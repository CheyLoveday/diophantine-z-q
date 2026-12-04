import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ChainModels
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.PinJ
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.CoreModels
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.PinJF

/-!
# The `j`-part of the start pin at a chain address (S2-chain, lane a3-iii)

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional`, proof (tex 3837–3866),
at a chain address on the staged `C_∅` (tex 3765–3767, 4142–4166).

* **`exists_pinJS`** (PROVED): a3-ii's frame-generic `PinJF` (a3-i's `PinJ` over a `PinFrame`)
  exists at SV2's chain frame `stagedFrame P`, from a3-i's generic
  layers (`CompJ.lim_jinj`, `lim_surj_core`, `CompJUnit`) and this lane's chain δ-inverses
  (`ChainModels`), given: the retained models of `C_∅` as explicit data `RX₀` on a set `G₀` in the
  ultrafilter (at the headline: the core's own, SV2 (ii)'s `rxOfChain`, so that the pin's limit
  model is the core's), the models of `selDS` / `selTS` (`hDT`, lane R1-chain), the old-place
  contractions with a uniform order bound (`OP`, `B`; lane S2-OP), the integrality of `O`, and the
  cycle condition on the classes `c`; its second conjunct says the limit model of `C_∅` it carries is
  HEq to `limCx U hU G₀ RX₀`, the limit of the given models (the tie that SV2's `ChainCoreT`
  consumes).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Contrib.OneProof.Ms7E9
open ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open ZInQ.Manuscript.RC.Uniform (Lambda)
open scoped PowerSeries.WithPiTopology Classical

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} {P : StagedPresentation C D F x Ψ}

/-- **The a3-i part of the start pin exists at the chain frame** (tex 3837–3866), with the given
retained models `RX₀` of `C_∅` on `G₀`. PROVED. -/
theorem exists_pinJS (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (S : Type) [CommRing S]
    [Algebra Lambda S] (O : Subring S) (c : ∀ s, ↑((selCx (selTS P s)).X 1))
    [∀ s, Fintype (Places C.K (P.S₀ s))]
    (hOinv : ∀ (a : Lambda) (n : ℕ), a ∉ twoX n → ∃ y ∈ O, y * algebraMap Lambda S a = 1)
    (hΛO : ∀ a : Lambda, algebraMap Lambda S a ∈ O)
    (hc : ∀ s, (selCx (selTS P s)).d 1 2 rfl (c s) = 0)
    (OP : ∀ s' (v : Places C.K (P.S₀ (s' + 1))), v.1 ∉ P.Pk → OldPlaceS P s' v)
    (B : ℕ) (hB : ∀ s', ∑ v, eAtS (OP s') v < B)
    {mX : ℕ × ℕ × ℕ} (G₀ : Set ℕ) (hG₀ : ∀ᶠ s in (U : Filter ℕ), s ∈ G₀)
    (RX₀ : ∀ s ∈ G₀, RModel mX.1 mX.2.1 mX.2.2 (selCx (selES P s)))
    (hDT : ∃ mY mZ : ℕ × ℕ × ℕ, ∀ᶠ s in (U : Filter ℕ),
      Nonempty (RModel mY.1 mY.2.1 mY.2.2 (selCx (selDS P s))) ∧
      Nonempty (RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (selTS P s)))) :
    ∃ J : PinJF (stagedFrame P) U S O c, J.mX = mX ∧ HEq J.X (limCx U hU G₀ RX₀) := by
  obtain ⟨mY, mZ, hM⟩ := hDT
  let G : Set ℕ := {s | 0 < s ∧ ∃ h : s ∈ G₀,
      Nonempty (RModel mY.1 mY.2.1 mY.2.2 (selCx (selDS P s))) ∧
      Nonempty (RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (selTS P s))) ∧ (RX₀ s h = RX₀ s h)}
  have hpos : ∀ᶠ s in (U : Filter ℕ), 0 < s :=
    hU (Filter.eventually_cofinite.mpr (by simp))
  have hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G := by
    filter_upwards [hpos, hG₀, hM] with s h1 h2 h3
    exact ⟨h1, h2, h3.1, h3.2, rfl⟩
  have hsub : G ⊆ G₀ := fun s h => h.2.1
  let RX : ∀ s ∈ G, RModel mX.1 mX.2.1 mX.2.2 (selCx (selES P s)) := fun s h => RX₀ s (hsub h)
  let RY : ∀ s ∈ G, RModel mY.1 mY.2.1 mY.2.2 (selCx (selDS P s)) :=
    fun s h => Classical.choice h.2.2.1
  let RZ : ∀ s ∈ G, RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (selTS P s)) :=
    fun s h => Classical.choice h.2.2.2.1
  let OC : ∀ s', OldContrS P s' := fun s' => oldContrOfS (OP s')
  have hδ : ulimS U G (fun s _ => δFS OC s) ∉ twoX B := by
    refine ulimS_not_mem U G _ B hG ?_
    have hBs : ∀ᶠ s in (U : Filter ℕ), B ≤ s :=
      hU (Filter.eventually_cofinite.mpr (by simpa using Set.finite_lt_nat B))
    filter_upwards [hBs] with s hs hsG
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hsG.1.ne'
    exact liftS_not_mem hs s'.succ_pos (hB s') _ _ (Units.isUnit _) (δProdS_spec (OP s'))
  obtain ⟨y0, hy0O, hy0⟩ := hOinv _ B hδ
  have hδu : IsUnit (algebraMap Lambda S (ulimS U G fun s _ => δFS OC s)) :=
    ⟨⟨_, y0, by rw [mul_comm]; exact hy0, hy0⟩, rfl⟩
  have hinv : ((hδu.unit⁻¹ : Sˣ) : S) = y0 :=
    Units.inv_eq_of_mul_eq_one_left (by rw [IsUnit.unit_spec]; exact hy0)
  set f := algebraMap Lambda S
  let cL := ulimVecOn U G (fun s h => classCoord (RZ s h) (c s))
  have hcz : ((ulimOn U G fun s h => (RZ s h).d1).map f) *ᵥ (f ∘ cL) = 0 := by
    have h0 : (ulimOn U G fun s h => (RZ s h).d1) *ᵥ cL = 0 := by
      rw [ulimOn_mulVec U hU]
      have : (fun s h => (RZ s h).d1 *ᵥ classCoord (RZ s h) (c s)) =
          fun s (_ : s ∈ G) => (0 : cD2 mZ.2.1 mZ.2.2 0 → StageRing s) := by
        funext s h
        rw [show classCoord (RZ s h) (c s) = pr1 (RZ s h) (c s) from rfl, ← pr2_d, hc, map_zero]
      rw [this, ulimVecOn_zero U hU G]
    funext b
    rw [← RingHom.map_mulVec, h0]
    exact map_zero f
  have core := lim_surj_core (U := U) (hU := hU) (G := G) (j := fun s => jDS P s) (RY := RY)
    (RZ := RZ) (δ := fun s _ => δFS OC s) (k1 := fun s _ => kOS OC s) (H := fun s _ => hOS OC s)
    (hP2 := fun s _ z hz => kOS_cycle OC s z hz) (hP4 := fun s _ z hz => δS_sub_jk OC s z hz)
    S hδu
  have hXeq : limCx U hU G RX = limCx U hU G₀ RX₀ := by
    have e0 := ulimOn_restrict U hU hsub hG (fun s h => (RX₀ s h).d0)
    have e1 := ulimOn_restrict U hU hsub hG (fun s h => (RX₀ s h).d1)
    have e2 := ulimOn_restrict U hU hsub hG (fun s h => (RX₀ s h).d2)
    unfold limCx
    congr 1
  refine ⟨{
    G := G, hG := hG, hpos := (fun s h => h.1), mX := mX, mY := mY, mZ := mZ,
    RX := RX, RY := RY, RZ := RZ,
    X := limCx U hU G RX, hX := ⟨rfl, rfl, rfl⟩,
    Y := limCx U hU G RY, hY := ⟨rfl, rfl, rfl⟩,
    Z := limCx U hU G RZ, hZ := ⟨rfl, rfl, rfl⟩,
    j0 := ulimOn U G (fun s h => mapCoord0 (RY s h) (RZ s h) (jDS P s)),
    j1 := ulimOn U G (fun s h => mapCoord1 (RY s h) (RZ s h) (jDS P s)),
    j2 := ulimOn U G (fun s h => mapCoord2 (RY s h) (RZ s h) (jDS P s)),
    j3 := ulimOn U G (fun s h => mapCoord3 (RY s h) (RZ s h) (jDS P s)),
    hj := ⟨rfl, rfl, rfl, rfl⟩, cL := cL, hcL := rfl,
    hjinj := lim_jinj (U := U) (hU := hU) (G := G) (j := fun s => jDS P s) (RY := RY) (RZ := RZ)
      (δ := fun s _ => δFS OC s) (k0 := fun s _ => kZS OC s) (k1 := fun s _ => kOS OC s)
      (hP1 := fun s _ z => kOS_d OC s z) (hP3 := fun s _ y => kOS_j OC s y) S hδu,
    hjsurj := (fun z hz => ⟨_, (core z hz).1, _, (core z hz).2⟩),
    zPerp := ((hδu.unit⁻¹ : Sˣ) : S) • ((ulimOn U G (sK1 G (fun s => jDS P s) RY RZ
      (fun s _ => δFS OC s) (fun s _ => kOS OC s) (fun s _ => hOS OC s)
      (fun s _ z hz => kOS_cycle OC s z hz) (fun s _ z hz => δS_sub_jk OC s z hz))).map f *ᵥ
        (f ∘ cL)),
    hzc := (core (f ∘ cL) hcz).1,
    hz := ⟨_, (core (f ∘ cL) hcz).2⟩,
    hzO := (fun b => ?_) }, rfl, heq_of_eq hXeq⟩
  rw [Pi.smul_apply, smul_eq_mul, hinv, ← RingHom.map_mulVec]
  exact O.mul_mem hy0O (hΛO _)

end ZInQ.Contrib.OneProof.Ms7Mx.SPW

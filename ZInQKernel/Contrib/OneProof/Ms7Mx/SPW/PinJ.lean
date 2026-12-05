import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Models

/-!
# The `j`-part of the start pin (a3-i): models, `j`, `hjinj`, `hjsurj`, `z^⊥` integral

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional`, proof (tex 3837–3866).
`PinJ N U S O c` collects exactly the fields of SPF ed2 `StartPinLim` that lane a3-i provides,
plus `hzO`: the coordinates of `z^⊥` lie in `O` (the input to `ha`, `a₀ = 0`). The remaining
seven fields `st`, `PD`, `hPD`, `lam`, `hlam`, `ha`, `hrep` are lane a3-ii's
(`λ = PD(−, z^⊥)`, `ha` from `hzO`, `hrep`, and the assembly into `StartPinLim`); `c`/`hc` are a2's
`cS`/`cS_closed`.

`exists_pinJ` (PROVED) builds it from:
* `hModels`: retained models of constant shape of the three complexes on a set in the
  ultrafilter (R1, lane a3-i-R1; for `selE` from `Ms7Mx.E9.exists_cx0_st0`);
* `OP`: at every stage and every old place a local contraction with scalar `≡ X^e · unit (mod 2)`
  and a uniform bound on `Σ e` (the old-place Galois inputs);
* `hO`: elements of `Λ` outside `(2, X^n)` are units of `O` (for `KHat`/`OAt2`:
  `inv_mem_OAt2`); `hΛO`: `Λ` maps into `O`;
* `hc`: the stage classes are cycles.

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
open ZInQ.Manuscript.RC.Uniform (Lambda)
open scoped PowerSeries.WithPiTopology Classical

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

/-- **The limit four-term complex of retained models.** Kind: definition. -/
def limCx (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (G : Set ℕ) {m0 m1 m2 : ℕ}
    {X : ∀ s, GCx (StageRing s)} (R : ∀ s ∈ G, RModel m0 m1 m2 (X s)) :
    FourCx Lambda (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2) where
  d0 := ulimOn U G fun s h => (R s h).d0
  d1 := ulimOn U G fun s h => (R s h).d1
  d2 := ulimOn U G fun s h => (R s h).d2
  d10 := by
    rw [← ulimOn_mul U hU]
    simp only [RModel.h10]
    exact ulimOn_zero U hU G
  d21 := by
    rw [← ulimOn_mul U hU]
    simp only [RModel.h21]
    exact ulimOn_zero U hU G

/-- **The fields of `StartPinLim` provided by a3-i**, plus `hzO` (`z^⊥` is `O`-integral). -/
structure PinJ (U : Ultrafilter ℕ) (S : Type) [CommRing S] [Algebra Lambda S] (O : Subring S)
    (c : ∀ s, ↑((selCx (SPF.selT N s)).X 1)) : Type 1 where
  G : Set ℕ
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G
  hpos : ∀ s ∈ G, 0 < s
  mX : ℕ × ℕ × ℕ
  mY : ℕ × ℕ × ℕ
  mZ : ℕ × ℕ × ℕ
  RX : ∀ s ∈ G, RModel mX.1 mX.2.1 mX.2.2 (selCx (selE N s))
  RY : ∀ s ∈ G, RModel mY.1 mY.2.1 mY.2.2 (selCx (selD N s))
  RZ : ∀ s ∈ G, RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (SPF.selT N s))
  X : FourCx Lambda (Fin mX.1) (cD1 mX.1 mX.2.1 0) (cD2 mX.2.1 mX.2.2 0) (Fin mX.2.2)
  hX : X.d0 = ulimOn U G (fun s h => (RX s h).d0) ∧ X.d1 = ulimOn U G (fun s h => (RX s h).d1) ∧
    X.d2 = ulimOn U G (fun s h => (RX s h).d2)
  Y : FourCx Lambda (Fin mY.1) (cD1 mY.1 mY.2.1 0) (cD2 mY.2.1 mY.2.2 0) (Fin mY.2.2)
  hY : Y.d0 = ulimOn U G (fun s h => (RY s h).d0) ∧ Y.d1 = ulimOn U G (fun s h => (RY s h).d1) ∧
    Y.d2 = ulimOn U G (fun s h => (RY s h).d2)
  Z : FourCx Lambda (Fin mZ.1) (cD1 mZ.1 mZ.2.1 0) (cD2 mZ.2.1 mZ.2.2 0) (Fin mZ.2.2)
  hZ : Z.d0 = ulimOn U G (fun s h => (RZ s h).d0) ∧ Z.d1 = ulimOn U G (fun s h => (RZ s h).d1) ∧
    Z.d2 = ulimOn U G (fun s h => (RZ s h).d2)
  j0 : Matrix (Fin mZ.1) (Fin mY.1) Lambda
  j1 : Matrix (cD1 mZ.1 mZ.2.1 0) (cD1 mY.1 mY.2.1 0) Lambda
  j2 : Matrix (cD2 mZ.2.1 mZ.2.2 0) (cD2 mY.2.1 mY.2.2 0) Lambda
  j3 : Matrix (Fin mZ.2.2) (Fin mY.2.2) Lambda
  hj : j0 = ulimOn U G (fun s h => mapCoord0 (RY s h) (RZ s h) (jD N s)) ∧
    j1 = ulimOn U G (fun s h => mapCoord1 (RY s h) (RZ s h) (jD N s)) ∧
    j2 = ulimOn U G (fun s h => mapCoord2 (RY s h) (RZ s h) (jD N s)) ∧
    j3 = ulimOn U G (fun s h => mapCoord3 (RY s h) (RZ s h) (jD N s))
  cL : cD1 mZ.1 mZ.2.1 0 → Lambda
  hcL : cL = ulimVecOn U G (fun s h => classCoord (RZ s h) (c s))
  hjinj : ∀ y : cD1 mY.1 mY.2.1 0 → S, (Y.d1.map (algebraMap Lambda S)) *ᵥ y = 0 →
    (∃ w : Fin mZ.1 → S, (j1.map (algebraMap Lambda S)) *ᵥ y =
      (Z.d0.map (algebraMap Lambda S)) *ᵥ w) →
    ∃ u : Fin mY.1 → S, y = (Y.d0.map (algebraMap Lambda S)) *ᵥ u
  hjsurj : ∀ z : cD1 mZ.1 mZ.2.1 0 → S, (Z.d1.map (algebraMap Lambda S)) *ᵥ z = 0 →
    ∃ y : cD1 mY.1 mY.2.1 0 → S, (Y.d1.map (algebraMap Lambda S)) *ᵥ y = 0 ∧
      ∃ w : Fin mZ.1 → S, (j1.map (algebraMap Lambda S)) *ᵥ y =
        z + (Z.d0.map (algebraMap Lambda S)) *ᵥ w
  zPerp : cD1 mY.1 mY.2.1 0 → S
  hzc : (Y.d1.map (algebraMap Lambda S)) *ᵥ zPerp = 0
  hz : ∃ w : Fin mZ.1 → S, (j1.map (algebraMap Lambda S)) *ᵥ zPerp =
    (algebraMap Lambda S ∘ cL) + (Z.d0.map (algebraMap Lambda S)) *ᵥ w
  /-- `z^⊥ = j^{-1} c(z)` is `O`-integral (the input to `ha`, `a₀ = 0`) -/
  hzO : ∀ b, zPerp b ∈ O

theorem ulimVecOn_zero (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (G : Set ℕ)
    {m : Type} : ulimVecOn U G (fun s _ => (0 : m → StageRing s)) = 0 := by
  funext a
  rw [ulimVecOn_eq, show (fun s (_ : s ∈ G) => colOf (0 : m → StageRing s)) =
    fun s _ => (0 : Matrix m Unit (StageRing s)) from rfl, ulimOn_zero U hU G]
  rfl

variable {N}

include N in
/-- **The a3-i part of the start pin exists** (tex 3837–3866), given the models (`hModels`), the
old-place contractions with a uniform order bound (`OP`, `B`), and the integrality facts `hO`,
`hΛO` of `O`. PROVED. -/
theorem exists_pinJ (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (S : Type) [CommRing S]
    [Algebra Lambda S] (O : Subring S) (c : ∀ s, ↑((selCx (SPF.selT N s)).X 1))
    [∀ s, Fintype (Places C.K (N.S₀ s))]
    (hOinv : ∀ (a : Lambda) (n : ℕ), a ∉ twoX n → ∃ y ∈ O, y * algebraMap Lambda S a = 1)
    (hΛO : ∀ a : Lambda, algebraMap Lambda S a ∈ O)
    (hc : ∀ s, (selCx (SPF.selT N s)).d 1 2 rfl (c s) = 0)
    (OP : ∀ s' (v : Places C.K (N.S₀ (s' + 1))), v.1 ∉ placesTwoN C.K ℓ → OldPlace N s' v)
    (B : ℕ) (hB : ∀ s', ∑ v, eAt (OP s') v < B)
    (hModels : ∃ mX mY mZ : ℕ × ℕ × ℕ, ∀ᶠ s in (U : Filter ℕ), 0 < s ∧
      Nonempty (RModel mX.1 mX.2.1 mX.2.2 (selCx (selE N s))) ∧
      Nonempty (RModel mY.1 mY.2.1 mY.2.2 (selCx (selD N s))) ∧
      Nonempty (RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (SPF.selT N s)))) :
    Nonempty (PinJ N U S O c) := by
  obtain ⟨mX, mY, mZ, hM⟩ := hModels
  let G : Set ℕ := {s | 0 < s ∧ Nonempty (RModel mX.1 mX.2.1 mX.2.2 (selCx (selE N s))) ∧
      Nonempty (RModel mY.1 mY.2.1 mY.2.2 (selCx (selD N s))) ∧
      Nonempty (RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (SPF.selT N s)))}
  have hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G := hM
  let RX : ∀ s ∈ G, RModel mX.1 mX.2.1 mX.2.2 (selCx (selE N s)) := fun s h => Classical.choice h.2.1
  let RY : ∀ s ∈ G, RModel mY.1 mY.2.1 mY.2.2 (selCx (selD N s)) :=
    fun s h => Classical.choice h.2.2.1
  let RZ : ∀ s ∈ G, RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (SPF.selT N s)) :=
    fun s h => Classical.choice h.2.2.2
  let OC : ∀ s', OldContr N s' := fun s' => oldContrOf (OP s')
  have hδ : ulimS U G (fun s _ => δF OC s) ∉ twoX B := by
    refine ulimS_not_mem U G _ B hG ?_
    have hBs : ∀ᶠ s in (U : Filter ℕ), B ≤ s :=
      hU (Filter.eventually_cofinite.mpr (by simpa using Set.finite_lt_nat B))
    filter_upwards [hBs] with s hs hsG
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hsG.1.ne'
    exact liftS_not_mem hs s'.succ_pos (hB s') _ _ (Units.isUnit _) (δProd_spec (OP s'))
  obtain ⟨y0, hy0O, hy0⟩ := hOinv _ B hδ
  have hδu : IsUnit (algebraMap Lambda S (ulimS U G fun s _ => δF OC s)) :=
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
  have core := lim_surj_core (U := U) (hU := hU) (G := G) (j := fun s => jD N s) (RY := RY)
    (RZ := RZ) (δ := fun s _ => δF OC s) (k1 := fun s _ => kO OC s) (H := fun s _ => hO OC s)
    (hP2 := fun s _ z hz => kO_cycle OC s z hz) (hP4 := fun s _ z hz => δ_sub_jk OC s z hz)
    S hδu
  refine ⟨{
    G := G, hG := hG, hpos := (fun s h => h.1), mX := mX, mY := mY, mZ := mZ,
    RX := RX, RY := RY, RZ := RZ,
    X := limCx U hU G RX, hX := ⟨rfl, rfl, rfl⟩,
    Y := limCx U hU G RY, hY := ⟨rfl, rfl, rfl⟩,
    Z := limCx U hU G RZ, hZ := ⟨rfl, rfl, rfl⟩,
    j0 := ulimOn U G (fun s h => mapCoord0 (RY s h) (RZ s h) (jD N s)),
    j1 := ulimOn U G (fun s h => mapCoord1 (RY s h) (RZ s h) (jD N s)),
    j2 := ulimOn U G (fun s h => mapCoord2 (RY s h) (RZ s h) (jD N s)),
    j3 := ulimOn U G (fun s h => mapCoord3 (RY s h) (RZ s h) (jD N s)),
    hj := ⟨rfl, rfl, rfl, rfl⟩, cL := cL, hcL := rfl,
    hjinj := lim_jinj (U := U) (hU := hU) (G := G) (j := fun s => jD N s) (RY := RY) (RZ := RZ)
      (δ := fun s _ => δF OC s) (k0 := fun s _ => kZ OC s) (k1 := fun s _ => kO OC s)
      (hP1 := fun s _ z => kO_d OC s z) (hP3 := fun s _ y => kO_j OC s y) S hδu,
    hjsurj := (fun z hz => ⟨_, (core z hz).1, _, (core z hz).2⟩),
    zPerp := ((hδu.unit⁻¹ : Sˣ) : S) • ((ulimOn U G (sK1 G (fun s => jD N s) RY RZ
      (fun s _ => δF OC s) (fun s _ => kO OC s) (fun s _ => hO OC s)
      (fun s _ z hz => kO_cycle OC s z hz) (fun s _ z hz => δ_sub_jk OC s z hz))).map f *ᵥ
        (f ∘ cL)),
    hzc := (core (f ∘ cL) hcz).1,
    hz := ⟨_, (core (f ∘ cL) hcz).2⟩,
    hzO := (fun b => ?_) }⟩
  rw [Pi.smul_apply, smul_eq_mul, hinv, ← RingHom.map_mulVec]
  exact O.mul_mem hy0O (hΛO _)

/-- A start state forgets to a retained model. Kind: definition. -/
def RModel.ofCMState {A : Type} [CommRing A] {m0 m1 m2 : ℕ} {X : GCx A}
    (st : CMState m0 m1 m2 X 0) : RModel m0 m1 m2 X :=
  ⟨st.d0, st.d1, st.d2, st.h10, st.h21, st.R⟩

/-- **Retained models of `C_∅`** from the PROVED `Ms7Mx.E9.exists_cx0_st0` (with `z = 0`,
`λ = 0`). PROVED. -/
theorem exists_models_E (N : NoChainPres C D F x Ψ)
    (h410 : RankCounts.MilneADT_I_4_10_totallyComplex)
    (h51 : RankCounts.MilneADT_I_5_1_totallyComplex) (h28 : Limits.MilneADT_I_2_8)
    (h23 : Limits.MilneADT_I_2_3_trivial)
    (hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo)
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hS₁ : S₁.Finite)
    (hsub : ∀ s, N.S₀ s ⊆ S₁ ∪ placesOf C.K (Ψ.r s : ℤ))
    (hsplit : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape.MovingPrimesSplit Ψ)
    (G : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) :
    ∃ mX : ℕ × ℕ × ℕ, ∀ᶠ s in (U : Filter ℕ), s ∈ G ∧
      Nonempty (RModel mX.1 mX.2.1 mX.2.2 (selCx (selE N s))) := by
  obtain ⟨m0, m1, m2, h⟩ := ZInQ.Contrib.OneProof.Ms7Mx.E9.exists_cx0_st0 N h410 h51 h28 h23
    hlcd hloc hglob hk0 hS₁ hsub hsplit G U hpos hG (fun _ => 0) (fun _ => map_zero _)
    (fun _ => 0) (fun _ => LinearMap.zero_comp _)
  exact ⟨(m0, m1, m2), h.mono fun s ⟨hs, ⟨st⟩⟩ => ⟨hs, ⟨RModel.ofCMState st⟩⟩⟩

open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun in
/-- **The a3-i part of the start pin over `KHat`, `O = 𝒪`, at the no-chain presentation**:
from the counted inputs of `exists_cx0_st0` (models of `C_∅`), the models of `selD`/`selT`
(`hDT`, lane a3-i-R1), and the old-place contractions (`OP`, `B`). PROVED. -/
theorem exists_pinJ_KHat (N : NoChainPres C D F x Ψ)
    (h410 : RankCounts.MilneADT_I_4_10_totallyComplex)
    (h51 : RankCounts.MilneADT_I_5_1_totallyComplex) (h28 : Limits.MilneADT_I_2_8)
    (h23 : Limits.MilneADT_I_2_3_trivial)
    (hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo)
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hS₁ : S₁.Finite)
    (hsub : ∀ s, N.S₀ s ⊆ S₁ ∪ placesOf C.K (Ψ.r s : ℤ))
    (hsplit : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape.MovingPrimesSplit Ψ)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (c : ∀ s, ↑((selCx (SPF.selT N s)).X 1)) (hc : ∀ s, (selCx (SPF.selT N s)).d 1 2 rfl (c s) = 0)
    [∀ s, Fintype (Places C.K (N.S₀ s))]
    (OP : ∀ s' (v : Places C.K (N.S₀ (s' + 1))), v.1 ∉ placesTwoN C.K ℓ → OldPlace N s' v)
    (B : ℕ) (hB : ∀ s', ∑ v, eAt (OP s') v < B)
    (hDT : ∃ mY mZ : ℕ × ℕ × ℕ, ∀ᶠ s in (U : Filter ℕ),
      Nonempty (RModel mY.1 mY.2.1 mY.2.2 (selCx (selD N s))) ∧
      Nonempty (RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (SPF.selT N s)))) :
    Nonempty (PinJ N U ZInQ.Contrib.OneProof.Ms7Mx.LimFun.KHat
      ZInQ.Contrib.OneProof.Ms7Mx.LimFun.OAt2 c) := by
  have hpos : ∀ᶠ s in (U : Filter ℕ), s ∈ {s : ℕ | 0 < s} :=
    hU (Filter.eventually_cofinite.mpr (by simp))
  obtain ⟨mX, hX⟩ := exists_models_E N h410 h51 h28 h23 hlcd hloc hglob hk0 hS₁ hsub hsplit
    {s | 0 < s} U (fun _ h => h) hpos
  obtain ⟨mY, mZ, hYZ⟩ := hDT
  refine exists_pinJ U hU _ _ c (fun a n h => inv_mem_OAt2 a n h)
    ZInQ.Contrib.OneProof.Ms7Mx.LimFun.algebraMap_lambda_mem_OAt2 hc OP B hB
    ⟨mX, mY, mZ, ?_⟩
  filter_upwards [hX, hYZ] with s h1 h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun in
/-- **CP-c: the a3-i part of the start pin from the old-place local data** (`dat`, lane S2-OP:
M1–M4 and the coefficient-module glue), with the uniform order bound from `ncard_S₀_le`.
PROVED. -/
theorem exists_pinJ_of_oldData (N : NoChainPres C D F x Ψ)
    (h410 : RankCounts.MilneADT_I_4_10_totallyComplex)
    (h51 : RankCounts.MilneADT_I_5_1_totallyComplex) (h28 : Limits.MilneADT_I_2_8)
    (h23 : Limits.MilneADT_I_2_3_trivial)
    (hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo)
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness) (hk0 : D.kfin < 0)
    (h2 : Module.finrank ℚ C.K = 2)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hS₁ : S₁.Finite)
    (hsub : ∀ s, N.S₀ s ⊆ S₁ ∪ placesOf C.K (Ψ.r s : ℤ))
    (hsplit : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape.MovingPrimesSplit Ψ)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (c : ∀ s, ↑((selCx (SPF.selT N s)).X 1)) (hc : ∀ s, (selCx (SPF.selT N s)).d 1 2 rfl (c s) = 0)
    (dat : ∀ s' (v : Places C.K (N.S₀ (s' + 1))), v.1 ∉ placesTwoN C.K ℓ →
      ActiveData N s' v ⊕ MovingData N s' v)
    (hDT : ∃ mY mZ : ℕ × ℕ × ℕ, ∀ᶠ s in (U : Filter ℕ),
      Nonempty (RModel mY.1 mY.2.1 mY.2.2 (selCx (selD N s))) ∧
      Nonempty (RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (SPF.selT N s)))) :
    Nonempty (PinJ N U ZInQ.Contrib.OneProof.Ms7Mx.LimFun.KHat
      ZInQ.Contrib.OneProof.Ms7Mx.LimFun.OAt2 c) := by
  have hfin := ZInQ.Contrib.OneProof.Ms7Mx.E9.ncard_S₀_le N h2 hS₁ hsub
  let _ : ∀ s, Fintype (Places C.K (N.S₀ s)) := fun s => (hfin s).2.fintype
  refine exists_pinJ_KHat N h410 h51 h28 h23 hlcd hloc hglob hk0 hS₁ hsub hsplit U hU c hc
    (fun s' v hv => OldPlace.ofData (dat s' v hv)) (4 * (S₁.ncard + 2) + 1) (fun s' => ?_) hDT
  refine lt_of_le_of_lt (sum_eAt_le (dat s')) (Nat.lt_succ_of_le ?_)
  refine Nat.mul_le_mul_left 4 (le_trans (le_of_eq ?_) (hfin (s' + 1)).1)
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end ZInQ.Contrib.OneProof.Ms7Mx.SPW

import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.DattNC
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPStaged

/-!
# S2-datT: the moving-place `datT` at chain addresses (the staged `LocPlaceTS`)

Manuscript `diophantine_zq.tex`, tex 3756–3766, at a chain address: the old places of the staged
support `P.S₀ (s'+1)` outside `P.Pk` are active or moving exactly as at a no-chain address, and the
same contractions apply to the staged dual module `famMDS P` (S2-OP's `OPStaged`). At a moving
place, CP-1's frame-generic `Datt.frobContractionC` with Cayley–Hamilton from D4's term; at an
active place, a3-ii's `LocPlaceTS.ofU` of S2-OP's `activeUS`.

* `Datt.famMDS_charpoly_of`, `Datt.alphaDS_eq_stageMap`, `Datt.constantCoeff_dform` (PROVED);
* `Datt.movingTS` (definition);
* **`Datt.datTS`**, **`Datt.datTSB`** (definitions): `∀ s' v, v.1 ∉ P.Pk → LocPlaceTS P b s' v`,
  `b = max 2 (2 cE)`, and the bundled `Σ b, …`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (stageEquiv stageIdeal stageMap)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion TateS)
open ZInQ.Manuscript.RC.Local (IsIwasawaTriple)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (alphaDS famMDS)
open ZInQKernel.OneProof.R16.MovingTraceDet (act)
open TauCeti ValuativeRel

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] ZInQ.Contrib.OneProof.Ms7Mx.SlotView.alphaDS_isOpenKer
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSModule
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSSMulComm
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSContinuousConstSMul
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSFree

namespace Datt

/-- **The central value of the Λ-lift** for a lift `L` of `α^{-1}(φ)` with central value `ε`:
`r (1 − ε a + r)²` (with `S_Λ = Σ_{i<r} (1 + X w)^i`). PROVED. -/
theorem constantCoeff_dform (L w : Lambda) (ε : ℤˣ)
    (hL : PowerSeries.constantCoeff L = ((ε : ℤ) : ℤ_[2])) (a : ℤ) (r : ℕ) :
    PowerSeries.constantCoeff
      (((∑ i ∈ Finset.range r, (1 + PowerSeries.X * w) ^ i) ^ 2 -
          (∑ i ∈ Finset.range r, (1 + PowerSeries.X * w) ^ i) * (L * (a : Lambda)) +
            L ^ 2 * ((r : ℤ) : Lambda)) *
        (1 - L * (a : Lambda) + L ^ 2 * ((r : ℤ) : Lambda))) =
      (r : ℤ_[2]) * ((1 - (ε : ℤ) * a + r : ℤ) : ℤ_[2]) ^ 2 := by
  have hS : PowerSeries.constantCoeff (∑ i ∈ Finset.range r, (1 + PowerSeries.X * w) ^ i :
      Lambda) = (r : ℤ_[2]) := by
    rw [map_sum]
    simp
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_intCast, hS, hL]
  rcases Int.units_eq_one_or ε with hε | hε <;> rw [hε] <;> push_cast <;> ring

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F x Ψ)
  {s' : ℕ} {v : Places C.K (P.S₀ (s' + 1))}

/-- **Cayley–Hamilton for `φ` on the staged dual module** with integer trace `a` and norm `r`.
PROVED. -/
theorem famMDS_charpoly_of (φ : Gloc C.K v.1) (a r : ℤ)
    (hT : ∀ Q : TateS C.K (P.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K),
      act _ _ (locMap C.K (P.S₀ (s' + 1)) v.1 φ) (act _ _ (locMap C.K (P.S₀ (s' + 1)) v.1 φ) Q) -
        (a : ℤ_[2]) • act _ _ (locMap C.K (P.S₀ (s' + 1)) v.1 φ) Q + (r : ℤ_[2]) • Q = 0)
    (m : ResMod (locMap C.K (P.S (s' + 1)) v.1) (famMDS P (s' + 1) (s' + 1))) :
    φ • φ • m - (stageEquiv (s' + 1)).symm
        ((alphaDS P (s' + 1) (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 φ) : Acoef (s' + 1)) *
          (a : Acoef (s' + 1))) • φ • m +
      (stageEquiv (s' + 1)).symm
        ((alphaDS P (s' + 1) (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 φ) : Acoef (s' + 1)) ^ 2 *
          (r : Acoef (s' + 1))) • m = 0 := by
  rw [OP.famMDS_scalar_eq, OP.famMDS_scalar_eq, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply, OP.famMDS_smul_eq P (s' + 1) v φ (φ • m),
    OP.famMDS_smul_eq P (s' + 1) v φ m]
  exact OP.coefMod_charpoly (Acoef (s' + 1)) (alphaDS P (s' + 1) (s' + 1))
    (TorsS C.K (P.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (s' + 1) : ℕ) : ℤ))
    (locMap C.K (P.S₀ (s' + 1)) v.1 φ) a r
    (torsS_charpoly (locMap C.K (P.S₀ (s' + 1)) v.1 φ) a r (s' + 1) hT) m

omit [(Ecurve ℓ).IsElliptic] in
/-- **`α^{-1}(g)` (staged) is the stage image of `(liftU ε e)⁻¹`.** PROVED. -/
theorem alphaDS_eq_stageMap (s : ℕ) (g : GKS C.K (P.S₀ s)) :
    (alphaDS P s s g : Acoef s) = stageMap s
      (((liftU (quadChar (P.sh s) (P.hs s) (P.hs0 s) g)
        (Multiplicative.toAdd (P.ξ s g)).val)⁻¹ : Lambdaˣ) : Lambda) := by
  have hU : Units.map (stageMap s).toMonoidHom (liftU (quadChar (P.sh s) (P.hs s) (P.hs0 s) g)
      (Multiplicative.toAdd (P.ξ s g)).val) =
      intUnitsTo (Acoef s) (quadChar (P.sh s) (P.hs s) (P.hs0 s) g) * expU s (P.ξ s g) := by
    ext
    show stageMap s (liftU _ _ : Lambda) = _
    rw [stageMap_liftU, Units.val_mul]
    rfl
  rw [OP.alphaDS_eq, ← hU, ← map_inv, Units.coe_map]
  rfl

/-- **The staged `LocPlaceTS` datum at a moving place.** Definition. -/
def movingTS {φ σ : Gloc C.K v.1} {Pw : Subgroup (Gloc C.K v.1)}
    (hT : IsIwasawaTriple C.K v.1 φ σ Pw) (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal)
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} [HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)]
    (hvS' : v.1 ∉ S')
    (hodd : Odd (Multiplicative.toAdd (P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ))).val)
    (hχ : quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1))
      (locMap C.K (P.S₀ (s' + 1)) v.1 σ) = 1)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hgood : ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) r)
    (hN : Ideal.absNorm v.1.asIdeal = r)
    (hq : Nat.card (IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation (v.1.adicCompletion C.K)).integer) = r)
    {cE : ℕ} (hTB : ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE r) :
    LocPlaceTS P (max 2 (2 * cE)) s' v :=
  let ε := quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1))
    (locMap C.K (P.S₀ (s' + 1)) v.1 φ)
  let L : Lambda := ((liftU ε
    (Multiplicative.toAdd (P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 φ))).val)⁻¹ : Lambdaˣ)
  let t := (stageEquiv (s' + 1)).symm ((alphaDS P (s' + 1) (s' + 1)
    (locMap C.K (P.S₀ (s' + 1)) v.1 φ) : Acoef (s' + 1)) * ((Ecurve ℓ).LFunction r : Acoef (s' + 1)))
  let n := (stageEquiv (s' + 1)).symm ((alphaDS P (s' + 1) (s' + 1)
    (locMap C.K (P.S₀ (s' + 1)) v.1 φ) : Acoef (s' + 1)) ^ 2 * ((r : ℤ) : Acoef (s' + 1)))
  let w := (OP.movCS_hcX P σ hodd hχ).choose
  have hm : ¬ (2 : ℤ) ^ (cE + 1) ∣ (1 - (ε : ℤ) * (Ecurve ℓ).LFunction r + r) := by
    rcases Int.units_eq_one_or ε with hε | hε
    · rw [hε, Units.val_one, one_mul]
      exact hTB.2.2.2
    · rw [hε, Units.val_neg, Units.val_one, neg_one_mul, sub_neg_eq_add]
      exact hTB.2.2.1
  have hmk : ∀ z : ℤ, ∀ k : ℕ, Ideal.Quotient.mk (stageIdeal (s' + 1)) (L ^ k * z) =
      (stageEquiv (s' + 1)).symm ((alphaDS P (s' + 1) (s' + 1)
        (locMap C.K (P.S₀ (s' + 1)) v.1 φ) : Acoef (s' + 1)) ^ k * (z : Acoef (s' + 1))) :=
    fun z k => by
      apply (stageEquiv (s' + 1)).injective
      rw [ZInQ.Manuscript.RC.Limits.stageEquiv_mk, RingEquiv.apply_symm_apply, map_mul, map_pow,
        map_intCast, ← alphaDS_eq_stageMap]
  { δ := ((∑ i ∈ Finset.range (Nat.card 𝓀[v.1.adicCompletion C.K]), OP.movCS P σ ^ i) ^ 2 -
        (∑ i ∈ Finset.range (Nat.card 𝓀[v.1.adicCompletion C.K]), OP.movCS P σ ^ i) * t + n) *
          (1 - t + n)
    LC := frobContractionC φ σ (TauCeti.inertiaSubgroup (v.1.adicCompletion C.K)) Pw _
      (OP.iwasawa_closure_frob_sup_inertia hT) (OP.iwasawa_inertia_le_closure hT)
      (OP.iwasawa_rel_odd hT h2).1
      (OP.iwasawa_ev1_eq_zero_on_wild hT h2 (fun g hg m => OP.proP_trivialS P hT h2 hvS' g hg m)
        (s' + 1) (OP.famMDS_two_pow P (s' + 1) v))
      (OP.movCS P σ) (OP.famMDS_smul_of_fixT P σ (OP.inertia_fixes_torsS' P hvS' σ hT.mem_inertia))
      t n (famMDS_charpoly_of P φ _ _ (fun Q => by
        have h := ZInQ.Contrib.OneProof.Ms3StageInverseChain.act_charpoly_of_isArithFrobeniusLift
          (C := C) (S := P.S₀ (s' + 1)) (fun k => HasFullTwoTorsion.full k) v hr hr2 hgood hN φ
          hT.frob Q
        rw [Int.cast_natCast]
        exact h))
    d := ((∑ i ∈ Finset.range r, (1 + PowerSeries.X * w) ^ i) ^ 2 -
          (∑ i ∈ Finset.range r, (1 + PowerSeries.X * w) ^ i) * (L * (Ecurve ℓ).LFunction r) +
            L ^ 2 * ((r : ℤ) : Lambda)) * (1 - L * (Ecurve ℓ).LFunction r + L ^ 2 * ((r : ℤ) : Lambda))
    hd := by
      have hc : Ideal.Quotient.mk (stageIdeal (s' + 1)) (1 + PowerSeries.X * w) = OP.movCS P σ := by
        rw [map_add, map_one, ← (OP.movCS_hcX P σ hodd hχ).choose_spec.2, add_sub_cancel]
      have hS : Ideal.Quotient.mk (stageIdeal (s' + 1))
          (∑ i ∈ Finset.range r, (1 + PowerSeries.X * w) ^ i) =
            ∑ i ∈ Finset.range (Nat.card 𝓀[v.1.adicCompletion C.K]), OP.movCS P σ ^ i := by
        rw [map_sum]
        simp only [map_pow, hc]
        rw [← hq]
      have h1 := hmk ((Ecurve ℓ).LFunction r) 1
      have h2' := hmk (r : ℤ) 2
      rw [pow_one, pow_one] at h1
      rw [map_dform, hS, h1, h2']
    k := 2 * jOf _ cE hm
    hk := by
      have := jOf_le _ cE hm
      omega
    u := (ZInQ.Manuscript.RC.Wiring.isUnit_natCast_zTwo (hr.odd_of_ne_two hr2)).unit *
      uOf _ cE hm ^ 2
    hcc := by
      rw [constantCoeff_dform L w ε (constantCoeff_liftU_inv _ _) _ r, eq_jOf _ cE hm,
        Units.val_mul, IsUnit.unit_spec, Units.val_pow_eq_pow_val]
      ring }

open Classical in
/-- **The staged `datT`**: `LocPlaceTS.ofU` of S2-OP's `activeUS` at the active places, `movingTS`
at the moving places, at every old place of the staged support outside `P.Pk`. Definition. -/
def datTS (I : OP.DatInputs (C := C) (x := x) (Ψ := Ψ))
    (hS₀P : ∀ s, P.S₀ s = placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ Ψ.Sr s)
    (hsplit : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape.MovingPrimesSplit Ψ)
    (hR : ∀ s, (Ψ.r s).Prime ∧ Ψ.r s ≠ 2 ∧
      ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) (Ψ.r s))
    (cE : ℕ) (hTB : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (Ψ.r s))
    (s' : ℕ) (v : Places C.K (P.S₀ (s' + 1))) (hPk : v.1 ∉ P.Pk) :
    LocPlaceTS P (max 2 (2 * cE)) s' v :=
  haveI := I.full'
  have h2N : v.1 ∉ placesTwoN C.K ℓ := by rw [← P.hPk]; exact hPk
  have h2 := OP.two_not_mem_of_not_twoN h2N
  have hvS' : v.1 ∉ I.S' := fun h => h2N (I.hS' h)
  have hT := (OP.exists_tripleS I v h2N).choose_spec.choose_spec.choose_spec
  if hA : ∃ q ∈ F.Q, F.lam q x = 1 ∧ (v.1 = Ψ.orient q ∨ v.1 = Ψ.orientBar q) then
    LocPlaceTS.ofU (OP.activeUS P hT h2 hvS'
      (by
        obtain ⟨q, hq, hlam, hv⟩ := hA
        exact I.hdisj (s' + 1) v.1 (OP.active_mem_placesOf I.hsplit hq hlam hv))
      (by
        obtain ⟨q, hq, hlam, hv⟩ := hA
        exact OP.active_chiS I.hF I.hsplit v hq hlam hv hT h2)) rfl (le_max_left _ _)
  else
    have hmov : v.1 ∈ placesOf C.K (Ψ.r (s' + 1) : ℤ) :=
      (OP.oldPlace_cases x Ψ I.hsplit (I.hex (s' + 1)) (hS₀P (s' + 1)) v.2 h2N).resolve_left hA
    have hcard : Nat.card (𝓞 C.K ⧸ v.1.asIdeal) = Ψ.r (s' + 1) := by
      obtain ⟨w', hw', hne⟩ := Set.exists_ne_of_one_lt_ncard
        (s := placesOf C.K ((Ψ.r (s' + 1) : ℕ) : ℤ)) (by have := hsplit (s' + 1); omega) v.1
      have hv := hmov
      simp only [placesOf, Set.mem_ofPred_eq, Int.cast_natCast] at hv hw'
      exact ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.card_residue_of_two_places I.hdeg.le _
        (hR (s' + 1)).1 v.1 w' hv hw' hne.symm
    movingTS P hT h2 hvS'
      (by
        rw [OP.xiS_locMap P]
        exact OP.psi_odd_moving' Ψ (by omega) I.hdeg (I.Cc (s' + 1)) (I.hκ (s' + 1))
          (I.hconj (s' + 1)) hmov hT h2)
      (OP.quadChar_eq_one_of_unram
        (show ZInQ.Contrib.OneProof.Ms4Address.pinnedSupport ℓ (F.h x) ∅ ⊆ P.S₀ (s' + 1) by
          show placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ ∅ ⊆ _
          rw [hS₀P (s' + 1)]
          exact Set.union_subset_union_right _ (Set.empty_subset _))
        _ _ _
        (ZInQ.Contrib.OneProof.Ms4Address.exists_sqrt_pinned (ℓ := ℓ)
          (Family.h_ne_zero I.hF x) ∅).choose
        (ZInQ.Contrib.OneProof.Ms4Address.exists_sqrt_pinned (ℓ := ℓ)
          (Family.h_ne_zero I.hF x) ∅).choose_spec.1
        (by
          show v.1 ∉ placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ ∅
          simp only [Set.union_empty, Set.mem_union, not_or]
          exact ⟨h2N, fun hh => I.hdisj (s' + 1) v.1 hh (by rw [I.hex]; exact hmov)⟩)
        _ hT.mem_inertia)
      (hR (s' + 1)).1 (hR (s' + 1)).2.1 (hR (s' + 1)).2.2
      (by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hcard)
      (by rw [ZInQ.Manuscript.RC.Local.natCard_residueField_adicCompletion]; exact hcard)
      (hTB (s' + 1))

/-- **The bundled staged `datT`** `⟨b, datTS⟩`. Definition. -/
def datTSB (I : OP.DatInputs (C := C) (x := x) (Ψ := Ψ))
    (hS₀P : ∀ s, P.S₀ s = placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ Ψ.Sr s)
    (hsplit : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape.MovingPrimesSplit Ψ)
    (hR : ∀ s, (Ψ.r s).Prime ∧ Ψ.r s ≠ 2 ∧
      ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) (Ψ.r s))
    (cE : ℕ) (hTB : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (Ψ.r s)) :
    Σ b : ℕ, ∀ s' (v : Places C.K (P.S₀ (s' + 1))), v.1 ∉ P.Pk → LocPlaceTS P b s' v :=
  ⟨max 2 (2 * cE), datTS P I hS₀P hsplit hR cE hTB⟩

end Datt

end ZInQ.Contrib.OneProof.Ms7Mx.SPW

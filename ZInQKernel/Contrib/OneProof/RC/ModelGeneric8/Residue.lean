import ZInQKernel.Contrib.OneProof.RC.ModelGeneric8.Cardinal
import ZInQKernel.Contrib.OneProof.SZThm33.GeomResidueField
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.P2M.Sol.S_WittVector_exists_valuationSubring_lift_with_transcendental
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-! **The residue field of a valuation subring of `K'` over `W(k)`** (rc-model-generic8, item 2
(e1)(i)).

Let `k` be algebraically closed of characteristic `ell`, `W(k) = WittVector ell k`,
`K' = AlgebraicClosure (FractionRing W(k))` (`LiftField`) and `j : W(k) → K'` the canonical map
(`wittToLift`). Let `A` be a valuation subring of `K'` with `j(W(k)) ⊆ A` and `W(k) → A` local
(`exists_dominating`, from Mathlib's `IsLocalRing.exists_factor_valuationRing`).

* `mem_range_of_mem`: an element of `FractionRing W(k)` whose image lies in `A` comes from `W(k)`
  (`W(k)` is a valuation ring, and `W(k) → A` reflects units). So `A` lies over `W(k)`.
* `residueMap_bijective`: the vendored `residueMap : k → ResidueField A` (with
  `residueMap (constantCoeff w) = residue A (j w)`) is bijective: `ResidueField A` is algebraic over
  the residue field of `A.comap (FractionRing W(k) → K')` (`SZRaynaud.Ambient.residue_isAlgebraic_of_isAlgebraic`),
  whose elements are residues of elements of `W(k)`, and `k` is algebraically closed.
* `residueEquiv` (`ψ`): its inverse, `ResidueField A ≃+* k`, with
  `residueEquiv_residue : ψ (residue A (j w)) = constantCoeff w`.

Provenance: on the spot (c). -/

set_option autoImplicit false

noncomputable section

namespace ZInQ.Manuscript.RC.ModelGeneric8

open IsLocalRing

variable (ell : ℕ) [Fact ell.Prime] (k : Type) [Field k] [CharP k ell]

/-- The canonical map `W(k) → K'`. -/
def wittToLift : WittVector ell k →+* LiftField ell k :=
  (algebraMap (FractionRing (WittVector ell k)) (LiftField ell k)).comp
    (algebraMap (WittVector ell k) (FractionRing (WittVector ell k)))

theorem wittToLift_injective : Function.Injective (wittToLift ell k) :=
  (algebraMap (FractionRing (WittVector ell k)) (LiftField ell k)).injective.comp
    (IsFractionRing.injective (WittVector ell k) (FractionRing (WittVector ell k)))

variable [IsAlgClosed k]

/-- A valuation subring of `K'` dominating `W(k)` (Mathlib's
`IsLocalRing.exists_factor_valuationRing`). -/
theorem exists_dominating : ∃ (A : ValuationSubring (LiftField ell k))
    (hA : ∀ w, wittToLift ell k w ∈ A),
    IsLocalHom ((wittToLift ell k).codRestrict A.toSubring hA) :=
  IsLocalRing.exists_factor_valuationRing (wittToLift ell k)

variable {ell k} (A : ValuationSubring (LiftField ell k)) (hA : ∀ w, wittToLift ell k w ∈ A)

/-- The map `W(k) → A`. -/
def wittToA : WittVector ell k →+* A :=
  (wittToLift ell k).codRestrict A.toSubring hA

@[simp] theorem wittToA_coe (w : WittVector ell k) :
    (wittToA A hA w : LiftField ell k) = wittToLift ell k w := rfl

/-- `A` lies over `W(k)`: an element of the fraction field whose image lies in `A` comes from
`W(k)`. -/
theorem mem_range_of_mem [IsLocalHom (wittToA A hA)] (y : FractionRing (WittVector ell k))
    (hy : algebraMap (FractionRing (WittVector ell k)) (LiftField ell k) y ∈ A) :
    ∃ w : WittVector ell k, algebraMap (WittVector ell k) (FractionRing (WittVector ell k)) w = y := by
  rcases ValuationRing.isInteger_or_isInteger (WittVector ell k) y with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact ⟨w, hw⟩
  by_cases hy0 : y = 0
  · exact ⟨0, by rw [map_zero, hy0]⟩
  by_cases hu : IsUnit w
  · obtain ⟨u, rfl⟩ := hu
    refine ⟨↑u⁻¹, ?_⟩
    have h1 : algebraMap (WittVector ell k) (FractionRing (WittVector ell k)) ↑u⁻¹ *
        algebraMap (WittVector ell k) (FractionRing (WittVector ell k)) ↑u = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [hw] at h1
    calc _ = (y⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left h1
      _ = y := inv_inv y
  · exfalso
    apply hu
    have hmul : wittToA A hA w *
        (⟨algebraMap (FractionRing (WittVector ell k)) (LiftField ell k) y, hy⟩ : A) = 1 := by
      apply Subtype.ext
      change wittToLift ell k w * algebraMap _ (LiftField ell k) y = 1
      rw [wittToLift, RingHom.comp_apply, hw, ← map_mul, inv_mul_cancel₀ hy0, map_one]
    exact IsLocalHom.map_nonunit (f := wittToA A hA) w (IsUnit.of_mul_eq_one _ hmul)

open P2MW.S_WittVector_exists_valuationSubring_lift_with_transcendental.WittLift in
/-- The vendored residue map `k → ResidueField A`. -/
abbrev residueMapA [IsLocalHom (wittToA A hA)] : k →+* ResidueField A :=
  residueMap ell k (wittToA A hA)

open P2MW.S_WittVector_exists_valuationSubring_lift_with_transcendental.WittLift in
theorem residueMapA_constantCoeff [IsLocalHom (wittToA A hA)] (w : WittVector ell k) :
    residueMapA A hA (WittVector.constantCoeff w) = residue A (wittToA A hA w) :=
  residueMap_constantCoeff ell k (wittToA A hA) w

/-- **`k → ResidueField A` is bijective.** -/
theorem residueMapA_bijective [IsLocalHom (wittToA A hA)] : Function.Bijective (residueMapA A hA) := by
  classical
  let F := FractionRing (WittVector ell k)
  let O : ValuationSubring F := A.comap (algebraMap F (LiftField ell k))
  have hw : A.comap (algebraMap F (LiftField ell k)) = O := rfl
  have halg := SZRaynaud.Ambient.residue_isAlgebraic_of_isAlgebraic hw
  letI := (ReductGlue.resMap hw).toAlgebra
  -- every residue of `O` is a residue of `W(k)`
  have hres : ∀ o : ResidueField O, ∃ a : k, residueMapA A hA a = ReductGlue.resMap hw o := by
    intro o
    obtain ⟨o, rfl⟩ := residue_surjective o
    obtain ⟨w, hw'⟩ := mem_range_of_mem A hA (o : F) o.2
    refine ⟨WittVector.constantCoeff w, ?_⟩
    rw [residueMapA_constantCoeff, ReductGlue.resMap_residue]
    congr 1
    apply Subtype.ext
    change wittToLift ell k w = algebraMap F (LiftField ell k) (o : F)
    rw [wittToLift, RingHom.comp_apply, hw']
  apply IsAlgClosed.ringHom_bijective_of_isIntegral
  intro z
  letI := (residueMapA A hA).toAlgebra
  obtain ⟨p, hp0, hpz⟩ := halg.isAlgebraic z
  have hlift : p.map (ReductGlue.resMap hw) ∈ Polynomial.lifts (residueMapA A hA) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    obtain ⟨a, ha⟩ := hres (p.coeff n)
    exact ⟨a, ha⟩
  obtain ⟨q, hq⟩ := hlift
  replace hq : q.map (residueMapA A hA) = p.map (ReductGlue.resMap hw) := hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hq
    exact hp0 ((Polynomial.map_eq_zero_iff (ReductGlue.resMap hw).injective).mp hq.symm)
  have halgz : IsAlgebraic k z := by
    refine ⟨q, hq0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change Polynomial.eval z (q.map (residueMapA A hA)) = 0
    rw [hq, ← Polynomial.eval₂_eq_eval_map]
    exact hpz
  exact halgz.isIntegral

/-- **`ψ : ResidueField A ≃+* k`**, the inverse of the vendored residue map. -/
def residueEquiv [IsLocalHom (wittToA A hA)] : ResidueField A ≃+* k :=
  (RingEquiv.ofBijective (residueMapA A hA) (residueMapA_bijective A hA)).symm

theorem residueEquiv_residue [IsLocalHom (wittToA A hA)] (w : WittVector ell k) :
    residueEquiv A hA (residue A (wittToA A hA w)) = WittVector.constantCoeff w := by
  rw [residueEquiv, RingEquiv.symm_apply_eq]
  exact (residueMapA_constantCoeff A hA w).symm

theorem residueEquiv_symm_apply [IsLocalHom (wittToA A hA)] (a : k) :
    (residueEquiv A hA).symm a = residueMapA A hA a := rfl

end ZInQ.Manuscript.RC.ModelGeneric8

#print axioms ZInQ.Manuscript.RC.ModelGeneric8.wittToLift_injective
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.exists_dominating
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.mem_range_of_mem
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.residueMapA_bijective
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.residueEquiv
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.residueEquiv_residue
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.wittToA_coe
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.residueMapA_constantCoeff
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.residueEquiv_symm_apply

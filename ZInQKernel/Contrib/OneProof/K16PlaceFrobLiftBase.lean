import ZInQKernel.Contrib.OneProof.K16TameRelation
import ZInQKernel.Contrib.OneProof.StrictHenselizationInertiaCohomology
import ZInQKernel.Contrib.OneProof.StrictHenselizationResidueGaloisSurjective

/-!
# Frobenius lifts in the decomposition group of a strict henselization

Setting of the inertia package: `R` a DVR with fraction field `K₀`, `κˢ` a separable closure of
its residue field `κ`, `Kˢʰ = Frac R^{sh}`, `Ω` a separable closure of `Kˢʰ`, `O_Ω` the integral
closure of `R^{sh}` in `Ω` (a valuation ring), `D = D(O_Ω | K₀) ⊆ Gal(Ω/K₀)` and
`I = Gal(Ω/Kˢʰ) ⊆ D` (`range_restrictScalarsHom_eq_inertiaSubgroup`).

For `g ∈ D` inducing `x ↦ x ^ q` on `κˢ` (via `residueGalHom`) we discharge the three
hypotheses on a Frobenius lift used by the field-level tame relation (`K16TameRelation`):

* `decomp_mapsTo_Ksh` (`hΦK`): every `g ∈ D` maps `Kˢʰ` into `Kˢʰ`, because `D` normalises `I`
  and `Kˢʰ` is the fixed field of `Gal(Ω/Kˢʰ)` (`InfiniteGalois.mem_range_algebraMap_iff_fixed`);
* `placeFrob_residue_pow`, `placeFrob_hres` (`hres`): `g` acts on the residue field `ℓ` of
  `O_Ω` as `z ↦ z ^ q`; on the image of `κˢ` this is the hypothesis, and `ℓ / κˢ` is purely
  inseparable (`isPurelyInseparable_res`), so `z ^ (e ^ n)` lies in `κˢ` for the exponential
  characteristic `e`, and `z ↦ z ^ (e ^ n)` is injective on the field `ℓ`;
* `placeFrob_hϖ` (`hϖ`): `g` fixes the image `ϖ` of a uniformizer `ϖ_R` of `R`. The image of
  `ϖ_R` in `R^{sh}` is a uniformizer (`StrictHenselization.irreducible_algebraMap`), so it is
  associated to the chosen uniformizer of the inertia valuation data, and
  `placeInertiaValuationData` is the inertia valuation data with this `ϖ ∈ K₀`.

Main results: `placeFrob_htame` (the tame relation `∀ U open, F⁻¹ * ψ F ^ q ∈ kummerN ⊔ U` for
every `F`, `ψ = frobConj g`) and `placeFrob_exists_h1TrivEquiv_frob`.
-/

universe u v

noncomputable section

attribute [local instance] IsSepClosure.sep_closed

namespace ZInQ.Contrib.K16LocalCone

open IsLocalRing StrictHenselization StrictHenselizationGalois ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.TwoAdicInertia
open scoped Pointwise

section Base

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (κs : Type u) [Field κs] [Algebra R κs] [Algebra (ResidueField R) κs]
  [IsScalarTower R (ResidueField R) κs] [IsSepClosure (ResidueField R) κs]
  (K₀ : Type v) [Field K₀] [Algebra R K₀]
  (Ksh : Type v) [Field Ksh] [Algebra (StrictHenselization R κs) Ksh]
  [IsFractionRing (StrictHenselization R κs) Ksh]
  [Algebra R Ksh] [IsScalarTower R (StrictHenselization R κs) Ksh]
  [Algebra K₀ Ksh] [IsScalarTower R K₀ Ksh]
  (Ω : Type v) [Field Ω] [Algebra Ksh Ω] [IsSepClosure Ksh Ω] [Algebra K₀ Ω]
  [IsScalarTower K₀ Ksh Ω] [Algebra (StrictHenselization R κs) Ω]
  [IsScalarTower (StrictHenselization R κs) Ksh Ω]

/-- **`hΦK`.** Every element of the decomposition group maps `Kˢʰ` into `Kˢʰ`. -/
theorem decomp_mapsTo_Ksh (g : decomp R κs K₀ Ksh Ω) (c : Ksh) :
    ∃ c' : Ksh, (g : Gal(Ω/K₀)) (algebraMap Ksh Ω c) = algebraMap Ksh Ω c' := by
  have hfix : ∀ τ : Gal(Ω/Ksh), τ ((g : Gal(Ω/K₀)) (algebraMap Ksh Ω c)) =
      (g : Gal(Ω/K₀)) (algebraMap Ksh Ω c) := by
    intro τ
    have hτ : AlgEquiv.restrictScalarsHom K₀ τ ∈
        ((integralClosureValuationSubring R κs Ksh Ω).inertiaSubgroup K₀).map
          ((integralClosureValuationSubring R κs Ksh Ω).decompositionSubgroup K₀).subtype := by
      rw [← range_restrictScalarsHom_eq_inertiaSubgroup R κs K₀ Ksh Ω]
      exact ⟨τ, rfl⟩
    obtain ⟨t, ht, hte⟩ := hτ
    have hconj : g⁻¹ * t * g ∈ (integralClosureValuationSubring R κs Ksh Ω).inertiaSubgroup K₀ := by
      simpa using (inferInstance : ((integralClosureValuationSubring R κs Ksh Ω).inertiaSubgroup
        K₀).Normal).conj_mem t ht g⁻¹
    have hr : (g : Gal(Ω/K₀))⁻¹ * AlgEquiv.restrictScalarsHom K₀ τ * (g : Gal(Ω/K₀)) ∈
        (AlgEquiv.restrictScalarsHom K₀ : Gal(Ω/Ksh) →* Gal(Ω/K₀)).range := by
      rw [range_restrictScalarsHom_eq_inertiaSubgroup R κs K₀ Ksh Ω]
      refine ⟨g⁻¹ * t * g, hconj, ?_⟩
      rw [map_mul, map_mul, map_inv, hte]
      rfl
    obtain ⟨τ', hτ'⟩ := hr
    have h1 := congrArg (fun σ : Gal(Ω/K₀) => σ (algebraMap Ksh Ω c)) hτ'
    have h2 : (AlgEquiv.restrictScalarsHom K₀ τ' : Gal(Ω/K₀)) (algebraMap Ksh Ω c) =
        algebraMap Ksh Ω c := τ'.commutes c
    rw [h2, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h1
    have h3 := congrArg (g : Gal(Ω/K₀)) h1
    rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at h3
    exact h3.symm
  obtain ⟨c', hc'⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 hfix
  exact ⟨c', hc'.symm⟩

/-- **The residue action of a Frobenius lift.** If `g ∈ D` induces `x ↦ x ^ q` on `κˢ`, then
`g` acts on the residue field `ℓ` of `O_Ω` as `z ↦ z ^ q`. -/
theorem placeFrob_residue_pow (g : decomp R κs K₀ Ksh Ω) (q : ℕ)
    (hg : ∀ x : κs, residueGalHom R κs K₀ Ksh Ω g x = x ^ q) (z : ResO R κs Ksh Ω) :
    g • z = z ^ q := by
  let _ := algebraSep R κs Ksh Ω
  have := isPurelyInseparable_res R κs Ksh Ω
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem κs (ringExpChar κs) z
  have : ExpChar (ResO R κs Ksh Ω) (ringExpChar κs) :=
    expChar_of_injective_algebraMap (algebraMap κs (ResO R κs Ksh Ω)).injective _
  apply iterateFrobenius_inj (ResO R κs Ksh Ω) (ringExpChar κs) n
  rw [iterateFrobenius_def, iterateFrobenius_def, ← smul_pow', ← hy, pow_right_comm, ← hy]
  change g • residueEmb R κs Ksh Ω y = residueEmb R κs Ksh Ω y ^ q
  rw [← residueEmb_residueGalHom, hg, map_pow]

/-- **`hres`.** If `g ∈ D` induces `x ↦ x ^ q` on `κˢ`, then `v(g y - y ^ q) < 1` for every
`y ∈ O_Ω`. -/
theorem placeFrob_hres (g : decomp R κs K₀ Ksh Ω) (q : ℕ)
    (hg : ∀ x : κs, residueGalHom R κs K₀ Ksh Ω g x = x ^ q) :
    ∀ y ∈ integralClosureValuationSubring R κs Ksh Ω,
      (integralClosureValuationSubring R κs Ksh Ω).valuation ((g : Gal(Ω/K₀)) y - y ^ q) < 1 := by
  intro y hy
  have hmem : g • (⟨y, hy⟩ : integralClosureValuationSubring R κs Ksh Ω) -
      (⟨y, hy⟩ : integralClosureValuationSubring R κs Ksh Ω) ^ q ∈
        maximalIdeal (integralClosureValuationSubring R κs Ksh Ω) := by
    rw [← residue_eq_zero_iff, map_sub, map_pow, ResidueField.residue_smul,
      placeFrob_residue_pow R κs K₀ Ksh Ω g q hg, sub_self]
  exact ((integralClosureValuationSubring R κs Ksh Ω).valuation_lt_one_iff _).1 hmem

/-- A chosen uniformizer of the DVR `R`. -/
def placeUniformizerRing : R :=
  Classical.choose (IsDiscreteValuationRing.exists_irreducible R)

theorem placeUniformizerRing_irreducible : Irreducible (placeUniformizerRing R) :=
  Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible R)

/-- The uniformizer of `R`, in `K₀`. -/
def placeUniformizer : K₀ := algebraMap R K₀ (placeUniformizerRing R)

omit [IsSepClosure (ResidueField R) κs] [Algebra K₀ Ω] [IsScalarTower K₀ Ksh Ω] in
theorem algebraMap_placeUniformizer :
    algebraMap Ksh Ω (algebraMap K₀ Ksh (placeUniformizer R K₀)) =
      ((toO R κs Ksh Ω (algebraMap R (StrictHenselization R κs) (placeUniformizerRing R)) :
        integralClosureValuationSubring R κs Ksh Ω) : Ω) := by
  rw [placeUniformizer, ← IsScalarTower.algebraMap_apply R K₀ Ksh,
    IsScalarTower.algebraMap_apply R (StrictHenselization R κs) Ksh,
    algebraMap_algebraMap_eq_toO]

omit [IsSepClosure (ResidueField R) κs] [Algebra K₀ Ω] [IsScalarTower K₀ Ksh Ω] in
/-- The image of `ϖ_R` has the valuation of the chosen uniformizer of `R^{sh}`. -/
theorem valuation_placeUniformizer :
    (integralClosureValuationSubring R κs Ksh Ω).valuation
        (algebraMap Ksh Ω (algebraMap K₀ Ksh (placeUniformizer R K₀))) =
      (integralClosureValuationSubring R κs Ksh Ω).valuation
        (algebraMap Ksh Ω (strictUniformizer R κs Ksh)) := by
  have ha := irreducible_algebraMap (K := κs) (placeUniformizerRing_irreducible R)
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.associated_of_irreducible _ ha
    (strictUniformizerRing_irreducible R κs)
  have hw1 : (integralClosureValuationSubring R κs Ksh Ω).valuation
      ((toO R κs Ksh Ω (w : StrictHenselization R κs) : integralClosureValuationSubring R κs Ksh Ω) :
        Ω) = 1 :=
    ((integralClosureValuationSubring R κs Ksh Ω).valuation_eq_one_iff _).1
      ((Units.isUnit w).map (toO R κs Ksh Ω))
  rw [algebraMap_placeUniformizer R κs K₀ Ksh Ω, strictUniformizer, algebraMap_algebraMap_eq_toO, ← hw,
    map_mul, Subring.coe_mul, map_mul, hw1, mul_one]

omit [Algebra K₀ Ω] [IsScalarTower K₀ Ksh Ω] in
/-- **The inertia valuation data with a uniformizer from `K₀`.** -/
theorem placeInertiaValuationData (h2 : IsUnit (2 : R)) :
    InertiaValuationData Ksh Ω (integralClosureValuationSubring R κs Ksh Ω)
      (algebraMap K₀ Ksh (placeUniformizer R K₀)) where
  stable := (strictInertiaValuationData R κs Ksh Ω h2).stable
  inertia := (strictInertiaValuationData R κs Ksh Ω h2).inertia
  two := (strictInertiaValuationData R κs Ksh Ω h2).two
  ne_zero := by
    intro h0
    have h := valuation_placeUniformizer R κs K₀ Ksh Ω
    rw [h0, map_zero, map_zero, eq_comm, Valuation.zero_iff,
      map_eq_zero_iff _ (algebraMap Ksh Ω).injective] at h
    exact (strictInertiaValuationData R κs Ksh Ω h2).ne_zero h
  lt_one := by
    rw [valuation_placeUniformizer]
    exact (strictInertiaValuationData R κs Ksh Ω h2).lt_one
  value c hc := by
    rw [valuation_placeUniformizer]
    exact (strictInertiaValuationData R κs Ksh Ω h2).value c hc

omit [Algebra R Ksh] [IsScalarTower R K₀ Ksh] [IsSepClosure Ksh Ω] in
/-- **`hϖ`.** Every `g ∈ Gal(Ω/K₀)` fixes the uniformizer `ϖ ∈ K₀`. -/
theorem placeFrob_hϖ (g : Gal(Ω/K₀)) :
    g (algebraMap Ksh Ω (algebraMap K₀ Ksh (placeUniformizer R K₀))) =
      algebraMap Ksh Ω (algebraMap K₀ Ksh (placeUniformizer R K₀)) :=
  frobLift_fixes_of_tower g (placeUniformizer R K₀)

/-- **The tame relation at a Frobenius lift in `D`**, all hypotheses on the lift discharged:
for `g ∈ D` inducing `x ↦ x ^ q` on `κˢ` and every `F ∈ Gal(Ω/Kˢʰ)`,
`∀ U open, F⁻¹ * (g⁻¹ F g) ^ q ∈ kummerN ⊔ U`. -/
theorem placeFrob_htame (h2 : IsUnit (2 : R)) (g : decomp R κs K₀ Ksh Ω) (q : ℕ)
    (hg : ∀ x : κs, residueGalHom R κs K₀ Ksh Ω g x = x ^ q) (F : Gal(Ω/Ksh)) :
    ∀ U : Subgroup Gal(Ω/Ksh), IsOpen (U : Set Gal(Ω/Ksh)) →
      F⁻¹ * frobConj (g : Gal(Ω/K₀)) (decomp_mapsTo_Ksh R κs K₀ Ksh Ω g) F ^ q ∈
        kummerN Ksh Ω (algebraMap K₀ Ksh (placeUniformizer R K₀))
          (placeInertiaValuationData R κs K₀ Ksh Ω h2).two_ne_zero ⊔ U :=
  htame_of_frobLift (placeInertiaValuationData R κs K₀ Ksh Ω h2) (g : Gal(Ω/K₀))
    (decomp_mapsTo_Ksh R κs K₀ Ksh Ω g) (placeFrob_hϖ R K₀ Ksh Ω g) q
    (placeFrob_hres R κs K₀ Ksh Ω g q hg) F

/-- **Frobenius on `H¹` of inertia, at a Frobenius lift in `D`**: `exists_h1TrivEquiv_frob` with
the hypotheses on the lift discharged. -/
theorem placeFrob_exists_h1TrivEquiv_frob (h2 : IsUnit (2 : R)) (g : decomp R κs K₀ Ksh Ω)
    (q : ℕ) (hg : ∀ x : κs, residueGalHom R κs K₀ Ksh Ω g x = x ^ q) :
    ∃ F : Gal(Ω/Ksh), ∃ hq : HasTwoAdicFrobenius (kummerN Ksh Ω
        (algebraMap K₀ Ksh (placeUniformizer R K₀))
        (placeInertiaValuationData R κs K₀ Ksh Ω h2).two_ne_zero) F,
      ∀ (M : Type v) [AddCommGroup M] [DistribMulAction Gal(Ω/Ksh) M]
        (htriv : ∀ (σ : Gal(Ω/Ksh)) (m : M), σ • m = m) (hM : IsTwoPrimary M)
        (FrM : M →+ M) (f : contCocycles1 Gal(Ω/Ksh) M),
        haveI : Algebra.IsIntegral Ksh Ω := ⟨Algebra.IsSeparable.isIntegral Ksh⟩
        q • h1TrivEquiv hq htriv hM (QuotientAddGroup.mk
            (frobCocycle htriv (frobConj (g : Gal(Ω/K₀)) (decomp_mapsTo_Ksh R κs K₀ Ksh Ω g))
              (frobConj_continuous _ (decomp_mapsTo_Ksh R κs K₀ Ksh Ω g)) FrM f)) =
          FrM (h1TrivEquiv hq htriv hM (QuotientAddGroup.mk f)) :=
  exists_h1TrivEquiv_frob (placeInertiaValuationData R κs K₀ Ksh Ω h2) (g : Gal(Ω/K₀))
    (decomp_mapsTo_Ksh R κs K₀ Ksh Ω g) (placeFrob_hϖ R K₀ Ksh Ω g) q
    (placeFrob_hres R κs K₀ Ksh Ω g q hg)

end Base

end ZInQ.Contrib.K16LocalCone

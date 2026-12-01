import ZInQKernel.Contrib.OneProof.TwoAdicInertiaCohomology
import ZInQKernel.Contrib.OneProof.StrictHenselizationGaloisTopology
import ZInQKernel.Contrib.OneProof.HochschildSerreSubgroupCohProfinite

/-! # `cd₂ ≤ 1` for the inertia group of a strictly henselian DVR with residue characteristic `≠ 2`

Setting of the strict-henselization inertia package: `R` a DVR, `κˢ` a separable closure of its
residue field, `Rˢʰ = StrictHenselization R κˢ`, `Kˢʰ` a fraction field of `Rˢʰ`, `Ω` a separable
closure of `Kˢʰ`, `O_Ω` the integral closure of `Rˢʰ` in `Ω` (a valuation subring). We assume
`2` is a unit in `R` (residue characteristic `≠ 2`).

* `strictInertiaValuationData`: `(Kˢʰ, Ω, O_Ω, ϖ)` satisfies `InertiaValuationData`, for `ϖ` a
  uniformizer of `Rˢʰ`. The inertia condition (`Gal(Ω/Kˢʰ)` acts trivially on the residue
  field of `O_Ω`) is the package's `mem_inertia_of_fix`.
* `strictInertia_groupCoh_isZero`: `H^q(Gal(Ω/Kˢʰ), M) = 0` for `q ≥ 2` and every discrete
  module `M` killed by a power of `2`.
* `subgroupCoh_isZero_of_strictInertiaEquiv`: the Hochschild–Serre hypothesis `hI`. For a
  profinite group `D` with a normal subgroup `I` identified with `Gal(Ω/Kˢʰ)` as topological
  groups, `subgroupCoh I q M = 0` for `q ≥ 2` and every `2`-primary discrete `D`-module `M`
  (via the subgroup-cohomology package's `subgroupCohTransportIsoProfinite`).
-/

open CategoryTheory Limits IsLocalRing ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TwoAdicCohomology ZInQ.Contrib.TwoAdicInertia StrictHenselization

noncomputable section

universe w u v

namespace StrictHenselizationGalois

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (κs : Type u) [Field κs] [Algebra R κs] [Algebra (ResidueField R) κs]
  [IsScalarTower R (ResidueField R) κs]
  (Ksh : Type v) [Field Ksh] [Algebra (StrictHenselization R κs) Ksh]
  [IsFractionRing (StrictHenselization R κs) Ksh]
  (Ω : Type v) [Field Ω] [Algebra Ksh Ω] [IsSepClosure Ksh Ω]
  [Algebra (StrictHenselization R κs) Ω] [IsScalarTower (StrictHenselization R κs) Ksh Ω]

/-- A chosen uniformizer of `Rˢʰ`. -/
def strictUniformizerRing : StrictHenselization R κs :=
  Classical.choose (IsDiscreteValuationRing.exists_irreducible (StrictHenselization R κs))

theorem strictUniformizerRing_irreducible : Irreducible (strictUniformizerRing R κs) :=
  Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible (StrictHenselization R κs))

/-- The uniformizer of `Rˢʰ` in `Kˢʰ`. -/
def strictUniformizer : Ksh := algebraMap (StrictHenselization R κs) Ksh (strictUniformizerRing R κs)

theorem algebraMap_algebraMap_eq_toO (a : StrictHenselization R κs) :
    algebraMap Ksh Ω (algebraMap (StrictHenselization R κs) Ksh a) =
      ((toO R κs Ksh Ω a : integralClosureValuationSubring R κs Ksh Ω) : Ω) := by
  rw [coe_toO, ← IsScalarTower.algebraMap_apply]

theorem valuation_algebraMap_eq_pow (a : StrictHenselization R κs) (ha : a ≠ 0) :
    ∃ n : ℕ, (integralClosureValuationSubring R κs Ksh Ω).valuation
        (algebraMap Ksh Ω (algebraMap (StrictHenselization R κs) Ksh a)) =
      (integralClosureValuationSubring R κs Ksh Ω).valuation
        (algebraMap Ksh Ω (strictUniformizer R κs Ksh)) ^ n := by
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha
    (strictUniformizerRing_irreducible R κs)
  refine ⟨n, ?_⟩
  have hu1 : (integralClosureValuationSubring R κs Ksh Ω).valuation
      ((toO R κs Ksh Ω (u : StrictHenselization R κs) : integralClosureValuationSubring R κs Ksh Ω) :
        Ω) = 1 :=
    ((integralClosureValuationSubring R κs Ksh Ω).valuation_eq_one_iff _).1
      ((Units.isUnit u).map (toO R κs Ksh Ω))
  rw [algebraMap_algebraMap_eq_toO, strictUniformizer, algebraMap_algebraMap_eq_toO, map_mul,
    map_pow, Subring.coe_mul, Subring.coe_pow, map_mul, map_pow, hu1, one_mul]

theorem strictUniformizer_valuation_lt_one :
    (integralClosureValuationSubring R κs Ksh Ω).valuation
      (algebraMap Ksh Ω (strictUniformizer R κs Ksh)) < 1 := by
  rw [strictUniformizer, algebraMap_algebraMap_eq_toO]
  refine ((integralClosureValuationSubring R κs Ksh Ω).valuation_lt_one_iff _).1 ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact (strictUniformizerRing_irreducible R κs).not_isUnit
    ((isUnit_map_iff (toO R κs Ksh Ω) _).1 hu)

theorem strictUniformizer_ne_zero : strictUniformizer R κs Ksh ≠ 0 := by
  rw [strictUniformizer, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact (strictUniformizerRing_irreducible R κs).ne_zero

theorem strict_valuation_value (c : Ksh) (hc : c ≠ 0) : ∃ j : ℤ,
    (integralClosureValuationSubring R κs Ksh Ω).valuation (algebraMap Ksh Ω c) =
      (integralClosureValuationSubring R κs Ksh Ω).valuation
        (algebraMap Ksh Ω (strictUniformizer R κs Ksh)) ^ j := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (StrictHenselization R κs) c
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hc
    exact hc rfl
  obtain ⟨n, hn⟩ := valuation_algebraMap_eq_pow R κs Ksh Ω a ha0
  obtain ⟨m, hm⟩ := valuation_algebraMap_eq_pow R κs Ksh Ω s hs0
  have hϖ0 : (integralClosureValuationSubring R κs Ksh Ω).valuation
      (algebraMap Ksh Ω (strictUniformizer R κs Ksh)) ≠ 0 := by
    rw [Valuation.ne_zero_iff, ne_eq, map_eq_zero_iff _ (algebraMap Ksh Ω).injective]
    exact strictUniformizer_ne_zero R κs Ksh
  refine ⟨(n : ℤ) - m, ?_⟩
  rw [map_div₀, map_div₀, hn, hm, zpow_sub₀ hϖ0, zpow_natCast, zpow_natCast]

/-- If `2` is a unit in `R`, it is a unit of `O_Ω`. -/
theorem strict_valuation_two (h2 : IsUnit (2 : R)) :
    (integralClosureValuationSubring R κs Ksh Ω).valuation (2 : Ω) = 1 := by
  have hu : IsUnit (toO R κs Ksh Ω (algebraMap R (StrictHenselization R κs) 2)) :=
    (h2.map (algebraMap R (StrictHenselization R κs))).map (toO R κs Ksh Ω)
  rw [map_ofNat, map_ofNat] at hu
  have h1 := ((integralClosureValuationSubring R κs Ksh Ω).valuation_eq_one_iff _).1 hu
  exact h1

/-- Residue characteristic `≠ 2` means `2` is a unit of the local ring `R`. -/
theorem isUnit_two_of_ringChar_ne_two (h : ringChar (ResidueField R) ≠ 2) : IsUnit (2 : R) := by
  have h2 : IsLocalRing.residue R 2 ≠ 0 := by
    rw [map_ofNat]
    exact Ring.two_ne_zero h
  by_contra hu
  exact h2 ((IsLocalRing.residue_eq_zero_iff 2).2 ((IsLocalRing.mem_maximalIdeal _).2 hu))

variable [IsSepClosure (ResidueField R) κs]

/-- `Gal(Ω/Kˢʰ)` acts trivially on the residue field of `O_Ω` (the package's
`mem_inertia_of_fix`, at `K₀ = Kˢʰ`). -/
theorem strict_inertia_valuation_lt_one (τ : Ω ≃ₐ[Ksh] Ω) (x : Ω)
    (hx : x ∈ integralClosureValuationSubring R κs Ksh Ω) :
    (integralClosureValuationSubring R κs Ksh Ω).valuation (τ x - x) < 1 := by
  have hD : τ ∈ (integralClosureValuationSubring R κs Ksh Ω).decompositionSubgroup Ksh := by
    have h := smul_integralClosureValuationSubring R κs Ksh Ksh Ω τ
    have he : AlgEquiv.restrictScalarsHom Ksh τ = τ := AlgEquiv.ext fun _ => rfl
    rw [he] at h
    exact h
  have hI := mem_inertia_of_fix R κs Ksh Ksh Ω ⟨τ, hD⟩ (fun a => by
    change τ (algebraMap (StrictHenselization R κs) Ω a) = _
    rw [IsScalarTower.algebraMap_apply (StrictHenselization R κs) Ksh Ω, AlgEquiv.commutes])
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker] at hI
  have hres := congrArg (fun e : RingAut (ResidueField (integralClosureValuationSubring R κs Ksh Ω))
    => e (IsLocalRing.residue (integralClosureValuationSubring R κs Ksh Ω) ⟨x, hx⟩)) hI
  change (⟨τ, hD⟩ : (integralClosureValuationSubring R κs Ksh Ω).decompositionSubgroup Ksh) •
    IsLocalRing.residue (integralClosureValuationSubring R κs Ksh Ω) ⟨x, hx⟩ =
      IsLocalRing.residue (integralClosureValuationSubring R κs Ksh Ω) ⟨x, hx⟩ at hres
  rw [← ResidueField.residue_smul] at hres
  have hmem : ((⟨τ, hD⟩ : (integralClosureValuationSubring R κs Ksh Ω).decompositionSubgroup Ksh) •
      (⟨x, hx⟩ : integralClosureValuationSubring R κs Ksh Ω)) - ⟨x, hx⟩ ∈
        IsLocalRing.maximalIdeal (integralClosureValuationSubring R κs Ksh Ω) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hres, sub_self]
  exact ((integralClosureValuationSubring R κs Ksh Ω).valuation_lt_one_iff _).1 hmem

/-- **The valuation data of the inertia group** `Gal(Ω/Kˢʰ)`. -/
theorem strictInertiaValuationData (h2 : IsUnit (2 : R)) :
    InertiaValuationData Ksh Ω (integralClosureValuationSubring R κs Ksh Ω)
      (strictUniformizer R κs Ksh) where
  stable σ x hx := (hx : IsIntegral (StrictHenselization R κs) x).map
    (σ.toAlgHom.restrictScalars (StrictHenselization R κs))
  inertia σ x hx := strict_inertia_valuation_lt_one R κs Ksh Ω σ x hx
  two := strict_valuation_two R κs Ksh Ω h2
  ne_zero := strictUniformizer_ne_zero R κs Ksh
  lt_one := strictUniformizer_valuation_lt_one R κs Ksh Ω
  value c hc := strict_valuation_value R κs Ksh Ω c hc

variable [HasDerivedCategory.{w} AddCommGrpCat.{v}]

include κs in
/-- **Target.** For `R` a DVR with `2` a unit, `Kˢʰ = Frac (StrictHenselization R κˢ)` and `Ω` a
separable closure of `Kˢʰ`: `H^q(Gal(Ω/Kˢʰ), M) = 0` for every `q ≥ 2` and every discrete
`Gal(Ω/Kˢʰ)`-module `M` killed by `2 ^ k`. -/
theorem strictInertia_groupCoh_isZero (h2 : IsUnit (2 : R)) (M : DiscMod (Ω ≃ₐ[Ksh] Ω)) (k : ℕ)
    (hM : ∀ x : M.obj.V, 2 ^ k • x = 0) (q : ℤ) (hq : 2 ≤ q) :
    IsZero (groupCoh (Ω ≃ₐ[Ksh] Ω) q M) :=
  galois_groupCoh_isZero_of_two_pow (strictInertiaValuationData R κs Ksh Ω h2) M k hM q hq

include κs in
include κs in
/-- **Target, residue-characteristic form**: `ringChar κ ≠ 2`. -/
theorem strictInertia_groupCoh_isZero_of_ringChar (h : ringChar (ResidueField R) ≠ 2)
    (M : DiscMod (Ω ≃ₐ[Ksh] Ω)) (k : ℕ) (hM : ∀ x : M.obj.V, 2 ^ k • x = 0) (q : ℤ)
    (hq : 2 ≤ q) : IsZero (groupCoh (Ω ≃ₐ[Ksh] Ω) q M) :=
  strictInertia_groupCoh_isZero R κs Ksh Ω (isUnit_two_of_ringChar_ne_two R h) M k hM q hq

include κs in
/-- The same for `2`-primary modules. -/
theorem strictInertia_groupCoh_isZero_of_twoPrimary (h2 : IsUnit (2 : R))
    (M : DiscMod (Ω ≃ₐ[Ksh] Ω)) (hM : IsTwoPrimaryDisc M) (q : ℤ) (hq : 2 ≤ q) :
    IsZero (groupCoh (Ω ≃ₐ[Ksh] Ω) q M) :=
  galois_groupCoh_isZero_of_twoPrimary (strictInertiaValuationData R κs Ksh Ω h2) M hM q hq

end StrictHenselizationGalois

namespace ZInQ.Contrib.HochschildSerre

/-- The underlying-group functor of discrete modules reflects zero objects. -/
theorem isZero_of_isZero_forgetDisc {Q : Type v} [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] {X : DiscMod Q} (h : IsZero ((forgetDisc Q).obj X)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  apply (forgetDisc Q).map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact h.eq_of_src _ _

end ZInQ.Contrib.HochschildSerre

namespace StrictHenselizationGalois

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (κs : Type u) [Field κs] [Algebra R κs] [Algebra (ResidueField R) κs]
  [IsScalarTower R (ResidueField R) κs] [IsSepClosure (ResidueField R) κs]
  (Ksh : Type v) [Field Ksh] [Algebra (StrictHenselization R κs) Ksh]
  [IsFractionRing (StrictHenselization R κs) Ksh]
  (Ω : Type v) [Field Ω] [Algebra Ksh Ω] [IsSepClosure Ksh Ω]
  [Algebra (StrictHenselization R κs) Ω] [IsScalarTower (StrictHenselization R κs) Ksh Ω]
  [HasDerivedCategory.{w} AddCommGrpCat.{v}]

include κs in
/-- **The Hochschild–Serre hypothesis `hI`.** Let `D` be a profinite group and `I` a normal
subgroup identified with `Gal(Ω/Kˢʰ)` as topological groups (for instance the inertia
subgroup, via `galContinuousMulEquivInertia`). Then for every `2`-primary discrete
`D`-module `M`, the subgroup cohomology `H^q(I, M) = subgroupCoh I q M` vanishes for
`q ≥ 2`. -/
theorem subgroupCoh_isZero_of_strictInertiaEquiv (h2 : IsUnit (2 : R)) {D : Type v} [Group D]
    [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D]
    [T2Space D] (I : Subgroup D) [I.Normal] (e : (Ω ≃ₐ[Ksh] Ω) ≃ₜ* I) (M : DiscMod D)
    (hM : IsTwoPrimaryDisc M) (q : ℤ) (hq : 2 ≤ q) : IsZero (subgroupCoh I q M) := by
  apply isZero_of_isZero_forgetDisc
  refine IsZero.of_iso ?_ (subgroupCohTransportIsoProfinite I e q M).symm
  exact strictInertia_groupCoh_isZero_of_twoPrimary R κs Ksh Ω h2 _ hM q hq

end StrictHenselizationGalois

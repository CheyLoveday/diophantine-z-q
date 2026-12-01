import ZInQKernel.Contrib.OneProof.KatoOddPlaceInertiaCohomology
import ZInQKernel.Contrib.OneProof.TwoAdicDiscreteCohomologyOne

/-! # Finiteness and torsion of `H¹` of inertia at the odd places of the K16 local cone

For a strictly henselian `Kˢʰ` with residue characteristic `≠ 2` and `Ω` a separable closure,
`Gal(Ω/Kˢʰ)` satisfies `HasTwoAdicFrobenius` (`TwoAdicInertiaCohomology`), so by
`TwoAdicDiscreteCohomologyOne`:

* `strictInertia_groupCoh_one_finite`, `strictInertia_groupCoh_one_twoPrimary`;
* `subgroupCoh_one_finite_of_strictInertiaEquiv`, `subgroupCoh_one_twoPrimary_of_strictInertiaEquiv`:
  for a profinite `D` with a normal subgroup `I ≅ Gal(Ω/Kˢʰ)` and a `2`-primary discrete
  `D`-module `M`, `subgroupCoh I 1 M` is `2`-primary (hence torsion), and finite if `M` is;
* at a deleted odd place `v` of K16, with `D` the decomposition group of `O_{Ω'}` in
  `Gal(Ω'/Frac O_v)` and `I` its inertia subgroup: `W_v = subgroupCoh I 1 N` is finite for `N`
  finite and killed by `2 ^ k` (`katoOddPlaceW_finite`) and torsion for `N` `2`-primary
  (`katoOddPlaceW_isTorsionDisc`).
-/

open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TwoAdicCohomology ZInQ.Contrib.TwoAdicInertia
  ZInQ.Contrib.ProcyclicCohomology

noncomputable section

universe w u v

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
/-- `H¹(Gal(Ω/Kˢʰ), M)` is finite for `M` finite and `2`-primary. -/
theorem strictInertia_groupCoh_one_finite (h2 : IsUnit (2 : R)) (M : DiscMod (Ω ≃ₐ[Ksh] Ω))
    (hM : IsTwoPrimaryDisc M) [Finite M.obj.V] : Finite (groupCoh (Ω ≃ₐ[Ksh] Ω) 1 M) := by
  obtain ⟨N, F, hNF⟩ := hasTwoAdicFrobenius (strictInertiaValuationData R κs Ksh Ω h2)
  exact groupCoh_one_finite hNF M hM

include κs in
/-- `H¹(Gal(Ω/Kˢʰ), M)` is `2`-primary for `M` `2`-primary. -/
theorem strictInertia_groupCoh_one_twoPrimary (h2 : IsUnit (2 : R)) (M : DiscMod (Ω ≃ₐ[Ksh] Ω))
    (hM : IsTwoPrimaryDisc M) (x : groupCoh (Ω ≃ₐ[Ksh] Ω) 1 M) : ∃ k : ℕ, 2 ^ k • x = 0 := by
  obtain ⟨N, F, hNF⟩ := hasTwoAdicFrobenius (strictInertiaValuationData R κs Ksh Ω h2)
  exact groupCoh_one_twoPrimary hNF M hM x

variable {D : Type v} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]

include κs in
/-- **`subgroupCoh I 1 M` is finite** for `I ≅ Gal(Ω/Kˢʰ)` and `M` finite and `2`-primary. -/
theorem subgroupCoh_one_finite_of_strictInertiaEquiv (h2 : IsUnit (2 : R))
    (e : (Ω ≃ₐ[Ksh] Ω) ≃ₜ* I) (M : DiscMod D) (hM : IsTwoPrimaryDisc M) [Finite M.obj.V] :
    Finite (subgroupCoh I 1 M).obj.V := by
  have hfin : Finite ((transportFunctor e).obj ((resFunctor I).obj M)).obj.V :=
    (inferInstance : Finite M.obj.V)
  have hcoh := strictInertia_groupCoh_one_finite R κs Ksh Ω h2
    ((transportFunctor e).obj ((resFunctor I).obj M)) hM
  exact Finite.of_equiv _ (subgroupCohTransportIsoProfinite I e 1 M).addCommGroupIsoToAddEquiv.toEquiv

include κs in
/-- **`subgroupCoh I 1 M` is `2`-primary** for `I ≅ Gal(Ω/Kˢʰ)` and `M` `2`-primary. -/
theorem subgroupCoh_one_twoPrimary_of_strictInertiaEquiv (h2 : IsUnit (2 : R))
    (e : (Ω ≃ₐ[Ksh] Ω) ≃ₜ* I) (M : DiscMod D) (hM : IsTwoPrimaryDisc M) :
    IsTwoPrimaryDisc (subgroupCoh I 1 M) := by
  intro x
  let φ := (subgroupCohTransportIsoProfinite I e 1 M).addCommGroupIsoToAddEquiv
  obtain ⟨y, rfl⟩ := φ.surjective x
  obtain ⟨k, hk⟩ := strictInertia_groupCoh_one_twoPrimary R κs Ksh Ω h2
    ((transportFunctor e).obj ((resFunctor I).obj M)) hM y
  refine ⟨k, ?_⟩
  have h := map_nsmul φ (2 ^ k) y
  rw [hk, map_zero] at h
  exact h.symm

include κs in
/-- **`subgroupCoh I 1 M` is torsion** for `I ≅ Gal(Ω/Kˢʰ)` and `M` `2`-primary. -/
theorem subgroupCoh_one_isTorsionDisc_of_strictInertiaEquiv (h2 : IsUnit (2 : R))
    (e : (Ω ≃ₐ[Ksh] Ω) ≃ₜ* I) (M : DiscMod D) (hM : IsTwoPrimaryDisc M) :
    IsTorsionDisc (subgroupCoh I 1 M) := fun x => by
  obtain ⟨k, hk⟩ := subgroupCoh_one_twoPrimary_of_strictInertiaEquiv R κs Ksh Ω I h2 e M hM x
  exact (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨2 ^ k, pow_pos two_pos k, hk⟩

end StrictHenselizationGalois

namespace ZInQ.Manuscript.RC.KatoSupport

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- **Gap B: `W_v` is finite.** At a deleted odd place `v`, with `D` the decomposition group of
`O_{Ω'}` in `Gal(Ω'/Frac O_v)` and `I` its inertia subgroup, `W_v = subgroupCoh I 1 N` is finite
for every finite discrete `D`-module `N` killed by `2 ^ k`. -/
theorem katoOddPlaceW_finite
    (N : DiscMod ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').decompositionSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))))
    [Finite N.obj.V] (k : ℕ) (hN : ∀ x : N.obj.V, 2 ^ k • x = 0) :
    Finite (subgroupCoh ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').inertiaSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))) 1 N).obj.V := by
  have hsc : IsSepClosure (FractionRing (katoOddPlaceLocalRing K v)) Ω' :=
    StrictHenselizationGalois.isSepClosure (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  have hc : CompactSpace ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').decompositionSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))) :=
    StrictHenselizationGalois.compactSpace_decomp (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  exact StrictHenselizationGalois.subgroupCoh_one_finite_of_strictInertiaEquiv
    (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω' _
    (katoOddPlace_two_isUnit' K v)
    ((katoOddPlaceInertiaEquiv K v Ω Ω').trans (subgroupMapSubtypeContinuousMulEquiv _ _))
    N (fun x => ⟨k, hN x⟩)

/-- **`W_v` is `2`-primary** for every `2`-primary discrete `D`-module `N`. -/
theorem katoOddPlaceW_twoPrimary
    (N : DiscMod ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').decompositionSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))))
    (hN : IsTwoPrimaryDisc N) :
    IsTwoPrimaryDisc (subgroupCoh ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').inertiaSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))) 1 N) := by
  have hsc : IsSepClosure (FractionRing (katoOddPlaceLocalRing K v)) Ω' :=
    StrictHenselizationGalois.isSepClosure (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  have hc : CompactSpace ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').decompositionSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))) :=
    StrictHenselizationGalois.compactSpace_decomp (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  exact StrictHenselizationGalois.subgroupCoh_one_twoPrimary_of_strictInertiaEquiv
    (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω' _
    (katoOddPlace_two_isUnit' K v)
    ((katoOddPlaceInertiaEquiv K v Ω Ω').trans (subgroupMapSubtypeContinuousMulEquiv _ _))
    N hN

/-- **`W_v` is torsion** (`IsTorsionDisc`) for every `2`-primary discrete `D`-module `N`; this
discharges an `IsTorsionDisc W` hypothesis. -/
theorem katoOddPlaceW_isTorsionDisc
    (N : DiscMod ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').decompositionSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))))
    (hN : IsTwoPrimaryDisc N) :
    IsTorsionDisc (subgroupCoh ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').inertiaSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))) 1 N) := fun x => by
  obtain ⟨k, hk⟩ := katoOddPlaceW_twoPrimary K v Ω Ω' N hN x
  exact (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨2 ^ k, pow_pos two_pos k, hk⟩

end ZInQ.Manuscript.RC.KatoSupport

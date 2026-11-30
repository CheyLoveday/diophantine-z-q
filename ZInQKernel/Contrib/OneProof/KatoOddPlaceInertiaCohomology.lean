import ZInQKernel.Contrib.OneProof.StrictHenselizationInertiaCohomology
import ZInQKernel.Contrib.OneProof.KatoEtaleOddPlaceDecomposition

/-! # The hypothesis `hI` at the odd places of the K16 local cone

Instantiates `StrictHenselizationInertiaCohomology` at `R = katoOddPlaceLocalRing K v` for an
odd prime `v` of `oddClosedSupport K M` (`2 ∉ v`, so `2` is a unit in `R`), with `Ω` a separable
closure of the residue field, `R' = katoOddPlaceStrict K v Ω`, `Kˢʰ = Frac R'` and `Ω'` a
separable closure of `Kˢʰ`. Let `O = O_{Ω'}` be the integral closure of `R'` in `Ω'`,
`D ⊆ Gal(Ω'/Frac R)` its decomposition group and `I ⊆ D` its (Mathlib) inertia subgroup.

* `katoOddPlaceStrictInertia_groupCoh_isZero`: `H^q(Gal(Ω'/Kˢʰ), M) = 0` for `q ≥ 2` and `M`
  killed by `2 ^ k`.
* `katoOddPlaceInertia_groupCoh_isZero`: the same for the inertia group `I` itself, viewed in
  `Gal(Ω'/Frac R)`, via `katoOddPlaceInertiaEquiv` and `groupCohTransportIso`.
* `katoOddPlace_hI`: the Hochschild–Serre hypothesis
  `hI : ∀ q, 2 ≤ q → IsZero (subgroupCoh I q M)` for the normal subgroup `I` of the
  (profinite) decomposition group `D` and every `2`-primary discrete `D`-module `M`, via
  `subgroupCohTransportIsoProfinite`.
-/

open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TwoAdicCohomology

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe w u

/-- For `I ≤ D ≤ G`, the image of `I` in `G` is isomorphic to `I` as a topological group. -/
def subgroupMapSubtypeContinuousMulEquiv {G : Type u} [Group G] [TopologicalSpace G]
    (D : Subgroup G) (I : Subgroup D) : (I.map D.subtype) ≃ₜ* I where
  toMulEquiv := (I.equivMapOfInjective D.subtype D.subtype_injective).symm
  continuous_toFun := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff,
      Topology.IsInducing.subtypeVal.continuous_iff]
    have h : ∀ y : I.map D.subtype,
        ((((I.equivMapOfInjective D.subtype D.subtype_injective).symm y : I) : D) : G) =
          (y : G) := fun y => by
      obtain ⟨x, rfl⟩ := (I.equivMapOfInjective D.subtype D.subtype_injective).surjective y
      rw [MulEquiv.symm_apply_apply, Subgroup.coe_equivMapOfInjective_apply]
      rfl
    exact continuous_subtype_val.congr (fun y => (h y).symm)
  continuous_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    have h : ∀ x : I, (((I.equivMapOfInjective D.subtype D.subtype_injective) x :
        I.map D.subtype) : G) = ((x : D) : G) := fun x =>
      Subgroup.coe_equivMapOfInjective_apply _ _ _ _
    exact (continuous_subtype_val.comp continuous_subtype_val).congr (fun x => (h x).symm)

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

omit [NumberField K] [NeZero M] in
/-- `2` is a unit at an odd place. -/
theorem katoOddPlace_two_isUnit' : IsUnit (2 : katoOddPlaceLocalRing K v) := by
  have h := katoOddPlace_two_isUnit K v
  rwa [map_ofNat] at h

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

omit [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- `H^q(Gal(Ω'/Frac O^{sh}_v), M) = 0` for `q ≥ 2` and `M` killed by `2 ^ k`. -/
theorem katoOddPlaceStrictInertia_groupCoh_isZero
    (N : DiscMod Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω))) (k : ℕ)
    (hN : ∀ x : N.obj.V, 2 ^ k • x = 0) (q : ℤ) (hq : 2 ≤ q) :
    IsZero (groupCoh Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)) q N) :=
  StrictHenselizationGalois.strictInertia_groupCoh_isZero (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω' (katoOddPlace_two_isUnit' K v) N k hN q hq

/-- **`cd₂ I_v ≤ 1`.** For the inertia subgroup `I_v ⊆ Gal(Ω'/Frac O_v)` of `O_{Ω'}` (Mathlib's
`inertiaSubgroup`, viewed in `Gal(Ω'/Frac O_v)`), `H^q(I_v, N) = 0` for `q ≥ 2` and every
`2`-primary discrete `I_v`-module `N`. -/
theorem katoOddPlaceInertia_groupCoh_isZero
    (N : DiscMod (((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').inertiaSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))).map
      ((StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceStrict K v Ω)) Ω').decompositionSubgroup
          (FractionRing (katoOddPlaceLocalRing K v))).subtype))
    (hN : IsTwoPrimaryDisc N) (q : ℤ) (hq : 2 ≤ q) :
    IsZero (groupCoh _ q N) :=
  IsZero.of_iso
    (StrictHenselizationGalois.strictInertia_groupCoh_isZero_of_twoPrimary
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
      (katoOddPlace_two_isUnit' K v) _ hN q hq)
    (groupCohTransportIso (katoOddPlaceInertiaEquiv K v Ω Ω') q N).symm

/-- **The Hochschild–Serre hypothesis `hI` at the odd place `v`.** Let `D` be the
decomposition group of `O_{Ω'}` in `Gal(Ω'/Frac O_v)` (a profinite group) and `I ⊆ D` its inertia
subgroup. For every `2`-primary discrete `D`-module `N` (e.g. killed by `2 ^ k`),
`subgroupCoh I q N = 0` for all `q ≥ 2`. -/
theorem katoOddPlace_hI
    (N : DiscMod ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').decompositionSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))))
    (hN : IsTwoPrimaryDisc N) :
    ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').inertiaSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))) q N) := by
  intro q hq
  have hsc : IsSepClosure (FractionRing (katoOddPlaceLocalRing K v)) Ω' :=
    StrictHenselizationGalois.isSepClosure (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  have hc : CompactSpace ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').decompositionSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))) :=
    StrictHenselizationGalois.compactSpace_decomp (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  exact StrictHenselizationGalois.subgroupCoh_isZero_of_strictInertiaEquiv
    (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
    (katoOddPlace_two_isUnit' K v) _
    ((katoOddPlaceInertiaEquiv K v Ω Ω').trans (subgroupMapSubtypeContinuousMulEquiv _ _))
    N hN q hq

/-- `hI` for a module killed by `2 ^ k`. -/
theorem katoOddPlace_hI_of_two_pow
    (N : DiscMod ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').decompositionSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))))
    (k : ℕ) (hN : ∀ x : N.obj.V, 2 ^ k • x = 0) :
    ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh ((StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω').inertiaSubgroup
        (FractionRing (katoOddPlaceLocalRing K v))) q N) :=
  katoOddPlace_hI K v Ω Ω' N (fun x => ⟨k, hN x⟩)

end ZInQ.Manuscript.RC.KatoSupport

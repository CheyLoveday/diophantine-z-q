import ZInQKernel.Contrib.OneProof.K16GapAEdition3
import ZInQKernel.Contrib.OneProof.K16GapAStrictSections

/-! # Gap A: the unconditional local-cone input `K16GapA`

* `katoGapAStrictSectionsDataInst`: the strict-sections datum `KatoGapAStrictSectionsData` at an
  odd place, for the strict-henselian generic map `katoGapAGenericMap` (from
  `katoGapAStrictSectionsIso`, its naturality and germ formula);
* `katoGapAStalkComparisonInst`: the stalk comparison `(j_* G)_x̄ ≅ (G_η̄)^I` of discrete
  `D ⧸ I`-modules, natural in `G`;
* `katoK16GapAOfClosures`: `K16GapA K M` for any families of separable closures `Ω v`, `Ω' v`;
* `katoK16GapAInst : K16GapA K M`, with `Ω v` the separable closure of the residue field of the
  local ring at `v` and `Ω' v` the separable closure of `Frac (Rˢʰ_v)`; here
  `W v = H¹(I_v, N_v(-))` and `φ v = F − 1` for `katoOddPlaceFrob`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open ZInQ.Contrib.HochschildSerre ZInQ.Contrib.K16Finiteness

noncomputable section

universe u

namespace ZInQ.Manuscript.RC.KatoSupport

section Place

variable {K : Type u} [Field K] [NumberField K] {M : ℕ} [NeZero M] {v : oddClosedSupport K M}
  {Ω : Type u} [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable {Ω' : Type u} [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]
  [IsSepClosed Ω']

variable (K v Ω Ω') in
/-- **The strict-sections datum** for the strict-henselian generic map. -/
def katoGapAStrictSectionsDataInst : KatoGapAStrictSectionsData K v Ω Ω' where
  iso := katoGapAStrictSectionsIso (katoGapAGenericMap K v Ω) (katoGapAGenericMap_compat K v Ω Ω')
  naturality α := katoGapAStrictSectionsIso_naturality (katoGapAGenericMap K v Ω)
    (katoGapAGenericMap_compat K v Ω Ω') α
  germ G Y σ := katoGapAStrictSectionsIso_unit (katoGapAGenericMap K v Ω)
    (katoGapAGenericMap_compat K v Ω Ω') G Y σ

variable (K v Ω Ω') in
/-- **The stalk comparison** `(j_* G)_x̄ ≅ (G_η̄)^I` as discrete `D ⧸ I`-modules, natural in `G`. -/
def katoGapAStalkComparisonInst : KatoGapAStalkComparison K v Ω Ω' :=
  katoGapAStalkComparisonOfData (katoGapAStrictSectionsDataInst K v Ω Ω')

end Place

section Glue

variable {K : Type u} [Field K] [NumberField K] {M : ℕ} [NeZero M]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable {Ω : oddClosedSupport K M → Type u} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing K v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  {Ω' : oddClosedSupport K M → Type u} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing K v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict K v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict K v (Ω v)) (FractionRing (katoOddPlaceStrict K v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)]

variable (Ω Ω') in
/-- **`K16GapA K M`** for any families of separable closures. -/
def katoK16GapAOfClosures : K16GapA K M :=
  katoK16GapA fun v => katoGapAStalkComparisonInst K v (Ω v) (Ω' v)

end Glue

section Closures

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

/-- `Ω v`: a separable closure of the residue field of the local ring at `v`. -/
abbrev katoGapAΩ (v : oddClosedSupport K M) : Type u :=
  SeparableClosure (ResidueField (katoOddPlaceLocalRing K v))

/-- `R_v → κ_v → Ω v`. -/
abbrev katoGapAΩAlgebra (v : oddClosedSupport K M) :
    Algebra (katoOddPlaceLocalRing K v) (katoGapAΩ K v) :=
  ((algebraMap (ResidueField (katoOddPlaceLocalRing K v)) (katoGapAΩ K v)).comp
    (IsLocalRing.residue (katoOddPlaceLocalRing K v))).toAlgebra

attribute [local instance] katoGapAΩAlgebra

omit [NumberField K] [NeZero M] in
theorem katoGapAΩ_isScalarTower (v : oddClosedSupport K M) :
    IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v))
      (katoGapAΩ K v) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] katoGapAΩ_isScalarTower

/-- `Ω' v`: a separable closure of `Frac (Rˢʰ_v)`. -/
abbrev katoGapAΩ' (v : oddClosedSupport K M) : Type u :=
  SeparableClosure (FractionRing (katoOddPlaceStrict K v (katoGapAΩ K v)))

/-- `Frac R_v → Frac Rˢʰ_v → Ω' v`. -/
abbrev katoGapAΩ'FracAlgebra (v : oddClosedSupport K M) :
    Algebra (FractionRing (katoOddPlaceLocalRing K v)) (katoGapAΩ' K v) :=
  ((algebraMap (FractionRing (katoOddPlaceStrict K v (katoGapAΩ K v))) (katoGapAΩ' K v)).comp
    (algebraMap (FractionRing (katoOddPlaceLocalRing K v))
      (FractionRing (katoOddPlaceStrict K v (katoGapAΩ K v))))).toAlgebra

/-- `Rˢʰ_v → Frac Rˢʰ_v → Ω' v`. -/
abbrev katoGapAΩ'StrictAlgebra (v : oddClosedSupport K M) :
    Algebra (katoOddPlaceStrict K v (katoGapAΩ K v)) (katoGapAΩ' K v) :=
  ((algebraMap (FractionRing (katoOddPlaceStrict K v (katoGapAΩ K v))) (katoGapAΩ' K v)).comp
    (algebraMap (katoOddPlaceStrict K v (katoGapAΩ K v))
      (FractionRing (katoOddPlaceStrict K v (katoGapAΩ K v))))).toAlgebra

attribute [local instance] katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra

theorem katoGapAΩ'_isScalarTowerFrac (v : oddClosedSupport K M) :
    IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
      (FractionRing (katoOddPlaceStrict K v (katoGapAΩ K v))) (katoGapAΩ' K v) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem katoGapAΩ'_isScalarTowerStrict (v : oddClosedSupport K M) :
    IsScalarTower (katoOddPlaceStrict K v (katoGapAΩ K v))
      (FractionRing (katoOddPlaceStrict K v (katoGapAΩ K v))) (katoGapAΩ' K v) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict

theorem katoGapAΩ_isSeparableHensel (v : oddClosedSupport K M) :
    Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (katoGapAΩ K v) :=
  katoGapA_isSeparableHensel K v (katoGapAΩ K v)

attribute [local instance] katoGapAΩ_isSeparableHensel

variable (M) in
/-- **The local-cone input `K16GapA K M`**, with `W v = H¹(I_v, N_v(-))`, `φ v = F − 1` for
`katoOddPlaceFrob`, at separable closures. -/
def katoK16GapAInst : K16GapA K M :=
  katoK16GapAOfClosures (katoGapAΩ K) (katoGapAΩ' K)

end Closures

end ZInQ.Manuscript.RC.KatoSupport

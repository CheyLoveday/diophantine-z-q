import ZInQKernel.Contrib.OneProof.KatoEtaleR1FiniteEtale

/-! # Corestriction and the K16 sequence at the odd places

Setting: a commutative square `j' ≫ πY = π ≫ j` of schemes, `j : U ⟶ Y` and `j' : U' ⟶ Y'`
open immersions, `π_*` and `πY_*` exact (for instance `π`, `πY` finite étale:
`etaleR1DirectImage_preservesEpi_of_finiteEtale`). For a sheaf `G` on `U'` (e.g. `G = π^* F`) and a
map `τ : π_* G ⟶ F` (the trace `π_* π^* F ⟶ F` in the application) define
* `etaleC2CorU τ : RΓ(U', G) ≅ RΓ(U, π_* G) ⟶ RΓ(U, F)` (Shapiro, then `τ`),
* `etaleC2CorY τ : RΓ(Y', j'_* G) ≅ RΓ(Y, j_* π_* G) ⟶ RΓ(Y, j_* F)` (Shapiro on `Y`, then `j_* τ`).

Main results.
* `etaleC2_globalSquare`: `RΓ(Y', j'_* G) → RΓ(U', G)` followed by `cor_U` equals `cor_Y`
  followed by `RΓ(Y, j_* F) → RΓ(U, F)` (the first maps of the K16 sequences).
* `katoC2_globalSquare_H2`, `katoC2_localSquare_H2`: for number fields `K`, `K'` the K16 sequences
  `H²(Y', j'_* G) → H²(U', G)` (for `K'`) and `H²(Y, j_* F) → H²(U, F) → H²(⨁_v RΓ(Spec K^h_v, ·))`
  (for `K`) form commutative squares with `H²(cor_Y)`, `H²(cor_U)` on the left and, on the local
  terms, with `H²(⊕_v tU_v^* τ)` after the Shapiro isomorphism (the local trace). Identifying the
  local trace with `Σ_{w | v} cor_w` is the local splitting, not done here.
* `katoC2_globalSquare_H2_of_finiteEtale`: the left square with exactness discharged for
  `π = Spec S ⟶ Spec R`, `πY = Spec S₂ ⟶ Spec R₂` finite étale over domains.

No property of `τ` is used: the squares commute for every `τ`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section General

variable {U' U Y' Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] (j' : U' ⟶ Y')
  [IsOpenImmersion j'] (π : U' ⟶ U) (πY : Y' ⟶ Y) (hsq : j' ≫ πY = π ≫ j)
  (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
  (hπY : (etaleDirectImage πY AddCommGrpCat.{u}).PreservesEpimorphisms)

/-- Corestriction on `U`: `RΓ(U', G) ≅ RΓ(U, π_* G) ⟶ RΓ(U, F)`. -/
def etaleC2CorU {G : EtaleAb U'} {F : EtaleAb U}
    (τ : (etaleDirectImage π AddCommGrpCat.{u}).obj G ⟶ F) :
    (etaleGamma U').rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U' G)) ⟶
      (etaleGamma U).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U F)) :=
  (etaleR1Shapiro π hπ G).hom ≫ (etaleGamma U).rightDerivedFunctorPlus.map
    (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap U τ))

/-- Corestriction on `Y`: `RΓ(Y', j'_* G) ≅ RΓ(Y, j_* π_* G) ⟶ RΓ(Y, j_* F)`. -/
def etaleC2CorY {G : EtaleAb U'} {F : EtaleAb U}
    (τ : (etaleDirectImage π AddCommGrpCat.{u}).obj G ⟶ F) :
    (etaleGamma Y').rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero Y' ((etaleDirectImage j' AddCommGrpCat.{u}).obj G))) ⟶
      (etaleGamma Y).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero Y ((etaleDirectImage j AddCommGrpCat.{u}).obj F))) :=
  (etaleR1ShapiroY j j' π πY hsq hπY G).hom ≫ (etaleGamma Y).rightDerivedFunctorPlus.map
    (DerivedCategory.Plus.Q.map
      (etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{u}).map τ)))

/-- **The global K16 square commutes with corestriction.** -/
theorem etaleC2_globalSquare {G : EtaleAb U'} {F : EtaleAb U}
    (τ : (etaleDirectImage π AddCommGrpCat.{u}).obj G ⟶ F) :
    etaleK16GlobalArrow j' G ≫ etaleC2CorU π hπ τ =
      etaleC2CorY j j' π πY hsq hπY τ ≫ etaleK16GlobalArrow j F := by
  dsimp only [etaleC2CorU, etaleC2CorY]
  rw [reassoc_of% (etaleR1Shapiro_globalArrow j j' π πY hsq hπ hπY G), Category.assoc,
    etaleK16GlobalArrow_naturality j τ]

end General

section OddPlaces

variable (K K' : Type u) [Field K] [NumberField K] [Field K'] [NumberField K'] {M : ℕ} [NeZero M]
  (π : Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))) ⟶
    Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))
  (πY : Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K'))) ⟶
    Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))))
  (hsq : katoFullOpen K' M ≫ πY = π ≫ katoFullOpen K M)
  (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
  (hπY : (etaleDirectImage πY AddCommGrpCat.{u}).PreservesEpimorphisms)

/-- `H²` of a morphism of bounded-below complexes of abelian groups. -/
abbrev katoC2H2 {A B : DerivedCategory.Plus AddCommGrpCat.{u}} (f : A ⟶ B) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map (DerivedCategory.Plus.ι.map f)

omit [NumberField K] [NumberField K'] [NeZero M] in
/-- **Left square.** The first maps of the K16 sequences of `K'` and `K` commute with
`H²(cor_Y)` and `H²(cor_U)`. -/
theorem katoC2_globalSquare_H2
    {G : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))))}
    {F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))}
    (τ : (etaleDirectImage π AddCommGrpCat.{u}).obj G ⟶ F) :
    (katoK16GlobalNat K' (M := M)).app G ≫ katoC2H2 (etaleC2CorU π hπ τ) =
      katoC2H2 (etaleC2CorY (katoFullOpen K M) (katoFullOpen K' M) π πY hsq hπY τ) ≫
        (katoK16GlobalNat K (M := M)).app F := by
  have h := congrArg (fun f => (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
    (DerivedCategory.Plus.ι.map f))
    (etaleC2_globalSquare (katoFullOpen K M) (katoFullOpen K' M) π πY hsq hπ hπY τ)
  simp only [Functor.map_comp] at h
  exact h

omit [NumberField K'] in
/-- **Right square (local trace).** Corestriction on `U` followed by the local map of the K16
sequence of `K` equals the Shapiro isomorphism, the local map for `π_* G`, and the map induced
by `τ` on the local terms. -/
theorem katoC2_localSquare_H2
    {G : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))))}
    {F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))}
    (τ : (etaleDirectImage π AddCommGrpCat.{u}).obj G ⟶ F) :
    katoC2H2 (etaleC2CorU π hπ τ) ≫ (katoK16LocalNat K (M := M)).app F =
      katoC2H2 (etaleR1Shapiro π hπ G).hom ≫
        (katoK16LocalNat K (M := M)).app ((etaleDirectImage π AddCommGrpCat.{u}).obj G) ≫
        (katoK16H2Loc K (M := M)).map τ := by
  have h := (katoK16LocalNat K (M := M)).naturality τ
  dsimp only [katoC2H2, etaleC2CorU]
  rw [Functor.map_comp, Functor.map_comp]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)

end OddPlaces

section FiniteEtale

/-- The left square with exactness discharged for finite étale `π`, `πY` over domains. -/
theorem katoC2_globalSquare_H2_of_finiteEtale (K K' : Type u) [Field K] [NumberField K]
    [Field K'] [NumberField K'] {M : ℕ} [NeZero M]
    [Algebra (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
      (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))]
    [IsDomain (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))]
    [Algebra.Etale (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
      (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))]
    [Module.Finite (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
      (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))]
    [Algebra (Localization.Away (2 : 𝓞 K)) (Localization.Away (2 : 𝓞 K'))]
    [IsDomain (Localization.Away (2 : 𝓞 K))]
    [Algebra.Etale (Localization.Away (2 : 𝓞 K)) (Localization.Away (2 : 𝓞 K'))]
    [Module.Finite (Localization.Away (2 : 𝓞 K)) (Localization.Away (2 : 𝓞 K'))]
    (hsq : katoFullOpen K' M ≫ Spec.map (CommRingCat.ofHom (algebraMap
        (Localization.Away (2 : 𝓞 K)) (Localization.Away (2 : 𝓞 K')))) =
      Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
        (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K'))))) ≫ katoFullOpen K M)
    {G : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))))}
    {F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))}
    (τ : (etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap
        (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))
        (Localization.Away ((2 : 𝓞 K') * (M : 𝓞 K')))))) AddCommGrpCat.{u}).obj G ⟶ F) :
    (katoK16GlobalNat K' (M := M)).app G ≫
        katoC2H2 (etaleC2CorU _ etaleR1DirectImage_preservesEpi_of_finiteEtale_domain τ) =
      katoC2H2 (etaleC2CorY (katoFullOpen K M) (katoFullOpen K' M) _ _ hsq
          etaleR1DirectImage_preservesEpi_of_finiteEtale_domain τ) ≫
        (katoK16GlobalNat K (M := M)).app F :=
  katoC2_globalSquare_H2 K K' _ _ hsq _ _ τ

end FiniteEtale

end ZInQ.Manuscript.RC.KatoSupport

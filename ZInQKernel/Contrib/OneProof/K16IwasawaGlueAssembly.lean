import ZInQKernel.Contrib.OneProof.K16IwasawaGlueSequence
import ZInQKernel.Contrib.OneProof.K16IwasawaGlueCofinal
import ZInQKernel.Contrib.OneProof.IwasawaLimitK16Glue
import ZInQKernel.Contrib.OneProof.IwasawaLimitK16Canonical
import ZInQKernel.Contrib.OneProof.KatoEtaleOddPlaceGalois
import ZInQKernel.Contrib.OneProof.KatoFinitenessLiterature

/-! # K16 Iwasawa glue: the L3 limit theorem with the actual finite-level K16 data

This file instantiates the abstract Iwasawa-limit theorem `k16_iwasawa_exact_of_finite_H2`
(`K16Tower`, namespace `ZInQ.Manuscript.RC.IwasawaLimit`) with the actual K16 sequences.

## Finite levels

For an open immersion `j : X ⟶ Y`, a sheaf `F` on `X` and a distinguished completion `(g, h)` of
the localization arrow, `etaleK16GlueLES j F g h : K16LES ℤ` is the sequence of G1
(`K16IwasawaGlueSequence`), each abelian group viewed as a `ℤ`-module:
`H¹(RΓ(Y, j_*F[0])) → H¹(RΓ(X, F[0])) → H¹(RΓ(Y, B)) → H²(RΓ(Y, j_*F[0])) → H²(RΓ(X, F[0]))
  → H²(RΓ(Y, B))`. `etaleK16GlueLES_exact` gives injectivity of `f₁` (G2) and exactness at the
four interior spots (G1). For a coefficient map `α`, `etaleK16GlueLESHom` is the map of
sequences of G3 (five commuting squares).

`etaleK16GlueLevel j F` and `etaleK16GlueLevelHom j α` make these canonical up to the choice of
one distinguished completion per sheaf (`etaleK16GlueCone`, chosen once by `Classical.choose`)
and one cofiber map per coefficient map.

## Finiteness (G4)

`etaleK16Glue_finite_H2_of_sheafH`: `H²(RΓ(Y, j_*F[0])) ≅ Sheaf.H (j_*F) 2`
(`etaleDerivedGammaHomologyIsoH`), so finiteness of `Sheaf.H ((katoFullDirectImage K M).obj F) 2`
gives L3's hypothesis `Finite H²(Y, j_*F)`. `katoK16Glue_finite_H2` discharges it from
`FinitenessLiterature.directImage` at `q = 2` for `F` with `IsFiniteLocallyConstantTwoPower F`.

## One base field (G6)

Fix a number field `K`, `M ≠ 0`, and an inverse system of coefficient sheaves `𝓜 n` on
`U = Spec 𝓞_K[1/(2M)]` with transitions `t n : 𝓜 (n+1) ⟶ 𝓜 n`.
`katoK16GlueCoeffTower K M 𝓜 t : K16Tower ℤ` has levels `etaleK16GlueLevel (𝓜 n)` and
transitions `etaleK16GlueLevelHom (t n)` (the field direction of L3's format is trivial:
`E' = E`, `cor = 𝟙`).

* `katoK16Glue_coeff_iwasawa_exact`: given `FinitenessLiterature`, `M ≠ 0` and the coefficient
  hypothesis `IsFiniteLocallyConstantTwoPower (𝓜 n)` for every `n`, `lim f₁` is injective and
  `lim H¹(Y, j_*𝓜) → lim H¹(U, 𝓜) → lim H¹(Y, B)` and `lim H²(Y, j_*𝓜) → lim H²(U, 𝓜) →
  lim H²(Y, B)` are exact. `katoK16Glue_twoPower_iwasawa_exact`: the case `𝓜 n = T / 2^n`.
* `katoK16TwoPower_lim_exact_of_literature`: the finiteness hypothesis of L3's canonical
  degree-two theorem `katoK16TwoPower_lim_exact` discharged by `FinitenessLiterature`.
* `katoK16Glue_iwasawa_exact_of_lift`, `katoK16Glue_appE_inputs`: the same exactness for any
  `O`-linear `K16Tower` (e.g. `O = Λ` or `Λ[1/2]`) identified levelwise with these sequences
  (`K16LESUnderlying`), and the receiver's three exactness inputs after a flat base change
  `O → R` and identifications `R ⊗_O (Iwasawa modules) ≃ (receiver modules)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open IsLocalRing NumberField Opposite
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16Finiteness

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section ZModule

/-- An abelian group as a `ℤ`-module. -/
def k16GlueZ (A : AddCommGrpCat.{u}) : ModuleCat.{u} ℤ := ModuleCat.of ℤ A

/-- A group homomorphism as a `ℤ`-linear map. -/
def k16GlueZMap {A B : AddCommGrpCat.{u}} (f : A ⟶ B) : k16GlueZ A ⟶ k16GlueZ B :=
  ModuleCat.ofHom f.hom.toIntLinearMap

@[simp]
theorem k16GlueZMap_apply {A B : AddCommGrpCat.{u}} (f : A ⟶ B) (x : A) :
    (k16GlueZMap f).hom x = f x := rfl

theorem k16GlueZMap_comp {A B C : AddCommGrpCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    k16GlueZMap (f ≫ g) = k16GlueZMap f ≫ k16GlueZMap g := by
  ext x
  rfl

theorem k16GlueZMap_square {A B C D : AddCommGrpCat.{u}} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C}
    {d : C ⟶ D} (h : a ≫ b = c ≫ d) :
    k16GlueZMap a ≫ k16GlueZMap b = k16GlueZMap c ≫ k16GlueZMap d := by
  rw [← k16GlueZMap_comp, h, k16GlueZMap_comp]

theorem k16GlueZMap_exact {A B C : AddCommGrpCat.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (H : ∃ hz : f ≫ g = 0, (ShortComplex.mk f g hz).Exact) :
    Function.Exact (k16GlueZMap f).hom (k16GlueZMap g).hom := by
  obtain ⟨hz, hex⟩ := H
  exact (ShortComplex.ab_exact_iff_function_exact _).mp hex

theorem k16GlueZMap_injective {A B : AddCommGrpCat.{u}} {f : A ⟶ B} (hf : Mono f) :
    Function.Injective (k16GlueZMap f).hom :=
  (AddCommGrpCat.mono_iff_injective f).mp hf

end ZModule

section Level

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- **The finite-level K16 sequence as L3 data.** -/
def etaleK16GlueLES (F : EtaleAb X) {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : (etaleDerivedDirectImage j).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) ⟶ B)
    (h : B ⟶ (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero Y
      ((etaleDirectImage j AddCommGrpCat.{u}).obj F)))⟦(1 : ℤ)⟧) : K16LES.{0, u} ℤ where
  Hj1 := k16GlueZ ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).obj
    (DerivedCategory.Plus.ι.obj ((etaleGamma Y).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero Y ((etaleDirectImage j AddCommGrpCat.{u}).obj F))))))
  Hf1 := k16GlueZ ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).obj
    (DerivedCategory.Plus.ι.obj ((etaleGamma X).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)))))
  Hc1 := k16GlueZ ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).obj
    (DerivedCategory.Plus.ι.obj ((etaleGamma Y).rightDerivedFunctorPlus.obj B)))
  Hj2 := k16GlueZ ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).obj
    (DerivedCategory.Plus.ι.obj ((etaleGamma Y).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero Y ((etaleDirectImage j AddCommGrpCat.{u}).obj F))))))
  Hf2 := k16GlueZ ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).obj
    (DerivedCategory.Plus.ι.obj ((etaleGamma X).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)))))
  Hc2 := k16GlueZ ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).obj
    (DerivedCategory.Plus.ι.obj ((etaleGamma Y).rightDerivedFunctorPlus.obj B)))
  f₁ := k16GlueZMap ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
    ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleK16GlobalArrow j F)))
  π₁ := k16GlueZMap ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
    (etaleGlobalLocalizationTriangleD j F g h).mor₂)
  δ := k16GlueZMap
    (DerivedCategory.HomologySequence.δ (etaleGlobalLocalizationTriangleD j F g h) 1 2)
  f₂ := k16GlueZMap ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
    ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleK16GlobalArrow j F)))
  c₂ := k16GlueZMap ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
    (etaleGlobalLocalizationTriangleD j F g h).mor₂)

/-- **G1 + G2 in L3's form.** `f₁` is injective and the sequence is exact at `H¹(U)`,
`H¹(Y, B)`, `H²(Y, j_*F)` and `H²(U)`. -/
theorem etaleK16GlueLES_exact (F : EtaleAb X) {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _) :
    Function.Injective (etaleK16GlueLES j F g h).f₁.hom ∧
    Function.Exact (etaleK16GlueLES j F g h).f₁.hom (etaleK16GlueLES j F g h).π₁.hom ∧
    Function.Exact (etaleK16GlueLES j F g h).π₁.hom (etaleK16GlueLES j F g h).δ.hom ∧
    Function.Exact (etaleK16GlueLES j F g h).δ.hom (etaleK16GlueLES j F g h).f₂.hom ∧
    Function.Exact (etaleK16GlueLES j F g h).f₂.hom (etaleK16GlueLES j F g h).c₂.hom :=
  (etaleK16Glue_les j F g h hT).elim fun hm hrest =>
    hrest.elim fun h₁ hrest => hrest.elim fun h₂ hrest => hrest.elim fun h₃ h₄ =>
      ⟨k16GlueZMap_injective hm, k16GlueZMap_exact h₁, k16GlueZMap_exact h₂,
        k16GlueZMap_exact h₃, k16GlueZMap_exact h₄⟩

/-- **G3 in L3's form.** The map of sequences induced by a coefficient map `α` and a cofiber
map `c` completing the map of localization triangles. -/
def etaleK16GlueLESHom {F G : EtaleAb X} (α : F ⟶ G)
    {B B' : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _) (g' : _ ⟶ B')
    (h' : B' ⟶ _) (c : B ⟶ B')
    (hc₂ : g ≫ c = (etaleDerivedDirectImage j).map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)) ≫ g')
    (hc₃ : h ≫ (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap Y
        ((etaleDirectImage j AddCommGrpCat.{u}).map α)))⟦(1 : ℤ)⟧' = c ≫ h') :
    K16LESHom (etaleK16GlueLES j F g h) (etaleK16GlueLES j G g' h') where
  hj1 := k16GlueZMap ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
    ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
      ((etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{u}).map α))))))
  hf1 := k16GlueZMap ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
    ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
      ((etaleGamma X).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)))))
  hc1 := k16GlueZMap ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).map
    ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
      ((etaleGamma Y).rightDerivedFunctorPlus.map c)))
  hj2 := k16GlueZMap ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
    ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
      ((etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{u}).map α))))))
  hf2 := k16GlueZMap ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
    ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
      ((etaleGamma X).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X α)))))
  hc2 := k16GlueZMap ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
    ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
      ((etaleGamma Y).rightDerivedFunctorPlus.map c)))
  comm_f₁ := k16GlueZMap_square ((etaleK16Glue_squares j α g h g' h' c hc₂ hc₃).1 1)
  comm_π₁ := k16GlueZMap_square ((etaleK16Glue_squares j α g h g' h' c hc₂ hc₃).2.1 1)
  comm_δ := k16GlueZMap_square ((etaleK16Glue_squares j α g h g' h' c hc₂ hc₃).2.2 1 2 rfl)
  comm_f₂ := k16GlueZMap_square ((etaleK16Glue_squares j α g h g' h' c hc₂ hc₃).1 2)
  comm_c₂ := k16GlueZMap_square ((etaleK16Glue_squares j α g h g' h' c hc₂ hc₃).2.1 2)

/-- The chosen cofiber of `j_* F[0] ⟶ Rj_* F`. -/
def etaleK16GlueCone (F : EtaleAb X) : DerivedCategory.Plus (EtaleAb Y) :=
  (etaleLocalizationArrow_triangle j F).choose

/-- The chosen second arrow. -/
def etaleK16GlueConeG (F : EtaleAb X) :
    (etaleDerivedDirectImage j).obj (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) ⟶
      etaleK16GlueCone j F :=
  (etaleLocalizationArrow_triangle j F).choose_spec.choose

/-- The chosen third arrow. -/
def etaleK16GlueConeH (F : EtaleAb X) :
    etaleK16GlueCone j F ⟶ (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero Y
      ((etaleDirectImage j AddCommGrpCat.{u}).obj F)))⟦(1 : ℤ)⟧ :=
  (etaleLocalizationArrow_triangle j F).choose_spec.choose_spec.choose

omit [IsOpenImmersion j] in
theorem etaleK16GlueCone_distinguished (F : EtaleAb X) :
    Triangle.mk (etaleLocalizationArrow j F) (etaleK16GlueConeG j F) (etaleK16GlueConeH j F) ∈
      distTriang _ :=
  (etaleLocalizationArrow_triangle j F).choose_spec.choose_spec.choose_spec

/-- The finite-level sequence for the chosen completion. -/
def etaleK16GlueLevel (F : EtaleAb X) : K16LES.{0, u} ℤ :=
  etaleK16GlueLES j F (etaleK16GlueConeG j F) (etaleK16GlueConeH j F)

theorem etaleK16GlueLevel_exact (F : EtaleAb X) :
    Function.Injective (etaleK16GlueLevel j F).f₁.hom ∧
    Function.Exact (etaleK16GlueLevel j F).f₁.hom (etaleK16GlueLevel j F).π₁.hom ∧
    Function.Exact (etaleK16GlueLevel j F).π₁.hom (etaleK16GlueLevel j F).δ.hom ∧
    Function.Exact (etaleK16GlueLevel j F).δ.hom (etaleK16GlueLevel j F).f₂.hom ∧
    Function.Exact (etaleK16GlueLevel j F).f₂.hom (etaleK16GlueLevel j F).c₂.hom :=
  etaleK16GlueLES_exact j F _ _ (etaleK16GlueCone_distinguished j F)

/-- The chosen cofiber map for a coefficient map. -/
def etaleK16GlueConeMap {F G : EtaleAb X} (α : F ⟶ G) :
    etaleK16GlueCone j F ⟶ etaleK16GlueCone j G :=
  (etaleLocalizationTriangle_exists_hom j α _ _ _ _ (etaleK16GlueCone_distinguished j F)
    (etaleK16GlueCone_distinguished j G)).choose

/-- **Coefficient-reduction transitions.** The map of finite-level sequences induced by a
coefficient map `α : F ⟶ G`. -/
def etaleK16GlueLevelHom {F G : EtaleAb X} (α : F ⟶ G) :
    K16LESHom (etaleK16GlueLevel j F) (etaleK16GlueLevel j G) :=
  etaleK16GlueLESHom j α _ _ _ _ (etaleK16GlueConeMap j α)
    (etaleLocalizationTriangle_exists_hom j α _ _ _ _ (etaleK16GlueCone_distinguished j F)
      (etaleK16GlueCone_distinguished j G)).choose_spec.1
    (etaleLocalizationTriangle_exists_hom j α _ _ _ _ (etaleK16GlueCone_distinguished j F)
      (etaleK16GlueCone_distinguished j G)).choose_spec.2

/-- **G4, transport.** `H²(RΓ(Y, j_*F[0]))` is finite as soon as `Sheaf.H (j_*F) 2` is
(`etaleDerivedGammaHomologyIsoH`). -/
theorem etaleK16Glue_finite_H2_of_sheafH (F : EtaleAb X) {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : (etaleDerivedDirectImage j).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) ⟶ B)
    (h : B ⟶ (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero Y
      ((etaleDirectImage j AddCommGrpCat.{u}).obj F)))⟦(1 : ℤ)⟧)
    (hF : Finite (Sheaf.H ((etaleDirectImage j AddCommGrpCat.{u}).obj F) 2)) :
    Finite (etaleK16GlueLES j F g h).Hj2 :=
  Finite.of_equiv _ (etaleDerivedGammaHomologyIsoH Y
    ((etaleDirectImage j AddCommGrpCat.{u}).obj F) 2).addCommGroupIsoToAddEquiv.symm.toEquiv

end Level

section K16

/-- **G4.** For `F` finite locally constant of 2-power order on `U = Spec 𝓞_K[1/(2M)]`,
`FinitenessLiterature.directImage` at `q = 2` gives L3's hypothesis `Finite H²(Y, j_*F)`. -/
theorem katoK16Glue_finite_H2 (hL : FinitenessLiterature.{u}) (K : Type u) [Field K]
    [NumberField K] (M : ℕ) (hM : M ≠ 0) (F : EtaleAb (k16U K M))
    (hF : IsFiniteLocallyConstantTwoPower F) :
    Finite (etaleK16GlueLevel (katoFullOpen K M) F).Hj2 :=
  etaleK16Glue_finite_H2_of_sheafH (katoFullOpen K M) F _ _ (hL.directImage K M hM F hF 2)

/-- **G4 for the canonical degree-two ladder.** `FinitenessLiterature.directImage` discharges
the finiteness hypothesis of L3's `katoK16TwoPower_lim_exact` (one field, coefficients
`T / 2^b`), given that each `T / 2^b` is finite locally constant of 2-power order. -/
theorem katoK16TwoPower_lim_exact_of_literature (hL : FinitenessLiterature.{u}) (K : Type u)
    [Field K] [NumberField K] {M : ℕ} [NeZero M] (T : EtaleAb (k16U K M))
    (hloc : ∀ b, IsFiniteLocallyConstantTwoPower (etaleK16TwoPowerQuotient T b)) :
    Function.Exact (caLimFirst (katoK16TwoPowerLES K (M := M) T) (katoK16TwoPowerLESTrans K T))
      (caLimSecond (katoK16TwoPowerLES K (M := M) T) (katoK16TwoPowerLESTrans K T)) :=
  katoK16TwoPower_lim_exact K T fun b =>
    katoK16Glue_finite_H2 hL K M (NeZero.ne M) _ (hloc b)

/-- The identity map of a K16 sequence. -/
def k16LESHomId (E : K16LES.{0, u} ℤ) : K16LESHom E E where
  hj1 := 𝟙 _
  hf1 := 𝟙 _
  hc1 := 𝟙 _
  hj2 := 𝟙 _
  hf2 := 𝟙 _
  hc2 := 𝟙 _
  comm_f₁ := by rw [Category.comp_id, Category.id_comp]
  comm_π₁ := by rw [Category.comp_id, Category.id_comp]
  comm_δ := by rw [Category.comp_id, Category.id_comp]
  comm_f₂ := by rw [Category.comp_id, Category.id_comp]
  comm_c₂ := by rw [Category.comp_id, Category.id_comp]

variable (K : Type u) [Field K] (M : ℕ) (𝓜 : ℕ → EtaleAb (k16U K M))
  (t : ∀ n, 𝓜 (n + 1) ⟶ 𝓜 n)

/-- The level `n` sequence `etaleK16GlueLevel` of the coefficient sheaf `𝓜 n` on
`U = Spec 𝓞_K[1/(2M)]`. -/
def katoK16GlueCoeffLES (n : ℕ) : K16LES.{0, u} ℤ :=
  etaleK16GlueLevel (katoFullOpen K M) (𝓜 n)

/-- **The one-field coefficient system as an L3 tower.** One base field `K`; levels the K16
sequences of the coefficient sheaves `𝓜 n`; transitions the maps of sequences induced by the
coefficient transitions `t n : 𝓜 (n+1) ⟶ 𝓜 n` (G3). In L3's `K16Tower` format the field
direction is trivial: `E' = E` and `cor = 𝟙`. -/
def katoK16GlueCoeffTower : K16Tower.{0, u} ℤ where
  E := katoK16GlueCoeffLES K M 𝓜
  E' := katoK16GlueCoeffLES K M 𝓜
  red n := etaleK16GlueLevelHom (katoFullOpen K M) (t n)
  cor _ := k16LESHomId _

/-- **G6, one base field.** Given the finiteness literature hypothesis, `M ≠ 0`, and the
coefficient hypothesis that every `𝓜 n` is finite locally constant of 2-power order, for the
inverse system `(𝓜 n, t n)`: `lim_n f₁` is injective, and
`lim_n H¹(Y, j_*𝓜_n) → lim_n H¹(U, 𝓜_n) → lim_n H¹(Y, B_n)` and
`lim_n H²(Y, j_*𝓜_n) → lim_n H²(U, 𝓜_n) → lim_n H²(Y, B_n)` are exact. No input is left
besides `FinitenessLiterature` and the coefficient hypothesis. -/
theorem katoK16Glue_coeff_iwasawa_exact [NumberField K] (hL : FinitenessLiterature.{u})
    (hM : M ≠ 0) (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (𝓜 n)) :
    Function.Injective (katoK16GlueCoeffTower K M 𝓜 t).limF₁ ∧
      Function.Exact (katoK16GlueCoeffTower K M 𝓜 t).limF₁
        (katoK16GlueCoeffTower K M 𝓜 t).limPi₁ ∧
      Function.Exact (katoK16GlueCoeffTower K M 𝓜 t).limF₂
        (katoK16GlueCoeffTower K M 𝓜 t).limC₂ :=
  k16_iwasawa_exact_of_finite_H2 (katoK16GlueCoeffTower K M 𝓜 t)
    (fun _ => (etaleK16GlueLevel_exact _ _).1)
    (fun _ => (etaleK16GlueLevel_exact _ _).2.1)
    (fun _ => (etaleK16GlueLevel_exact _ _).2.2.2.2)
    (fun n => katoK16Glue_finite_H2 hL K M hM _ (hloc n))

/-- **G6 for `T / 2^n`.** The special case `𝓜 n = T / 2^n` with the reductions
`T / 2^{n+1} → T / 2^n`. -/
theorem katoK16Glue_twoPower_iwasawa_exact [NumberField K] (hL : FinitenessLiterature.{u})
    (hM : M ≠ 0) (T : EtaleAb (k16U K M))
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (etaleK16TwoPowerQuotient T n)) :
    Function.Injective (katoK16GlueCoeffTower K M (etaleK16TwoPowerQuotient T)
        (etaleK16TwoPowerReduction T)).limF₁ ∧
      Function.Exact (katoK16GlueCoeffTower K M (etaleK16TwoPowerQuotient T)
          (etaleK16TwoPowerReduction T)).limF₁
        (katoK16GlueCoeffTower K M (etaleK16TwoPowerQuotient T)
          (etaleK16TwoPowerReduction T)).limPi₁ ∧
      Function.Exact (katoK16GlueCoeffTower K M (etaleK16TwoPowerQuotient T)
          (etaleK16TwoPowerReduction T)).limF₂
        (katoK16GlueCoeffTower K M (etaleK16TwoPowerQuotient T)
          (etaleK16TwoPowerReduction T)).limC₂ :=
  katoK16Glue_coeff_iwasawa_exact K M _ _ hL hM hloc

end K16

section Lift

universe w v

variable {O : Type w} [CommRing O]

/-- An identification of the underlying additive data of an `O`-linear K16 sequence `E'` with a
`ℤ`-linear one `E` (in particular with `etaleK16GlueLevel`): additive equivalences of the six
groups commuting with `f₁, π₁, f₂, c₂`. This is how a sequence carrying an `O`-module structure
(for example `O = Λ` or `A = Λ[1/2]`, acting through the finite quotients) is tied to the étale
groups. -/
structure K16LESUnderlying (E' : K16LES.{w, v} O) (E : K16LES.{0, u} ℤ) where
  eHj1 : E'.Hj1 ≃+ E.Hj1
  eHf1 : E'.Hf1 ≃+ E.Hf1
  eHc1 : E'.Hc1 ≃+ E.Hc1
  eHj2 : E'.Hj2 ≃+ E.Hj2
  eHf2 : E'.Hf2 ≃+ E.Hf2
  eHc2 : E'.Hc2 ≃+ E.Hc2
  comm_f₁ : ∀ x, E.f₁.hom (eHj1 x) = eHf1 (E'.f₁.hom x)
  comm_π₁ : ∀ x, E.π₁.hom (eHf1 x) = eHc1 (E'.π₁.hom x)
  comm_f₂ : ∀ x, E.f₂.hom (eHj2 x) = eHf2 (E'.f₂.hom x)
  comm_c₂ : ∀ x, E.c₂.hom (eHf2 x) = eHc2 (E'.c₂.hom x)

theorem function_exact_of_addEquiv_ladder {A B C A' B' C' : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    {f : A → B} {g : B → C} {f' : A' → B'} {g' : B' → C'} (eA : A' ≃+ A) (eB : B' ≃+ B)
    (eC : C' ≃+ C) (hf : ∀ x, f (eA x) = eB (f' x)) (hg : ∀ y, g (eB y) = eC (g' y))
    (H : Function.Exact f g) : Function.Exact f' g' := by
  intro y
  constructor
  · intro hy
    have h0 : g (eB y) = 0 := by rw [hg, hy, map_zero]
    obtain ⟨x, hx⟩ := (H (eB y)).mp h0
    refine ⟨eA.symm x, eB.injective ?_⟩
    rw [← hf, AddEquiv.apply_symm_apply, hx]
  · rintro ⟨x, rfl⟩
    apply eC.injective
    rw [← hg, ← hf, map_zero]
    exact (H _).mpr ⟨_, rfl⟩

theorem function_injective_of_addEquiv_square {A B A' B' : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B'] {f : A → B} {f' : A' → B'}
    (eA : A' ≃+ A) (eB : B' ≃+ B) (hf : ∀ x, f (eA x) = eB (f' x))
    (H : Function.Injective f) : Function.Injective f' := by
  intro x y hxy
  apply eA.injective
  apply H
  rw [hf, hf, hxy]

variable (K : Type u) [Field K] [NumberField K] (M : ℕ) (𝓜 : ℕ → EtaleAb (k16U K M))

/-- **G6 for an `O`-linear system.** Any `K16Tower O` whose levels are identified (underlying
additive data) with the K16 levels `katoK16GlueCoeffLES K M 𝓜 k` has exact Iwasawa-level
sequences. Its transition maps are its own (for instance `Λ`-linear lifts of the coefficient
transitions); only the levelwise identification is used. -/
theorem katoK16Glue_iwasawa_exact_of_lift (hL : FinitenessLiterature.{u}) (hM : M ≠ 0)
    (hloc : ∀ k, IsFiniteLocallyConstantTwoPower (𝓜 k))
    (T' : K16Tower.{w, v} O) (ι : ∀ k, K16LESUnderlying (T'.E k) (katoK16GlueCoeffLES K M 𝓜 k)) :
    Function.Injective T'.limF₁ ∧ Function.Exact T'.limF₁ T'.limPi₁ ∧
      Function.Exact T'.limF₂ T'.limC₂ :=
  k16_iwasawa_exact_of_finite_H2 T'
    (fun k => function_injective_of_addEquiv_square (ι k).eHj1 (ι k).eHf1 (ι k).comm_f₁
      (etaleK16GlueLevel_exact _ _).1)
    (fun k => function_exact_of_addEquiv_ladder (ι k).eHj1 (ι k).eHf1 (ι k).eHc1
      (ι k).comm_f₁ (ι k).comm_π₁ (etaleK16GlueLevel_exact _ _).2.1)
    (fun k => function_exact_of_addEquiv_ladder (ι k).eHj2 (ι k).eHf2 (ι k).eHc2
      (ι k).comm_f₂ (ι k).comm_c₂ (etaleK16GlueLevel_exact _ _).2.2.2.2)
    (fun k => @Finite.of_equiv _ _ (katoK16Glue_finite_H2 hL K M hM _ (hloc k))
      (ι k).eHj2.symm.toEquiv)

/-- **The receiver's three exactness inputs from the K16 tower.** For an `O`-linear tower `T'`
identified levelwise with the K16 levels, a flat `O`-algebra `R`, and identifications
`e₁ … e₆` of `R ⊗_O (Iwasawa modules)` with the receiver's modules compatible with the maps,
the receiver's `f₁` is injective and `f₁, π₁` and `f₂, c₂` are exact. -/
theorem katoK16Glue_appE_inputs (hL : FinitenessLiterature.{u}) (hM : M ≠ 0)
    (hloc : ∀ k, IsFiniteLocallyConstantTwoPower (𝓜 k))
    (T' : K16Tower.{w, v} O) (ι : ∀ k, K16LESUnderlying (T'.E k) (katoK16GlueCoeffLES K M 𝓜 k))
    {R : Type*} [CommRing R] [Algebra O R] [Module.Flat O R]
    {Mj Mfull P₁ H2j H2full P₂ : Type*}
    [AddCommGroup Mj] [Module R Mj] [AddCommGroup Mfull] [Module R Mfull]
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup H2j] [Module R H2j]
    [AddCommGroup H2full] [Module R H2full] [AddCommGroup P₂] [Module R P₂]
    (e₁ : TensorProduct O R T'.limHj1 ≃ₗ[R] Mj) (e₂ : TensorProduct O R T'.limHf1 ≃ₗ[R] Mfull)
    (e₃ : TensorProduct O R T'.limHc1 ≃ₗ[R] P₁) (e₄ : TensorProduct O R T'.limHj2 ≃ₗ[R] H2j)
    (e₅ : TensorProduct O R T'.limHf2 ≃ₗ[R] H2full) (e₆ : TensorProduct O R T'.limHc2 ≃ₗ[R] P₂)
    (f₁ : Mj →ₗ[R] Mfull) (π₁ : Mfull →ₗ[R] P₁) (f₂ : H2j →ₗ[R] H2full)
    (c₂ : H2full →ₗ[R] P₂)
    (hf₁ : ∀ x, f₁ (e₁ x) = e₂ (T'.limF₁.baseChange R x))
    (hπ₁ : ∀ x, π₁ (e₂ x) = e₃ (T'.limPi₁.baseChange R x))
    (hf₂ : ∀ x, f₂ (e₄ x) = e₅ (T'.limF₂.baseChange R x))
    (hc₂ : ∀ x, c₂ (e₅ x) = e₆ (T'.limC₂.baseChange R x)) :
    Function.Injective f₁ ∧ Function.Exact f₁ π₁ ∧ Function.Exact f₂ c₂ :=
  (katoK16Glue_iwasawa_exact_of_lift K M 𝓜 hL hM hloc T' ι).elim fun h₁ h' =>
    h'.elim fun h₂ h₃ =>
      appE_cone_inputs_of_flat T'.limF₁ T'.limPi₁ T'.limF₂ T'.limC₂ h₁ h₂ h₃ e₁ e₂ e₃ e₄ e₅ e₆
        f₁ π₁ f₂ c₂ hf₁ hπ₁ hf₂ hc₂

end Lift

end ZInQ.Manuscript.RC.KatoSupport

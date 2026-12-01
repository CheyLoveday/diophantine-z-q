import ZInQKernel.Contrib.OneProof.K16EtaPushSurj

/-! # `η_*` on unramified modules: the stalk at a closed point

For a maximal ideal `p` of `A₀ = 𝓞_ℚ[1/(2M)]` and the geometric point `Spec Ω_p → U`, the stalk
of `η_* Ñ` is identified with `N` up to the inclusion of `Gal(Qb/Kˢʰ)`-invariants:

  `(η_* Ñ)_x̄ ≅ (q^* Ñ)(Spec Kˢʰ) → Ñ_η̄ ≅ N`

(`nbhdDirectImageStalkIso`, then `θ`, then the stalk of the field sheaf). The middle map is
injective, and surjective when `N` is unramified (`etaKsh_trivial`, `etaθOfHom_surjective`).

* `etaClosedΦ`: the composite, natural in `N` (`etaClosedΦ_naturality`);
* `etaClosed_stalk_surjective`: for `f : N ⟶ N'` surjective with `N` unramified on `U`, the stalk
  of `η_* f` at `Spec Ω_p → U` is surjective.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16EtaPush

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing NumberField
open StrictHenselization
open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.HochschildSerre ZInQ.Contrib.K16CoeffSheaf
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois

/-! ### Elementary lemmas, stated for arbitrary morphisms -/

/-- Pasting three commutative squares. -/
theorem etaPaste3 {C : Type*} [Category C] {X₀ X₁ Y₀ Y₁ Z₀ Z₁ W₀ W₁ : C} (x : X₀ ⟶ X₁)
    (a : X₀ ⟶ Y₀) (a' : X₁ ⟶ Y₁) (y : Y₀ ⟶ Y₁) (b : Y₀ ⟶ Z₀) (b' : Y₁ ⟶ Z₁) (z : Z₀ ⟶ Z₁)
    (c : Z₀ ⟶ W₀) (c' : Z₁ ⟶ W₁) (w : W₀ ⟶ W₁) (h₁ : x ≫ a' = a ≫ y) (h₂ : y ≫ b' = b ≫ z)
    (h₃ : z ≫ c' = c ≫ w) : x ≫ a' ≫ b' ≫ c' = (a ≫ b ≫ c) ≫ w := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

/-- A composite of three injective morphisms of abelian groups is injective. -/
theorem etaInjective3 {A B C D : AddCommGrpCat.{u}} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D)
    (ha : Function.Injective a) (hb : Function.Injective b) (hc : Function.Injective c) :
    Function.Injective (a ≫ b ≫ c) :=
  hc.comp (hb.comp ha)

/-- A composite of three surjective morphisms of abelian groups is surjective. -/
theorem etaSurjective3 {A B C D : AddCommGrpCat.{u}} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D)
    (ha : Function.Surjective a) (hb : Function.Surjective b) (hc : Function.Surjective c) :
    Function.Surjective (a ≫ b ≫ c) :=
  hc.comp (hb.comp ha)

/-- The underlying map of an isomorphism of abelian groups is bijective. -/
theorem etaIso_bijective {A B : AddCommGrpCat.{u}} (e : A ≅ B) : Function.Bijective e.hom :=
  ConcreteCategory.bijective_of_isIso e.hom

attribute [local instance] etaAlgebra etaRpAlgebra etaAΩAlgebra

variable (M : ℕ) [NeZero M] (p : Ideal (EtaA M)) [p.IsMaximal]

attribute [local instance] etaKshAlgebra

/-- The closed geometric point `Spec Ω_p → U`. -/
abbrev etaClosedPt : Spec (CommRingCat.of (etaΩp M p)) ⟶ Spec (CommRingCat.of (EtaA M)) :=
  nbhdGeomPoint (EtaA M) (etaΩp M p)

/-- The field sheaf `Ñ` on `Spec ℚ` attached to `N`. -/
abbrev etaTilde (N : DiscreteModCat Gal(EtaQb/ℚ)) : EtaleAb (Spec (CommRingCat.of ℚ)) :=
  (etaleSheafEquiv ℚ EtaQb).inverse.obj ((inflation (MonoidHom.id _) continuous_id).obj N)

/-- `(η_* Ñ)_x̄ ≅ (q^* Ñ)(Spec Kˢʰ) → Ñ_η̄ ≅ N`. -/
def etaClosedΦ (N : DiscreteModCat Gal(EtaQb/ℚ)) :
    (Scheme.pointSmallEtale (etaClosedPt M p)).sheafFiber.obj
        ((etaleDirectImage (etaη M) AddCommGrpCat.{0}).obj (etaTilde N)) ⟶
      ((IsDiscreteAction Gal(EtaQb/ℚ)).ι ⋙ Action.forget AddCommGrpCat.{0} Gal(EtaQb/ℚ)).obj
        ((inflation (MonoidHom.id _) continuous_id).obj N) :=
  (nbhdDirectImageStalkIso (etaΩp M p) (etagp M p) (etaqp M p) (etaKshp_isPushout M p)
      (etaTilde N)).hom ≫
    etaθOfHom (L := EtaQb) (etaqp M p) (etaKsh_hq M p) (etaTilde N) ≫
    etaFieldNat.hom.app ((inflation (MonoidHom.id _) continuous_id).obj N)

theorem etaClosedΦ_naturality {N N' : DiscreteModCat Gal(EtaQb/ℚ)} (f : N ⟶ N') :
    (Scheme.pointSmallEtale (etaClosedPt M p)).sheafFiber.map
        ((etaleDirectImage (etaη M) AddCommGrpCat.{0}).map
          ((etaleSheafEquiv ℚ EtaQb).inverse.map ((inflation (MonoidHom.id _) continuous_id).map f))) ≫
      etaClosedΦ M p N' =
    etaClosedΦ M p N ≫ ((IsDiscreteAction Gal(EtaQb/ℚ)).ι ⋙
      Action.forget AddCommGrpCat.{0} Gal(EtaQb/ℚ)).map
        ((inflation (MonoidHom.id _) continuous_id).map f) := by
  have e1 := nbhdDirectImageStalkIso_naturality (etaΩp M p) (etagp M p) (etaqp M p)
    (etaKshp_isPushout M p)
    ((etaleSheafEquiv ℚ EtaQb).inverse.map ((inflation (MonoidHom.id _) continuous_id).map f))
  have e2 := etaθOfHom_naturality (L := EtaQb) (etaqp M p) (etaKsh_hq M p)
    ((etaleSheafEquiv ℚ EtaQb).inverse.map ((inflation (MonoidHom.id _) continuous_id).map f))
  have e3 : (point ℚ EtaQb).sheafFiber.map ((etaleSheafEquiv ℚ EtaQb).inverse.map
        ((inflation (MonoidHom.id _) continuous_id).map f)) ≫
      etaFieldNat.hom.app ((inflation (MonoidHom.id _) continuous_id).obj N') =
      etaFieldNat.hom.app ((inflation (MonoidHom.id _) continuous_id).obj N) ≫
        ((IsDiscreteAction Gal(EtaQb/ℚ)).ι ⋙ Action.forget AddCommGrpCat.{0} Gal(EtaQb/ℚ)).map
          ((inflation (MonoidHom.id _) continuous_id).map f) :=
    etaFieldNat.hom.naturality ((inflation (MonoidHom.id _) continuous_id).map f)
  exact etaPaste3 _ _ _ _ _ _ _ _ _ _ e1 e2 e3

/-- `etaClosedΦ` is injective. -/
theorem etaClosedΦ_injective (N : DiscreteModCat Gal(EtaQb/ℚ)) :
    Function.Injective (etaClosedΦ M p N) := by
  unfold etaClosedΦ
  exact etaInjective3 _ _ _
    (etaIso_bijective (nbhdDirectImageStalkIso (etaΩp M p) (etagp M p) (etaqp M p)
      (etaKshp_isPushout M p) (etaTilde N))).1
    (etaθOfHom_injective (L := EtaQb) (etaqp M p) (etaKsh_hq M p) (etaTilde N))
    (etaIso_bijective (etaFieldNat.app ((inflation (MonoidHom.id _) continuous_id).obj N))).1

/-- `etaClosedΦ` is surjective when `N` is unramified on `U`. -/
theorem etaClosedΦ_surjective (N : DiscreteModCat Gal(EtaQb/ℚ)) (hN : EtaUnramOutside M N) :
    Function.Surjective (etaClosedΦ M p N) := by
  unfold etaClosedΦ
  exact etaSurjective3 _ _ _
    (etaIso_bijective (nbhdDirectImageStalkIso (etaΩp M p) (etagp M p) (etaqp M p)
      (etaKshp_isPushout M p) (etaTilde N))).2
    (etaθOfHom_surjective (L := EtaQb) (etaqp M p) (etaKsh_hq M p) (etaTilde N)
      (etaKsh_trivial M p N hN))
    (etaIso_bijective (etaFieldNat.app ((inflation (MonoidHom.id _) continuous_id).obj N))).2

/-- **The closed stalk.** At `Spec Ω_p → U`, the stalk of `η_* f` is surjective when `f` is and
`N` is unramified on `U`. -/
theorem etaClosed_stalk_surjective {N N' : DiscreteModCat Gal(EtaQb/ℚ)} (f : N ⟶ N')
    (hf : Function.Surjective f.hom.hom.hom) (hN : EtaUnramOutside M N) :
    Function.Surjective ((Scheme.pointSmallEtale (nbhdGeomPoint (EtaA M) (etaΩp M p))).sheafFiber.map
        ((coeffFunctor (K := ℚ) (M := M) EtaQb (MonoidHom.id _) continuous_id).map f)) := by
  rw [etaCoeff_map]
  exact etaSurj_of_comm' _ (etaClosedΦ M p N) (etaClosedΦ M p N') _ (etaClosedΦ_naturality M p f)
    (etaClosedΦ_surjective M p N hN) (etaClosedΦ_injective M p N') hf

end ZInQ.Contrib.K16EtaPush

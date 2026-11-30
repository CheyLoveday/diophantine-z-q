import ZInQKernel.Contrib.OneProof.K16EtaPushLocal
import ZInQKernel.Contrib.OneProof.KatoEtaleGenericCounit
import ZInQKernel.Contrib.OneProof.K16GapAStrictSections

/-! # `η_*` on unramified modules: stalks

`U = Spec A₀`, `A₀ = 𝓞_ℚ[1/(2M)]`, `η : Spec ℚ → U`, `Qb = AlgebraicClosure ℚ`, `η_* = coeffFunctor`.

* `etaSurj_of_comm`: a map conjugate, through isomorphisms, to a surjection is surjective.
* `etaGeneric_stalk_surjective`: at the geometric generic point `Spec Qb → Spec ℚ → U`, the stalk
  of `η_* f` is the map `f` itself (through `η^* η_* ≅ id` and the stalk of the field sheaf),
  hence surjective when `f` is;
* `etaθ`, `etaθ_naturality`, `etaθ_injective` and their `OfHom` versions: the map from the sections
  of an inverse image over `Spec K₁` to the stalk at `Spec L`, for a field map `K₂ → K₁` with a
  common separable closure `L`;
* `etaInvActOfHom`: the inverse stalk isomorphism intertwines the two Galois actions;
* `etaKsh_trivial`: `Gal(Qb/Kˢʰ_p)` acts trivially on the generic stalk of a module unramified at
  every closed point of `U`.
-/

noncomputable section

namespace ZInQ.Contrib.K16EtaPush

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing NumberField
open StrictHenselization
open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.HochschildSerre ZInQ.Contrib.K16CoeffSheaf
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.EtaleGenericStalk

attribute [local instance] etaAlgebra etaRpAlgebra etaAΩAlgebra

/-- A map conjugate (through isomorphisms) to a surjection is surjective. -/
theorem etaSurj_of_comm {A B A' B' : AddCommGrpCat.{0}} (φ : A ⟶ B) (φ' : A' ⟶ B')
    (eA : A ⟶ A') (eB : B ⟶ B') [IsIso eA] [IsIso eB] (h : φ ≫ eB = eA ≫ φ')
    (hs : Function.Surjective φ') : Function.Surjective φ := by
  intro b
  obtain ⟨a', ha'⟩ := hs (eB b)
  refine ⟨(inv eA) a', ?_⟩
  have h1 : eB (φ ((inv eA) a')) = φ' (eA ((inv eA) a')) := by
    change (φ ≫ eB) _ = (eA ≫ φ') _
    rw [h]
  have h2 : eA ((inv eA) a') = a' := by
    change (inv eA ≫ eA) a' = a'
    rw [IsIso.inv_hom_id]
    rfl
  rw [h2, ha'] at h1
  have h3 : (inv eB) (eB (φ ((inv eA) a'))) = (inv eB) (eB b) := by rw [h1]
  change (eB ≫ inv eB) _ = (eB ≫ inv eB) _ at h3
  rw [IsIso.hom_inv_id] at h3
  exact h3

variable (M : ℕ) [NeZero M]

/-- `Qb`. -/
abbrev EtaQb := AlgebraicClosure ℚ

/-- The generic point `η = Spec (A₀ → ℚ)`. -/
abbrev etaη : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of (EtaA M)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (EtaA M) ℚ))

/-- The geometric generic point `Spec Qb → Spec ℚ → U`. -/
abbrev etaGenPt : Spec (CommRingCat.of (EtaQb)) ⟶ Spec (CommRingCat.of (EtaA M)) :=
  geomPt ℚ EtaQb ≫ etaη M

/-- `η_* = coeffFunctor` is `inflation ⋙ (field equivalence)⁻¹ ⋙ η_*`. -/
theorem etaCoeff_map (N N' : DiscreteModCat Gal(EtaQb/ℚ)) (f : N ⟶ N') :
    (coeffFunctor (K := ℚ) (M := M) EtaQb (MonoidHom.id _) continuous_id).map f =
      (etaleDirectImage (etaη M) AddCommGrpCat.{0}).map ((etaleSheafEquiv ℚ EtaQb).inverse.map
        ((inflation (MonoidHom.id _) continuous_id).map f)) := rfl

/-- The stalk of the field sheaf at `Spec Qb` is the module: `functor ⋙ ι ⋙ forget` is the
stalk functor. -/
def etaFieldStalkIso :
    (etaleSheafEquiv ℚ EtaQb).functor ⋙ (IsDiscreteAction Gal(EtaQb/ℚ)).ι ⋙
        Action.forget AddCommGrpCat.{0} Gal(EtaQb/ℚ) ≅ (point ℚ EtaQb).sheafFiber :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- **The stalk at the generic geometric point** of `η_* Ñ` is `N`, naturally: `E⁻¹`, the
counit `η^* η_* ≅ id`, and the counit of the field equivalence. -/
def etaGenNat0 :
    (etaleSheafEquiv ℚ EtaQb).inverse ⋙ etaleDirectImage (etaη M) AddCommGrpCat.{0} ⋙
        (Scheme.pointSmallEtale (etaGenPt M)).sheafFiber ≅
      (IsDiscreteAction Gal(EtaQb/ℚ)).ι ⋙ Action.forget AddCommGrpCat.{0} Gal(EtaQb/ℚ) :=
  Functor.isoWhiskerLeft ((etaleSheafEquiv ℚ EtaQb).inverse ⋙ etaleDirectImage (etaη M) AddCommGrpCat.{0})
      (etaleInverseImageStalkIso' (etaη M) (geomPt ℚ EtaQb) (etaGenPt M) rfl).symm ≪≫
    Functor.isoWhiskerLeft (etaleSheafEquiv ℚ EtaQb).inverse
      (Functor.isoWhiskerRight (etaleGenericCounitIso (EtaA M) ℚ) (point ℚ EtaQb).sheafFiber ≪≫
        Functor.leftUnitor _) ≪≫
    Functor.isoWhiskerLeft (etaleSheafEquiv ℚ EtaQb).inverse etaFieldStalkIso.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (etaleSheafEquiv ℚ EtaQb).counitIso
      ((IsDiscreteAction Gal(EtaQb/ℚ)).ι ⋙ Action.forget AddCommGrpCat.{0} Gal(EtaQb/ℚ)) ≪≫
    Functor.leftUnitor _

/-- The same, precomposed with inflation: `η_* ⋙ (stalk at Spec Qb → U) ≅ (underlying group)`. -/
def etaGenNat :
    coeffFunctor (K := ℚ) (M := M) EtaQb (MonoidHom.id _) continuous_id ⋙
        (Scheme.pointSmallEtale (etaGenPt M)).sheafFiber ≅
      inflation (MonoidHom.id _) continuous_id ⋙ (IsDiscreteAction Gal(EtaQb/ℚ)).ι ⋙
        Action.forget AddCommGrpCat.{0} Gal(EtaQb/ℚ) :=
  Functor.isoWhiskerLeft (inflation (MonoidHom.id _) continuous_id) (etaGenNat0 M)

/-- **The generic stalk.** At `Spec Qb → U`, the stalk of `η_* f` is surjective when `f` is. -/
theorem etaGeneric_stalk_surjective {N N' : DiscreteModCat Gal(EtaQb/ℚ)} (f : N ⟶ N')
    (hf : Function.Surjective f.hom.hom.hom) :
    Function.Surjective ((Scheme.pointSmallEtale (etaGenPt M)).sheafFiber.map
        ((coeffFunctor (K := ℚ) (M := M) EtaQb (MonoidHom.id _) continuous_id).map f)) :=
  etaSurj_of_comm _ _ ((etaGenNat M).hom.app N) ((etaGenNat M).hom.app N')
    ((etaGenNat M).hom.naturality f) hf

/-- A map `φ` with `φ ≫ Φ' = Φ ≫ f`, `Φ` surjective, `Φ'` injective and `f` surjective is
surjective. -/
theorem etaSurj_of_comm' {A B N N' : AddCommGrpCat.{0}} (φ : A ⟶ B) (Φ : A ⟶ N) (Φ' : B ⟶ N')
    (f : N ⟶ N') (h : φ ≫ Φ' = Φ ≫ f) (hΦ : Function.Surjective Φ)
    (hΦ' : Function.Injective Φ') (hf : Function.Surjective f) : Function.Surjective φ := by
  intro b
  obtain ⟨n, hn⟩ := hf (Φ' b)
  obtain ⟨a, rfl⟩ := hΦ n
  refine ⟨a, hΦ' ?_⟩
  change (φ ≫ Φ') a = _
  rw [h]
  exact hn

/-- The stalk of the field sheaf at `Spec Qb`, as a natural isomorphism to the module. -/
def etaFieldNat :
    (etaleSheafEquiv ℚ EtaQb).inverse ⋙ (point ℚ EtaQb).sheafFiber ≅
      (IsDiscreteAction Gal(EtaQb/ℚ)).ι ⋙ Action.forget AddCommGrpCat.{0} Gal(EtaQb/ℚ) :=
  Functor.isoWhiskerLeft (etaleSheafEquiv ℚ EtaQb).inverse etaFieldStalkIso.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (etaleSheafEquiv ℚ EtaQb).counitIso
      ((IsDiscreteAction Gal(EtaQb/ℚ)).ι ⋙ Action.forget AddCommGrpCat.{0} Gal(EtaQb/ℚ)) ≪≫
    Functor.leftUnitor _

section FieldSections

/-! ### Sections over `Spec K₁` of an inverse image, generically in the stalk isomorphism `E` -/

variable {K₁ K₂ L : Type} [Field K₁] [Field K₂] [Field L] [Algebra K₁ L] [Algebra K₂ L]
  [IsSepClosed L] [Algebra.IsSeparable K₁ L] [Algebra.IsSeparable K₂ L]
  {f : Spec (.of K₁) ⟶ Spec (.of K₂)} {hf : geomPt K₁ L ≫ f = geomPt K₂ L}
  (E : etaleInverseImage f ⋙ (Scheme.pointSmallEtale (geomPt K₁ L)).sheafFiber
    (A := AddCommGrpCat.{0}) ≅ (Scheme.pointSmallEtale (geomPt K₂ L)).sheafFiber)

/-- `θ_G : (f^* G)(Spec K₁) → G_η̄`: the germ at the base point, then `E`. -/
def etaθ (G : EtaleAb (Spec (CommRingCat.of K₂))) :
    ((etaleInverseImage f).obj G).obj.obj (op (specK K₁)) ⟶ (point K₂ L).sheafFiber.obj G :=
  sheafGerm (point K₁ L) ((etaleInverseImage f).obj G) (specK K₁) (basePtK K₁ L) ≫ E.hom.app G

omit [Algebra.IsSeparable K₁ L] [Algebra.IsSeparable K₂ L] in
theorem etaθ_apply (G : EtaleAb (Spec (CommRingCat.of K₂)))
    (a : ((etaleInverseImage f).obj G).obj.obj (op (specK K₁))) :
    etaθ E G a = (E.hom.app G) ((sheafGerm (point K₁ L) ((etaleInverseImage f).obj G) (specK K₁)
      (basePtK K₁ L)) a) := rfl

omit [Algebra.IsSeparable K₁ L] [Algebra.IsSeparable K₂ L] in
theorem etaθ_naturality {G₁ G₂ : EtaleAb (Spec (CommRingCat.of K₂))} (α : G₁ ⟶ G₂) :
    ((sheafToPresheaf _ _).map ((etaleInverseImage f).map α)).app (op (specK K₁)) ≫ etaθ E G₂ =
      etaθ E G₁ ≫ (point K₂ L).sheafFiber.map α := by
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => ?_)
  refine (addCommGrpCat_comp_hom_apply _ (etaθ E G₂) a).trans
    (Eq.trans ?_ (addCommGrpCat_comp_hom_apply (etaθ E G₁) _ a).symm)
  refine (etaθ_apply E G₂ _).trans ?_
  refine (congrArg (E.hom.app G₂).hom (sheafGerm_naturality_apply (point K₁ L)
    ((etaleInverseImage f).map α) (specK K₁) (basePtK K₁ L) a).symm).trans ?_
  exact (addCommGrpCat_comp_hom_apply ((etaleInverseImage f ⋙
      (Scheme.pointSmallEtale (geomPt K₁ L)).sheafFiber).map α) (E.hom.app G₂) _).symm.trans
    ((congrArg (fun φ => φ.hom ((sheafGerm (point K₁ L) ((etaleInverseImage f).obj G₁) (specK K₁)
      (basePtK K₁ L)).hom a)) (E.hom.naturality α)).trans
      (addCommGrpCat_comp_hom_apply (E.hom.app G₁) ((point K₂ L).sheafFiber.map α) _))

omit [Algebra.IsSeparable K₂ L] in
theorem etaθ_injective (G : EtaleAb (Spec (CommRingCat.of K₂))) :
    Function.Injective (etaθ E G) := by
  have hT : Function.Injective (sheafGerm (point K₁ L) ((etaleInverseImage f).obj G) (specK K₁)
      (basePtK K₁ L)) := fun a b h =>
    (globalSectionsEquiv (Ω := L) ((etaleInverseImage f).obj G)).injective (Subtype.ext h)
  have hE : Function.Injective (E.hom.app G) := (ConcreteCategory.bijective_of_isIso (E.hom.app G)).1
  exact hE.comp hT

end FieldSections

section FieldSectionsOfHom

variable {K₁ K₂ L : Type} [Field K₁] [Field K₂] [Field L] [Algebra K₁ L] [Algebra K₂ L]
  [IsSepClosed L] [Algebra.IsSeparable K₁ L] [Algebra.IsSeparable K₂ L]
  (q : K₂ →+* K₁) (hq : ∀ x, algebraMap K₁ L (q x) = algebraMap K₂ L x)

/-- `θ` for `f = Spec q`, with `E` the inverse-image stalk isomorphism. -/
def etaθOfHom (G : EtaleAb (Spec (CommRingCat.of K₂))) :
    ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).obj G).obj.obj (op (specK K₁)) ⟶
      (point K₂ L).sheafFiber.obj G :=
  etaθ (etaleInverseImageStalkIso' (Spec.map (CommRingCat.ofHom q)) (geomPt K₁ L) (geomPt K₂ L)
    (geomPt_comp_specMap_ofHom q hq)) G

omit [Algebra.IsSeparable K₁ L] [Algebra.IsSeparable K₂ L] in
theorem etaθOfHom_naturality {G₁ G₂ : EtaleAb (Spec (CommRingCat.of K₂))} (α : G₁ ⟶ G₂) :
    ((sheafToPresheaf _ _).map ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).map α)).app
        (op (specK K₁)) ≫ etaθOfHom q hq G₂ =
      etaθOfHom q hq G₁ ≫ (point K₂ L).sheafFiber.map α :=
  etaθ_naturality _ α

omit [Algebra.IsSeparable K₂ L] in
theorem etaθOfHom_injective (G : EtaleAb (Spec (CommRingCat.of K₂))) :
    Function.Injective (etaθOfHom q hq G) :=
  etaθ_injective _ G

omit [Algebra.IsSeparable K₁ L] [Algebra.IsSeparable K₂ L] in
/-- `E⁻¹` intertwines the Galois actions, for `E` the inverse-image stalk isomorphism. -/
theorem etaInvActOfHom (G : EtaleAb (Spec (CommRingCat.of K₂))) (σ : L ≃ₐ[K₁] L) (σ' : L ≃ₐ[K₂] L)
    (h : ∀ x, σ x = σ' x) (y : (point K₂ L).sheafFiber (A := AddCommGrpCat.{0}).obj G) :
    ((etaleInverseImageStalkIso' (Spec.map (CommRingCat.ofHom q)) (geomPt K₁ L) (geomPt K₂ L)
      (geomPt_comp_specMap_ofHom q hq)).inv.app G).hom ((((galAction K₂ L).stalkRep G σ').asHom).hom y) =
      (((galAction K₁ L).stalkRep ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).obj G) σ).asHom).hom
        (((etaleInverseImageStalkIso' (Spec.map (CommRingCat.ofHom q)) (geomPt K₁ L) (geomPt K₂ L)
      (geomPt_comp_specMap_ofHom q hq)).inv.app G).hom y) :=
  galStalkIso_inv_act _ (galStalkIsoOfHom_spec q hq) G σ σ' h y

end FieldSectionsOfHom


section Closed

variable (p : Ideal (EtaA M)) [p.IsMaximal]

/-- `Kˢʰ → Qb`. -/
abbrev etaKshAlgebra : Algebra (etaKshp M p) EtaQb := (etaιp M p).toAlgebra

attribute [local instance] etaKshAlgebra

/-- `Qb` is separable over `Kˢʰ`. -/
instance etaKsh_isSeparable : Algebra.IsSeparable (etaKshp M p) EtaQb := etaιp_isSeparable M p

omit [NeZero M] in
theorem etaKsh_hq [NeZero M] (x : ℚ) :
    algebraMap (etaKshp M p) EtaQb (etaqp M p x) = algebraMap ℚ EtaQb x :=
  congrArg (fun φ : ℚ →+* EtaQb => φ x) (etaιp_comp_qp M p)

/-- The Galois group of `Kˢʰ` acts trivially on the stalk of `Ñ` for `N` unramified. -/
theorem etaKsh_trivial (N : DiscreteModCat Gal(EtaQb/ℚ)) (hN : EtaUnramOutside M N)
    (σ : EtaQb ≃ₐ[etaKshp M p] EtaQb) :
    ∃ σ' : EtaQb ≃ₐ[ℚ] EtaQb, (∀ x, σ x = σ' x) ∧
      ∀ y, (((galAction ℚ EtaQb).stalkRep ((etaleSheafEquiv ℚ EtaQb).inverse.obj
        ((inflation (MonoidHom.id _) continuous_id).obj N)) σ').asHom).hom y = y := by
  let σ' : EtaQb ≃ₐ[ℚ] EtaQb := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun r => map_ratCast _ r)
  refine ⟨σ', fun _ => rfl, fun y => ?_⟩
  have h1 : (ObjectProperty.FullSubcategory.obj N).ρ σ' = 1 :=
    etaUnram_trivial M p σ' (fun x => σ.commutes x) N hN
  let c := (etaleSheafEquiv ℚ EtaQb).counitIso.hom.app ((inflation (MonoidHom.id _) continuous_id).obj N)
  have hc := c.hom.comm σ'
  have hinj : Function.Injective c.hom.hom :=
    (ConcreteCategory.bijective_of_isIso ((Action.forget _ _).map ((IsDiscreteAction _).ι.map
      ((etaleSheafEquiv ℚ EtaQb).counitIso.hom.app _)))).1
  apply hinj
  have h2 := congrArg (fun φ => φ.hom y) hc
  change c.hom.hom ((((galAction ℚ EtaQb).stalkRep _ σ').asHom).hom y) =
    ((((inflation (MonoidHom.id _) continuous_id).obj N).obj.ρ σ').asHom).hom (c.hom.hom y) at h2
  refine h2.trans ?_
  change (((ObjectProperty.FullSubcategory.obj N).ρ σ').asHom).hom (c.hom.hom y) = _
  rw [h1]
  rfl

end Closed

end ZInQ.Contrib.K16EtaPush

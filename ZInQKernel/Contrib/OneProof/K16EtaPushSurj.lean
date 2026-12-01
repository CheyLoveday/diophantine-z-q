import ZInQKernel.Contrib.OneProof.K16EtaPushStalk

/-! # `η_*` on unramified modules: surjectivity of `θ`

For a field map `q : K₂ →+* K₁` with a common separable closure `L` and an abelian sheaf `G` on
`Spec K₂`, the map `θ_G : (q^* G)(Spec K₁) → G_η̄` (germ at the base point, then the inverse-image
stalk isomorphism) is surjective as soon as every element of `Gal(L/K₁)` acts on `G_η̄` as an
element of `Gal(L/K₂)` acting trivially.

* `etaθ_surjective`: generically in the stalk isomorphism `E`, from `(f^* G)_η̄^{Gal(L/K₁)} = ⊤`;
  global sections are the invariants (`globalSectionsEquiv`).
* `etaInvTop`: generically in `E` and its description on germs, the invariants are everything
  when every element of `Gal(L/K₁)` is an element of `Gal(L/K₂)` acting trivially (`E⁻¹`
  intertwines the actions, `galStalkIso_inv_act`).
* `etaθOfHom_surjective`: the instance `f = Spec q`.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16EtaPush

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.HochschildSerre ZInQ.Contrib.K16CoeffSheaf
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois

section FieldSectionsSurj

variable {K₁ K₂ L : Type} [Field K₁] [Field K₂] [Field L] [Algebra K₁ L] [Algebra K₂ L]
  [IsSepClosed L] [Algebra.IsSeparable K₁ L]
  {f : Spec (.of K₁) ⟶ Spec (.of K₂)}
  (E : etaleInverseImage f ⋙ (Scheme.pointSmallEtale (geomPt K₁ L)).sheafFiber
    (A := AddCommGrpCat.{0}) ≅ (Scheme.pointSmallEtale (geomPt K₂ L)).sheafFiber)

/-- The germ at the base point of `Spec K₁` is surjective when the invariants are everything. -/
theorem etaGerm_surjective (F : EtaleAb (Spec (CommRingCat.of K₁)))
    (htop : invariants ((galAction K₁ L).stalkFunctor.obj F) ⊤ = ⊤) :
    Function.Surjective (sheafGerm (point K₁ L) F (specK K₁) (basePtK K₁ L)) := by
  intro y
  have hy : y ∈ invariants ((galAction K₁ L).stalkFunctor.obj F) ⊤ := by
    rw [htop]
    exact AddSubgroup.mem_top y
  refine ⟨(globalSectionsEquiv (Ω := L) F).symm ⟨y, hy⟩, ?_⟩
  exact congrArg Subtype.val ((globalSectionsEquiv (Ω := L) F).apply_symm_apply ⟨y, hy⟩)

/-- **`θ` is surjective** when the `Gal(L/K₁)`-invariants of `(f^* G)_η̄` are everything. -/
theorem etaθ_surjective (G : EtaleAb (Spec (CommRingCat.of K₂)))
    (htop : invariants ((galAction K₁ L).stalkFunctor.obj ((etaleInverseImage f).obj G)) ⊤ = ⊤) :
    Function.Surjective (etaθ E G) := by
  have hE : Function.Surjective (E.hom.app G) :=
    (ConcreteCategory.bijective_of_isIso (E.hom.app G)).2
  exact hE.comp (etaGerm_surjective ((etaleInverseImage f).obj G) htop)

end FieldSectionsSurj

section InvariantsTop

/-! ### The invariants are everything, generically in `E` and its germ description `hE`

Stated in an arbitrary universe, with the same binders as `galStalkIso_inv_act`. -/

variable {K₁ K₂ L : Type u} [Field K₁] [Field K₂] [Field L] [Algebra K₁ L] [Algebra K₂ L]
  [IsSepClosed L] {f : Spec (.of K₁) ⟶ Spec (.of K₂)} {hf : geomPt K₁ L ≫ f = geomPt K₂ L}
  (E : etaleInverseImage f ⋙ (Scheme.pointSmallEtale (geomPt K₁ L)).sheafFiber
    (A := AddCommGrpCat.{u}) ≅ (Scheme.pointSmallEtale (geomPt K₂ L)).sheafFiber)
  (hE : ∀ (H : EtaleAb (Spec (.of K₂))) (V : (Spec (.of K₂)).Etale)
    (x : (Scheme.pointSmallEtale (geomPt K₂ L)).fiber.obj V),
    (Scheme.pointSmallEtale (geomPt K₂ L)).toPresheafFiber V x H.obj ≫ E.inv.app H =
      ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction f).unit.app H)).app (op V) ≫
        (Scheme.pointSmallEtale (geomPt K₁ L)).toPresheafFiber ((etaleBaseChange f).obj V)
          (etaleComapFiberElt f (geomPt K₁ L) (geomPt K₂ L) hf V x) ((etaleInverseImage f).obj H).obj)

include hE in
/-- The `Gal(L/K₁)`-invariants of `(f^* G)_η̄` are everything when each `σ ∈ Gal(L/K₁)` is an
element of `Gal(L/K₂)` acting trivially on `G_η̄` (`E⁻¹` intertwines the actions). -/
theorem etaInvTop (G : EtaleAb (Spec (.of K₂)))
    (htriv : ∀ σ : L ≃ₐ[K₁] L, ∃ σ' : L ≃ₐ[K₂] L, (∀ x, σ x = σ' x) ∧
      ∀ y, (((galAction K₂ L).stalkRep G σ').asHom).hom y = y) :
    invariants ((galAction K₁ L).stalkFunctor.obj ((etaleInverseImage f).obj G)) ⊤ = ⊤ := by
  ext y
  simp only [AddSubgroup.mem_top, iff_true]
  intro σ _
  obtain ⟨σ', hσ, hσ'⟩ := htriv σ
  have hy : (E.inv.app G).hom ((E.hom.app G).hom y) = y := natIso_hom_inv_app_apply E G y
  have h1 := galStalkIso_inv_act E hE G σ σ' hσ ((E.hom.app G).hom y)
  rw [hσ', hy] at h1
  exact h1.symm

end InvariantsTop

section FieldSectionsSurjOfHom

variable {K₁ K₂ L : Type} [Field K₁] [Field K₂] [Field L] [Algebra K₁ L] [Algebra K₂ L]
  [IsSepClosed L] [Algebra.IsSeparable K₁ L] [Algebra.IsSeparable K₂ L]
  (q : K₂ →+* K₁) (hq : ∀ x, algebraMap K₁ L (q x) = algebraMap K₂ L x)

omit [Algebra.IsSeparable K₁ L] [Algebra.IsSeparable K₂ L] in
include hq in
/-- For `f = Spec q`, the invariants of `(q^* G)_η̄` are everything. -/
theorem etaInvTopOfHom (G : EtaleAb (Spec (CommRingCat.of K₂)))
    (htriv : ∀ σ : L ≃ₐ[K₁] L, ∃ σ' : L ≃ₐ[K₂] L, (∀ x, σ x = σ' x) ∧
      ∀ y, (((galAction K₂ L).stalkRep G σ').asHom).hom y = y) :
    invariants ((galAction K₁ L).stalkFunctor.obj
      ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).obj G)) ⊤ = ⊤ :=
  etaInvTop _ (galStalkIsoOfHom_spec q hq) G htriv

omit [Algebra.IsSeparable K₂ L] in
/-- **`θ` is surjective for `f = Spec q`** when every element of `Gal(L/K₁)` acts on `G_η̄` as an
element of `Gal(L/K₂)` acting trivially. -/
theorem etaθOfHom_surjective (G : EtaleAb (Spec (CommRingCat.of K₂)))
    (htriv : ∀ σ : L ≃ₐ[K₁] L, ∃ σ' : L ≃ₐ[K₂] L, (∀ x, σ x = σ' x) ∧
      ∀ y, (((galAction K₂ L).stalkRep G σ').asHom).hom y = y) :
    Function.Surjective (etaθOfHom q hq G) :=
  etaθ_surjective _ G (etaInvTopOfHom q hq G htriv)

end FieldSectionsSurjOfHom

end ZInQ.Contrib.K16EtaPush

import ZInQKernel.Contrib.OneProof.KatoEtaleFieldGaloisRestriction

/-! # Étale inverse image along a field extension is restriction of Galois modules

Let `f : F →+* L` be a map of fields, `Ω_F`, `Ω_L` separable closures, `ι : Ω_F →+* Ω_L`
compatible with `f`, and `D` a topological group with continuous homomorphisms
`r : D →* Gal(Ω_F/F)` and `s : D →* Gal(Ω_L/L)` such that `ι ∘ r(d) = s(d) ∘ ι`. The usual
case is `D = Gal(Ω_L/L)`, `s = id` and `r` the restriction to `Ω_F`.

* `discreteResHom r hr : Mod_{Gal(Ω_F/F)} ⥤ Mod_D` is restriction of discrete modules along
  a continuous homomorphism.
* `fieldStalkResIso`: as discrete `D`-modules, `r^*(G_x̄) ≅ s^*((Spec f)^* G)_ȳ`, naturally
  in the sheaf `G` on `Spec F`.

This is a homomorphism version of the field-extension stalk identification of the
henselisation–completion bridge (which treats an isomorphism of Galois groups), built from
its stalk isomorphism and its Galois-equivariance lemma.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Manuscript.RC.KatoSupport

noncomputable section

universe u

namespace ZInQ.Contrib.K16CoeffSheaf

section Res

variable {D G : Type u} [Group D] [TopologicalSpace D] [Group G] [TopologicalSpace G]

/-- Restriction of discrete modules along a continuous homomorphism. -/
def discreteResHom (r : D →* G) (hr : Continuous r) : DiscreteGMod G ⥤ DiscreteGMod D :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Action.res _ r)
    (fun M x => (M.property x).preimage hr)

@[simp] theorem discreteResHom_obj_V (r : D →* G) (hr : Continuous r) (M : DiscreteGMod G) :
    ((discreteResHom r hr).obj M).obj.V = M.obj.V := rfl

theorem discreteResHom_obj_ρ (r : D →* G) (hr : Continuous r) (M : DiscreteGMod G) (d : D) :
    ((discreteResHom r hr).obj M).obj.ρ d = M.obj.ρ (r d) := rfl

theorem discreteResHom_map_hom (r : D →* G) (hr : Continuous r) {M N : DiscreteGMod G}
    (g : M ⟶ N) : ((discreteResHom r hr).map g).hom.hom = g.hom.hom := rfl

end Res

section FieldStalk

variable {F L : Type u} [Field F] [Field L] (f : F →+* L)
  (ΩF : Type u) [Field ΩF] [Algebra F ΩF] (ΩL : Type u) [Field ΩL] [Algebra L ΩL]
  (ι : ΩF →+* ΩL) (hι : ι.comp (algebraMap F ΩF) = (algebraMap L ΩL).comp f)
  [IsSepClosed ΩF] [IsSepClosed ΩL] [Algebra.IsSeparable F ΩF] [Algebra.IsSeparable L ΩL]
  {D : Type u} [Group D] [TopologicalSpace D]
  (r : D →* (ΩF ≃ₐ[F] ΩF)) (hr : Continuous r) (s : D →* (ΩL ≃ₐ[L] ΩL)) (hs : Continuous s)
  (hrs : ∀ d y, ι (r d y) = s d (ι y))

/-- **Inverse image along a field extension is restriction of Galois modules.** As discrete
`D`-modules, `r^*(G_x̄) ≅ s^*(((Spec f)^* G)_ȳ)`, naturally in `G`. -/
def fieldStalkResIso :
    (etaleSheafEquiv F ΩF).functor ⋙ discreteResHom r hr ≅
      etaleInverseImage (Spec.map (CommRingCat.ofHom f)) ⋙ (etaleSheafEquiv L ΩL).functor ⋙
        discreteResHom s hs :=
  NatIso.ofComponents
    (fun G => ObjectProperty.isoMk _
      (Action.mkIso ((fieldStalkIso f ΩF ΩL ι hι).app G)
        (fun d => fieldStalkIso_galois_comm f ΩF ΩL ι hι (s d) (r d) (hrs d) G)))
    (fun {G G'} g => by
      apply ObjectProperty.hom_ext
      apply Action.Hom.ext
      exact (fieldStalkIso f ΩF ΩL ι hι).hom.naturality g)

theorem fieldStalkResIso_hom_app_hom (G : Sheaf (Spec (.of F)).smallEtaleTopology AddCommGrpCat.{u}) :
    ((fieldStalkResIso f ΩF ΩL ι hι r hr s hs hrs).hom.app G).hom.hom =
      (fieldStalkIso f ΩF ΩL ι hι).hom.app G := rfl

end FieldStalk

end ZInQ.Contrib.K16CoeffSheaf

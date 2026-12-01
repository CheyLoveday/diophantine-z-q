import ZInQKernel.Contrib.OneProof.EtaleFieldGaloisCohomology
import ZInQKernel.Contrib.OneProof.KatoEtaleDerivedGamma

/-! Discrete modules along an isomorphism of topological groups, and global sections over
the terminal object of the small étale site of a field.

* `discreteRes e` restricts a discrete `H`-module to a discrete `G`-module along a
  topological group isomorphism `e : G ≃ₜ* H` (`G` acts through `e`); `discreteResEquiv e`
  is the resulting equivalence `Mod_H ≌ Mod_G`.
* It does not change invariants (`invariants_discreteRes`), and it sends the trivial
  module `ℤ` to the trivial module `ℤ` (`discreteResTrivialZIso`).
* `abelianOfDiscreteRes e` transports an abelian structure on `Mod_G` to `Mod_H`, and
  `extDiscreteResEquiv e` identifies `Ext^q_{Mod_H}(ℤ, M)` with `Ext^q_{Mod_G}(ℤ, M|_G)` for
  any abelian structures with Ext groups.
* For a field `K` with separable closure `Ω`, `etaleGammaEquivInvariants` identifies the
  sections of `F` over the terminal object `⊤_` of `(Spec K)_ét` (the object used by the
  derived-sections functor `etaleGamma`) with the Galois invariants of the stalk; it is the
  field package's `globalSectionsEquiv` (stated at `specK K`) composed with the canonical
  isomorphism `⊤_ ≅ specK K` of terminal objects. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian
open ZInQ.Contrib.EtaleFieldGalois

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section Transport

variable {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- Restriction of a discrete `H`-module along a topological group isomorphism
`e : G ≃ₜ* H`: the group `G` acts through `e`. Stabilizers are preimages under `e`, hence
open. -/
def discreteRes (e : G ≃ₜ* H) : DiscreteGMod H ⥤ DiscreteGMod G :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Action.res _ e.toMulEquiv.toMonoidHom)
    (fun M x => (M.property x).preimage e.continuous)

@[simp] theorem discreteRes_obj_V (e : G ≃ₜ* H) (M : DiscreteGMod H) :
    ((discreteRes e).obj M).obj.V = M.obj.V := rfl

theorem discreteRes_obj_ρ (e : G ≃ₜ* H) (M : DiscreteGMod H) (g : G) :
    ((discreteRes e).obj M).obj.ρ g = M.obj.ρ (e g) := rfl

/-- Restriction along `e` and along `e.symm` are inverse equivalences of the categories of
discrete modules. -/
def discreteResEquiv (e : G ≃ₜ* H) : DiscreteGMod H ≌ DiscreteGMod G :=
  CategoryTheory.Equivalence.mk (discreteRes e) (discreteRes e.symm)
    (NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _)
      (fun h => by
        change (M.obj.ρ h).asHom ≫ 𝟙 _ = 𝟙 _ ≫ (M.obj.ρ (e (e.symm h))).asHom
        simp))) (fun f => by
        apply ObjectProperty.hom_ext
        apply Action.Hom.ext
        change f.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom
        simp))
    (NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _)
      (fun g => by
        change (M.obj.ρ (e.symm (e g))).asHom ≫ 𝟙 _ = 𝟙 _ ≫ (M.obj.ρ g).asHom
        simp))) (fun f => by
        apply ObjectProperty.hom_ext
        apply Action.Hom.ext
        change f.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom
        simp))

theorem discreteResEquiv_functor (e : G ≃ₜ* H) : (discreteResEquiv e).functor = discreteRes e :=
  rfl

theorem discreteResEquiv_inverse (e : G ≃ₜ* H) :
    (discreteResEquiv e).inverse = discreteRes e.symm :=
  rfl

instance discreteRes_isEquivalence (e : G ≃ₜ* H) : (discreteRes e).IsEquivalence :=
  (discreteResEquiv e).isEquivalence_functor

/-- Restriction along an isomorphism does not change the invariants of the whole group. -/
theorem invariants_discreteRes (e : G ≃ₜ* H) (M : DiscreteGMod H) :
    invariants ((discreteRes e).obj M).obj ⊤ = invariants M.obj ⊤ := by
  ext m
  constructor
  · intro hm h _
    have := hm (e.symm h) (Subgroup.mem_top _)
    rw [discreteRes_obj_ρ, ContinuousMulEquiv.apply_symm_apply] at this
    exact this
  · intro hm g _
    exact hm (e g) (Subgroup.mem_top _)

/-- The invariants of the restricted module are the invariants of the original one. -/
def invariantsDiscreteResEquiv (e : G ≃ₜ* H) (M : DiscreteGMod H) :
    invariants ((discreteRes e).obj M).obj ⊤ ≃+ invariants M.obj ⊤ :=
  AddEquiv.addSubgroupCongr (invariants_discreteRes e M)

theorem invariantsDiscreteResEquiv_apply (e : G ≃ₜ* H) (M : DiscreteGMod H)
    (m : invariants ((discreteRes e).obj M).obj ⊤) :
    (invariantsDiscreteResEquiv e M m).1 = m.1 := rfl

/-- The trivial module `ℤ` restricts to the trivial module `ℤ`. -/
def discreteResTrivialZIso (e : G ≃ₜ* H) : (discreteRes e).obj (trivialZ H) ≅ trivialZ G :=
  ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => rfl))

/-- An abelian structure on `Mod_G` induces one on `Mod_H` along `e : G ≃ₜ* H` (with the
preadditive structure of the full subcategory of `H`-modules). -/
@[instance_reducible]
def abelianOfDiscreteRes (e : G ≃ₜ* H) [Abelian (DiscreteGMod G)] : Abelian (DiscreteGMod H) :=
  haveI : HasFiniteProducts (DiscreteGMod H) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (discreteRes e)⟩
  abelianOfEquivalence (discreteRes e)

section Ext

variable [Abelian (DiscreteGMod G)] [Abelian (DiscreteGMod H)]
  [HasExt.{u} (DiscreteGMod G)] [HasExt.{u} (DiscreteGMod H)]

/-- **Ext along a topological group isomorphism.** For `e : G ≃ₜ* H` and a discrete
`H`-module `M`, `Ext^q_{Mod_H}(ℤ, M) ≅ Ext^q_{Mod_G}(ℤ, M|_G)`. It is the Ext bijection of
the adjoint equivalence `discreteResEquiv e`, after `ℤ|_H ≅ ℤ`. The two restriction functors
are assumed additive for the given abelian structures; as for any equivalence this follows
from `Functor.additive_of_preserves_binary_products`. -/
def extDiscreteResEquiv (e : G ≃ₜ* H)
    [hE : @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive (discreteRes e)]
    [hE' : @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive
      (discreteRes e.symm)]
    (M : DiscreteGMod H) (q : ℕ) :
    Ext (trivialZ H) M q ≃+ Ext (trivialZ G) ((discreteRes e).obj M) q :=
  letI E := discreteResEquiv e
  haveI : @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive
      E.symm.functor := hE'
  haveI : @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive
      E.symm.inverse := hE
  (extIsoLeft (discreteResTrivialZIso e.symm).symm q).trans E.symm.toAdjunction.extEquiv

end Ext

end Transport

section Field

variable (K : Type u) [Field K] (Ω : Type u) [Field Ω] [Algebra K Ω]
  [IsSepClosed Ω] [Algebra.IsSeparable K Ω]

/-- The terminal object `⊤_` of `(Spec K)_ét` used by `etaleGamma` is canonically isomorphic
to the field package's terminal object `specK K = (Spec K, 𝟙)`. -/
def etaleTerminalIsoSpecK : ⊤_ (Spec (.of K)).Etale ≅ specK K :=
  terminalIsTerminal.uniqueUpToIso (specKIsTerminal (K := K))

/-- **Sections over the terminal object are the Galois invariants of the stalk.**
For an abelian sheaf `F` on `(Spec K)_ét`, `Γ(⊤_, F) ≅ (F_x̄)^{Gal(Ω/K)}`: restriction along
the canonical isomorphism `⊤_ ≅ specK K`, followed by the field package's
`globalSectionsEquiv` (`a ↦ [a]` at the base point). -/
def etaleGammaEquivInvariants (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleGamma (Spec (.of K))).obj F ≃+
      invariants ((etaleSheafEquiv K Ω).functor.obj F).obj ⊤ :=
  (F.obj.mapIso (etaleTerminalIsoSpecK K).symm.op).addCommGroupIsoToAddEquiv.trans
    (globalSectionsEquiv (Ω := Ω) F)

theorem etaleGammaEquivInvariants_apply
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (a : (etaleGamma (Spec (.of K))).obj F) :
    (etaleGammaEquivInvariants K Ω F a).1 =
      ((point K Ω).toPresheafFiber (specK K) (basePtK K Ω) F.obj).hom
        (F.obj.map (etaleTerminalIsoSpecK K).inv.op a) :=
  rfl

end Field

end ZInQ.Manuscript.RC.KatoSupport

end

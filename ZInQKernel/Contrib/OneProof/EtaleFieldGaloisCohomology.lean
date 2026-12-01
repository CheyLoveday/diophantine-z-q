module

public import ZInQKernel.Contrib.OneProof.EtaleFieldGalois
public import ZInQKernel.Contrib.OneProof.EtaleFieldGaloisConstant
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-! # Étale cohomology of `Spec K` is Galois cohomology

Stacks, Lemma 59.59.2 (tag 03QU): for an abelian sheaf `F` on `(Spec K)_ét` with
`G`-module `M = F_x̄`, `H^q_ét(Spec K, F) = H^q(G, M)`. Here `H^q(G, -)` is, as in
Stacks, Definitions 59.57.1–59.57.2 (Section 59.57, tag 0A2H), the `q`-th right
derived functor of `M ↦ M^G` on the category `Mod_G` of discrete `G`-modules.

Status of Mathlib at this pin: `Mathlib/RepresentationTheory/Homological/ContCohomology`
defines continuous cohomology `continuousCohomology` of topological representations
(`TopRep`), as the cohomology of homogeneous continuous cochains. Mathlib does not
construct the category of discrete modules, its derived functors of invariants,
or a comparison between them and cochain continuous cohomology (its TODO list
notes that even the long exact sequence is missing). Here `H^q(G, M)` is therefore
the Ext group `Ext^q_{Mod_G}(ℤ, M)` in the abelian category `DiscreteGMod G`.
Since `Hom_{Mod_G}(ℤ, M) = M^G` (`homTrivialEquivInvariants`), these Ext groups
are the right derived functors of `M ↦ M^G`, computed by injective resolutions in
`Mod_G`. No comparison with Mathlib's cochain `continuousCohomology` is made.

Sheaf cohomology is Mathlib's `Sheaf.H F q = Ext^q(ℤ_sh, F)`, the derived functors
of global sections on abelian sheaves. The identification goes through the
equivalence `etaleSheafEquiv`: Ext groups are invariant under an equivalence of
abelian categories (`Adjunction.extEquiv`), and the constant sheaf `ℤ` goes to the
trivial module `ℤ` (`stalkConstantSheafIso`).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian

namespace ZInQ.Contrib.EtaleFieldGalois

section ExtIso

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{u} 𝒜]

/-- Ext groups are invariant under an isomorphism in the first variable. -/
def extIsoLeft {X X' Y : 𝒜} (i : X ≅ X') (n : ℕ) : Ext X Y n ≃+ Ext X' Y n where
  toFun e := (Ext.mk₀ i.inv).comp e (zero_add n)
  invFun e := (Ext.mk₀ i.hom).comp e (zero_add n)
  left_inv e := by
    simp only
    rw [Ext.mk₀_comp_mk₀_assoc, i.hom_inv_id, Ext.mk₀_id_comp]
  right_inv e := by
    simp only
    rw [Ext.mk₀_comp_mk₀_assoc, i.inv_hom_id, Ext.mk₀_id_comp]
  map_add' a b := by simp

end ExtIso

section Discrete

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The trivial discrete `G`-module `ℤ` (as `ULift ℤ`, matching Mathlib's
constant sheaf in `Sheaf.H`). -/
def trivialZ : DiscreteGMod G :=
  ⟨Action.trivial G (AddCommGrpCat.of (ULift.{u} ℤ)), fun x => by
    convert isOpen_univ
    ext g
    simp only [Set.mem_univ, iff_true]
    rfl⟩

variable {G}

/-- `Hom_{Mod_G}(ℤ, M) = M^G`: a morphism from the trivial module `ℤ` is determined
by the image of `1`, which is any `G`-invariant element. -/
def homTrivialEquivInvariants (M : DiscreteGMod G) :
    (trivialZ G ⟶ M) ≃+ invariants M.obj ⊤ where
  toFun f := ⟨f.hom.hom.hom (ULift.up 1), fun σ _ => by
    have := congrArg (fun h => h.hom (ULift.up (1 : ℤ))) (f.hom.comm σ)
    exact this.symm⟩
  invFun m := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom ((zmultiplesHom M.obj.V m.1).comp
        AddEquiv.ulift.toAddMonoidHom)
      comm := fun σ => by
        ext ⟨k⟩
        change (k • m.1 : M.obj.V) = (M.obj.ρ σ).asHom.hom (k • m.1)
        rw [map_zsmul, m.2 σ (Subgroup.mem_top σ)] }
  left_inv f := by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    ext ⟨k⟩
    change (k • f.hom.hom.hom (ULift.up 1) : M.obj.V) = f.hom.hom.hom (ULift.up k)
    have h : (k • (ULift.up 1 : ULift.{u} ℤ)) = ULift.up k := by
      ext
      simp
    exact (map_zsmul f.hom.hom.hom k _).symm.trans (congrArg f.hom.hom.hom h)
  right_inv m := by
    apply Subtype.ext
    change ((1 : ℤ) • m.1 : M.obj.V) = m.1
    exact one_zsmul _
  map_add' f g := rfl

end Discrete

variable (K : Type u) [Field K] (Ω : Type u) [Field Ω] [Algebra K Ω]
  [IsSepClosed Ω] [Algebra.IsSeparable K Ω]

instance : HasFiniteProducts (DiscreteGMod (Ω ≃ₐ[K] Ω)) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (etaleSheafEquiv K Ω).inverse⟩

/-- `Mod_G` is abelian (transported along the equivalence with étale sheaves; it is
the abelian structure of the full subcategory of `G`-modules). -/
instance : Abelian (DiscreteGMod (Ω ≃ₐ[K] Ω)) :=
  abelianOfEquivalence (etaleSheafEquiv K Ω).inverse

instance : (etaleSheafEquiv K Ω).symm.functor.Additive :=
  Functor.additive_of_preserves_binary_products _

instance : (etaleSheafEquiv K Ω).symm.inverse.Additive :=
  Equivalence.inverse_additive (etaleSheafEquiv K Ω).symm

instance : IsGrothendieckAbelian.{u} (DiscreteGMod (Ω ≃ₐ[K] Ω)) :=
  IsGrothendieckAbelian.of_equivalence (etaleSheafEquiv K Ω)

/-- The constant sheaf `ℤ` corresponds to the trivial `G`-module `ℤ`. -/
def etaleSheafEquivConstantIso :
    (etaleSheafEquiv K Ω).functor.obj
      ((constantSheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))) ≅ trivialZ (Ω ≃ₐ[K] Ω) :=
  ObjectProperty.isoMk _ ((galAction K Ω).stalkConstantSheafIso _)

/-- **Stacks, Lemma 59.59.2 (tag 03QU).** For every `q`,
`H^q((Spec K)_ét, F) ≅ Ext^q_{Mod_G}(ℤ, F_x̄)`, the `q`-th derived functor of
`G`-invariants on discrete `G = Gal(Ω/K)`-modules, evaluated at the stalk `F_x̄`
with its Galois action. -/
def etaleCohomologyEquiv (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (q : ℕ) :
    Sheaf.H F q ≃+ Ext (trivialZ (Ω ≃ₐ[K] Ω)) ((etaleSheafEquiv K Ω).functor.obj F) q :=
  let e := etaleSheafEquiv K Ω
  let ZZ := (constantSheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  -- `ℤ_sh ≅ e⁻¹(ℤ)`
  let i : ZZ ≅ e.inverse.obj (trivialZ (Ω ≃ₐ[K] Ω)) :=
    e.unitIso.app ZZ ≪≫ e.inverse.mapIso (etaleSheafEquivConstantIso K Ω)
  (extIsoLeft i q).trans e.symm.toAdjunction.extEquiv

/-- In degree `0`: `H^0((Spec K)_ét, F) ≅ (F_x̄)^G`. -/
def etaleCohomologyZeroEquiv (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf.H F 0 ≃+ invariants ((etaleSheafEquiv K Ω).functor.obj F).obj ⊤ :=
  ((etaleCohomologyEquiv K Ω F 0).trans Ext.addEquiv₀).trans (homTrivialEquivInvariants _)

end ZInQ.Contrib.EtaleFieldGalois

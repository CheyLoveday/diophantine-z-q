module

public import ZInQKernel.Contrib.OneProof.EtaleFieldGaloisFactor
public import ZInQKernel.Contrib.OneProof.EtaleFieldGaloisAbstract
public import Mathlib.FieldTheory.KrullTopology

/-! # Abelian sheaves on `(Spec K)_ét` are discrete `Gal(Kˢ/K)`-modules

Let `K` be a field, `Ω` a separable closure of `K` (`IsSepClosed Ω` and `Ω/K`
separable), and `G = Gal(Ω/K)` with its Krull topology.

Main result: `etaleSheafEquiv K Ω`. The stalk functor at the geometric point
`Spec Ω ⟶ Spec K`, with the Galois action on stalks, is an equivalence between
abelian sheaves on `(Spec K)_ét` and discrete `G`-modules. This is
Stacks, Lemma 59.59.1 (tag 04JQ), in Section 59.59 (tag 03QQ). The Galois
action is the one of Section 59.56 (tag 03QW, equation 59.56.0.1). See also
Milne, *Étale Cohomology*, II, Example 1.9.

The hypotheses of the abstract equivalence are verified here:
* stabilizers of fiber points are open: a point `Spec Ω ⟶ X` factors through
  `Spec E` for a finite subextension `E` (`exists_factor_basePt`), and
  `Gal(Ω/E)` is open;
* every open subgroup contains some `Gal(Ω/E)` with `E/K` finite
  (`krullTopology_mem_nhds_one_iff`), and `Mor_K(Spec Ω, Spec E)` is a single
  orbit with stabilizer `Gal(Ω/E)`;
* the single geometric point is conservative (Mathlib
  `isConservative_pointSmallEtale`; `Spec K` has one point).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace ZInQ.Contrib.EtaleFieldGalois

variable (K : Type u) [Field K] (Ω : Type u) [Field Ω] [Algebra K Ω]
  [IsSepClosed Ω] [Algebra.IsSeparable K Ω]

/-- The action of `Gal(Ω/K)` on the geometric point of `Spec K`. -/
def galAction : PointAction (point K Ω) (Ω ≃ₐ[K] Ω) where
  act := galPointHom
  act_one := galPointHom_one
  act_mul := galPointHom_mul

variable {K Ω}

omit [Algebra.IsSeparable K Ω] in
lemma galAction_smul (σ : Ω ≃ₐ[K] Ω) {X : (Spec (.of K)).Etale} (t : Fib K Ω X) :
    (galAction K Ω).smul σ t = galOver σ ≫ t := rfl

/-- The stabilizer of the base point of `Spec E` is `Gal(Ω/E)`. -/
lemma fiberStab_basePt (E : IntermediateField K Ω) [FiniteDimensional K E] :
    (galAction K Ω).fiberStab (basePt E) = E.fixingSubgroup := by
  ext σ
  exact galOver_comp_basePt_eq_iff E σ

lemma fixingSubgroup_le_fiberStab {X : (Spec (.of K)).Etale} (E : IntermediateField K Ω)
    [FiniteDimensional K E] (f : specE E ⟶ X) :
    E.fixingSubgroup ≤ (galAction K Ω).fiberStab ((point K Ω).fiber.map f (basePt E)) := by
  intro σ hσ
  have h1 : (galAction K Ω).smul σ (basePt E) = basePt E := by
    rw [← fiberStab_basePt E] at hσ
    exact hσ
  exact ((galAction K Ω).map_smul f σ (basePt E)).symm.trans (congrArg _ h1)

omit [Algebra.IsSeparable K Ω] in
lemma point_reflects_iso {F F' : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}}
    (g : F ⟶ F') (hg : IsIso ((point K Ω).sheafFiber.map g)) : IsIso g := by
  have hcons := Scheme.isConservative_pointSmallEtale (ι := PUnit.{1})
    (fun _ => geomPt K Ω) (by
      ext x
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨PUnit.unit, default, Subsingleton.elim _ _⟩)
  have hj := hcons.jointlyReflectIsomorphisms AddCommGrpCat.{u}
  have : ∀ i : (ObjectProperty.ofObj (fun _ : PUnit.{1} =>
      Scheme.pointSmallEtale (geomPt K Ω))).FullSubcategory, IsIso (i.obj.sheafFiber.map g) := by
    rintro ⟨_, ⟨_⟩⟩
    exact hg
  exact hj.isIso g

/-- The four hypotheses of the abstract comparison hold for the geometric point of
`Spec K` with its Galois action. -/
theorem galAction_galoisHypotheses : (galAction K Ω).GaloisHypotheses where
  isOpen_stab X t := by
    obtain ⟨E, _, f, rfl⟩ := exists_factor_basePt X t
    exact Subgroup.isOpen_mono (fixingSubgroup_le_fiberStab E f)
      (IntermediateField.fixingSubgroup_isOpen E)
  exists_transitive_le U hU := by
    obtain ⟨E, hE, hle⟩ := (krullTopology_mem_nhds_one_iff K Ω (U : Set (Ω ≃ₐ[K] Ω))).1
      (hU.mem_nhds U.one_mem)
    refine ⟨specE E, basePt E, ?_, fun t' => exists_galOver_comp_basePt E t'⟩
    rw [fiberStab_basePt E]
    exact hle
  exists_transitive_lift X t := by
    obtain ⟨E, _, f, hf⟩ := exists_factor_basePt X t
    exact ⟨specE E, f, basePt E, hf, fun t' => exists_galOver_comp_basePt E t'⟩
  reflects_iso g hg := point_reflects_iso g hg

variable (K Ω)

/-- **Stacks, Lemma 59.59.1 (tag 04JQ).** Taking the stalk at the geometric point
`Spec Ω ⟶ Spec K`, with its `Gal(Ω/K)`-action, is an equivalence between abelian
sheaves on the small étale site of `Spec K` and discrete `Gal(Ω/K)`-modules. -/
def etaleSheafEquiv :
    Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u} ≌ DiscreteGMod (Ω ≃ₐ[K] Ω) :=
  (galAction K Ω).sheafEquivDiscrete galAction_galoisHypotheses

/-- The underlying abelian group of the discrete module attached to `F` is the
stalk of `F` at the geometric point. -/
lemma etaleSheafEquiv_functor_obj_V
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    ((etaleSheafEquiv K Ω).functor.obj F).obj.V = (point K Ω).sheafFiber.obj F := rfl

/-- The Galois action on the stalk sends the germ `[a]_t` to `[a]_{Spec(σ) ≫ t}`. -/
lemma etaleSheafEquiv_functor_obj_ρ
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) (σ : Ω ≃ₐ[K] Ω)
    (X : (Spec (.of K)).Etale) (t : Fib K Ω X) (a : F.obj.obj (op X)) :
    (((etaleSheafEquiv K Ω).functor.obj F).obj.ρ σ).asHom.hom
        (((point K Ω).toPresheafFiber X t F.obj).hom a) =
      ((point K Ω).toPresheafFiber X (galOver σ ≫ t) F.obj).hom a :=
  (galAction K Ω).stalkRep_apply F σ X t a


variable {K Ω}

/-- Finite subextensions correspond to open subgroups: the fixing subgroup of an
intermediate field `E` is open in the Krull topology iff `E/K` is finite
(infinite Galois theory, Mathlib `InfiniteGalois.isOpen_iff_finite`). -/
theorem isOpen_fixingSubgroup_iff (E : IntermediateField K Ω) :
    IsOpen (E.fixingSubgroup : Set (Ω ≃ₐ[K] Ω)) ↔ FiniteDimensional K E := by
  have : IsSepClosure K Ω := ⟨inferInstance, inferInstance⟩
  exact InfiniteGalois.isOpen_iff_finite E

/-- **Sections over `Spec E` are `Gal(Ω/E)`-invariants.** For a finite subextension
`K ⊆ E ⊆ Ω`, `F(Spec E) ≅ (F_x̄)^{Gal(Ω/E)}` via `a ↦ [a]` at the base point. -/
def sectionsSpecEEquiv (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (E : IntermediateField K Ω) [FiniteDimensional K E] :
    F.obj.obj (op (specE E)) ≃+
      invariants ((galAction K Ω).stalkFunctor.obj F) E.fixingSubgroup :=
  ((galAction K Ω).sectionsEquivInvariants galAction_galoisHypotheses F (basePt E)
    (exists_galOver_comp_basePt E)).trans
    (AddEquiv.addSubgroupCongr (by rw [fiberStab_basePt E]))

lemma sectionsSpecEEquiv_apply (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (E : IntermediateField K Ω) [FiniteDimensional K E] (a : F.obj.obj (op (specE E))) :
    (sectionsSpecEEquiv F E a).1 = ((point K Ω).toPresheafFiber (specE E) (basePt E) F.obj).hom a :=
  rfl

variable (K) in
/-- `Spec K` itself, the final object of its small étale site. -/
abbrev specK : (Spec (.of K)).Etale := Scheme.Etale.mk (𝟙 (Spec (.of K)))

variable (K Ω) in
/-- The unique point of the fiber of `Spec K`. -/
def basePtK : Fib K Ω (specK K) :=
  Over.homMk (geomPt K Ω) (Category.comp_id _)

omit [IsSepClosed Ω] [Algebra.IsSeparable K Ω] in
lemma eq_basePtK (t : Fib K Ω (specK K)) : t = basePtK K Ω := by
  apply Over.OverMorphism.ext
  exact (Category.comp_id _).symm.trans (Over.w t)

omit [Algebra.IsSeparable K Ω] in
lemma fiberStab_basePtK : (galAction K Ω).fiberStab (basePtK K Ω) = ⊤ := by
  ext σ
  simp only [Subgroup.mem_top, iff_true]
  exact eq_basePtK _

/-- **Global sections are `G`-invariants** (Stacks, Lemma 59.56.5, tag 04JM):
`Γ(Spec K, F) ≅ (F_x̄)^G` via `a ↦ [a]`. -/
def globalSectionsEquiv (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    F.obj.obj (op (specK K)) ≃+ invariants ((galAction K Ω).stalkFunctor.obj F) ⊤ :=
  ((galAction K Ω).sectionsEquivInvariants galAction_galoisHypotheses F (basePtK K Ω)
    (fun t => ⟨1, ((galAction K Ω).smul_one _).trans (eq_basePtK t).symm⟩)).trans
    (AddEquiv.addSubgroupCongr (by rw [fiberStab_basePtK]))

lemma globalSectionsEquiv_apply
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) (a : F.obj.obj (op (specK K))) :
    (globalSectionsEquiv (Ω := Ω) F a).1 =
      ((point K Ω).toPresheafFiber (specK K) (basePtK K Ω) F.obj).hom a :=
  rfl

/-- `specK K` is a terminal object of the small étale site. -/
def specKIsTerminal : Limits.IsTerminal (specK K) :=
  Limits.IsTerminal.ofUniqueHom
    (fun X => MorphismProperty.Over.homMk X.hom (Category.comp_id _))
    (fun X f => by
      apply (Scheme.Etale.forget _).map_injective
      apply Over.OverMorphism.ext
      exact (Category.comp_id _).symm.trans (Over.w ((Scheme.Etale.forget _).map f)))

end ZInQ.Contrib.EtaleFieldGalois

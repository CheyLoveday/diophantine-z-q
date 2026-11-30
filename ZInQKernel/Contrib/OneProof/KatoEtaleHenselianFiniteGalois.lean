module

public import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianFiniteSite
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Algebra.Polynomial.Lifts

/-! # The finite étale site of a henselian local ring and Galois modules

Let `A` be a henselian local ring with residue field `κ`, and let `Ω` be a separable closure
of `κ`. The closed geometric point `x̄ : Spec Ω → Spec A` restricts to a point
`henselianFEtPoint A Ω` of the finite étale subsite `(HenselianFEt A, henselianFEtTopology A)`:
its fiber functor is `X ↦ Mor_{Spec A}(Spec Ω, X)` on finite étale `X`. The Galois group
`Gal(Ω/κ)` acts on it by `t ↦ Spec(σ) ≫ t` (Stacks 03QW).

The four hypotheses of the abstract comparison of abelian sheaves with discrete modules are
verified:
* stabilizers are open (they are already open for the étale point);
* an open subgroup contains `Gal(Ω/κ(α))` for a primitive element `α` of a finite
  subextension; the standard étale algebra `A[X]_{m'}/(m)`, for a monic lift `m` of the
  minimal polynomial of `α`, has a geometric point `X ↦ α`, and the finite étale neighbourhood
  dominating it (Stacks 04GG, 04GK) has a transitive fiber;
* every geometric point lifts to a finite étale neighbourhood with a transitive fiber
  (Stacks 04GK);
* the point is conservative: a sieve whose fibers are jointly surjective covers, since
  finite étale objects are universally closed over `Spec A`.

Hence abelian sheaves on the finite étale site of `Spec A` are equivalent to discrete
`Gal(Ω/κ)`-modules (Stacks 04JQ, 03QR; compare Stacks 04GK for the equivalence of the
finite étale sites of `A` and of `κ`). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing Polynomial
open ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section Elements

variable {C : Type*} [Category* C] {D : Type*} [Category* D] (F : C ⥤ D)
  (G : D ⥤ Type*)

lemma elements_precomp_full [F.Full] : (Functor.Elements.precomp F G).Full where
  map_surjective {x y} g :=
    ⟨Functor.Elements.homMk (F.preimage g.hom) (by
      change G.map (F.map (F.preimage g.hom)) x.val = y.val
      rw [Functor.map_preimage]
      exact g.map_val), by
      apply Functor.Elements.hom_ext
      exact F.map_preimage g.hom⟩

lemma elements_precomp_faithful [F.Faithful] : (Functor.Elements.precomp F G).Faithful where
  map_injective {x y} f g h := by
    apply Functor.Elements.hom_ext
    apply F.map_injective
    exact congrArg Functor.Elements.Hom.hom h

end Elements

section FiniteGalois

variable (A : Type u) [CommRing A] [HenselianLocalRing A]

instance henselianFEt_essentiallySmall : EssentiallySmall.{u} (HenselianFEt A) :=
  essentiallySmall_of_fully_faithful (henselianFEtProp A).ι

variable (Ω : Type u) [Field Ω] [Algebra (ResidueField A) Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable (ResidueField A) Ω]

variable {A Ω} in
/-- Every geometric point of an étale neighbourhood of `x̄` is dominated by a geometric point of
a finite étale object whose fiber is a single Galois orbit (Stacks 04GG, 04GK). -/
theorem henselianFEt_exists_refine {U : Scheme.{u}} (f : U ⟶ Spec (.of A)) [Etale f]
    (u : Spec (.of Ω) ⟶ U) (hu : u ≫ f = henselianGeomPoint A Ω) :
    ∃ (Y : HenselianFEt A) (g : ((henselianFEtIncl A).obj Y).left ⟶ U)
      (y : (henselianGaloisPoint A Ω).fiber.obj ((henselianFEtIncl A).obj Y)),
      g ≫ f = ((henselianFEtIncl A).obj Y).hom ∧ y.left ≫ g = u ∧
      ∀ y' : (henselianGaloisPoint A Ω).fiber.obj ((henselianFEtIncl A).obj Y),
        ∃ σ : Ω ≃ₐ[ResidueField A] Ω, (henselianGaloisAction A Ω).smul σ y = y' := by
  obtain ⟨V, p, hp, hpf, g, v, hg, hv, hvp, htr⟩ :=
    henselian_exists_finite_etale_nbhd A Ω f u hu
  obtain ⟨Y, e, he⟩ := exists_henselianFEt_of_finite p
  refine ⟨Y, e.hom ≫ g, Over.homMk (v ≫ e.inv) ?_, ?_, ?_, ?_⟩
  · change (v ≫ e.inv) ≫ ((henselianFEtIncl A).obj Y).hom = henselianGeomPoint A Ω
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc]
    exact hvp
  · rw [Category.assoc, hg, he]
  · change (v ≫ e.inv) ≫ e.hom ≫ g = u
    rw [Category.assoc, Iso.inv_hom_id_assoc, hv]
  · intro y'
    obtain ⟨l, hl⟩ : ∃ l : Spec (.of Ω) ⟶ ((henselianFEtIncl A).obj Y).left, y'.left = l :=
      ⟨_, rfl⟩
    have hy' : l ≫ ((henselianFEtIncl A).obj Y).hom = henselianGeomPoint A Ω :=
      hl ▸ Over.w y'
    obtain ⟨σ, hσ⟩ := htr (l ≫ e.hom) (by rw [Category.assoc, he]; exact hy')
    refine ⟨σ, ?_⟩
    apply Over.OverMorphism.ext
    refine Eq.trans ?_ hl.symm
    change Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ v ≫ e.inv = l
    rw [← Category.assoc, hσ, Category.assoc, e.hom_inv_id, Category.comp_id]

omit [IsSepClosed Ω] in
variable {A} in
/-- An element `α ∈ Ω` is the image of the geometric point `X ↦ α` of the standard étale
algebra `A[X]_{m'}/(m)`, for a monic lift `m` of the minimal polynomial of `α` (Stacks 00UE);
an automorphism fixing this geometric point fixes `α`. -/
theorem henselian_exists_etale_point (α : Ω) :
    ∃ (U : Scheme.{u}) (f : U ⟶ Spec (.of A)) (_ : Etale f) (w : Spec (.of Ω) ⟶ U),
      w ≫ f = henselianGeomPoint A Ω ∧
      ∀ σ : Ω ≃ₐ[ResidueField A] Ω, Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ w = w →
        σ α = α := by
  classical
  let _ : Algebra A Ω := ((algebraMap (ResidueField A) Ω).comp (residue A)).toAlgebra
  have : IsScalarTower A (ResidueField A) Ω :=
    .of_algebraMap_eq' (by rw [ResidueField.algebraMap_eq]; rfl)
  have hint : IsIntegral (ResidueField A) α := Algebra.IsIntegral.isIntegral α
  have hsep : (minpoly (ResidueField A) α).Separable :=
    Algebra.IsSeparable.isSeparable (ResidueField A) α
  have hlifts : minpoly (ResidueField A) α ∈ lifts (residue A) := by
    obtain ⟨q, hq⟩ := Polynomial.map_surjective (residue A) residue_surjective
      (minpoly (ResidueField A) α)
    exact ⟨q, hq⟩
  obtain ⟨m, hmap, -, hmm⟩ := lifts_and_degree_eq_and_monic hlifts (minpoly.monic hint)
  have haeval : ∀ q : A[X], aeval α (q.map (residue A)) = aeval α q := fun q => by
    rw [← ResidueField.algebraMap_eq, aeval_map_algebraMap]
  let P : StandardEtalePair A := ⟨m, hmm, derivative m, 1, 0, 1, by ring⟩
  have hP : P.HasMap α := by
    refine ⟨?_, ?_⟩
    · change aeval α m = 0
      rw [← haeval, hmap]
      exact minpoly.aeval _ _
    · change IsUnit (aeval α (derivative m))
      rw [← haeval, ← Polynomial.derivative_map, hmap]
      exact (hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)).isUnit
  let π : P.Ring →ₐ[A] Ω := P.lift α hP
  refine ⟨Spec (.of P.Ring), Spec.map (CommRingCat.ofHom (algebraMap A P.Ring)), ?_,
    Spec.map (CommRingCat.ofHom (π : P.Ring →+* Ω)), ?_, ?_⟩
  · rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom,
      RingHom.etale_algebraMap]
    infer_instance
  · rw [henselianGeomPoint, geomPt, henselianClosedPoint, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    change π (algebraMap A P.Ring a) = algebraMap (ResidueField A) Ω (residue A a)
    rw [AlgHom.commutes]
    rfl
  · intro σ hσ
    rw [← Spec.map_comp] at hσ
    have h := congrArg (fun φ => φ.hom P.X) (Spec.map_injective hσ)
    change σ (π P.X) = π P.X at h
    rwa [StandardEtalePair.lift_X] at h

/-- The closed geometric point of `Spec A`, restricted to the finite étale subsite. -/
def henselianFEtPoint : (henselianFEtTopology A).Point.{u} where
  fiber := henselianFEtIncl A ⋙ (henselianGaloisPoint A Ω).fiber
  isCofiltered := by
    have := elements_precomp_full (henselianFEtIncl A) (henselianGaloisPoint A Ω).fiber
    have := elements_precomp_faithful (henselianFEtIncl A) (henselianGaloisPoint A Ω).fiber
    refine IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful
      (Functor.Elements.precomp (henselianFEtIncl A) (henselianGaloisPoint A Ω).fiber)
      (fun d => ?_)
    have : Etale d.obj.hom := d.obj.prop
    obtain ⟨Y, g, y, hg, hy, -⟩ := henselianFEt_exists_refine d.obj.hom d.val.left (Over.w d.val)
    refine ⟨(henselianFEtIncl A ⋙ (henselianGaloisPoint A Ω).fiber).elementsMk Y y,
      ⟨Functor.Elements.homMk (MorphismProperty.Over.homMk g hg trivial) ?_⟩⟩
    apply Over.OverMorphism.ext
    exact hy
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective {X} R hR x := by
    obtain ⟨Y, f, ⟨W, g, h, hg, rfl⟩, y, rfl⟩ :=
      (henselianGaloisPoint A Ω).jointly_surjective (R.functorPushforward (henselianFEtIncl A))
        ((mem_henselianFEtTopology_iff R).1 hR) x
    exact ⟨W, g, hg, (henselianGaloisPoint A Ω).fiber.map h y, by
      rw [Functor.map_comp_apply]
      rfl⟩

lemma henselianFEtPoint_fiber :
    (henselianFEtPoint A Ω).fiber = henselianFEtIncl A ⋙ (henselianGaloisPoint A Ω).fiber :=
  rfl

/-- The action of `Gal(Ω/κ)` on the closed geometric point of the finite étale subsite. -/
def henselianFEtAction : PointAction (henselianFEtPoint A Ω) (Ω ≃ₐ[ResidueField A] Ω) where
  act σ := ⟨Functor.whiskerLeft (henselianFEtIncl A) (henselianGaloisPointHom σ).hom⟩
  act_one := by
    ext X t
    change henselianGaloisOver 1 ≫ t = t
    rw [henselianGaloisOver_one]
    exact Category.id_comp _
  act_mul σ τ := by
    ext X t
    change henselianGaloisOver (σ * τ) ≫ t = henselianGaloisOver σ ≫ henselianGaloisOver τ ≫ t
    rw [henselianGaloisOver_mul]
    exact Category.assoc _ _ _

variable {A Ω} in
lemma henselianFEtAction_smul (σ : Ω ≃ₐ[ResidueField A] Ω) {X : HenselianFEt A}
    (t : (henselianFEtPoint A Ω).fiber.obj X) :
    (henselianFEtAction A Ω).smul σ t = henselianGaloisOver σ ≫ t := rfl

variable {A Ω} in
lemma henselianFEtPoint_reflects_iso {F F' : Sheaf (henselianFEtTopology A) AddCommGrpCat.{u}}
    (g : F ⟶ F') (hg : IsIso ((henselianFEtPoint A Ω).sheafFiber.map g)) : IsIso g := by
  have : HasSheafify (henselianFEtTopology A) (Type u) := hasSheafifyEssentiallySmallSite _ _
  have hcons : (ObjectProperty.ofObj (fun _ : PUnit.{1} =>
      henselianFEtPoint A Ω)).IsConservativeFamilyOfPoints := by
    refine .mk' (fun X S hS => ?_)
    rw [mem_henselianFEtTopology_iff]
    let ι := {p : Σ Y : HenselianFEt A, Y ⟶ X // S p.2}
    refine (Spec (.of A)).smallEtaleTopology.superset_covering ?_
      (henselian_ofArrows_mem (W := (henselianFEtIncl A).obj X)
        (Z := fun i : ι => (henselianFEtIncl A).obj i.1.1)
        (fun i => (henselianFEtIncl A).map i.1.2) ?_)
    · rintro Z₀ _ ⟨Z', a, _, ⟨i⟩, rfl⟩
      exact ⟨i.1.1, i.1.2, a, i.2, rfl⟩
    · intro x hx
      obtain ⟨w, hw⟩ := exists_fiber_of_closedPt (Ω := Ω) ((henselianFEtIncl A).obj X) x hx
      obtain ⟨Y, f, hf, y, hy⟩ := hS ⟨_, ⟨PUnit.unit⟩⟩ w
      refine ⟨⟨⟨Y, f⟩, hf⟩, y.left (default : Spec (.of Ω)), ?_⟩
      rw [← hw, ← hy]
      rfl
  have hj := hcons.jointlyReflectIsomorphisms AddCommGrpCat.{u}
  have : ∀ i : (ObjectProperty.ofObj (fun _ : PUnit.{1} =>
      henselianFEtPoint A Ω)).FullSubcategory, IsIso (i.obj.sheafFiber.map g) := by
    rintro ⟨_, ⟨_⟩⟩
    exact hg
  exact hj.isIso g

/-- The four hypotheses of the abstract comparison hold for the closed geometric point of the
finite étale subsite of a henselian local ring. -/
theorem henselianFEtAction_galoisHypotheses : (henselianFEtAction A Ω).GaloisHypotheses where
  isOpen_stab X t := henselianGaloisAction_isOpen_fiberStab ((henselianFEtIncl A).obj X) t
  exists_transitive_le U hU := by
    obtain ⟨E, hE, hle⟩ := (krullTopology_mem_nhds_one_iff (ResidueField A) Ω
      (U : Set (Ω ≃ₐ[ResidueField A] Ω))).1 (hU.mem_nhds U.one_mem)
    have : Algebra.IsSeparable (ResidueField A) E :=
      Algebra.isSeparable_tower_bot_of_isSeparable (ResidueField A) E Ω
    obtain ⟨α, hα⟩ := Field.exists_primitive_element (ResidueField A) E
    have hE' : IntermediateField.adjoin (ResidueField A) {(α : Ω)} = E := by
      rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
    obtain ⟨Z, f, _, w, hw, hstab⟩ := henselian_exists_etale_point (A := A) (Ω := Ω) (α : Ω)
    obtain ⟨Y, g, y, -, hy, htr⟩ := henselianFEt_exists_refine f w hw
    refine ⟨Y, y, ?_, htr⟩
    intro σ hσ
    apply hle
    obtain ⟨l, hl⟩ : ∃ l : Spec (.of Ω) ⟶ ((henselianFEtIncl A).obj Y).left, y.left = l :=
      ⟨_, rfl⟩
    have h1 : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ l = l :=
      hl ▸ (henselianGaloisAction_smul_left σ y).symm.trans (congrArg CommaMorphism.left hσ)
    have hy' : l ≫ g = w := hl ▸ hy
    have h2 : σ (α : Ω) = α := hstab σ (by rw [← hy', ← Category.assoc, h1])
    let H := MulAction.stabilizer (Ω ≃ₐ[ResidueField A] Ω) (α : Ω)
    have hle' : IntermediateField.adjoin (ResidueField A) {(α : Ω)} ≤
        IntermediateField.fixedField H :=
      IntermediateField.adjoin_simple_le_iff.2
        ((IntermediateField.mem_fixedField_iff _ _).2 (fun g hg => hg))
    rw [← hE']
    exact (IntermediateField.le_iff_le H _).1 hle' (show σ • (α : Ω) = α from h2)
  exists_transitive_lift X t := by
    have : Etale ((henselianFEtIncl A).obj X).hom := ((henselianFEtIncl A).obj X).prop
    obtain ⟨Y, g, y, hg, hy, htr⟩ :=
      henselianFEt_exists_refine ((henselianFEtIncl A).obj X).hom t.left (Over.w t)
    refine ⟨Y, (henselianFEtIncl A).preimage (MorphismProperty.Over.homMk g hg trivial), y,
      ?_, htr⟩
    apply Over.OverMorphism.ext
    have hk := (henselianFEtIncl A).map_preimage (MorphismProperty.Over.homMk g hg trivial)
    exact (congrArg (fun φ => y.left ≫ φ.left) hk).trans hy
  reflects_iso g hg := henselianFEtPoint_reflects_iso g hg

/-- **Abelian sheaves on the finite étale site of a henselian local ring are discrete Galois
modules** (Stacks 04JQ, 03QR; with Stacks 04GK). -/
def henselianFEtSheafEquiv :
    Sheaf (henselianFEtTopology A) AddCommGrpCat.{u} ≌ DiscreteGMod (Ω ≃ₐ[ResidueField A] Ω) :=
  (henselianFEtAction A Ω).sheafEquivDiscrete (henselianFEtAction_galoisHypotheses A Ω)

end FiniteGalois

end ZInQ.Manuscript.RC.KatoSupport

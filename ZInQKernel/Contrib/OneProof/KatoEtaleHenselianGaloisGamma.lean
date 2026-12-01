module

public import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianGaloisPoint
public import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianGammaCriterion
public import ZInQKernel.Contrib.OneProof.HochschildSerreInvariants
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Global sections over a henselian local scheme are Galois invariants of the stalk

Let `A` be a henselian local ring with residue field `κ`, `Ω` a separable closure of `κ`,
and `x̄ : Spec Ω → Spec A` the closed geometric point with its `Gal(Ω/κ)`-action.

* `henselian_ofArrows_mem`: on the small étale site of `Spec A`, a family of étale maps
  into an object `W → Spec A` that is universally closed (for instance finite) is a
  covering as soon as its images contain all points of `W` over the closed point. Indeed
  every point of `W` specializes to a point over the closed point (the image of its
  closure is closed and nonempty in the local scheme), and images of étale maps are open.
* `henselian_eq_zero_of_germ_eq_zero`: over such a `W`, a section of an abelian sheaf
  is detected by its germs at the geometric points of `W` over `x̄`.
* `henselianSectionsEquivInvariants` / `henselianGammaIsoInvariants`: assuming the
  finite neighbourhood property `HenselianFiniteNbhd A Ω` (every étale neighbourhood of
  `x̄` is dominated by a finite étale one whose geometric points over `x̄` form a single
  Galois orbit; this is Stacks 04GG/04GK and is proved in
  `KatoEtaleHenselianFiniteNeighborhood`), the germ map is a natural isomorphism
  `Γ(Spec A, F) ≅ (F_x̄)^{Gal(Ω/κ)}` (Stacks 09ZH in the local case, combined with
  Stacks 04JM for the residue field; compare Milne, *Étale Cohomology*, II.3 and III.3). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section Geometry

variable (A : Type u) [CommRing A] [HenselianLocalRing A]

/-- The closed point of `Spec A`. -/
abbrev henselianClosedPt : Spec (.of A) := henselianClosedPoint A default

lemma henselianClosedPt_eq : henselianClosedPt A = (closedPoint A : PrimeSpectrum A) := by
  change Spec.map (CommRingCat.ofHom (residue A)) default = closedPoint A
  rw [Subsingleton.elim (default : Spec (.of (ResidueField A))) (closedPoint (ResidueField A))]
  have : IsLocalHom (CommRingCat.ofHom (residue A)).hom := by
    change IsLocalHom (residue A)
    infer_instance
  exact Spec_closedPoint

lemma henselian_specializes_closedPt (x : Spec (.of A)) : x ⤳ henselianClosedPt A := by
  rw [henselianClosedPt_eq]
  exact specializes_closedPoint (R := A) x

lemma henselianGeomPoint_default (Ω : Type u) [Field Ω] [Algebra (ResidueField A) Ω] :
    henselianGeomPoint A Ω default = henselianClosedPt A := by
  change henselianClosedPoint A (geomPt (ResidueField A) Ω default) = _
  rw [Subsingleton.elim (geomPt (ResidueField A) Ω default) default]

variable {A}

/-- Every point of a universally closed scheme over `Spec A` specializes to a point over
the closed point. -/
lemma exists_specializes_closedPt {W : Scheme.{u}} (q : W ⟶ Spec (.of A)) [UniversallyClosed q]
    (x : W) : ∃ x' : W, x ⤳ x' ∧ q x' = henselianClosedPt A := by
  have hcl : IsClosed (q '' closure {x}) := q.isClosedMap _ isClosed_closure
  have hmem : henselianClosedPt A ∈ q '' closure {x} :=
    (henselian_specializes_closedPt A (q x)).mem_closed hcl ⟨x, subset_closure rfl, rfl⟩
  obtain ⟨x', hx', hq⟩ := hmem
  exact ⟨x', specializes_iff_mem_closure.2 hx', hq⟩

/-- **Coverings of universally closed objects.** A family of étale maps into an object of
the small étale site of `Spec A` that is universally closed over `Spec A` is a covering
once its images contain every point over the closed point. -/
theorem henselian_ofArrows_mem {W : (Spec (.of A)).Etale} [UniversallyClosed W.hom]
    {ι : Type*} {Z : ι → (Spec (.of A)).Etale} (f : ∀ i, Z i ⟶ W)
    (h : ∀ x : W.left, W.hom x = henselianClosedPt A → ∃ i, x ∈ Set.range (f i).left) :
    Sieve.ofArrows Z f ∈ (Spec (.of A)).smallEtaleTopology W := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨x', hxx', hx'⟩ := exists_specializes_closedPt W.hom x
  obtain ⟨i, hi⟩ := h x' hx'
  exact ⟨i, hxx'.mem_open (f i).left.isOpenMap.isOpen_range hi⟩

variable {Ω : Type u} [Field Ω] [Algebra (ResidueField A) Ω] [IsSepClosed Ω]

/-- Every point of an étale `W` over the closed point is the image of a geometric point
over `x̄`. -/
lemma exists_fiber_of_closedPt (W : (Spec (.of A)).Etale) (x : W.left)
    (hx : W.hom x = henselianClosedPt A) :
    ∃ w : (henselianGaloisPoint A Ω).fiber.obj W, w.left (default : Spec (.of Ω)) = x := by
  obtain ⟨w, hw⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective
    (henselianGeomPoint A Ω) (henselianGeomPoint_default A Ω) W ⟨x, hx⟩
  exact ⟨w, congrArg Subtype.val hw⟩

/-- Over a universally closed étale `W`, sections of an abelian sheaf are detected by their
germs at the geometric points over `x̄`. -/
theorem henselian_eq_zero_of_germ_eq_zero (W : (Spec (.of A)).Etale) [UniversallyClosed W.hom]
    (F : EtaleAb (Spec (.of A))) (c : F.obj.obj (op W))
    (hc : ∀ w : (henselianGaloisPoint A Ω).fiber.obj W,
      ((henselianGaloisPoint A Ω).toPresheafFiber W w F.obj).hom c = 0) : c = 0 := by
  refine eq_zero_of_germ_eq_zero (Φ := henselianGaloisPoint A Ω) ?_ F c hc
  intro Y f hY
  apply henselian_ofArrows_mem
  intro x hx
  obtain ⟨w, rfl⟩ := exists_fiber_of_closedPt (Ω := Ω) W x hx
  obtain ⟨y, hy⟩ := hY w
  refine ⟨w, y.left (default : Spec (.of Ω)), ?_⟩
  exact congrArg (fun z : (henselianGaloisPoint A Ω).fiber.obj W =>
    z.left (default : Spec (.of Ω))) hy

end Geometry

section Gamma

variable (A : Type u) [CommRing A] [HenselianLocalRing A]
  (Ω : Type u) [Field Ω] [Algebra (ResidueField A) Ω] [IsSepClosed Ω]

/-- The finite neighbourhood property of the closed geometric point (Stacks 04GG, 04GK):
every étale neighbourhood is dominated by a finite étale one whose geometric points over
`x̄` form one Galois orbit. -/
def HenselianFiniteNbhd : Prop :=
  ∀ {U : Scheme.{u}} (f : U ⟶ Spec (.of A)) [Etale f]
    (u : Spec (.of Ω) ⟶ U) (_ : u ≫ f = henselianGeomPoint A Ω),
    ∃ (V : Scheme.{u}) (p : V ⟶ Spec (.of A)) (_ : Etale p) (_ : IsFinite p)
      (g : V ⟶ U) (v : Spec (.of Ω) ⟶ V),
      g ≫ f = p ∧ v ≫ g = u ∧ v ≫ p = henselianGeomPoint A Ω ∧
      ∀ v' : Spec (.of Ω) ⟶ V, v' ≫ p = henselianGeomPoint A Ω →
        ∃ σ : Ω ≃ₐ[ResidueField A] Ω, Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ v = v'

variable {A Ω}

omit [HenselianLocalRing A] in
lemma isIso_terminal_hom : IsIso (⊤_ (Spec (.of A)).Etale).hom := by
  let T₀ : (Spec (.of A)).Etale := Scheme.Etale.mk (𝟙 (Spec (.of A)))
  have hT₀ : IsTerminal T₀ := IsTerminal.ofUniqueHom
    (fun X => MorphismProperty.Over.homMk X.hom (Category.comp_id _))
    (fun X f => by
      apply (Scheme.Etale.forget _).map_injective
      apply Over.OverMorphism.ext
      exact (Category.comp_id _).symm.trans (Over.w ((Scheme.Etale.forget _).map f)))
  let e : ⊤_ (Spec (.of A)).Etale ≅ T₀ := terminalIsTerminal.uniqueUpToIso hT₀
  have he : e.hom.left ≫ 𝟙 _ = (⊤_ (Spec (.of A)).Etale).hom :=
    Over.w ((Scheme.Etale.forget _).map e.hom)
  rw [← he, Category.comp_id]
  exact ((Scheme.Etale.forget _ ⋙ Over.forget _).mapIso e).isIso_hom

scoped instance : UniversallyClosed (⊤_ (Spec (.of A)).Etale).hom := by
  have := isIso_terminal_hom (A := A)
  infer_instance

/-- Every neighbourhood of `x̄` covers the final object. -/
theorem henselian_covers_terminal (X : (Spec (.of A)).Etale)
    (x : (henselianGaloisPoint A Ω).fiber.obj X) (f : X ⟶ ⊤_ (Spec (.of A)).Etale) :
    Sieve.generate (Presieve.singleton f) ∈
      (Spec (.of A)).smallEtaleTopology (⊤_ (Spec (.of A)).Etale) := by
  rw [← Presieve.ofArrows_pUnit.{0}]
  apply henselian_ofArrows_mem
  intro y hy
  refine ⟨PUnit.unit, x.left (default : Spec (.of Ω)), ?_⟩
  have hinj : Function.Injective (⊤_ (Spec (.of A)).Etale).hom := by
    have := isIso_terminal_hom (A := A)
    exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
      (asIso (⊤_ (Spec (.of A)).Etale).hom))).injective
  have hw : f.left ≫ (⊤_ (Spec (.of A)).Etale).hom = X.hom :=
    Over.w ((Scheme.Etale.forget _).map f)
  have hxw : x.left ≫ X.hom = henselianGeomPoint A Ω := Over.w x
  apply hinj
  rw [hy]
  have h3 : x.left ≫ f.left ≫ (⊤_ (Spec (.of A)).Etale).hom = henselianGeomPoint A Ω :=
    (congrArg (x.left ≫ ·) hw).trans hxw
  exact (congrArg (fun g : Spec (.of Ω) ⟶ Spec (.of A) => g (default : Spec (.of Ω))) h3).trans
    (henselianGeomPoint_default A Ω)

/-- From the finite neighbourhood property: every element of every fiber of `x̄` lifts to a
finite étale neighbourhood with a single Galois orbit, whose fiber square (the fiber
product over `Spec A`, finite over `Spec A`) has sections detected by germs. -/
theorem henselian_nbhd_of_finiteNbhd (hN : HenselianFiniteNbhd A Ω) (F : EtaleAb (Spec (.of A)))
    (X : (Spec (.of A)).Etale) (x : (henselianGaloisPoint A Ω).fiber.obj X) :
    ∃ (V : (Spec (.of A)).Etale) (g : V ⟶ X) (v : (henselianGaloisPoint A Ω).fiber.obj V),
      (henselianGaloisPoint A Ω).fiber.map g v = x ∧
      (∀ v' : (henselianGaloisPoint A Ω).fiber.obj V,
        ∃ σ : Ω ≃ₐ[ResidueField A] Ω, (henselianGaloisAction A Ω).smul σ v = v') ∧
      ∃ (P : (Spec (.of A)).Etale) (p₁ p₂ : P ⟶ V),
        (∀ (Y : (Spec (.of A)).Etale) (h₁ h₂ : Y ⟶ V), ∃ k : Y ⟶ P, k ≫ p₁ = h₁ ∧ k ≫ p₂ = h₂) ∧
        ∀ c : F.obj.obj (op P),
          (∀ w : (henselianGaloisPoint A Ω).fiber.obj P,
            ((henselianGaloisPoint A Ω).toPresheafFiber _ w F.obj).hom c = 0) → c = 0 := by
  have : Etale X.hom := X.prop
  obtain ⟨V, p, hp, hpf, g, v, hg, hv, hvp, htr⟩ := hN X.hom x.left (Over.w x)
  let V' : (Spec (.of A)).Etale := Scheme.Etale.mk p
  let g' : V' ⟶ X := MorphismProperty.Over.homMk g hg trivial
  let v' : (henselianGaloisPoint A Ω).fiber.obj V' := Over.homMk v hvp
  have hUC : UniversallyClosed (pullback.fst p p ≫ p) := inferInstance
  let P : (Spec (.of A)).Etale := Scheme.Etale.mk (pullback.fst p p ≫ p)
  have : UniversallyClosed P.hom := hUC
  let p₁ : P ⟶ V' := MorphismProperty.Over.homMk (pullback.fst p p) rfl trivial
  let p₂ : P ⟶ V' := MorphismProperty.Over.homMk (pullback.snd p p)
    (pullback.condition.symm) trivial
  refine ⟨V', g', v', ?_, ?_, P, p₁, p₂, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    exact hv
  · intro v''
    obtain ⟨σ, hσ⟩ := htr v''.left (Over.w v'')
    refine ⟨σ, ?_⟩
    apply Over.OverMorphism.ext
    exact hσ
  · intro Y h₁ h₂
    have e₁ : h₁.left ≫ p = Y.hom := Over.w ((Scheme.Etale.forget _).map h₁)
    have e₂ : h₂.left ≫ p = Y.hom := Over.w ((Scheme.Etale.forget _).map h₂)
    let k : Y ⟶ P := MorphismProperty.Over.homMk (pullback.lift h₁.left h₂.left (e₁.trans e₂.symm))
      (by
        change pullback.lift h₁.left h₂.left (e₁.trans e₂.symm) ≫ pullback.fst p p ≫ p = Y.hom
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ p) (pullback.lift_fst _ _ _)).trans e₁)) trivial
    refine ⟨k, ?_, ?_⟩
    · apply (Scheme.Etale.forget _).map_injective
      apply Over.OverMorphism.ext
      exact pullback.lift_fst _ _ _
    · apply (Scheme.Etale.forget _).map_injective
      apply Over.OverMorphism.ext
      exact pullback.lift_snd _ _ _
  · exact henselian_eq_zero_of_germ_eq_zero P F

/-- **Global sections over a henselian local scheme are Galois invariants of the stalk at
the closed geometric point** (Stacks 09ZH, local case; with Stacks 04JM for `Spec κ`). -/
def henselianSectionsEquivInvariants (hN : HenselianFiniteNbhd A Ω) (F : EtaleAb (Spec (.of A))) :
    F.obj.obj (op (⊤_ (Spec (.of A)).Etale)) ≃+
      invariants ((henselianGaloisAction A Ω).stalkFunctor.obj F) ⊤ :=
  sectionsEquivInvariantsOfNbhd (A₀ := henselianGaloisAction A Ω) terminalIsTerminal F
    (fun X x f => henselian_covers_terminal X x f) (henselian_nbhd_of_finiteNbhd hN F)

lemma henselianSectionsEquivInvariants_apply (hN : HenselianFiniteNbhd A Ω)
    (F : EtaleAb (Spec (.of A))) (t : (henselianGaloisPoint A Ω).fiber.obj (⊤_ (Spec (.of A)).Etale))
    (a : F.obj.obj (op (⊤_ (Spec (.of A)).Etale))) :
    (henselianSectionsEquivInvariants hN F a :
      ((henselianGaloisAction A Ω).stalkFunctor.obj F).V) =
      ((henselianGaloisPoint A Ω).toPresheafFiber _ t F.obj).hom a :=
  terminalGerm_apply terminalIsTerminal F t a

variable [Algebra.IsSeparable (ResidueField A) Ω]

/-- The natural isomorphism `Γ(Spec A, -) ≅ (-)_x̄^{Gal(Ω/κ)}` of functors from abelian
sheaves to abelian groups, through discrete `Gal(Ω/κ)`-modules. -/
def henselianGammaIsoInvariants (hN : HenselianFiniteNbhd A Ω) :
    etaleGamma (Spec (.of A)) ≅
      henselianGaloisStalk A Ω ⋙ invariantsTop (Ω ≃ₐ[ResidueField A] Ω) :=
  NatIso.ofComponents (fun F => (henselianSectionsEquivInvariants hN F).toAddCommGrpIso) (by
    intro F F' φ
    ext a
    apply Subtype.ext
    let t : (henselianGaloisPoint A Ω).fiber.obj (⊤_ (Spec (.of A)).Etale) :=
      ((henselianGaloisPoint A Ω).uniqueFiberObj _ terminalIsTerminal).default
    change (henselianSectionsEquivInvariants hN F' (φ.hom.app _ a) :
        ((henselianGaloisAction A Ω).stalkFunctor.obj F').V) =
      (henselianGaloisPoint A Ω).sheafFiber.map φ (henselianSectionsEquivInvariants hN F a :
        ((henselianGaloisAction A Ω).stalkFunctor.obj F).V)
    refine (henselianSectionsEquivInvariants_apply hN F' t (φ.hom.app _ a)).trans ?_
    refine ((henselianGaloisPoint A Ω).toPresheafFiber_naturality_apply φ.hom _ t a).symm.trans ?_
    exact congrArg _ (henselianSectionsEquivInvariants_apply hN F t a).symm)

end Gamma

end ZInQ.Manuscript.RC.KatoSupport

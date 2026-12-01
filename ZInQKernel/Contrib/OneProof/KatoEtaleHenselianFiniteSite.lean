module

public import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianGaloisGamma
public import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianFiniteNeighborhood
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-! # The finite étale subsite of a henselian local scheme

Let `A` be a henselian local ring. `HenselianFEt A` is the full subcategory of the small affine
étale site of `Spec A` on the objects whose structure morphism is finite, i.e. the finite
étale `A`-schemes, and `henselianFEtIncl A` is its (fully faithful) functor to the small
étale site of `Spec A`.

`henselianFEtIncl A` is locally cover dense: a covering of a finite étale `X` can be refined by
finite étale objects (Stacks 04GG/04GK through `henselian_exists_finite_etale_nbhd`, and the
covering criterion `henselian_ofArrows_mem` for universally closed objects). The finite étale
subsite carries the topology restricted from the étale topology (`henselianFEtTopology A`),
whose covering sieves are exactly those whose image generates an étale covering
(`mem_henselianFEtTopology_iff`). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing
open ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section FiniteSite

variable (A : Type u) [CommRing A] [HenselianLocalRing A]

/-- Finite étale objects of the small affine étale site of `Spec A`. -/
def henselianFEtProp : ObjectProperty (Spec (.of A)).AffineEtale :=
  fun X => IsFinite X.hom

/-- The finite étale subsite of `Spec A`. -/
abbrev HenselianFEt := (henselianFEtProp A).FullSubcategory

/-- The inclusion of finite étale objects into the small étale site of `Spec A`. -/
def henselianFEtIncl : HenselianFEt A ⥤ (Spec (.of A)).Etale :=
  (henselianFEtProp A).ι ⋙ Scheme.AffineEtale.Spec (Spec (.of A))

instance : (henselianFEtIncl A).Full := by
  dsimp [henselianFEtIncl]
  infer_instance

instance : (henselianFEtIncl A).Faithful := by
  dsimp [henselianFEtIncl]
  infer_instance

instance henselianFEtIncl_isFinite (X : HenselianFEt A) :
    IsFinite ((henselianFEtIncl A).obj X).hom := by
  have h : IsFinite X.obj.hom := X.property
  exact h

instance henselianFEtIncl_universallyClosed (X : HenselianFEt A) :
    UniversallyClosed ((henselianFEtIncl A).obj X).hom := by
  have := henselianFEtIncl_isFinite A X
  infer_instance

variable {A}

omit [HenselianLocalRing A] in
/-- A finite étale scheme over `Spec A`, as an object of the finite étale subsite, together with
an isomorphism of its image in the small étale site with the given étale scheme. -/
theorem exists_henselianFEt_of_finite {V : Scheme.{u}} (p : V ⟶ Spec (.of A)) [Etale p]
    [IsFinite p] : ∃ (Y : HenselianFEt A) (e : ((henselianFEtIncl A).obj Y).left ≅ V),
      e.hom ≫ p = ((henselianFEtIncl A).obj Y).hom := by
  have : IsAffine V := isAffine_of_isAffineHom p
  let e : Spec Γ(V, ⊤) ≅ V := V.isoSpec.symm
  have : Etale (e.hom ≫ p) := inferInstance
  have : IsFinite (e.hom ≫ p) := inferInstance
  refine ⟨⟨Scheme.AffineEtale.mk (e.hom ≫ p), (inferInstance : IsFinite (e.hom ≫ p))⟩, e, rfl⟩

variable (A)

/-- **Local cover density.** Every étale covering of a finite étale object is refined by
finite étale objects. -/
instance henselianFEtIncl_locallyCoverDense :
    (henselianFEtIncl A).LocallyCoverDense (Spec (.of A)).smallEtaleTopology where
  functorPushforward_functorPullback_mem X T := by
    let Ω := SeparableClosure (ResidueField A)
    let W := (henselianFEtIncl A).obj X
    let I := {x : W.left // W.hom x = henselianClosedPt A}
    have key : ∀ i : I, ∃ (Y : HenselianFEt A) (f : (henselianFEtIncl A).obj Y ⟶ W),
        T.val f ∧ i.1 ∈ Set.range f.left := by
      intro i
      obtain ⟨w, hw⟩ := exists_fiber_of_closedPt (Ω := Ω) W i.1 i.2
      obtain ⟨Z, f, hf, z, hz⟩ := (henselianGaloisPoint A Ω).jointly_surjective T.1 T.2 w
      have : Etale Z.hom := Z.prop
      obtain ⟨V, p, hp, hpf, g, v, hg, hv, -, -⟩ :=
        henselian_exists_finite_etale_nbhd A Ω Z.hom z.left (Over.w z)
      obtain ⟨Y, e, he⟩ := exists_henselianFEt_of_finite p
      let g' : (henselianFEtIncl A).obj Y ⟶ Z :=
        MorphismProperty.Over.homMk (e.hom ≫ g) (by rw [Category.assoc, hg, he]) trivial
      refine ⟨Y, g' ≫ f, T.val.downward_closed hf g', ?_⟩
      refine ⟨e.inv (v (default : Spec (.of Ω))), ?_⟩
      have h1 : (Over.mk (henselianGeomPoint A Ω)).hom = henselianGeomPoint A Ω := rfl
      rw [← hw, ← hz]
      change (e.inv ≫ e.hom ≫ g ≫ f.left) (v (default : Spec (.of Ω))) =
        (z.left ≫ f.left) (default : Spec (.of Ω))
      rw [Iso.inv_hom_id_assoc, ← hv]
      rfl
    choose Yf f hf hx using key
    refine (Spec (.of A)).smallEtaleTopology.superset_covering ?_
      (henselian_ofArrows_mem (W := W) f (fun x hx' => ⟨⟨x, hx'⟩, hx ⟨x, hx'⟩⟩))
    rintro Z₀ _ ⟨Z', a, _, ⟨i⟩, rfl⟩
    refine ⟨Yf i, (henselianFEtIncl A).preimage (f i), a, ?_, ?_⟩
    · change T.val ((henselianFEtIncl A).map ((henselianFEtIncl A).preimage (f i)))
      rw [Functor.map_preimage]
      exact hf i
    · rw [Functor.map_preimage]

/-- The topology on the finite étale subsite, restricted from the étale topology. -/
def henselianFEtTopology : GrothendieckTopology (HenselianFEt A) :=
  (henselianFEtIncl A).restrictedTopology (Spec (.of A)).smallEtaleTopology

variable {A}

/-- A sieve on a finite étale object covers iff its image generates an étale covering. -/
lemma mem_henselianFEtTopology_iff {X : HenselianFEt A} (S : Sieve X) :
    S ∈ henselianFEtTopology A X ↔
      S.functorPushforward (henselianFEtIncl A) ∈
        (Spec (.of A)).smallEtaleTopology ((henselianFEtIncl A).obj X) :=
  Functor.mem_restrictedTopology_iff

end FiniteSite

end ZInQ.Manuscript.RC.KatoSupport

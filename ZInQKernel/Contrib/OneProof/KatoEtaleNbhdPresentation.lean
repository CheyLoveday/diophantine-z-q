import ZInQKernel.Contrib.OneProof.KatoEtaleNbhdCommon
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Etale.Basic

/-! # Base change of pointed étale neighbourhoods and pro-presentations

Let `A₀ → A₁` be a ring map, `Ω` a field with an `A₀`-algebra structure, and let
`L = A₁ ⊗_{A₀} A₀^{sh}` in the sense that the square
```
A₀  ────→ A₀^{sh} = StrictHenselization A₀ Ω
│               │ g
↓               ↓
A₁  ──q──→      L
```
is a pushout of commutative rings. For a pointed étale neighbourhood `B` of `A₀` the ring
`A₁ ⊗[A₀] B` is étale over `A₁`; we call it the *stage ring* at `B`.

* `nbhdBaseChangeDiagram A₁ Ω`: the stages, as affine étale schemes `Spec (A₁ ⊗[A₀] B)` over
  `Spec A₁` (the stage ring is the honest tensor product `A₁ ⊗[A₀] B.Ring`, with its left
  `A₁`-algebra structure).
* `isColimitNbhdBaseChangeCocone`: `L` is the colimit of the stage rings (tensor products commute
  with the filtered colimit defining `A₀^{sh}`).
* `nbhdProPresentation`: hence `Spec L` (as an étale `Spec L`-scheme via the identity) is the
  cofiltered limit of the stages, an `EtaleProPresentation` over `Spec q : Spec L ⟶ Spec A₁`.
* `nbhdBaseChangeIso`: the stages are the base changes along `Spec A₁ ⟶ Spec A₀` of the
  neighbourhoods `Spec B` (pullback of spectra is the spectrum of the tensor product). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StrictHenselization
open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

section Stage

variable {A₀ : Type u} (A₁ : Type u) [CommRing A₀] [CommRing A₁] [Algebra A₀ A₁]
  (Ω : Type u) [Field Ω] [Algebra A₀ Ω]

/-- Two ring maps out of `A₁ ⊗[A₀] S` agree once they agree on `a ⊗ 1` and on `1 ⊗ s`. -/
lemma nbhdTensor_ringHom_ext {S R : Type u} [CommRing S] [Algebra A₀ S] [CommRing R]
    {f f' : A₁ ⊗[A₀] S →+* R} (h₁ : ∀ a : A₁, f (a ⊗ₜ 1) = f' (a ⊗ₜ 1))
    (h₂ : ∀ s : S, f (1 ⊗ₜ s) = f' (1 ⊗ₜ s)) : f = f' := by
  refine RingHom.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul a s =>
    have : a ⊗ₜ[A₀] s = (a ⊗ₜ[A₀] (1 : S)) * ((1 : A₁) ⊗ₜ s) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [this, map_mul, map_mul, h₁, h₂]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The transition map of stage rings `A₁ ⊗[A₀] B ⟶ A₁ ⊗[A₀] B'` along `B ⟶ B'`. -/
def nbhdBaseChangeRingMap {B B' : Nbhd A₀ Ω} (f : B ⟶ B') :
    A₁ ⊗[A₀] B.Ring →ₐ[A₁] A₁ ⊗[A₀] B'.Ring :=
  Algebra.TensorProduct.map (AlgHom.id A₁ A₁) f.1

@[simp] lemma nbhdBaseChangeRingMap_tmul {B B' : Nbhd A₀ Ω} (f : B ⟶ B') (a : A₁) (b : B.Ring) :
    nbhdBaseChangeRingMap A₁ Ω f (a ⊗ₜ b) = a ⊗ₜ f.1 b := rfl

/-- The stage rings `B ↦ A₁ ⊗[A₀] B` as a diagram of commutative rings. -/
abbrev nbhdBaseChangeRingDiagram : Nbhd A₀ Ω ⥤ CommRingCat.{u} where
  obj B := CommRingCat.of (A₁ ⊗[A₀] B.Ring)
  map f := CommRingCat.ofHom (nbhdBaseChangeRingMap A₁ Ω f).toRingHom
  map_id B := by
    apply CommRingCat.hom_ext
    apply nbhdTensor_ringHom_ext <;> intros <;> rfl
  map_comp f g := by
    apply CommRingCat.hom_ext
    apply nbhdTensor_ringHom_ext <;> intros <;> rfl

instance nbhdBaseChange_etale_specMap (B : Nbhd A₀ Ω) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap A₁ (A₁ ⊗[A₀] B.Ring)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact (RingHom.etale_algebraMap (R := A₁) (S := A₁ ⊗[A₀] B.Ring)).mpr inferInstance

lemma nbhdBaseChange_specMap_comp {B B' : Nbhd A₀ Ω} (f : B ⟶ B') :
    Spec.map (CommRingCat.ofHom (nbhdBaseChangeRingMap A₁ Ω f).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A₁ (A₁ ⊗[A₀] B.Ring))) =
      Spec.map (CommRingCat.ofHom (algebraMap A₁ (A₁ ⊗[A₀] B'.Ring))) := by
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact (nbhdBaseChangeRingMap A₁ Ω f).commutes x

/-- The base-changed neighbourhoods `Spec (A₁ ⊗[A₀] B)`, as affine étale `Spec A₁`-schemes.
The stage ring at `B` is the tensor product `A₁ ⊗[A₀] B.Ring` with structure map
`Spec (A₁ ⊗[A₀] B) ⟶ Spec A₁` induced by `a ↦ a ⊗ 1`. -/
def nbhdBaseChangeDiagram : (Nbhd A₀ Ω)ᵒᵖ ⥤ (Spec (CommRingCat.of A₁)).AffineEtale where
  obj B := Scheme.AffineEtale.mk
    (Spec.map (CommRingCat.ofHom (algebraMap A₁ (A₁ ⊗[A₀] B.unop.Ring))))
  map {B B'} f := MorphismProperty.CostructuredArrow.homMk
    ((nbhdBaseChangeRingDiagram A₁ Ω).map f.unop).op trivial
    (nbhdBaseChange_specMap_comp A₁ Ω f.unop)
  map_id B := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact congrArg Quiver.Hom.op ((nbhdBaseChangeRingDiagram A₁ Ω).map_id B.unop)
  map_comp f g := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact congrArg Quiver.Hom.op ((nbhdBaseChangeRingDiagram A₁ Ω).map_comp g.unop f.unop)

lemma nbhdBaseChangeDiagram_obj_scheme (B : (Nbhd A₀ Ω)ᵒᵖ) :
    (nbhdBaseChangeDiagram A₁ Ω ⋙ affineEtaleToScheme _).obj B =
      Spec (CommRingCat.of (A₁ ⊗[A₀] B.unop.Ring)) := rfl

lemma nbhdBaseChangeDiagram_map_scheme {B B' : (Nbhd A₀ Ω)ᵒᵖ} (f : B ⟶ B') :
    (nbhdBaseChangeDiagram A₁ Ω ⋙ affineEtaleToScheme _).map f =
      Spec.map (CommRingCat.ofHom (nbhdBaseChangeRingMap A₁ Ω f.unop).toRingHom) := rfl

lemma nbhdBaseChangeDiagram_obj_hom (B : (Nbhd A₀ Ω)ᵒᵖ) :
    ((Scheme.AffineEtale.Spec _).obj ((nbhdBaseChangeDiagram A₁ Ω).obj B)).hom =
      Spec.map (CommRingCat.ofHom (algebraMap A₁ (A₁ ⊗[A₀] B.unop.Ring))) := rfl

end Stage

section Presentation

variable {A₀ A₁ : Type u} [CommRing A₀] [CommRing A₁] [Algebra A₀ A₁]
  (Ω : Type u) [Field Ω] [Algebra A₀ Ω]
  {L : Type u} [CommRing L] (g : StrictHenselization A₀ Ω →+* L) (q : A₁ →+* L)
  (h : IsPushout (CommRingCat.ofHom (algebraMap A₀ A₁))
     (CommRingCat.ofHom (algebraMap A₀ (StrictHenselization A₀ Ω)))
     (CommRingCat.ofHom q) (CommRingCat.ofHom g))

include h in
lemma nbhdBaseChangeLift_aux (B : Nbhd A₀ Ω) :
    CommRingCat.ofHom (algebraMap A₀ A₁) ≫ CommRingCat.ofHom q =
      CommRingCat.ofHom (algebraMap A₀ B.Ring) ≫ CommRingCat.ofHom (g.comp (ι B)) := by
  have hw := h.w
  ext a
  have := congrArg (fun φ => φ.hom a) hw
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
    Function.comp_apply] at this ⊢
  rw [this, ι_algebraMap]

/-- The comparison map `A₁ ⊗[A₀] B → L` induced by `q` and `g ∘ ι B`. -/
def nbhdBaseChangeLift (B : Nbhd A₀ Ω) : A₁ ⊗[A₀] B.Ring →+* L :=
  ((CommRingCat.isPushout_tensorProduct A₀ A₁ B.Ring).desc (CommRingCat.ofHom q)
    (CommRingCat.ofHom (g.comp (ι B))) (nbhdBaseChangeLift_aux Ω g q h B)).hom

lemma nbhdBaseChangeLift_tmul_one (B : Nbhd A₀ Ω) (a : A₁) :
    nbhdBaseChangeLift Ω g q h B (a ⊗ₜ 1) = q a :=
  congrArg (fun φ => φ.hom a) ((CommRingCat.isPushout_tensorProduct A₀ A₁ B.Ring).inl_desc
    (CommRingCat.ofHom q) (CommRingCat.ofHom (g.comp (ι B))) (nbhdBaseChangeLift_aux Ω g q h B))

lemma nbhdBaseChangeLift_one_tmul (B : Nbhd A₀ Ω) (b : B.Ring) :
    nbhdBaseChangeLift Ω g q h B (1 ⊗ₜ b) = g (ι B b) :=
  congrArg (fun φ => φ.hom b) ((CommRingCat.isPushout_tensorProduct A₀ A₁ B.Ring).inr_desc
    (CommRingCat.ofHom q) (CommRingCat.ofHom (g.comp (ι B))) (nbhdBaseChangeLift_aux Ω g q h B))

@[simp] lemma nbhdBaseChangeLift_tmul (B : Nbhd A₀ Ω) (a : A₁) (b : B.Ring) :
    nbhdBaseChangeLift Ω g q h B (a ⊗ₜ b) = q a * g (ι B b) := by
  have : a ⊗ₜ[A₀] b = (a ⊗ₜ[A₀] (1 : B.Ring)) * ((1 : A₁) ⊗ₜ b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [this, map_mul, nbhdBaseChangeLift_tmul_one, nbhdBaseChangeLift_one_tmul]

lemma nbhdBaseChangeLift_comp {B B' : Nbhd A₀ Ω} (f : B ⟶ B') :
    (nbhdBaseChangeLift Ω g q h B').comp (nbhdBaseChangeRingMap A₁ Ω f).toRingHom =
      nbhdBaseChangeLift Ω g q h B := by
  apply nbhdTensor_ringHom_ext <;> intros <;> simp [ι_comp]

/-- The cocone of stage rings with vertex `L`. -/
@[simps ι_app]
def nbhdBaseChangeCocone : Cocone (nbhdBaseChangeRingDiagram (A₀ := A₀) A₁ Ω) where
  pt := CommRingCat.of L
  ι :=
    { app B := CommRingCat.ofHom (nbhdBaseChangeLift Ω g q h B)
      naturality B B' f := by
        apply CommRingCat.hom_ext
        exact nbhdBaseChangeLift_comp Ω g q h f }

section Colimit

variable {Ω g q h}
variable (s : Cocone (nbhdBaseChangeRingDiagram (A₀ := A₀) A₁ Ω))

lemma nbhdBaseChangeCocone_w {B B' : Nbhd A₀ Ω} (f : B ⟶ B') (x : A₁ ⊗[A₀] B.Ring) :
    (s.ι.app B').hom (nbhdBaseChangeRingMap A₁ Ω f x) = (s.ι.app B).hom x :=
  congrArg (fun φ => φ.hom x) (s.w f)

/-- The cocone `B ↦ (B → A₁ ⊗[A₀] B → s.pt)` over the neighbourhood diagram. -/
def nbhdBaseChangeRightCocone : Cocone (Nbhd.diagram (A := A₀) (K := Ω)) where
  pt := s.pt
  ι :=
    { app B := CommRingCat.ofHom
        ((s.ι.app B).hom.comp Algebra.TensorProduct.includeRight.toRingHom)
      naturality B B' f := by
        ext b
        exact nbhdBaseChangeCocone_w s f (1 ⊗ₜ b) }

/-- The induced map `A₀^{sh} → s.pt`. -/
def nbhdBaseChangeRightDesc : StrictHenselization A₀ Ω →+* s.pt :=
  (colimit.desc (Nbhd.diagram (A := A₀) (K := Ω)) (nbhdBaseChangeRightCocone s)).hom

lemma nbhdBaseChangeRightDesc_ι (B : Nbhd A₀ Ω) (b : B.Ring) :
    nbhdBaseChangeRightDesc s (ι B b) = (s.ι.app B).hom (1 ⊗ₜ b) :=
  congrArg (fun φ => φ.hom b) (colimit.ι_desc (nbhdBaseChangeRightCocone s) B)

/-- The induced map `A₁ → s.pt` (read off at the base neighbourhood). -/
def nbhdBaseChangeLeftDesc : A₁ →+* s.pt :=
  (s.ι.app Nbhd.base).hom.comp Algebra.TensorProduct.includeLeftRingHom

lemma nbhdBaseChangeLeftDesc_eq (B : Nbhd A₀ Ω) (a : A₁) :
    nbhdBaseChangeLeftDesc s a = (s.ι.app B).hom (a ⊗ₜ 1) := by
  change (s.ι.app Nbhd.base).hom (a ⊗ₜ (1 : (Nbhd.base : Nbhd A₀ Ω).Ring)) = _
  rw [← nbhdBaseChangeCocone_w s (Nbhd.fromBase B), nbhdBaseChangeRingMap_tmul, map_one]

lemma nbhdBaseChangeDesc_aux :
    CommRingCat.ofHom (algebraMap A₀ A₁) ≫ CommRingCat.ofHom (nbhdBaseChangeLeftDesc s) =
      CommRingCat.ofHom (algebraMap A₀ (StrictHenselization A₀ Ω)) ≫
        CommRingCat.ofHom (nbhdBaseChangeRightDesc s) := by
  ext a
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
  rw [← ι_algebraMap Nbhd.base, nbhdBaseChangeRightDesc_ι, nbhdBaseChangeLeftDesc_eq s Nbhd.base]
  congr 1
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

end Colimit

/-- `L` is the colimit of the stage rings `A₁ ⊗[A₀] B`: tensor products commute with the
filtered colimit `A₀^{sh} = colim B`. -/
def isColimitNbhdBaseChangeCocone : IsColimit (nbhdBaseChangeCocone Ω g q h) where
  desc s := h.desc (CommRingCat.ofHom (nbhdBaseChangeLeftDesc s))
    (CommRingCat.ofHom (nbhdBaseChangeRightDesc s)) (nbhdBaseChangeDesc_aux s)
  fac s B := by
    have hl : ∀ a : A₁, (h.desc (CommRingCat.ofHom (nbhdBaseChangeLeftDesc s))
        (CommRingCat.ofHom (nbhdBaseChangeRightDesc s)) (nbhdBaseChangeDesc_aux s)).hom (q a) =
          nbhdBaseChangeLeftDesc s a := fun a =>
      congrArg (fun φ => φ.hom a) (h.inl_desc (CommRingCat.ofHom (nbhdBaseChangeLeftDesc s))
        (CommRingCat.ofHom (nbhdBaseChangeRightDesc s)) (nbhdBaseChangeDesc_aux s))
    have hr : ∀ x : StrictHenselization A₀ Ω, (h.desc (CommRingCat.ofHom (nbhdBaseChangeLeftDesc s))
        (CommRingCat.ofHom (nbhdBaseChangeRightDesc s)) (nbhdBaseChangeDesc_aux s)).hom (g x) =
          nbhdBaseChangeRightDesc s x := fun x =>
      congrArg (fun φ => φ.hom x) (h.inr_desc (CommRingCat.ofHom (nbhdBaseChangeLeftDesc s))
        (CommRingCat.ofHom (nbhdBaseChangeRightDesc s)) (nbhdBaseChangeDesc_aux s))
    apply CommRingCat.hom_ext
    apply nbhdTensor_ringHom_ext
    · intro a
      change (h.desc _ _ _).hom (nbhdBaseChangeLift Ω g q h B (a ⊗ₜ 1)) = _
      rw [nbhdBaseChangeLift_tmul_one, hl, nbhdBaseChangeLeftDesc_eq s B]
    · intro b
      change (h.desc _ _ _).hom (nbhdBaseChangeLift Ω g q h B (1 ⊗ₜ b)) = _
      rw [nbhdBaseChangeLift_one_tmul, hr, nbhdBaseChangeRightDesc_ι]
  uniq s m hm := by
    apply h.hom_ext
    · rw [h.inl_desc]
      ext a
      have := congrArg (fun φ => φ.hom (a ⊗ₜ (1 : (Nbhd.base : Nbhd A₀ Ω).Ring))) (hm Nbhd.base)
      change m.hom (nbhdBaseChangeLift Ω g q h Nbhd.base (a ⊗ₜ 1)) = _ at this
      rw [nbhdBaseChangeLift_tmul_one] at this
      exact this
    · rw [h.inr_desc]
      ext x
      obtain ⟨B, b, rfl⟩ := exists_rep x
      have := congrArg (fun φ => φ.hom ((1 : A₁) ⊗ₜ b)) (hm B)
      change m.hom (nbhdBaseChangeLift Ω g q h B (1 ⊗ₜ b)) = _ at this
      rw [nbhdBaseChangeLift_one_tmul] at this
      change m.hom (g (ι B b)) = nbhdBaseChangeRightDesc s (ι B b)
      rw [this, nbhdBaseChangeRightDesc_ι]

/-- The stage diagram of spectra, written via `Spec` of the stage rings, agrees with the
underlying schemes of `nbhdBaseChangeDiagram` (componentwise the identity). -/
def nbhdBaseChangeSpecIso : (nbhdBaseChangeRingDiagram (A₀ := A₀) A₁ Ω).op ⋙ Scheme.Spec ≅
    nbhdBaseChangeDiagram A₁ Ω ⋙ affineEtaleToScheme _ :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
    (Category.comp_id _).trans ((Category.id_comp _).trans
      (nbhdBaseChangeDiagram_map_scheme A₁ Ω f).symm).symm)

/-- The legs `Spec L ⟶ Spec (A₁ ⊗[A₀] B)` of the pro-presentation: `Spec` of the cocone
`nbhdBaseChangeCocone`. -/
def nbhdProPresentationπ : (Functor.const (Nbhd A₀ Ω)ᵒᵖ).obj (Spec (CommRingCat.of L)) ⟶
    nbhdBaseChangeDiagram A₁ Ω ⋙ affineEtaleToScheme _ :=
  (Scheme.Spec.mapCone (nbhdBaseChangeCocone Ω g q h).op).π ≫
    (nbhdBaseChangeSpecIso (A₀ := A₀) (A₁ := A₁) Ω).hom

lemma nbhdProPresentationπ_app (B : (Nbhd A₀ Ω)ᵒᵖ) :
    (nbhdProPresentationπ Ω g q h).app B =
      Spec.map (CommRingCat.ofHom (nbhdBaseChangeLift Ω g q h B.unop)) :=
  Category.comp_id _

/-- The cone of the pro-presentation is a limit cone. -/
def isLimitNbhdProPresentation : IsLimit (Cone.mk _ (nbhdProPresentationπ Ω g q h)) :=
  (IsLimit.postcomposeHomEquiv (nbhdBaseChangeSpecIso (A₀ := A₀) (A₁ := A₁) Ω) _).symm
    (isLimitOfPreserves Scheme.Spec (isColimitNbhdBaseChangeCocone Ω g q h).op)

lemma nbhdProPresentation_w_aux (B : (Nbhd A₀ Ω)ᵒᵖ) :
    Spec.map (CommRingCat.ofHom (nbhdBaseChangeLift Ω g q h B.unop)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A₁ (A₁ ⊗[A₀] B.unop.Ring))) =
      Spec.map (CommRingCat.ofHom q) := by
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact nbhdBaseChangeLift_tmul_one Ω g q h B.unop a

/-- `Spec L`, as an étale `Spec L`-scheme via the identity, is the cofiltered limit of the
base-changed neighbourhoods `Spec (A₁ ⊗[A₀] B)` over `Spec q : Spec L ⟶ Spec A₁`. The leg at `B` is
`Spec` of the comparison map `A₁ ⊗[A₀] B → L` induced by `q` and `g ∘ ι B`; the limit property is
`Spec` applied to the colimit `isColimitNbhdBaseChangeCocone`. -/
def nbhdProPresentation : EtaleProPresentation (Spec.map (CommRingCat.ofHom q)) (Nbhd A₀ Ω)ᵒᵖ
    (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of L)))) where
  D := nbhdBaseChangeDiagram A₁ Ω
  π := nbhdProPresentationπ Ω g q h
  isLimit := isLimitNbhdProPresentation Ω g q h
  w B := by
    rw [nbhdProPresentationπ_app, nbhdBaseChangeDiagram_obj_hom]
    exact (nbhdProPresentation_w_aux Ω g q h B).trans (Category.id_comp _).symm

@[simp] lemma nbhdProPresentation_D :
    (nbhdProPresentation Ω g q h).D = nbhdBaseChangeDiagram A₁ Ω := rfl

lemma nbhdProPresentation_π :
    (nbhdProPresentation Ω g q h).π = nbhdProPresentationπ Ω g q h := rfl

@[simp] lemma nbhdProPresentation_π_app (B : (Nbhd A₀ Ω)ᵒᵖ) :
    (nbhdProPresentation Ω g q h).π.app B =
      Spec.map (CommRingCat.ofHom (nbhdBaseChangeLift Ω g q h B.unop)) :=
  nbhdProPresentationπ_app Ω g q h B

end Presentation

section BaseChange

variable {A₀ : Type u} (A₁ : Type u) [CommRing A₀] [CommRing A₁] [Algebra A₀ A₁]
  (Ω : Type u) [Field Ω] [Algebra A₀ Ω]

lemma nbhdEtale_baseChange_map_left_fst {B B' : (Nbhd A₀ Ω)ᵒᵖ} (f : B ⟶ B') :
    ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))).map
        ((nbhdEtale A₀ Ω).map f)).left ≫
        pullback.fst (nbhdStructureMap A₀ Ω B'.unop) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) =
      pullback.fst (nbhdStructureMap A₀ Ω B.unop) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) ≫
        Spec.map (CommRingCat.ofHom f.unop.1.toRingHom) :=
  pullback.lift_fst _ _ _

lemma nbhdEtale_baseChange_map_left_snd {B B' : (Nbhd A₀ Ω)ᵒᵖ} (f : B ⟶ B') :
    ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))).map
        ((nbhdEtale A₀ Ω).map f)).left ≫
        pullback.snd (nbhdStructureMap A₀ Ω B'.unop) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) =
      pullback.snd (nbhdStructureMap A₀ Ω B.unop) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) :=
  pullback.lift_snd _ _ _

/-- The cartesian square `Spec (A₁ ⊗[A₀] B) = Spec B ×_{Spec A₀} Spec A₁`. -/
lemma nbhdBaseChange_isPullback (B : Nbhd A₀ Ω) :
    IsPullback (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := A₀) (A := A₁) (B := B.Ring)).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap A₁ (A₁ ⊗[A₀] B.Ring))))
      (nbhdStructureMap A₀ Ω B) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct A₀ A₁ B.Ring)).flip

/-- The objectwise identification `Spec (A₁ ⊗[A₀] B) ≅ Spec B ×_{Spec A₀} Spec A₁`. -/
def nbhdBaseChangeObjIso (B : Nbhd A₀ Ω) :
    Spec (CommRingCat.of (A₁ ⊗[A₀] B.Ring)) ≅
      pullback (nbhdStructureMap A₀ Ω B) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) :=
  (nbhdBaseChange_isPullback A₁ Ω B).isoPullback

@[reassoc (attr := simp)]
lemma nbhdBaseChangeObjIso_hom_fst (B : Nbhd A₀ Ω) :
    (nbhdBaseChangeObjIso A₁ Ω B).hom ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := A₀) (A := A₁) (B := B.Ring)).toRingHom) :=
  IsPullback.isoPullback_hom_fst _

@[reassoc (attr := simp)]
lemma nbhdBaseChangeObjIso_hom_snd (B : Nbhd A₀ Ω) :
    (nbhdBaseChangeObjIso A₁ Ω B).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap A₁ (A₁ ⊗[A₀] B.Ring))) :=
  IsPullback.isoPullback_hom_snd _

/-- The objectwise identification as an isomorphism of étale `Spec A₁`-schemes. -/
def nbhdBaseChangeEtaleIso (B : (Nbhd A₀ Ω)ᵒᵖ) :
    (nbhdBaseChangeDiagram A₁ Ω ⋙ Scheme.AffineEtale.Spec _).obj B ≅
      (nbhdEtale A₀ Ω ⋙ etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))).obj B :=
  MorphismProperty.Over.isoMk (nbhdBaseChangeObjIso A₁ Ω B.unop)
    (nbhdBaseChangeObjIso_hom_snd A₁ Ω B.unop)

lemma nbhdBaseChangeEtaleIso_hom_left (B : (Nbhd A₀ Ω)ᵒᵖ) :
    (nbhdBaseChangeEtaleIso A₁ Ω B).hom.left = (nbhdBaseChangeObjIso A₁ Ω B.unop).hom := rfl

set_option backward.isDefEq.respectTransparency false in
lemma nbhdBaseChangeEtaleIso_naturality_left {B B' : (Nbhd A₀ Ω)ᵒᵖ} (f : B ⟶ B') :
    Spec.map (CommRingCat.ofHom (nbhdBaseChangeRingMap A₁ Ω f.unop).toRingHom) ≫
        (nbhdBaseChangeObjIso A₁ Ω B'.unop).hom =
      (nbhdBaseChangeObjIso A₁ Ω B.unop).hom ≫
        ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))).map
          ((nbhdEtale A₀ Ω).map f)).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, nbhdEtale_baseChange_map_left_fst,
      nbhdBaseChangeObjIso_hom_fst, nbhdBaseChangeObjIso_hom_fst_assoc, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 1
  · rw [Category.assoc, Category.assoc, nbhdEtale_baseChange_map_left_snd,
      nbhdBaseChangeObjIso_hom_snd, nbhdBaseChangeObjIso_hom_snd, ← Spec.map_comp]
    congr 1
    ext a
    exact (nbhdBaseChangeRingMap A₁ Ω f.unop).commutes a

/-- The base-changed neighbourhoods are the base changes of the neighbourhoods along
`Spec A₁ ⟶ Spec A₀`: pullback of spectra is the spectrum of the tensor product. -/
def nbhdBaseChangeIso : nbhdBaseChangeDiagram A₁ Ω ⋙ Scheme.AffineEtale.Spec _ ≅
    nbhdEtale A₀ Ω ⋙ etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) :=
  NatIso.ofComponents (nbhdBaseChangeEtaleIso A₁ Ω) (fun {B B'} f => by
    apply MorphismProperty.Over.Hom.ext
    exact nbhdBaseChangeEtaleIso_naturality_left A₁ Ω f)

@[simp] lemma nbhdBaseChangeIso_hom_app_left (B : (Nbhd A₀ Ω)ᵒᵖ) :
    ((nbhdBaseChangeIso A₁ Ω).hom.app B).left = (nbhdBaseChangeObjIso A₁ Ω B.unop).hom := rfl

end BaseChange

end ZInQ.Manuscript.RC.KatoSupport

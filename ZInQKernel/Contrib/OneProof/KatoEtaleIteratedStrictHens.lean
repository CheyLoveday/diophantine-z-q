import ZInQKernel.Contrib.OneProof.KatoEtaleStrictLocalize

/-! The strict henselization of a henselization.

Let `A` be a commutative ring and `A → K₀ → Ω` ring maps to fields, and write
`A^h = StrictHenselization A K₀` (the colimit of the pointed étale neighbourhoods of
`Spec K₀ → Spec A`). If `A^h → Ω` is the map `A^h → K₀ → Ω`, then the strict henselization of
`A^h` at `Ω` is the strict henselization of `A` at `Ω`, compatibly with the maps from `A^h` and
with the points (Stacks 04GW, 04HX; in the application `A` is a discrete valuation ring, `K₀` its
residue field and `Ω` a separable closure of `K₀`).

The proof follows the localization case: the comparison maps are built from pointed maps out of
neighbourhoods (uniqueness of pointed maps out of unramified algebras into rings local at the
point, and pointed sections of étale algebras over a strict henselization), and both composites
are identities by the same uniqueness. -/

universe u

open CategoryTheory Limits StrictHenselization
open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section IterDesc

variable {A : Type u} [CommRing A] {K₀ : Type u} [Field K₀] [Algebra A K₀] {Ω : Type u} [Field Ω]

/-- Uniqueness of maps out of `A^h_{K₀}` into a ring local at a point `κ : T → Ω`, compatible
with a field map `j : K₀ → Ω` on points. -/
theorem iterStrictHens_ringHom_ext {T : Type u} [CommRing T] [Algebra A T] (j : K₀ →+* Ω)
    (κ : T →+* Ω) (hκ : ∀ t, κ t ≠ 0 → IsUnit t) (F₁ F₂ : StrictHenselization A K₀ →+* T)
    (c₁ : ∀ a, F₁ (algebraMap A _ a) = algebraMap A T a)
    (c₂ : ∀ a, F₂ (algebraMap A _ a) = algebraMap A T a)
    (h₁ : ∀ x, κ (F₁ x) = j (toK x)) (h₂ : ∀ x, κ (F₂ x) = j (toK x)) : F₁ = F₂ := by
  ext x
  obtain ⟨X, b, rfl⟩ := exists_rep x
  let G₁ : X.Ring →ₐ[A] T :=
    { F₁.comp (ι X) with
      commutes' := fun a => by
        change F₁ (ι X (algebraMap A X.Ring a)) = _
        rw [ι_algebraMap, c₁] }
  let G₂ : X.Ring →ₐ[A] T :=
    { F₂.comp (ι X) with
      commutes' := fun a => by
        change F₂ (ι X (algebraMap A X.Ring a)) = _
        rw [ι_algebraMap, c₂] }
  have := algHom_ext_of_point κ hκ G₁ G₂ (fun c => by
    change κ (F₁ (ι X c)) = κ (F₂ (ι X c))
    rw [h₁, h₂])
  exact congrArg (fun ψ : X.Ring →ₐ[A] T => ψ b) this

variable (T : Type u) [CommRing T] [Algebra A T] (j : K₀ →+* Ω) (κ : T →+* Ω)
  (hκ : ∀ t, κ t ≠ 0 → IsUnit t)
  (hex : ∀ B : Nbhd A K₀, ∃ σ : B.Ring →ₐ[A] T, ∀ x, κ (σ x) = j (B.pt x))

/-- The cocone on the neighbourhood diagram of `(A, K₀)` given by the (unique) maps to `T`
that are pointed over `j : K₀ → Ω`. -/
def iterPointedCocone : Cocone (Nbhd.diagram (A := A) (K := K₀)) where
  pt := CommRingCat.of T
  ι :=
    { app B := CommRingCat.ofHom (hex B).choose.toRingHom
      naturality {B B'} f := by
        have := algHom_ext_of_point κ hκ ((hex B').choose.comp f.1) (hex B).choose
          (fun c => by
            simp only [AlgHom.comp_apply, (hex B').choose_spec, (hex B).choose_spec]
            exact congrArg j (Nbhd.pt_comp f c))
        ext x
        exact (congrArg (fun ψ : B.Ring →ₐ[A] T => ψ x) this).trans rfl }

/-- The ring map `A^h_{K₀} → T` determined by maps from all neighbourhoods that are pointed
over `j : K₀ → Ω`. -/
def iterPointedDesc : StrictHenselization A K₀ →+* T :=
  (colimit.desc (Nbhd.diagram (A := A) (K := K₀)) (iterPointedCocone T j κ hκ hex)).hom

lemma iterPointedDesc_ι (B : Nbhd A K₀) (x : B.Ring) :
    iterPointedDesc T j κ hκ hex (ι B x) = (hex B).choose x := by
  have := colimit.ι_desc (iterPointedCocone T j κ hκ hex) B
  exact congrArg (fun φ => φ.hom x) this

lemma iterPointedDesc_point (x : StrictHenselization A K₀) :
    κ (iterPointedDesc T j κ hκ hex x) = j (toK x) := by
  obtain ⟨B, b, rfl⟩ := exists_rep x
  rw [iterPointedDesc_ι, (hex B).choose_spec, toK_ι]

lemma iterPointedDesc_algebraMap (a : A) :
    iterPointedDesc T j κ hκ hex (algebraMap A (StrictHenselization A K₀) a) =
      algebraMap A T a := by
  rw [← ι_algebraMap Nbhd.base, iterPointedDesc_ι, AlgHom.commutes]

end IterDesc

section Iterated

variable {A : Type u} [CommRing A] (K₀ Ω : Type u) [Field K₀] [Field Ω] [Algebra A K₀]
  [Algebra K₀ Ω] [Algebra A Ω] [IsScalarTower A K₀ Ω]

/-- Every neighbourhood of `(A, K₀)` maps to `A^{sh}_Ω` compatibly with the points. -/
theorem exists_pointed_strictHensMap (B : Nbhd A K₀) :
    ∃ σ : B.Ring →ₐ[A] StrictHenselization A Ω, ∀ x, toK (σ x) = algebraMap K₀ Ω (B.pt x) := by
  obtain ⟨σ, hσ⟩ := exists_pointed_algHom (A := A) (Ω := Ω) B.Ring
    ((IsScalarTower.toAlgHom A K₀ Ω).comp B.pt)
  exact ⟨σ, fun x => by rw [hσ]; rfl⟩

/-- The canonical pointed map `A^h_{K₀} → A^{sh}_Ω`. -/
def strictHensMap : StrictHenselization A K₀ →+* StrictHenselization A Ω :=
  iterPointedDesc (StrictHenselization A Ω) (algebraMap K₀ Ω) toK
    (fun _ ht => isUnit_of_toK_ne_zero ht) (exists_pointed_strictHensMap K₀ Ω)

theorem strictHensMap_algebraMap (a : A) :
    strictHensMap K₀ Ω (algebraMap A _ a) = algebraMap A (StrictHenselization A Ω) a :=
  iterPointedDesc_algebraMap _ _ _ _ _ a

theorem toK_strictHensMap (x : StrictHenselization A K₀) :
    toK (strictHensMap K₀ Ω x) = algebraMap K₀ Ω (toK x) :=
  iterPointedDesc_point _ _ _ _ _ x

variable [Algebra (StrictHenselization A K₀) Ω]

/-- The `A`-algebra structure on `(A^h)^{sh}_Ω` through `A^h` (used only locally). -/
@[instance_reducible]
def iterStrictAlgebraA :
    Algebra A (StrictHenselization (StrictHenselization A K₀) Ω) :=
  ((algebraMap (StrictHenselization A K₀) (StrictHenselization (StrictHenselization A K₀) Ω)).comp
    (algebraMap A (StrictHenselization A K₀))).toAlgebra

attribute [local instance] iterStrictAlgebraA

omit [Algebra K₀ Ω] [Algebra A Ω] [IsScalarTower A K₀ Ω] in
lemma iterStrictAlgebraA_algebraMap (a : A) :
    algebraMap A (StrictHenselization (StrictHenselization A K₀) Ω) a =
      algebraMap (StrictHenselization A K₀) (StrictHenselization (StrictHenselization A K₀) Ω)
        (algebraMap A (StrictHenselization A K₀) a) := rfl

instance iterStrictScalarTower :
    IsScalarTower A (StrictHenselization A K₀) (StrictHenselization (StrictHenselization A K₀) Ω) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

variable {K₀ Ω} in
lemma iterStrict_scalarTower_pt
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x)) :
    IsScalarTower A (StrictHenselization A K₀) Ω :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    rw [hpt, toK_algebraMap, ← IsScalarTower.algebraMap_apply])

/-- Every neighbourhood `B` of `(A, Ω)` maps to `(A^h)^{sh}_Ω` compatibly with the points,
through the étale `A^h`-algebra `A^h ⊗_A B`. -/
theorem exists_pointed_toIterated
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x))
    (B : Nbhd A Ω) :
    ∃ σ : B.Ring →ₐ[A] StrictHenselization (StrictHenselization A K₀) Ω,
      ∀ x, toK (σ x) = B.pt x := by
  have := iterStrict_scalarTower_pt hpt
  let αC : StrictHenselization A K₀ ⊗[A] B.Ring →ₐ[StrictHenselization A K₀] Ω :=
    Algebra.TensorProduct.lift (Algebra.ofId (StrictHenselization A K₀) Ω) B.pt
      (fun _ _ => Commute.all _ _)
  obtain ⟨σ', hσ'⟩ := exists_pointed_algHom (A := StrictHenselization A K₀) (Ω := Ω)
    (StrictHenselization A K₀ ⊗[A] B.Ring) αC
  refine ⟨(σ'.restrictScalars A).comp Algebra.TensorProduct.includeRight, fun x => ?_⟩
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply, hσ', αC, Algebra.TensorProduct.lift_tmul, map_one,
    one_mul]

/-- The comparison map `A^{sh}_Ω → (A^h)^{sh}_Ω`. -/
def strictToIterated
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x)) :
    StrictHenselization A Ω →+* StrictHenselization (StrictHenselization A K₀) Ω :=
  pointedDesc (StrictHenselization (StrictHenselization A K₀) Ω) toK
    (fun _ ht => isUnit_of_toK_ne_zero ht) (exists_pointed_toIterated K₀ Ω hpt)

lemma toK_strictToIterated
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x))
    (y : StrictHenselization A Ω) : toK (strictToIterated K₀ Ω hpt y) = toK y :=
  pointedDesc_point _ _ _ _ y

lemma strictToIterated_algebraMap
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x))
    (a : A) :
    strictToIterated K₀ Ω hpt (algebraMap A (StrictHenselization A Ω) a) =
      algebraMap (StrictHenselization A K₀) (StrictHenselization (StrictHenselization A K₀) Ω)
        (algebraMap A (StrictHenselization A K₀) a) :=
  pointedDesc_algebraMap _ _ _ _ a

/-- Every neighbourhood `C` of `(A^h, Ω)` maps to `A^{sh}_Ω` (an `A^h`-algebra through
`strictHensMap`) compatibly with the points: `A^{sh} ⊗_{A^h} C` is étale over `A^{sh}` with a
point, hence has a pointed section. -/
theorem exists_pointed_fromIterated
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x))
    (C : Nbhd (StrictHenselization A K₀) Ω) :
    letI : Algebra (StrictHenselization A K₀) (StrictHenselization A Ω) :=
      (strictHensMap K₀ Ω).toAlgebra
    ∃ σ : C.Ring →ₐ[StrictHenselization A K₀] StrictHenselization A Ω,
      ∀ x, toK (σ x) = C.pt x := by
  let : Algebra (StrictHenselization A K₀) (StrictHenselization A Ω) :=
    (strictHensMap K₀ Ω).toAlgebra
  let toKH : StrictHenselization A Ω →ₐ[StrictHenselization A K₀] Ω :=
    { toK with
      commutes' := fun h => by
        change toK (strictHensMap K₀ Ω h) = _
        rw [toK_strictHensMap, hpt] }
  obtain ⟨σ, hσ⟩ := exists_pointed_of_etale_cover (A := A) (R := StrictHenselization A K₀)
    (Ω := Ω) C.Ring (StrictHenselization A Ω ⊗[StrictHenselization A K₀] C.Ring)
    Algebra.TensorProduct.includeRight
    (Algebra.TensorProduct.productMap toKH C.pt).toRingHom (fun x => by
      simp [toKH, Algebra.TensorProduct.algebraMap_apply])
  refine ⟨σ, fun x => ?_⟩
  rw [hσ]
  simp [toKH]

/-- The comparison map `(A^h)^{sh}_Ω → A^{sh}_Ω`. -/
def strictFromIterated
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x)) :
    StrictHenselization (StrictHenselization A K₀) Ω →+* StrictHenselization A Ω :=
  letI : Algebra (StrictHenselization A K₀) (StrictHenselization A Ω) :=
    (strictHensMap K₀ Ω).toAlgebra
  pointedDesc (StrictHenselization A Ω) toK (fun _ ht => isUnit_of_toK_ne_zero ht)
    (exists_pointed_fromIterated K₀ Ω hpt)

lemma toK_strictFromIterated
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x))
    (y : StrictHenselization (StrictHenselization A K₀) Ω) :
    toK (strictFromIterated K₀ Ω hpt y) = toK y :=
  letI : Algebra (StrictHenselization A K₀) (StrictHenselization A Ω) :=
    (strictHensMap K₀ Ω).toAlgebra
  pointedDesc_point _ _ _ _ y

lemma strictFromIterated_algebraMap
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x))
    (x : StrictHenselization A K₀) :
    strictFromIterated K₀ Ω hpt
        (algebraMap (StrictHenselization A K₀) (StrictHenselization (StrictHenselization A K₀) Ω)
          x) =
      strictHensMap K₀ Ω x :=
  letI : Algebra (StrictHenselization A K₀) (StrictHenselization A Ω) :=
    (strictHensMap K₀ Ω).toAlgebra
  pointedDesc_algebraMap _ _ _ _ x

lemma strictToIterated_strictHensMap
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x))
    (x : StrictHenselization A K₀) :
    strictToIterated K₀ Ω hpt (strictHensMap K₀ Ω x) =
      algebraMap (StrictHenselization A K₀) (StrictHenselization (StrictHenselization A K₀) Ω)
        x := by
  have : (strictToIterated K₀ Ω hpt).comp (strictHensMap K₀ Ω) =
      algebraMap (StrictHenselization A K₀) (StrictHenselization (StrictHenselization A K₀) Ω) := by
    apply iterStrictHens_ringHom_ext (A := A) (algebraMap K₀ Ω) toK
      (fun _ ht => isUnit_of_toK_ne_zero ht)
    · intro a
      rw [RingHom.comp_apply, strictHensMap_algebraMap, strictToIterated_algebraMap]
      rfl
    · intro a
      rfl
    · intro y
      rw [RingHom.comp_apply, toK_strictToIterated, toK_strictHensMap]
    · intro y
      rw [toK_algebraMap, hpt]
  exact congrArg (fun f : StrictHenselization A K₀ →+* _ => f x) this

lemma strictFromIterated_comp_toIterated
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x)) :
    (strictFromIterated K₀ Ω hpt).comp (strictToIterated K₀ Ω hpt) = RingHom.id _ := by
  apply strictHenselization_ringHom_ext (A := A) toK (fun _ ht => isUnit_of_toK_ne_zero ht)
  · intro a
    rw [RingHom.comp_apply, strictToIterated_algebraMap, strictFromIterated_algebraMap,
      strictHensMap_algebraMap]
  · intro a
    rfl
  · intro y
    rw [RingHom.comp_apply, toK_strictFromIterated, toK_strictToIterated]
  · intro y
    rfl

lemma strictToIterated_comp_fromIterated
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x)) :
    (strictToIterated K₀ Ω hpt).comp (strictFromIterated K₀ Ω hpt) = RingHom.id _ := by
  apply strictHenselization_ringHom_ext (A := StrictHenselization A K₀) toK
    (fun _ ht => isUnit_of_toK_ne_zero ht)
  · intro x
    rw [RingHom.comp_apply, strictFromIterated_algebraMap, strictToIterated_strictHensMap]
  · intro x
    rfl
  · intro y
    rw [RingHom.comp_apply, toK_strictToIterated, toK_strictFromIterated]
  · intro y
    rfl

/-- The strict henselization of the henselization `A^h_{K₀}` at `Ω` is the strict
henselization of `A` at `Ω`. -/
def strictIteratedEquiv
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x)) :
    StrictHenselization (StrictHenselization A K₀) Ω ≃+* StrictHenselization A Ω :=
  RingEquiv.ofRingHom (strictFromIterated K₀ Ω hpt) (strictToIterated K₀ Ω hpt)
    (strictFromIterated_comp_toIterated K₀ Ω hpt) (strictToIterated_comp_fromIterated K₀ Ω hpt)

lemma strictIteratedEquiv_apply
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x))
    (y : StrictHenselization (StrictHenselization A K₀) Ω) :
    strictIteratedEquiv K₀ Ω hpt y = strictFromIterated K₀ Ω hpt y := rfl

lemma strictIteratedEquiv_symm_apply
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x))
    (y : StrictHenselization A Ω) :
    (strictIteratedEquiv K₀ Ω hpt).symm y = strictToIterated K₀ Ω hpt y := rfl

/-- Compatibility with the maps from `A^h`. -/
theorem strictIteratedEquiv_algebraMap
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x))
    (x : StrictHenselization A K₀) :
    strictIteratedEquiv K₀ Ω hpt (algebraMap _ _ x) = strictHensMap K₀ Ω x :=
  strictFromIterated_algebraMap K₀ Ω hpt x

/-- Compatibility with the geometric points. -/
theorem toK_strictIteratedEquiv
    (hpt : ∀ x : StrictHenselization A K₀, algebraMap _ Ω x = algebraMap K₀ Ω (toK x))
    (x : StrictHenselization (StrictHenselization A K₀) Ω) :
    toK (strictIteratedEquiv K₀ Ω hpt x) = toK x :=
  toK_strictFromIterated K₀ Ω hpt x

end Iterated

end ZInQ.Manuscript.RC.KatoSupport

import ZInQKernel.Contrib.OneProof.StrictHenselization
import ZInQKernel.Contrib.OneProof.KatoEtaleContinuityDescent

/-! The strict henselization only depends on the local ring at the geometric point.

Let `A` be a commutative ring, `Ω` a field with an `A`-algebra structure, and `R = S⁻¹A` a
localization such that the structure map `A → Ω` factors through `R` (for example
`R = A_𝔭` with `𝔭` the kernel of `A → Ω`). The colimit of the pointed étale neighbourhoods
of `Spec Ω → Spec A` is isomorphic to the colimit of the pointed étale neighbourhoods of
`Spec Ω → Spec R`, compatibly with the maps from `A` and `R` and with the points
(Stacks 04HX for the étale neighbourhoods of a geometric point; 04GW).

The proof uses:
* uniqueness of pointed maps from an unramified algebra into a ring that is local at the
  point (the diagonal idempotent argument, as in `Nbhd.isFiltered`);
* existence of pointed sections of étale algebras over `A^{sh}`, obtained from the descent of
  étale algebras along the filtered colimit `A^{sh} = colim B` (Stacks 00U2 (9)). -/

universe u

open CategoryTheory Limits StrictHenselization
open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Unique

/-- Pointed maps out of an unramified algebra are unique: two `A`-algebra maps `C → T` that
agree after a ring map `κ : T → Ω` to a field, where `T` is local at `κ`, are equal. -/
theorem algHom_ext_of_point {A C T Ω : Type u} [CommRing A] [CommRing C] [CommRing T] [Field Ω]
    [Algebra A C] [Algebra A T] [Algebra.FormallyUnramified A C] [Algebra.EssFiniteType A C]
    (κ : T →+* Ω) (hκ : ∀ t, κ t ≠ 0 → IsUnit t) (σ₁ σ₂ : C →ₐ[A] T)
    (h : ∀ c, κ (σ₁ c) = κ (σ₂ c)) : σ₁ = σ₂ := by
  let φ : C ⊗[A] C →ₐ[A] T := Algebra.TensorProduct.productMap σ₁ σ₂
  have hφ : ∀ z, κ (φ z) = κ (σ₁ (Algebra.TensorProduct.lmul' A (S := C) z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [φ, Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
        map_mul, h]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h1 : κ (φ (Algebra.FormallyUnramified.elem A C)) = 1 := by
    rw [hφ, Algebra.FormallyUnramified.lmul_elem, map_one, map_one]
  have hu : IsUnit (φ (Algebra.FormallyUnramified.elem A C)) :=
    hκ _ (by rw [h1]; exact one_ne_zero)
  ext x
  have h0 := congrArg φ (Algebra.FormallyUnramified.one_tmul_sub_tmul_one_mul_elem (R := A) x)
  simp only [map_mul, map_sub, map_zero, φ, Algebra.TensorProduct.productMap_apply_tmul,
    map_one, one_mul, mul_one] at h0
  have := (hu.mul_left_eq_zero).mp h0
  exact (sub_eq_zero.mp this).symm

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [Algebra A Ω]

/-- The strict henselization is local at its point. -/
theorem strictHenselization_isUnit_of_toK {t : StrictHenselization A Ω} (ht : toK t ≠ 0) :
    IsUnit t :=
  isUnit_of_toK_ne_zero ht

/-- Pointed maps from an étale algebra into the strict henselization are unique. -/
theorem strictHenselization_algHom_ext {B : Type u} [CommRing B] {C : Type u} [CommRing C]
    [Algebra B C] [Algebra B (StrictHenselization A Ω)] [Algebra.Etale B C]
    (σ₁ σ₂ : C →ₐ[B] StrictHenselization A Ω) (h : ∀ c, toK (σ₁ c) = toK (σ₂ c)) : σ₁ = σ₂ :=
  algHom_ext_of_point toK (fun _ ht => isUnit_of_toK_ne_zero ht) σ₁ σ₂ h

/-- Every pointed étale `A`-algebra maps to `A^{sh}` compatibly with the points. -/
theorem exists_pointed_algHom (C : Type u) [CommRing C] [Algebra A C] [Algebra.Etale A C]
    (α : C →ₐ[A] Ω) : ∃ σ : C →ₐ[A] StrictHenselization A Ω, ∀ c, toK (σ c) = α c := by
  obtain ⟨X, e, he⟩ := Nbhd.exists_iso C α
  refine ⟨(ιₐ X).comp e.toAlgHom, fun c => ?_⟩
  simp only [AlgHom.comp_apply, ιₐ_apply, toK_ι]
  exact congrArg (fun ψ : C →ₐ[A] Ω => ψ c) he

/-- Two `A`-linear ring maps out of `A^{sh}` into a ring local at a point `κ`, compatible with
the points, are equal. -/
theorem strictHenselization_hom_ext {T : Type u} [CommRing T] [Algebra A T] (κ : T →+* Ω)
    (hκ : ∀ t, κ t ≠ 0 → IsUnit t) (F₁ F₂ : StrictHenselization A Ω →ₐ[A] T)
    (h₁ : ∀ x, κ (F₁ x) = toK x) (h₂ : ∀ x, κ (F₂ x) = toK x) : F₁ = F₂ := by
  ext x
  obtain ⟨X, b, rfl⟩ := exists_rep x
  have := algHom_ext_of_point κ hκ (F₁.comp (ιₐ X)) (F₂.comp (ιₐ X))
    (fun c => by simp only [AlgHom.comp_apply, ιₐ_apply, h₁, h₂])
  exact congrArg (fun ψ : X.Ring →ₐ[A] T => ψ b) this

/-- Ring-map form of `strictHenselization_hom_ext`. -/
theorem strictHenselization_ringHom_ext {T : Type u} [CommRing T] [Algebra A T] (κ : T →+* Ω)
    (hκ : ∀ t, κ t ≠ 0 → IsUnit t) (F₁ F₂ : StrictHenselization A Ω →+* T)
    (c₁ : ∀ a, F₁ (algebraMap A _ a) = algebraMap A T a)
    (c₂ : ∀ a, F₂ (algebraMap A _ a) = algebraMap A T a)
    (h₁ : ∀ x, κ (F₁ x) = toK x) (h₂ : ∀ x, κ (F₂ x) = toK x) : F₁ = F₂ := by
  have := strictHenselization_hom_ext κ hκ ⟨F₁, c₁⟩ ⟨F₂, c₂⟩ h₁ h₂
  exact congrArg AlgHom.toRingHom this

end Unique

section Desc

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [Algebra A Ω]
variable (T : Type u) [CommRing T] [Algebra A T] (κ : T →+* Ω) (hκ : ∀ t, κ t ≠ 0 → IsUnit t)
  (hex : ∀ B : Nbhd A Ω, ∃ σ : B.Ring →ₐ[A] T, ∀ x, κ (σ x) = B.pt x)

/-- The cocone on the neighbourhood diagram given by the (unique) pointed maps to `T`. -/
def pointedCocone : Cocone (Nbhd.diagram (A := A) (K := Ω)) where
  pt := CommRingCat.of T
  ι :=
    { app B := CommRingCat.ofHom (hex B).choose.toRingHom
      naturality {B B'} f := by
        have := algHom_ext_of_point κ hκ ((hex B').choose.comp f.1) (hex B).choose
          (fun c => by
            simp only [AlgHom.comp_apply, (hex B').choose_spec, (hex B).choose_spec]
            exact Nbhd.pt_comp f c)
        ext x
        exact (congrArg (fun ψ : B.Ring →ₐ[A] T => ψ x) this).trans rfl }

/-- The ring map `A^{sh} → T` determined by pointed maps from all neighbourhoods. -/
def pointedDesc : StrictHenselization A Ω →+* T :=
  (colimit.desc (Nbhd.diagram (A := A) (K := Ω)) (pointedCocone T κ hκ hex)).hom

lemma pointedDesc_ι (B : Nbhd A Ω) (x : B.Ring) :
    pointedDesc T κ hκ hex (ι B x) = (hex B).choose x := by
  have := colimit.ι_desc (pointedCocone T κ hκ hex) B
  exact congrArg (fun φ => φ.hom x) this

lemma pointedDesc_point (x : StrictHenselization A Ω) :
    κ (pointedDesc T κ hκ hex x) = toK x := by
  obtain ⟨B, b, rfl⟩ := exists_rep x
  rw [pointedDesc_ι, (hex B).choose_spec, toK_ι]

lemma pointedDesc_algebraMap (a : A) :
    pointedDesc T κ hκ hex (algebraMap A (StrictHenselization A Ω) a) = algebraMap A T a := by
  rw [← ι_algebraMap Nbhd.base, pointedDesc_ι, AlgHom.commutes]

/-- `pointedDesc` as an `A`-algebra map. -/
def pointedDescₐ : StrictHenselization A Ω →ₐ[A] T :=
  { pointedDesc T κ hκ hex with commutes' := pointedDesc_algebraMap T κ hκ hex }

end Desc

section Sections

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [Algebra A Ω]

/-- Pointed sections of étale algebras over the strict henselization (Stacks 04GG, in the
form needed here): an étale `A^{sh}`-algebra `C'` with a point extending the point of `A^{sh}`
has an `A^{sh}`-algebra section compatible with the points. The étale algebra descends to a
neighbourhood `B` (Stacks 00U2 (9)), and the descended algebra is itself a neighbourhood. -/
theorem exists_pointed_section {C' : CommRingCat.{u}}
    (φ : colimit (Nbhd.diagram (A := A) (K := Ω)) ⟶ C') (hφ : φ.hom.Etale)
    (pt' : C' →+* Ω) (hpt : ∀ x, pt' (φ.hom x) = toK x) :
    ∃ σ : C' ⟶ colimit (Nbhd.diagram (A := A) (K := Ω)),
      φ ≫ σ = 𝟙 _ ∧ ∀ y, toK (σ.hom y) = pt' y := by
  obtain ⟨i, Ci, ψ, θ, hψ, hpush⟩ := etale_descent_obj (Nbhd.diagram (A := A) (K := Ω))
    (colimit.cocone _) (colimit.isColimit _) φ hφ
  let ψ' : i.Ring →+* Ci := ψ.hom
  let _ : Algebra A Ci := (ψ'.comp (algebraMap A i.Ring)).toAlgebra
  have hét : Algebra.Etale A Ci := by
    rw [← RingHom.etale_algebraMap]
    exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.etale_algebraMap.mpr (inferInstance : Algebra.Etale A i.Ring)) hψ
  have hw : ∀ x : i.Ring, pt' (θ.hom (ψ' x)) = i.pt x := by
    intro x
    have := congrArg (fun f => f.hom x) hpush.w
    change (colimit.ι (Nbhd.diagram (A := A) (K := Ω)) i ≫ φ).hom x = (ψ ≫ θ).hom x at this
    change pt' ((ψ ≫ θ).hom x) = i.pt x
    rw [← this]
    change pt' (φ.hom ((colimit.ι (Nbhd.diagram (A := A) (K := Ω)) i).hom x)) = i.pt x
    rw [hpt]
    exact toK_ι i x
  let α : Ci →ₐ[A] Ω :=
    { (pt'.comp θ.hom) with
      commutes' := fun a => by
        change pt' (θ.hom (ψ' (algebraMap A i.Ring a))) = algebraMap A Ω a
        rw [hw, AlgHom.commutes] }
  obtain ⟨σ₀, hσ₀⟩ := exists_pointed_algHom Ci α
  let ψₐ : i.Ring →ₐ[A] Ci := { ψ' with commutes' := fun _ => rfl }
  have hcomp : σ₀.comp ψₐ = ιₐ i := by
    apply strictHenselization_algHom_ext
    intro x
    simp only [AlgHom.comp_apply, hσ₀, ιₐ_apply, toK_ι]
    exact hw x
  have hsq : colimit.ι (Nbhd.diagram (A := A) (K := Ω)) i ≫ 𝟙 _ =
      ψ ≫ CommRingCat.ofHom σ₀.toRingHom := by
    ext x
    exact (congrArg (fun f : i.Ring →ₐ[A] StrictHenselization A Ω => f x) hcomp).symm
  let σ := hpush.desc (𝟙 _) (CommRingCat.ofHom σ₀.toRingHom) hsq
  have h1 : φ ≫ σ = 𝟙 _ := hpush.inl_desc _ _ _
  have h2 : θ ≫ σ = CommRingCat.ofHom σ₀.toRingHom := hpush.inr_desc _ _ _
  refine ⟨σ, h1, ?_⟩
  let κ : colimit (Nbhd.diagram (A := A) (K := Ω)) ⟶ CommRingCat.of Ω := CommRingCat.ofHom toK
  have key : σ ≫ κ = CommRingCat.ofHom pt' := by
    apply hpush.hom_ext
    · rw [← Category.assoc, h1]
      ext x
      exact (hpt x).symm
    · rw [← Category.assoc, h2]
      ext x
      exact hσ₀ x
  intro y
  exact congrArg (fun f => f.hom y) key

end Sections

section Localization

variable {A : Type u} [CommRing A] {R : Type u} [CommRing R] [Algebra A R]
  (S : Submonoid A) [IsLocalization S R]
  (Ω : Type u) [Field Ω] [Algebra R Ω] [Algebra A Ω] [IsScalarTower A R Ω]

include R S in
lemma algebraMap_submonoid_ne_zero (s : S) : algebraMap A Ω s ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply A R Ω]
  exact ((IsLocalization.map_units R s).map (algebraMap R Ω)).ne_zero

include R S in
lemma strictHenselization_algebraMap_submonoid_isUnit (s : S) :
    IsUnit (algebraMap A (StrictHenselization A Ω) s) :=
  isUnit_of_toK_ne_zero (by rw [toK_algebraMap]; exact algebraMap_submonoid_ne_zero (R := R) S Ω s)

/-- The localization `R = S⁻¹A` maps to `A^{sh}`, since `S` maps to units there. -/
def strictLocMap : R →+* StrictHenselization A Ω :=
  IsLocalization.lift (M := S) (S := R) (strictHenselization_algebraMap_submonoid_isUnit (R := R) S Ω)

lemma strictLocMap_algebraMap (a : A) :
    strictLocMap S Ω (algebraMap A R a) = algebraMap A (StrictHenselization A Ω) a :=
  IsLocalization.lift_eq _ a

lemma toK_strictLocMap (r : R) : toK (strictLocMap S Ω r) = algebraMap R Ω r := by
  have : (toK.comp (strictLocMap S Ω) : R →+* Ω) = algebraMap R Ω := by
    apply IsLocalization.ringHom_ext S
    ext a
    simp only [RingHom.comp_apply, strictLocMap_algebraMap, toK_algebraMap]
    exact IsScalarTower.algebraMap_apply A R Ω a
  exact congrArg (fun f : R →+* Ω => f r) this

omit [Algebra A R] [Algebra R Ω] [IsScalarTower A R Ω] in
/-- Pointed maps from an `R`-algebra `C` into `A^{sh}`, given an étale `A^{sh}`-algebra `T`
receiving `C` and a point of `T` (in the application, `T = A^{sh} ⊗_R C`). -/
theorem exists_pointed_of_etale_cover (C : Type u) [CommRing C] [Algebra R C]
    [Algebra R (StrictHenselization A Ω)]
    (T : Type u) [CommRing T] [Algebra R T] [Algebra (StrictHenselization A Ω) T]
    [IsScalarTower R (StrictHenselization A Ω) T] [Algebra.Etale (StrictHenselization A Ω) T]
    (j : C →ₐ[R] T) (pt' : T →+* Ω) (hpt : ∀ x, pt' (algebraMap (StrictHenselization A Ω) T x) = toK x) :
    ∃ σ : C →ₐ[R] StrictHenselization A Ω, ∀ x, toK (σ x) = pt' (j x) := by
  let φ : CommRingCat.of (StrictHenselization A Ω) ⟶ CommRingCat.of T :=
    CommRingCat.ofHom (algebraMap (StrictHenselization A Ω) T)
  have hφ : φ.hom.Etale := RingHom.etale_algebraMap.mpr inferInstance
  obtain ⟨σ, h1, h2⟩ := exists_pointed_section (A := A) (Ω := Ω) (C' := CommRingCat.of T)
    φ hφ pt' hpt
  have hσ : ∀ y : StrictHenselization A Ω, σ.hom (algebraMap _ T y) = y := fun y =>
    congrArg (fun f => f.hom y) h1
  refine ⟨{ (σ.hom.comp j.toRingHom) with commutes' := fun r => ?_ }, fun x => h2 _⟩
  change σ.hom (j (algebraMap R C r)) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (StrictHenselization A Ω) T]
  exact hσ _

/-- Pointed étale `R`-algebras map to `A^{sh}` compatibly with the points: the base change
`A^{sh} ⊗_R C` is étale over `A^{sh}` with a point, hence has a pointed section. -/
theorem exists_pointed_strictLocMap (C : Nbhd R Ω) :
    letI : Algebra R (StrictHenselization A Ω) := (strictLocMap S Ω).toAlgebra
    ∃ σ : C.Ring →ₐ[R] StrictHenselization A Ω, ∀ x, toK (σ x) = C.pt x := by
  let : Algebra R (StrictHenselization A Ω) := (strictLocMap S Ω).toAlgebra
  let toKR : StrictHenselization A Ω →ₐ[R] Ω :=
    { toK with commutes' := toK_strictLocMap S Ω }
  obtain ⟨σ, hσ⟩ := exists_pointed_of_etale_cover (A := A) (R := R) (Ω := Ω) C.Ring
    (StrictHenselization A Ω ⊗[R] C.Ring) Algebra.TensorProduct.includeRight
    (Algebra.TensorProduct.productMap toKR C.pt).toRingHom (fun x => by
      simp [toKR, Algebra.TensorProduct.algebraMap_apply])
  refine ⟨σ, fun x => ?_⟩
  rw [hσ]
  simp [toKR]

/-- `A^{sh} → R^{sh}`, induced by the pointed maps `B → R ⊗_A B → R^{sh}`. -/
theorem exists_pointed_toLocalization (B : Nbhd A Ω) :
    letI : Algebra A (StrictHenselization R Ω) :=
      ((algebraMap R (StrictHenselization R Ω)).comp (algebraMap A R)).toAlgebra
    ∃ σ : B.Ring →ₐ[A] StrictHenselization R Ω, ∀ x, toK (σ x) = B.pt x := by
  let : Algebra A (StrictHenselization R Ω) :=
    ((algebraMap R (StrictHenselization R Ω)).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R (StrictHenselization R Ω) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let αC : R ⊗[A] B.Ring →ₐ[R] Ω :=
    Algebra.TensorProduct.lift (Algebra.ofId R Ω) B.pt (fun _ _ => Commute.all _ _)
  obtain ⟨σ', hσ'⟩ := exists_pointed_algHom (A := R) (Ω := Ω) (R ⊗[A] B.Ring) αC
  refine ⟨(σ'.restrictScalars A).comp Algebra.TensorProduct.includeRight, fun x => ?_⟩
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply, hσ', αC, Algebra.TensorProduct.lift_tmul, map_one,
    one_mul]

/-- The comparison map `A^{sh} → R^{sh}`. -/
def strictToLocalization : StrictHenselization A Ω →+* StrictHenselization R Ω :=
  letI : Algebra A (StrictHenselization R Ω) :=
    ((algebraMap R (StrictHenselization R Ω)).comp (algebraMap A R)).toAlgebra
  pointedDesc (StrictHenselization R Ω) toK (fun _ ht => isUnit_of_toK_ne_zero ht)
    (exists_pointed_toLocalization (R := R) Ω)

/-- The comparison map `R^{sh} → A^{sh}`. -/
def strictFromLocalization : StrictHenselization R Ω →+* StrictHenselization A Ω :=
  letI : Algebra R (StrictHenselization A Ω) := (strictLocMap S Ω).toAlgebra
  pointedDesc (StrictHenselization A Ω) toK (fun _ ht => isUnit_of_toK_ne_zero ht)
    (exists_pointed_strictLocMap S Ω)

lemma toK_strictToLocalization (x : StrictHenselization A Ω) :
    toK (strictToLocalization (R := R) Ω x) = toK x :=
  letI : Algebra A (StrictHenselization R Ω) :=
    ((algebraMap R (StrictHenselization R Ω)).comp (algebraMap A R)).toAlgebra
  pointedDesc_point _ _ _ _ x

lemma strictToLocalization_algebraMap (a : A) :
    strictToLocalization (R := R) Ω (algebraMap A (StrictHenselization A Ω) a) =
      algebraMap R (StrictHenselization R Ω) (algebraMap A R a) :=
  letI : Algebra A (StrictHenselization R Ω) :=
    ((algebraMap R (StrictHenselization R Ω)).comp (algebraMap A R)).toAlgebra
  pointedDesc_algebraMap _ _ _ _ a

lemma toK_strictFromLocalization (y : StrictHenselization R Ω) :
    toK (strictFromLocalization S Ω y) = toK y :=
  letI : Algebra R (StrictHenselization A Ω) := (strictLocMap S Ω).toAlgebra
  pointedDesc_point _ _ _ _ y

lemma strictFromLocalization_algebraMap (r : R) :
    strictFromLocalization S Ω (algebraMap R (StrictHenselization R Ω) r) = strictLocMap S Ω r :=
  letI : Algebra R (StrictHenselization A Ω) := (strictLocMap S Ω).toAlgebra
  pointedDesc_algebraMap _ _ _ _ r

lemma strictToLocalization_strictLocMap (r : R) :
    strictToLocalization (R := R) Ω (strictLocMap S Ω r) = algebraMap R (StrictHenselization R Ω) r := by
  have : ((strictToLocalization (R := R) Ω).comp (strictLocMap S Ω) : R →+* _) =
      algebraMap R (StrictHenselization R Ω) := by
    apply IsLocalization.ringHom_ext S
    ext a
    simp only [RingHom.comp_apply, strictLocMap_algebraMap, strictToLocalization_algebraMap]
  exact congrArg (fun f : R →+* _ => f r) this

lemma strictFromLocalization_comp_toLocalization :
    (strictFromLocalization S Ω).comp (strictToLocalization (R := R) Ω) = RingHom.id _ := by
  apply strictHenselization_ringHom_ext (A := A) toK (fun _ ht => isUnit_of_toK_ne_zero ht)
  · intro a
    simp only [RingHom.comp_apply, strictToLocalization_algebraMap,
      strictFromLocalization_algebraMap, strictLocMap_algebraMap]
  · intro a; rfl
  · intro x
    simp only [RingHom.comp_apply, toK_strictFromLocalization, toK_strictToLocalization]
  · intro x; rfl

lemma strictToLocalization_comp_fromLocalization :
    (strictToLocalization (R := R) Ω).comp (strictFromLocalization S Ω) = RingHom.id _ := by
  apply strictHenselization_ringHom_ext (A := R) toK (fun _ ht => isUnit_of_toK_ne_zero ht)
  · intro r
    simp only [RingHom.comp_apply, strictFromLocalization_algebraMap,
      strictToLocalization_strictLocMap]
  · intro r; rfl
  · intro y
    simp only [RingHom.comp_apply, toK_strictToLocalization, toK_strictFromLocalization]
  · intro y; rfl

/-- The strict henselization of `A` at a geometric point factoring through `R = S⁻¹A` is the
strict henselization of `R`: the colimit of the pointed étale neighbourhoods over `A` is the
colimit of those over `R`. -/
def strictLocalizationEquiv : StrictHenselization A Ω ≃+* StrictHenselization R Ω :=
  RingEquiv.ofRingHom (strictToLocalization (R := R) Ω) (strictFromLocalization S Ω)
    (strictToLocalization_comp_fromLocalization S Ω)
    (strictFromLocalization_comp_toLocalization S Ω)

@[simp] lemma strictLocalizationEquiv_apply (x : StrictHenselization A Ω) :
    strictLocalizationEquiv S Ω x = strictToLocalization (R := R) Ω x := rfl

@[simp] lemma strictLocalizationEquiv_symm_apply (y : StrictHenselization R Ω) :
    (strictLocalizationEquiv S Ω).symm y = strictFromLocalization S Ω y := rfl

/-- Compatibility with the maps from `A`. -/
lemma strictLocalizationEquiv_algebraMap (a : A) :
    strictLocalizationEquiv S Ω (algebraMap A (StrictHenselization A Ω) a) =
      algebraMap R (StrictHenselization R Ω) (algebraMap A R a) :=
  strictToLocalization_algebraMap (R := R) Ω a

/-- Compatibility with the maps from `R`. -/
lemma strictLocalizationEquiv_strictLocMap (r : R) :
    strictLocalizationEquiv S Ω (strictLocMap S Ω r) = algebraMap R (StrictHenselization R Ω) r :=
  strictToLocalization_strictLocMap S Ω r

/-- Compatibility with the geometric points. -/
lemma toK_strictLocalizationEquiv (x : StrictHenselization A Ω) :
    toK (strictLocalizationEquiv (R := R) S Ω x) = toK x :=
  toK_strictToLocalization (R := R) Ω x

end Localization

end ZInQ.Manuscript.RC.KatoSupport

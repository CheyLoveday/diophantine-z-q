import Mathlib

/-!
# Base change for locally constant functions on a compact space

For a commutative `A`-algebra `B`, an `A`-module `M` and a compact space `X`, the natural map
`B ⊗[A] LocallyConstant X M → LocallyConstant X (B ⊗[A] M)`, `b ⊗ f ↦ (x ↦ b ⊗ f x)`, is a
`B`-linear isomorphism. It is natural in `M` (postcomposition with `LocallyConstant.mapₗ`) and in
`X` (precomposition with `LocallyConstant.comapₗ`).

The proof factors every finite family of locally constant functions through a single locally
constant map `q : X → S` to a finite type, and compares with `TensorProduct.piRight`.
-/

namespace ZInQ.Contrib.MsAppEPerfect

open scoped TensorProduct
open TensorProduct

section Helpers

universe uA uB uX uM uS uT

variable (A : Type uA) [CommRing A] (B : Type uB) [CommRing B] [Algebra A B]
  {X : Type uX} [TopologicalSpace X]
  (M : Type uM) [AddCommGroup M] [Module A M]

/-- The `B`-action on `LocallyConstant X (B ⊗[A] M)` is compatible with the `A`-action. -/
theorem lcIsScalarTower : IsScalarTower A B (LocallyConstant X (B ⊗[A] M)) :=
  ⟨fun a b F => by ext x; simp [smul_assoc]⟩

attribute [local instance] lcIsScalarTower

/-- Precomposition with a locally constant map `q : X → S`, as an `A`-linear map
`(S → M) → LocallyConstant X M`. -/
def lcPrecomp {S : Type uS} (q : LocallyConstant X S) : (S → M) →ₗ[A] LocallyConstant X M where
  toFun h := q.map h
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp] theorem lcPrecomp_apply {S : Type uS} (q : LocallyConstant X S) (h : S → M) (x : X) :
    lcPrecomp A M q h x = h (q x) := rfl

theorem lcPrecomp_comp_funLeft {S : Type uS} {T : Type uT} (q : LocallyConstant X T)
    (g : T → S) :
    (lcPrecomp A M q).comp (LinearMap.funLeft A M g) = lcPrecomp A M (q.map g) :=
  LinearMap.ext fun _ => LocallyConstant.ext fun _ => rfl

variable (X) in
/-- The forward map `b ⊗ f ↦ (x ↦ b ⊗ f x)`. -/
noncomputable def lcForward : B ⊗[A] LocallyConstant X M →ₗ[B] LocallyConstant X (B ⊗[A] M) :=
  LinearMap.liftBaseChange B (LocallyConstant.mapₗ A (TensorProduct.mk A B M 1))

theorem lcForward_tmul (b : B) (f : LocallyConstant X M) (x : X) :
    lcForward A B X M (b ⊗ₜ f) x = b ⊗ₜ f x := by
  simp [lcForward, LinearMap.liftBaseChange_tmul, TensorProduct.smul_tmul']

theorem lcForward_baseChange {S : Type uS} [Fintype S] [DecidableEq S]
    (q : LocallyConstant X S) (t : B ⊗[A] (S → M)) :
    lcForward A B X M ((lcPrecomp A M q).baseChange B t) =
      lcPrecomp B (B ⊗[A] M) q (piRight A B B (fun _ : S => M) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul b h =>
    ext x
    simp [lcForward_tmul, piRight_apply]
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]

/-- The range factorization of a locally constant map. -/
def lcRange {Y : Type uS} (f : LocallyConstant X Y) : LocallyConstant X (Set.range f) :=
  ⟨Set.rangeFactorization f,
    IsLocallyConstant.desc _ Subtype.val f.isLocallyConstant Subtype.val_injective⟩

@[simp] theorem lcRange_val {Y : Type uS} (f : LocallyConstant X Y) (x : X) :
    ((lcRange f x : Set.range f) : Y) = f x := rfl

theorem lcRange_map_val {Y : Type uS} (f : LocallyConstant X Y) :
    (lcRange f).map Subtype.val = f :=
  LocallyConstant.ext fun _ => rfl

variable [CompactSpace X]

theorem exists_lcFactor (t : B ⊗[A] LocallyConstant X M) :
    ∃ (S : Type uM) (_ : Finite S) (q : LocallyConstant X S) (t' : B ⊗[A] (S → M)),
      t = (lcPrecomp A M q).baseChange B t' := by
  induction t using TensorProduct.inductionOn with
  | tmul b f =>
    refine ⟨Set.range f, f.range_finite.to_subtype, lcRange f, b ⊗ₜ Subtype.val, ?_⟩
    rw [LinearMap.baseChange_tmul]
    congr 1
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨S₁, hS₁, q₁, t₁', rfl⟩ := h₁
    obtain ⟨S₂, hS₂, q₂, t₂', rfl⟩ := h₂
    let q : LocallyConstant X (S₁ × S₂) :=
      ⟨fun x => (q₁ x, q₂ x), q₁.isLocallyConstant.prodMk q₂.isLocallyConstant⟩
    have e₁ : lcPrecomp A M q₁ = (lcPrecomp A M q).comp (LinearMap.funLeft A M Prod.fst) := by
      rw [lcPrecomp_comp_funLeft]; rfl
    have e₂ : lcPrecomp A M q₂ = (lcPrecomp A M q).comp (LinearMap.funLeft A M Prod.snd) := by
      rw [lcPrecomp_comp_funLeft]; rfl
    refine ⟨S₁ × S₂, inferInstance, q,
      (LinearMap.funLeft A M Prod.fst).baseChange B t₁' +
        (LinearMap.funLeft A M Prod.snd).baseChange B t₂', ?_⟩
    rw [map_add, e₁, e₂, LinearMap.baseChange_comp, LinearMap.baseChange_comp,
      LinearMap.comp_apply, LinearMap.comp_apply]


theorem lcForward_surjective : Function.Surjective (lcForward A B X M) := by
  intro F
  classical
  have : Fintype (Set.range F) := F.range_finite.fintype
  refine ⟨(lcPrecomp A M (lcRange F)).baseChange B
    ((piRight A B B (fun _ : Set.range F => M)).symm Subtype.val), ?_⟩
  rw [lcForward_baseChange, LinearEquiv.apply_symm_apply]
  ext x
  rfl

theorem lcForward_injective : Function.Injective (lcForward A B X M) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨S, hS, q, t', rfl⟩ := exists_lcFactor A B M t
  classical
  have : Fintype (Set.range q) := Fintype.ofFinite _
  have e : lcPrecomp A M q =
      (lcPrecomp A M (lcRange q)).comp (LinearMap.funLeft A M (Subtype.val : Set.range q → S)) := by
    rw [lcPrecomp_comp_funLeft, lcRange_map_val]
  rw [e, LinearMap.baseChange_comp, LinearMap.comp_apply] at ht ⊢
  set t'' := (LinearMap.funLeft A M (Subtype.val : Set.range q → S)).baseChange B t'
  rw [lcForward_baseChange] at ht
  have h0 : piRight A B B (fun _ : Set.range q => M) t'' = 0 := by
    funext s
    obtain ⟨x, hx⟩ := s.2
    have hs : lcRange q x = s := Subtype.ext hx
    have := congrArg (fun F : LocallyConstant X (B ⊗[A] M) => F x) ht
    simp only [lcPrecomp_apply, LocallyConstant.coe_zero, Pi.zero_apply, hs] at this
    simpa using this
  have : t'' = 0 := (piRight A B B (fun _ : Set.range q => M)).injective (by rw [h0, map_zero])
  rw [this, map_zero]

end Helpers

attribute [local instance] lcIsScalarTower

variable {A : Type*} [CommRing A] (B : Type*) [CommRing B] [Algebra A B]
  (X : Type*) [TopologicalSpace X] [CompactSpace X]
  (M : Type*) [AddCommGroup M] [Module A M]

/-- `B ⊗_A LC(X, M) ≃ LC(X, B ⊗_A M)`, `b ⊗ f ↦ (x ↦ b ⊗ f x)`. -/
noncomputable def locallyConstantBaseChange :
    B ⊗[A] LocallyConstant X M ≃ₗ[B] LocallyConstant X (B ⊗[A] M) :=
  LinearEquiv.ofBijective (lcForward A B X M)
    ⟨lcForward_injective A B M, lcForward_surjective A B M⟩

@[simp] theorem locallyConstantBaseChange_tmul (b : B) (f : LocallyConstant X M) (x : X) :
    locallyConstantBaseChange B X M (b ⊗ₜ[A] f) x = b ⊗ₜ f x :=
  lcForward_tmul A B M b f x

/-- Naturality in `M`: for an `A`-linear `φ : M → N`, the square with `LocallyConstant.map`
commutes. -/
theorem locallyConstantBaseChange_naturality {N : Type*} [AddCommGroup N] [Module A N]
    (φ : M →ₗ[A] N) (t : B ⊗[A] LocallyConstant X M) :
    locallyConstantBaseChange B X N
        (LinearMap.baseChange B ((LocallyConstant.mapₗ A φ)) t) =
      LocallyConstant.map (φ.baseChange B) (locallyConstantBaseChange B X M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul b f =>
    ext x
    simp
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, map_add]
    ext x
    simp

/-- Naturality in the space: for a continuous map `c : Y → X` of compact spaces, the base change
isomorphism commutes with `LocallyConstant.comap c`. -/
theorem locallyConstantBaseChange_comap {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (c : C(Y, X)) (t : B ⊗[A] LocallyConstant X M) :
    locallyConstantBaseChange B Y M
        (LinearMap.baseChange B (LocallyConstant.comapₗ A c) t) =
      LocallyConstant.comap c (locallyConstantBaseChange B X M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul b f =>
    ext y
    simp
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, map_add]
    ext y
    simp

end ZInQ.Contrib.MsAppEPerfect

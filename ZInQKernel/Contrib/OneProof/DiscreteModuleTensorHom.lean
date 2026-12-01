module

public import ZInQKernel.Contrib.OneProof.ProcyclicDiscreteCohomology
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Module.Projective

/-! # Tensor products and internal homs of discrete modules

For a topological group `G` and discrete `G`-modules `M`, `X`:

* `tensObj M X`: `M ⊗_ℤ X` with the diagonal action `g (m ⊗ x) = g m ⊗ g x`, and the
  functor `tensFunctor X = (− ⊗ X)`;
* `ihomObj X M` (for `X` finitely generated): `Hom_ℤ(X, M)` with `(g f)(x) = g f(g⁻¹ x)`, and
  the functor `ihomFunctor X = Hom(X, −)`;
* `dualObj X = Hom_ℤ(X, ℤ)` with the contragredient action;
* the adjunction `tensFunctor X ⊣ ihomFunctor X` (`tensIhomAdjunction`);
* for `X` finite free over `ℤ`: `− ⊗ X` preserves monomorphisms, so `Hom(X, −)` preserves
  injective objects; `Hom(X, −)` is exact; and `− ⊗ X ≅ Hom(X^∨, −)`
  (`tensIsoIhomDual`, from `dualTensorHomEquiv`).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre

namespace ZInQ.Contrib.DiscreteTensor

section Actions

variable {G : Type u} [Group G]

/-- The action of `g` as a `ℤ`-linear map. -/
abbrev rhoL (M : Action AddCommGrpCat.{u} G) (g : G) : M.V →ₗ[ℤ] M.V :=
  (M.ρ g).asHom.hom.toIntLinearMap

omit [Group G] in
lemma rhoL_apply {G : Type u} [Group G] (M : Action AddCommGrpCat.{u} G) (g : G) (x : M.V) :
    rhoL M g x = (M.ρ g).asHom.hom x := rfl

lemma rhoL_mul (M : Action AddCommGrpCat.{u} G) (a b : G) :
    rhoL M (a * b) = rhoL M a ∘ₗ rhoL M b := by
  ext x
  exact rho_mul_apply M a b x

lemma rhoL_one (M : Action AddCommGrpCat.{u} G) : rhoL M 1 = LinearMap.id := by
  ext x
  exact rho_one_apply M x

/-- `M ⊗_ℤ X` with the diagonal action. -/
def tensAction (M X : Action AddCommGrpCat.{u} G) : Action AddCommGrpCat.{u} G where
  V := AddCommGrpCat.of (M.V ⊗[ℤ] X.V)
  ρ :=
    { toFun := fun g => End.of (AddCommGrpCat.ofHom
        (TensorProduct.map (rhoL M g) (rhoL X g)).toAddMonoidHom)
      map_one' := by
        ext t
        change TensorProduct.map (rhoL M 1) (rhoL X 1) t = t
        rw [rhoL_one, rhoL_one, TensorProduct.map_id]
        rfl
      map_mul' := fun a b => by
        ext t
        change TensorProduct.map (rhoL M (a * b)) (rhoL X (a * b)) t =
          TensorProduct.map (rhoL M a) (rhoL X a) (TensorProduct.map (rhoL M b) (rhoL X b) t)
        rw [rhoL_mul, rhoL_mul, TensorProduct.map_comp]
        rfl }

lemma tensAction_ρ_apply (M X : Action AddCommGrpCat.{u} G) (g : G) (t : M.V ⊗[ℤ] X.V) :
    ((tensAction M X).ρ g).asHom.hom t = TensorProduct.map (rhoL M g) (rhoL X g) t := rfl

lemma tensAction_ρ_tmul (M X : Action AddCommGrpCat.{u} G) (g : G) (m : M.V) (x : X.V) :
    ((tensAction M X).ρ g).asHom.hom (m ⊗ₜ x) =
      (M.ρ g).asHom.hom m ⊗ₜ (X.ρ g).asHom.hom x := rfl

/-- An element of `Hom_ℤ(X, M)` (as an object of `AddCommGrpCat`) as a linear map. -/
abbrev ihomEv {X M : Action AddCommGrpCat.{u} G} (f : AddCommGrpCat.of (X.V →ₗ[ℤ] M.V)) :
    X.V →ₗ[ℤ] M.V := f

/-- An element of `X^∨` (as an object of `AddCommGrpCat`) as a linear form. -/
abbrev dualEv {X : Action AddCommGrpCat.{u} G} (φ : AddCommGrpCat.of (Module.Dual ℤ X.V)) :
    Module.Dual ℤ X.V := φ

/-- The conjugation action on `ℤ`-linear maps. -/
def conjHom (X M : Action AddCommGrpCat.{u} G) (g : G) :
    (X.V →ₗ[ℤ] M.V) →+ (X.V →ₗ[ℤ] M.V) where
  toFun f := rhoL M g ∘ₗ f ∘ₗ rhoL X g⁻¹
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

/-- `Hom_ℤ(X, M)` with the action `(g f)(x) = g f(g⁻¹ x)`. -/
def ihomAction (X M : Action AddCommGrpCat.{u} G) : Action AddCommGrpCat.{u} G where
  V := AddCommGrpCat.of (X.V →ₗ[ℤ] M.V)
  ρ :=
    { toFun := fun g => End.of (AddCommGrpCat.ofHom (conjHom X M g))
      map_one' := by
        ext f x
        change (M.ρ 1).asHom.hom (f ((X.ρ 1⁻¹).asHom.hom x)) = f x
        rw [inv_one, rho_one_apply, rho_one_apply]
      map_mul' := fun a b => by
        ext f x
        change (M.ρ (a * b)).asHom.hom (f ((X.ρ (a * b)⁻¹).asHom.hom x)) =
          (M.ρ a).asHom.hom ((M.ρ b).asHom.hom (f ((X.ρ b⁻¹).asHom.hom ((X.ρ a⁻¹).asHom.hom x))))
        rw [mul_inv_rev, rho_mul_apply, rho_mul_apply] }

lemma ihomAction_ρ_apply (X M : Action AddCommGrpCat.{u} G) (g : G) (f : X.V →ₗ[ℤ] M.V)
    (x : X.V) : ihomEv (((ihomAction X M).ρ g).asHom.hom f) x =
      (M.ρ g).asHom.hom (f ((X.ρ g⁻¹).asHom.hom x)) := rfl

/-- The contragredient action on `Hom_ℤ(X, ℤ)`. -/
def dualHom (X : Action AddCommGrpCat.{u} G) (g : G) :
    Module.Dual ℤ X.V →+ Module.Dual ℤ X.V where
  toFun φ := φ ∘ₗ rhoL X g⁻¹
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `X^∨ = Hom_ℤ(X, ℤ)` with `(g φ)(x) = φ(g⁻¹ x)`. -/
def dualAction (X : Action AddCommGrpCat.{u} G) : Action AddCommGrpCat.{u} G where
  V := AddCommGrpCat.of (Module.Dual ℤ X.V)
  ρ :=
    { toFun := fun g => End.of (AddCommGrpCat.ofHom (dualHom X g))
      map_one' := by
        ext φ x
        change φ ((X.ρ 1⁻¹).asHom.hom x) = φ x
        rw [inv_one, rho_one_apply]
      map_mul' := fun a b => by
        ext φ x
        change φ ((X.ρ (a * b)⁻¹).asHom.hom x) = φ ((X.ρ b⁻¹).asHom.hom ((X.ρ a⁻¹).asHom.hom x))
        rw [mul_inv_rev, rho_mul_apply] }

lemma dualAction_ρ_apply (X : Action AddCommGrpCat.{u} G) (g : G) (φ : Module.Dual ℤ X.V)
    (x : X.V) : dualEv (((dualAction X).ρ g).asHom.hom φ) x = φ ((X.ρ g⁻¹).asHom.hom x) := rfl

end Actions

section Discrete

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma isOpen_stab_of_exists {M : Action AddCommGrpCat.{u} G} (x : M.V)
    (h : ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ g ∈ H, (M.ρ g).asHom.hom x = x) :
    IsOpen {g : G | (M.ρ g).asHom.hom x = x} := by
  obtain ⟨H, hH, hx⟩ := h
  exact isOpen_stab_of_le hH (fun g hg => hx g hg)

omit [IsTopologicalGroup G] in
lemma exists_open_inf {H₁ H₂ : Subgroup G} (h₁ : IsOpen (H₁ : Set G)) (h₂ : IsOpen (H₂ : Set G)) :
    IsOpen ((H₁ ⊓ H₂ : Subgroup G) : Set G) := by
  rw [Subgroup.coe_inf]
  exact h₁.inter h₂

lemma tensAction_isDiscrete (M X : DiscMod G) : IsDiscreteAction G (tensAction M.obj X.obj) := by
  intro t
  apply isOpen_stab_of_exists
  have key : ∀ t : M.obj.V ⊗[ℤ] X.obj.V, ∃ H : Subgroup G, IsOpen (H : Set G) ∧
      ∀ g ∈ H, TensorProduct.map (rhoL M.obj g) (rhoL X.obj g) t = t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul m x =>
      refine ⟨stabSubgroup M.obj m ⊓ stabSubgroup X.obj x,
        exists_open_inf (M.isOpen_stab m) (X.isOpen_stab x), fun g hg => ?_⟩
      rw [TensorProduct.map_tmul]
      change (M.obj.ρ g).asHom.hom m ⊗ₜ (X.obj.ρ g).asHom.hom x = m ⊗ₜ x
      rw [show (M.obj.ρ g).asHom.hom m = m from hg.1, show (X.obj.ρ g).asHom.hom x = x from hg.2]
    | add a b ha hb =>
      obtain ⟨H₁, h₁, ha⟩ := ha
      obtain ⟨H₂, h₂, hb⟩ := hb
      exact ⟨H₁ ⊓ H₂, exists_open_inf h₁ h₂, fun g hg => by
        rw [map_add, ha g hg.1, hb g hg.2]⟩
  exact key t

/-- `M ⊗_ℤ X` as a discrete module. -/
def tensObj (M X : DiscMod G) : DiscMod G := DiscMod.mk _ (tensAction_isDiscrete M X)

omit [IsTopologicalGroup G] in
/-- An open subgroup fixing finitely many elements. -/
lemma exists_open_fix_finset {X M : DiscMod G} (s : Finset X.obj.V) (f : X.obj.V → M.obj.V) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ g ∈ H, ∀ x ∈ s,
      (X.obj.ρ g).asHom.hom x = x ∧ (M.obj.ρ g).asHom.hom (f x) = f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, isOpen_univ, fun g _ x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert y s hy ih =>
    obtain ⟨H, hH, hs⟩ := ih
    refine ⟨H ⊓ (stabSubgroup X.obj y ⊓ stabSubgroup M.obj (f y)),
      exists_open_inf hH (exists_open_inf (X.isOpen_stab y) (M.isOpen_stab (f y))),
      fun g hg x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨hg.2.1, hg.2.2⟩
    · exact hs g hg.1 x hx

lemma ihomAction_isDiscrete (X M : DiscMod G) [hX : Module.Finite ℤ X.obj.V] :
    IsDiscreteAction G (ihomAction X.obj M.obj) := by
  intro f₀
  let f : X.obj.V →ₗ[ℤ] M.obj.V := f₀
  obtain ⟨s, hs⟩ := hX.fg_top
  obtain ⟨H, hH, hfix⟩ := exists_open_fix_finset (M := M) s f
  refine isOpen_stab_of_exists _ ⟨H, hH, fun g hg => ?_⟩
  change conjHom X.obj M.obj g f = f
  refine LinearMap.ext_on hs (fun x hx => ?_)
  change (M.obj.ρ g).asHom.hom (f ((X.obj.ρ g⁻¹).asHom.hom x)) = f x
  rw [(hfix g⁻¹ (H.inv_mem hg) x hx).1, (hfix g hg x hx).2]

/-- `Hom_ℤ(X, M)` as a discrete module (`X` finitely generated). -/
def ihomObj (X M : DiscMod G) [Module.Finite ℤ X.obj.V] : DiscMod G :=
  DiscMod.mk _ (ihomAction_isDiscrete X M)

lemma dualAction_isDiscrete (X : DiscMod G) [hX : Module.Finite ℤ X.obj.V] :
    IsDiscreteAction G (dualAction X.obj) := by
  intro φ₀
  let φ : Module.Dual ℤ X.obj.V := φ₀
  obtain ⟨s, hs⟩ := hX.fg_top
  obtain ⟨H, hH, hfix⟩ := exists_open_fix_finset (M := X) s id
  refine isOpen_stab_of_exists _ ⟨H, hH, fun g hg => ?_⟩
  change dualHom X.obj g φ = φ
  refine LinearMap.ext_on hs (fun x hx => ?_)
  change φ ((X.obj.ρ g⁻¹).asHom.hom x) = φ x
  rw [(hfix g⁻¹ (H.inv_mem hg) x hx).1]

/-- `X^∨ = Hom_ℤ(X, ℤ)` as a discrete module (`X` finitely generated). -/
def dualObj (X : DiscMod G) [Module.Finite ℤ X.obj.V] : DiscMod G :=
  DiscMod.mk _ (dualAction_isDiscrete X)

end Discrete

section Ext

variable {G : Type u} [Group G]

lemma ihom_ext {X M : Action AddCommGrpCat.{u} G} {f g : AddCommGrpCat.of (X.V →ₗ[ℤ] M.V)}
    (h : ∀ x, ihomEv f x = ihomEv g x) : f = g :=
  LinearMap.ext h

lemma dual_ext {X : Action AddCommGrpCat.{u} G} {φ ψ : AddCommGrpCat.of (Module.Dual ℤ X.V)}
    (h : ∀ x, dualEv φ x = dualEv ψ x) : φ = ψ :=
  LinearMap.ext h

/-- Morphisms out of a tensor product agree if they agree on pure tensors. -/
lemma tens_hom_ext {A B : Type u} [AddCommGroup A] [AddCommGroup B] {C : AddCommGrpCat.{u}}
    {f g : AddCommGrpCat.of (A ⊗[ℤ] B) ⟶ C} (h : ∀ a b, f.hom (a ⊗ₜ b) = g.hom (a ⊗ₜ b)) :
    f = g := by
  have hl : (f.hom.toIntLinearMap : A ⊗[ℤ] B →ₗ[ℤ] C) = g.hom.toIntLinearMap :=
    TensorProduct.ext' h
  ext t
  exact LinearMap.congr_fun hl t

end Ext

section Functors

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Morphisms out of `M ⊗ X` agree if they agree on pure tensors. -/
lemma tensObj_hom_ext {M X N : DiscMod G} {f g : tensObj M X ⟶ N}
    (h : ∀ m x, f.hom.hom.hom (m ⊗ₜ x) = g.hom.hom.hom (m ⊗ₜ x)) : f = g := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  exact tens_hom_ext (A := M.obj.V) (B := X.obj.V) h

/-- The map `f ⊗ X`. -/
def tensMap {M N : DiscMod G} (f : M ⟶ N) (X : DiscMod G) : tensObj M X ⟶ tensObj N X :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (f.hom.hom.hom.toIntLinearMap.rTensor X.obj.V).toAddMonoidHom
      comm := fun g => tens_hom_ext (A := M.obj.V) (B := X.obj.V) (fun m x => by
        change f.hom.hom.hom ((M.obj.ρ g).asHom.hom m) ⊗ₜ (X.obj.ρ g).asHom.hom x =
          (N.obj.ρ g).asHom.hom (f.hom.hom.hom m) ⊗ₜ (X.obj.ρ g).asHom.hom x
        rw [hom_ρ_apply f.hom g m]) }

lemma tensMap_tmul {M N : DiscMod G} (f : M ⟶ N) (X : DiscMod G) (m : M.obj.V) (x : X.obj.V) :
    (tensMap f X).hom.hom.hom (m ⊗ₜ x) = f.hom.hom.hom m ⊗ₜ x := rfl

/-- The functor `− ⊗_ℤ X`. -/
def tensFunctor (X : DiscMod G) : DiscMod G ⥤ DiscMod G where
  obj M := tensObj M X
  map f := tensMap f X
  map_id _ := tensObj_hom_ext (fun _ _ => rfl)
  map_comp _ _ := tensObj_hom_ext (fun _ _ => rfl)

instance tensFunctor_additive (X : DiscMod G) : (tensFunctor X).Additive where
  map_add {M N f g} := tensObj_hom_ext (fun m x => by
    change (f + g).hom.hom.hom m ⊗ₜ x = f.hom.hom.hom m ⊗ₜ x + g.hom.hom.hom m ⊗ₜ x
    rw [DiscMod.add_apply, TensorProduct.add_tmul])

variable (X : DiscMod G) [Module.Finite ℤ X.obj.V]

/-- The map `Hom(X, f)`. -/
def ihomMap {M N : DiscMod G} (f : M ⟶ N) : ihomObj X M ⟶ ihomObj X N :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom
        (LinearMap.toAddMonoidHom (LinearMap.llcomp ℤ X.obj.V M.obj.V N.obj.V
          f.hom.hom.hom.toIntLinearMap))
      comm := fun g => by
        ext φ
        apply ihom_ext
        intro x
        change f.hom.hom.hom ((M.obj.ρ g).asHom.hom (ihomEv φ ((X.obj.ρ g⁻¹).asHom.hom x))) =
          (N.obj.ρ g).asHom.hom (f.hom.hom.hom (ihomEv φ ((X.obj.ρ g⁻¹).asHom.hom x)))
        exact hom_ρ_apply f.hom g _ }

lemma ihomMap_apply {M N : DiscMod G} (f : M ⟶ N) (φ : (ihomObj X M).obj.V) (x : X.obj.V) :
    ihomEv ((ihomMap X f).hom.hom.hom φ) x = f.hom.hom.hom (ihomEv φ x) := rfl

/-- The functor `Hom_ℤ(X, −)`. -/
def ihomFunctor : DiscMod G ⥤ DiscMod G where
  obj M := ihomObj X M
  map f := ihomMap X f
  map_id M := by
    apply DiscMod.hom_ext
    intro φ
    exact ihom_ext (fun x => rfl)
  map_comp f g := by
    apply DiscMod.hom_ext
    intro φ
    exact ihom_ext (fun x => rfl)

instance ihomFunctor_additive : (ihomFunctor X).Additive where
  map_add {M N f g} := by
    apply DiscMod.hom_ext
    intro φ
    exact ihom_ext (fun x => rfl)

end Functors

section Adjunction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (X : DiscMod G) [Module.Finite ℤ X.obj.V]

/-- The curried map of a morphism out of a tensor product. -/
def curryHom {A B : DiscMod G} (f : tensObj A X ⟶ B) : A ⟶ ihomObj X B :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom
        (TensorProduct.curry (f.hom.hom.hom.toIntLinearMap :
          A.obj.V ⊗[ℤ] X.obj.V →ₗ[ℤ] B.obj.V)).toAddMonoidHom
      comm := fun g => by
        ext a
        apply ihom_ext
        intro x
        change f.hom.hom.hom ((A.obj.ρ g).asHom.hom a ⊗ₜ x) =
          (B.obj.ρ g).asHom.hom (f.hom.hom.hom (a ⊗ₜ (X.obj.ρ g⁻¹).asHom.hom x))
        refine Eq.trans ?_ (hom_ρ_apply f.hom g (a ⊗ₜ (X.obj.ρ g⁻¹).asHom.hom x))
        change f.hom.hom.hom ((A.obj.ρ g).asHom.hom a ⊗ₜ x) =
          f.hom.hom.hom ((A.obj.ρ g).asHom.hom a ⊗ₜ
            (X.obj.ρ g).asHom.hom ((X.obj.ρ g⁻¹).asHom.hom x))
        rw [← rho_mul_apply, mul_inv_cancel, rho_one_apply] }

lemma curryHom_apply {A B : DiscMod G} (f : tensObj A X ⟶ B) (a : A.obj.V) (x : X.obj.V) :
    ihomEv ((curryHom X f).hom.hom.hom a) x = f.hom.hom.hom (a ⊗ₜ x) := rfl

/-- The uncurried map of a morphism into an internal hom. -/
def uncurryHom {A B : DiscMod G} (h : A ⟶ ihomObj X B) : tensObj A X ⟶ B :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom
        (TensorProduct.lift
          (h.hom.hom.hom.toIntLinearMap : A.obj.V →ₗ[ℤ] X.obj.V →ₗ[ℤ] B.obj.V)).toAddMonoidHom
      comm := fun g => tens_hom_ext (A := A.obj.V) (B := X.obj.V) (fun a x => by
        refine (TensorProduct.lift.tmul _ _).trans ?_
        refine Eq.trans ?_ (congrArg (B.obj.ρ g).asHom.hom (TensorProduct.lift.tmul _ _).symm)
        change ihomEv (h.hom.hom.hom ((A.obj.ρ g).asHom.hom a)) ((X.obj.ρ g).asHom.hom x) =
          (B.obj.ρ g).asHom.hom (ihomEv (h.hom.hom.hom a) x)
        rw [hom_ρ_apply h.hom g a]
        change (B.obj.ρ g).asHom.hom (ihomEv (h.hom.hom.hom a)
          ((X.obj.ρ g⁻¹).asHom.hom ((X.obj.ρ g).asHom.hom x))) = _
        rw [← rho_mul_apply, inv_mul_cancel, rho_one_apply]) }

lemma uncurryHom_tmul {A B : DiscMod G} (h : A ⟶ ihomObj X B) (a : A.obj.V) (x : X.obj.V) :
    (uncurryHom X h).hom.hom.hom (a ⊗ₜ x) = ihomEv (h.hom.hom.hom a) x :=
  TensorProduct.lift.tmul _ _

/-- **`− ⊗ X ⊣ Hom(X, −)`** on discrete modules. -/
def tensIhomAdjunction : tensFunctor X ⊣ ihomFunctor X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B =>
        { toFun := fun f => curryHom X f
          invFun := fun h => uncurryHom X h
          left_inv := fun f => tensObj_hom_ext (fun a x => uncurryHom_tmul X _ a x)
          right_inv := fun h => by
            apply DiscMod.hom_ext
            intro a
            exact ihom_ext (fun x => uncurryHom_tmul X h a x) }
      homEquiv_naturality_left_symm := fun {A A' B} f g => tensObj_hom_ext (fun a x =>
        (uncurryHom_tmul X _ a x).trans (uncurryHom_tmul X g _ x).symm)
      homEquiv_naturality_right := fun {A B B'} f g => by
        apply DiscMod.hom_ext
        intro a
        exact ihom_ext (fun x => rfl) }

end Adjunction

section Free

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (X : DiscMod G) [Module.Free ℤ X.obj.V] [Module.Finite ℤ X.obj.V]

omit [IsTopologicalGroup G] [Module.Free ℤ X.obj.V] [Module.Finite ℤ X.obj.V] in
lemma discMod_injective_of_mono' {M N : DiscMod G} (f : M ⟶ N) [Mono f] :
    Function.Injective f.hom.hom.hom :=
  injective_of_mono ((DiscMod.ι G).map f)

instance tensFunctor_preservesMonomorphisms : (tensFunctor X).PreservesMonomorphisms where
  preserves {M N} f _ := by
    have hinj : Function.Injective (f.hom.hom.hom.toIntLinearMap.rTensor X.obj.V) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (discMod_injective_of_mono' f)
    have : Mono ((DiscMod.ι G).map ((tensFunctor X).map f)) := mono_of_injective _ hinj
    exact (DiscMod.ι G).mono_of_mono_map this

instance ihomFunctor_preservesInjectiveObjects : (ihomFunctor X).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (tensIhomAdjunction X)

/-- **`Hom(X, −)` takes injective discrete modules to injective ones** (`X` finite free). -/
theorem ihomFunctor_injective (J : DiscMod G) (hJ : Injective J) :
    Injective ((ihomFunctor X).obj J) :=
  Functor.PreservesInjectiveObjects.injective_obj hJ

instance ihomFunctor_isRightAdjoint : (ihomFunctor X).IsRightAdjoint :=
  (tensIhomAdjunction X).isRightAdjoint

instance ihomFunctor_preservesFiniteLimits : PreservesFiniteLimits (ihomFunctor X) :=
  have := (tensIhomAdjunction X).rightAdjoint_preservesLimits.{0, 0}
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _

instance ihomFunctor_preservesEpimorphisms : (ihomFunctor X).PreservesEpimorphisms where
  preserves {M N} f _ := by
    have hsurj := ZInQ.Contrib.ProcyclicCohomology.discMod_surjective_of_epi f
    have hs : Function.Surjective (((ihomFunctor X).map f).hom.hom.hom) := by
      intro ψ
      obtain ⟨φ, hφ⟩ := Module.projective_lifting_property f.hom.hom.hom.toIntLinearMap ψ hsurj
      exact ⟨φ, hφ⟩
    have : Epi ((DiscMod.ι G ⋙ Action.forget _ G).map ((ihomFunctor X).map f)) :=
      (AddCommGrpCat.epi_iff_surjective _).2 hs
    exact (DiscMod.ι G ⋙ Action.forget _ G).epi_of_epi_map this

instance ihomFunctor_preservesHomology : (ihomFunctor X).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- **`Hom(X, −)` is exact** (`X` finite free). -/
instance ihomFunctor_preservesFiniteColimits : PreservesFiniteColimits (ihomFunctor X) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- The linear isomorphism `M ⊗ X ≅ Hom(X^∨, M)`, `m ⊗ x ↦ (φ ↦ φ(x) m)`. -/
def tensDualEquiv (M : DiscMod G) :
    (M.obj.V ⊗[ℤ] X.obj.V) ≃ₗ[ℤ] (Module.Dual ℤ X.obj.V →ₗ[ℤ] M.obj.V) :=
  TensorProduct.comm ℤ M.obj.V X.obj.V ≪≫ₗ
    LinearEquiv.rTensor M.obj.V (Module.evalEquiv ℤ X.obj.V) ≪≫ₗ
    dualTensorHomEquiv ℤ (Module.Dual ℤ X.obj.V) M.obj.V

omit [IsTopologicalGroup G] in
lemma tensDualEquiv_tmul (M : DiscMod G) (m : M.obj.V) (x : X.obj.V)
    (φ : Module.Dual ℤ X.obj.V) : tensDualEquiv X M (m ⊗ₜ x) φ = φ x • m := rfl

instance dualObj_free : Module.Free ℤ (dualObj X).obj.V :=
  inferInstanceAs (Module.Free ℤ (Module.Dual ℤ X.obj.V))

instance dualObj_finite : Module.Finite ℤ (dualObj X).obj.V :=
  inferInstanceAs (Module.Finite ℤ (Module.Dual ℤ X.obj.V))

/-- The comparison `M ⊗ X ⟶ Hom(X^∨, M)`. -/
def tensToIhomDual (M : DiscMod G) : tensObj M X ⟶ ihomObj (dualObj X) M :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (tensDualEquiv X M).toLinearMap.toAddMonoidHom
      comm := fun g => tens_hom_ext (A := M.obj.V) (B := X.obj.V) (fun m x => by
        apply ihom_ext
        intro φ
        change tensDualEquiv X M ((M.obj.ρ g).asHom.hom m ⊗ₜ (X.obj.ρ g).asHom.hom x) (dualEv φ) =
          (M.obj.ρ g).asHom.hom (tensDualEquiv X M (m ⊗ₜ x) (dualHom X.obj g⁻¹ (dualEv φ)))
        rw [tensDualEquiv_tmul, tensDualEquiv_tmul, map_zsmul]
        change dualEv φ ((X.obj.ρ g).asHom.hom x) • (M.obj.ρ g).asHom.hom m =
          dualEv φ ((X.obj.ρ g⁻¹⁻¹).asHom.hom x) • (M.obj.ρ g).asHom.hom m
        rw [inv_inv]) }

/-- The underlying isomorphism of groups. -/
def tensDualIsoV (M : DiscMod G) : (tensObj M X).obj.V ≅ (ihomObj (dualObj X) M).obj.V where
  hom := AddCommGrpCat.ofHom (tensDualEquiv X M).toLinearMap.toAddMonoidHom
  inv := AddCommGrpCat.ofHom (tensDualEquiv X M).symm.toLinearMap.toAddMonoidHom
  hom_inv_id := by
    ext t
    exact (tensDualEquiv X M).symm_apply_apply t
  inv_hom_id := by
    ext ψ
    exact (tensDualEquiv X M).apply_symm_apply ψ

/-- **`M ⊗ X ≅ Hom(X^∨, M)`** as discrete modules. -/
def tensIsoIhomDualApp (M : DiscMod G) : tensObj M X ≅ ihomObj (dualObj X) M :=
  ObjectProperty.isoMk _ (Action.mkIso (M := (tensObj M X).obj)
    (N := (ihomObj (dualObj X) M).obj) (tensDualIsoV X M)
    (fun g => (tensToIhomDual X M).hom.comm g))

lemma tensIsoIhomDualApp_hom (M : DiscMod G) :
    (tensIsoIhomDualApp X M).hom = tensToIhomDual X M := rfl

/-- **`− ⊗ X ≅ Hom(X^∨, −)`** for `X` finite free over `ℤ`. -/
def tensIsoIhomDual : tensFunctor X ≅ ihomFunctor (dualObj X) :=
  NatIso.ofComponents (fun M => tensIsoIhomDualApp X M)
    (fun {M N} f => tensObj_hom_ext (fun m x => by
      apply ihom_ext
      intro φ
      change tensDualEquiv X N (f.hom.hom.hom m ⊗ₜ x) (dualEv φ) =
        f.hom.hom.hom (tensDualEquiv X M (m ⊗ₜ x) (dualEv φ))
      rw [tensDualEquiv_tmul, tensDualEquiv_tmul, map_zsmul]))

end Free

end ZInQ.Contrib.DiscreteTensor

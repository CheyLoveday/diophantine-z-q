module

public import ZInQKernel.Contrib.OneProof.IwasawaLimitExact
public import ZInQKernel.Contrib.OneProof.IwasawaLimitFlat
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Lane L3, edition 3: `Λ`-linear inverse limits of induced coefficient systems

Setting.
* Rings `O n` with transitions `ρ n : O (n + 1) →+* O n` (for the manuscript, the group rings
  `ℤ/2ⁿ[Γ_n]`); `Λ = lim O n` is `seqRingLim ρ`, the subring of compatible sequences, with
  projections `seqRingLimProj ρ n : Λ →+* O n`.
* A preadditive category `C` (étale sheaves), objects `X n` with transitions
  `τ n : X (n + 1) ⟶ X n`, and actions `act n : O n →+* End (X n)` compatible with the
  transitions (`IsCompatAction`: `(act (n+1) r).asHom ≫ τ n = τ n ≫ (act n (ρ n r)).asHom`).
* Additive functors `H : C ⥤ AddCommGrpCat` (cohomology functors).

Then `Λ` acts on every `H (X n)` through `O n` (`lamObj`), the maps `H (τ n)` are `Λ`-linear
(`lamTrans`), and a natural transformation `η : H₁ ⟶ H₂` gives `Λ`-linear maps of systems
(`lamMap`, `lamMap_isSeqHom`). The inverse limits `seqLim (lamTrans …)` are `Λ`-modules, and:

Morphism forms: `lamTransHom`, `lamMapHom`.

* `lam_lim_exact`: if `H₁ (X n) → H₂ (X n) → H₃ (X n)` is exact for every `n` and every
  `H₁ (X n)` is finite, the `Λ`-linear limit sequence is exact.
* `lam_lim_exact_baseChange`: the same after base change along a flat `Λ`-algebra `R`, e.g.
  `R = (Λ[1/2])_𝔭` (`flat_atPrime_away`).
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct

namespace ZInQ.Manuscript.RC.IwasawaLimit

universe u v w

section RingLim

variable {O : ℕ → Type u} [∀ n, CommRing (O n)] (ρ : ∀ n, O (n + 1) →+* O n)

/-- `Λ = lim O n`: the subring of compatible sequences. -/
def seqRingLim : Subring (∀ n, O n) where
  carrier := {x | ∀ n, ρ n (x (n + 1)) = x n}
  mul_mem' {a b} ha hb n := by
    have ha' : ∀ n, ρ n (a (n + 1)) = a n := ha
    have hb' : ∀ n, ρ n (b (n + 1)) = b n := hb
    simp only [Pi.mul_apply, map_mul, ha' n, hb' n]
  one_mem' n := by simp only [Pi.one_apply, map_one]
  add_mem' {a b} ha hb n := by
    have ha' : ∀ n, ρ n (a (n + 1)) = a n := ha
    have hb' : ∀ n, ρ n (b (n + 1)) = b n := hb
    simp only [Pi.add_apply, map_add, ha' n, hb' n]
  zero_mem' n := by simp only [Pi.zero_apply, map_zero]
  neg_mem' {a} ha n := by
    have ha' : ∀ n, ρ n (a (n + 1)) = a n := ha
    simp only [Pi.neg_apply, map_neg, ha' n]

/-- The projection `Λ → O n`. -/
def seqRingLimProj (n : ℕ) : seqRingLim ρ →+* O n :=
  (Pi.evalRingHom O n).comp (seqRingLim ρ).subtype

theorem seqRingLimProj_compat (n : ℕ) (l : seqRingLim ρ) :
    ρ n (seqRingLimProj ρ (n + 1) l) = seqRingLimProj ρ n l :=
  l.2 n

end RingLim

section Additive

variable {C : Type*} [Category.{w} C] [Preadditive C]

/-- An additive functor to abelian groups turns endomorphisms into additive endomorphisms. -/
def endToAddMonoidEnd (H : C ⥤ AddCommGrpCat.{v}) [H.Additive] (Y : C) :
    End Y →+* AddMonoid.End (H.obj Y) where
  toFun f := (H.map f.asHom).hom
  map_one' := by
    rw [End.one_asHom, H.map_id]
    rfl
  map_mul' f g := by
    rw [End.mul_asHom, H.map_comp]
    rfl
  map_zero' := by
    have h0 : (0 : End Y).asHom = 0 := rfl
    rw [h0, H.map_zero]
    rfl
  map_add' f g := by
    have hfg : (f + g).asHom = f.asHom + g.asHom := rfl
    rw [hfg, H.map_add]
    rfl

theorem endToAddMonoidEnd_apply (H : C ⥤ AddCommGrpCat.{v}) [H.Additive] (Y : C) (f : End Y)
    (y : H.obj Y) : endToAddMonoidEnd H Y f y = (H.map f.asHom).hom y :=
  rfl

end Additive

section Systems

variable {O : ℕ → Type u} [∀ n, CommRing (O n)] (ρ : ∀ n, O (n + 1) →+* O n)
  {C : Type*} [Category.{w} C] [Preadditive C]
  (X : ℕ → C) (τ : ∀ n, X (n + 1) ⟶ X n) (act : ∀ n, O n →+* End (X n))

/-- The actions commute with the transitions. -/
def IsCompatAction : Prop :=
  ∀ n (r : O (n + 1)), (act (n + 1) r).asHom ≫ τ n = τ n ≫ (act n (ρ n r)).asHom

/-- `Λ` acting on `X n` through `O n`. -/
def lamAct (n : ℕ) : seqRingLim ρ →+* End (X n) :=
  (act n).comp (seqRingLimProj ρ n)

variable (H : C ⥤ AddCommGrpCat.{v}) [H.Additive]

/-- `H (X n)` as a `Λ`-module. -/
def lamObj (n : ℕ) : ModuleCat.{v} (seqRingLim ρ) :=
  @ModuleCat.of (seqRingLim ρ) _ (H.obj (X n)) _
    (Module.compHom (H.obj (X n)) ((endToAddMonoidEnd H (X n)).comp (lamAct ρ X act n)))

theorem lamObj_smul (n : ℕ) (l : seqRingLim ρ) (y : lamObj ρ X act H n) :
    l • y = (H.map (act n (seqRingLimProj ρ n l)).asHom).hom y :=
  rfl

variable {ρ X τ act}

/-- The transition maps `H (τ n)` are `Λ`-linear. -/
def lamTrans (hc : IsCompatAction ρ X τ act) (n : ℕ) :
    lamObj ρ X act H (n + 1) →ₗ[seqRingLim ρ] lamObj ρ X act H n where
  toFun y := (H.map (τ n)).hom y
  map_add' y y' := map_add (H.map (τ n)).hom y y'
  map_smul' l y := by
    change (H.map (τ n)).hom
        ((H.map (act (n + 1) (seqRingLimProj ρ (n + 1) l)).asHom).hom y) =
      (H.map (act n (seqRingLimProj ρ n l)).asHom).hom ((H.map (τ n)).hom y)
    rw [← seqRingLimProj_compat ρ n l]
    have h := congrArg (fun φ => (H.map φ).hom y) (hc n (seqRingLimProj ρ (n + 1) l))
    simp only [H.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp] at h
    exact h

theorem lamTrans_apply (hc : IsCompatAction ρ X τ act) (n : ℕ)
    (y : lamObj ρ X act H (n + 1)) : lamTrans H hc n y = (H.map (τ n)).hom y :=
  rfl

variable {H} {H' : C ⥤ AddCommGrpCat.{v}} [H'.Additive]

/-- A natural transformation gives `Λ`-linear maps. -/
def lamMap (η : H ⟶ H') (n : ℕ) :
    lamObj ρ X act H n →ₗ[seqRingLim ρ] lamObj ρ X act H' n where
  toFun y := (η.app (X n)).hom y
  map_add' y y' := map_add (η.app (X n)).hom y y'
  map_smul' l y := by
    change (η.app (X n)).hom ((H.map (act n (seqRingLimProj ρ n l)).asHom).hom y) =
      (H'.map (act n (seqRingLimProj ρ n l)).asHom).hom ((η.app (X n)).hom y)
    have h := congrArg (fun φ => φ.hom y) (η.naturality (act n (seqRingLimProj ρ n l)).asHom)
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp] at h
    exact h

theorem lamMap_apply (η : H ⟶ H') (n : ℕ) (y : lamObj ρ X act H n) :
    lamMap η n y = (η.app (X n)).hom y :=
  rfl

theorem lamMap_isSeqHom (hc : IsCompatAction ρ X τ act) (η : H ⟶ H') :
    IsSeqHom (lamTrans H hc) (lamTrans H' hc) (lamMap (ρ := ρ) (act := act) η) := by
  intro n y
  have h := congrArg (fun φ => φ.hom y) (η.naturality (τ n))
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp] at h
  exact h

/-- `lamTrans` as a morphism of `ModuleCat Λ`. -/
def lamTransHom (hc : IsCompatAction ρ X τ act) (n : ℕ) :
    lamObj ρ X act H (n + 1) ⟶ lamObj ρ X act H n :=
  ModuleCat.ofHom (X := lamObj ρ X act H (n + 1)) (Y := lamObj ρ X act H n) (lamTrans H hc n)

/-- `lamMap` as a morphism of `ModuleCat Λ`. -/
def lamMapHom (η : H ⟶ H') (n : ℕ) : lamObj ρ X act H n ⟶ lamObj ρ X act H' n :=
  ModuleCat.ofHom (X := lamObj ρ X act H n) (Y := lamObj ρ X act H' n) (lamMap η n)

end Systems

section Exact

variable {O : ℕ → Type u} [∀ n, CommRing (O n)] {ρ : ∀ n, O (n + 1) →+* O n}
  {C : Type*} [Category.{w} C] [Preadditive C]
  {X : ℕ → C} {τ : ∀ n, X (n + 1) ⟶ X n} {act : ∀ n, O n →+* End (X n)}
  {H₁ H₂ H₃ : C ⥤ AddCommGrpCat.{v}} [H₁.Additive] [H₂.Additive] [H₃.Additive]

/-- The `Λ`-linear limit of the first maps. -/
def lamLimMap (hc : IsCompatAction ρ X τ act) (η : H₁ ⟶ H₂) :=
  seqLimMap (lamTrans H₁ hc) (lamTrans H₂ hc) (lamMap (ρ := ρ) (act := act) η)
    (lamMap_isSeqHom hc η)

/-- **The `Λ`-linear limit sequence is exact.** -/
theorem lam_lim_exact (hc : IsCompatAction ρ X τ act) (η : H₁ ⟶ H₂) (θ : H₂ ⟶ H₃)
    (hex : ∀ n, Function.Exact (η.app (X n)).hom (θ.app (X n)).hom)
    (hfin : ∀ n, Finite (H₁.obj (X n))) :
    Function.Exact (lamLimMap hc η) (lamLimMap hc θ) :=
  seqLim_exact_of_finite (A := fun n => lamObj ρ X act H₁ n) (B := fun n => lamObj ρ X act H₂ n)
    (C := fun n => lamObj ρ X act H₃ n) (lamTrans H₁ hc) (lamTrans H₂ hc) (lamTrans H₃ hc)
    (lamMap η) (lamMap θ) (lamMap_isSeqHom hc η) (lamMap_isSeqHom hc θ) hfin
    (fun n y => hex n y)

/-- **The base-changed `Λ`-linear limit sequence is exact**, for any flat `Λ`-algebra `R`
(e.g. `R = (Λ[1/2])_𝔭`, flat by `flat_atPrime_away`). -/
theorem lam_lim_exact_baseChange (hc : IsCompatAction ρ X τ act) (η : H₁ ⟶ H₂) (θ : H₂ ⟶ H₃)
    (hex : ∀ n, Function.Exact (η.app (X n)).hom (θ.app (X n)).hom)
    (hfin : ∀ n, Finite (H₁.obj (X n)))
    (R : Type*) [CommRing R] [Algebra (seqRingLim ρ) R] [Module.Flat (seqRingLim ρ) R] :
    Function.Exact ((lamLimMap hc η).baseChange R) ((lamLimMap hc θ).baseChange R) :=
  baseChange_exact_of_flat R (lam_lim_exact hc η θ hex hfin)

end Exact

end ZInQ.Manuscript.RC.IwasawaLimit

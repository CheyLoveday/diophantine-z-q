import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Inverse limits of acyclic complexes (E5, generic algebra: G2)

`limCx_exact` (PROVED): let `C k` (`k : ℕ`) be complexes of `R`-modules with transition maps
`t k : C (k + 1) ⟶ C k` surjective in every degree. If every `C k` is exact, so is the termwise
inverse limit `limCx C t` (the "`1 − s`" step: compatible preimages are built by recursion,
correcting a preimage at level `k + 1` by a boundary lifted from level `k`).

No local instances.
-/

noncomputable section

open CategoryTheory

namespace ZInQ.Manuscript.RC.Even.E5

section Limit

variable {R : Type} [Ring R] (C : ℕ → CochainComplex (ModuleCat.{0} R) ℤ)
  (t : ∀ k, C (k + 1) ⟶ C k)

/-- The compatible families in degree `n`. -/
def limSub (n : ℤ) : Submodule R (∀ k, (C k).X n) where
  carrier := {x | ∀ k, ((t k).f n).hom (x (k + 1)) = x k}
  add_mem' {x y} hx hy k := by
    simp only [Pi.add_apply, map_add, hx k, hy k]
  zero_mem' k := by simp
  smul_mem' c x hx k := by
    simp only [Pi.smul_apply, map_smul, hx k]

theorem limSub_d_mem (n m : ℤ) (x : limSub C t n) :
    (fun k => ((C k).d n m).hom (x.1 k)) ∈ limSub C t m := by
  intro k
  rw [← ConcreteCategory.comp_apply, ← (t k).comm, ConcreteCategory.comp_apply, x.2 k]

/-- **The termwise inverse limit** of the system `(C, t)`. -/
def limCx : CochainComplex (ModuleCat.{0} R) ℤ where
  X n := ModuleCat.of R (limSub C t n)
  d n m := ModuleCat.ofHom
    { toFun := fun x => ⟨fun k => ((C k).d n m).hom (x.1 k), limSub_d_mem C t n m x⟩
      map_add' := fun x y => by
        apply Subtype.ext
        funext k
        exact map_add _ _ _
      map_smul' := fun c x => by
        apply Subtype.ext
        funext k
        exact map_smul _ _ _ }
  shape n m h := by
    ext x : 2
    apply Subtype.ext
    funext k
    change ((C k).d n m).hom (x.1 k) = 0
    rw [(C k).shape n m h]
    rfl
  d_comp_d' n m l _ _ := by
    ext x : 2
    apply Subtype.ext
    funext k
    exact ConcreteCategory.congr_hom ((C k).d_comp_d n m l) (x.1 k)

variable {C t}

/-- The underlying family of an element of the limit. -/
def limVal {n : ℤ} (x : (limCx C t).X n) : ∀ k, (C k).X n := (show limSub C t n from x).1

theorem limVal_compat {n : ℤ} (x : (limCx C t).X n) (k : ℕ) :
    ((t k).f n).hom (limVal x (k + 1)) = limVal x k := (show limSub C t n from x).2 k

theorem limVal_d (n m : ℤ) (x : (limCx C t).X n) (k : ℕ) :
    limVal (((limCx C t).d n m).hom x) k = ((C k).d n m).hom (limVal x k) := rfl

theorem limVal_ext {n : ℤ} {x y : (limCx C t).X n} (h : ∀ k, limVal x k = limVal y k) : x = y :=
  Subtype.ext (funext h)

/-- **Exactness passes to the inverse limit** (PROVED), for termwise surjective transitions. -/
theorem limCx_exact (hsurj : ∀ k n, Function.Surjective ((t k).f n).hom)
    (hex : ∀ k (i n : ℤ), i + 1 = n → ∀ x : (C k).X n, ((C k).d n (n + 1)).hom x = 0 →
      ∃ y : (C k).X i, ((C k).d i n).hom y = x)
    (i n : ℤ) (hin : i + 1 = n) (x : (limCx C t).X n)
    (hx : ((limCx C t).d n (n + 1)).hom x = 0) :
    ∃ y : (limCx C t).X i, ((limCx C t).d i n).hom y = x := by
  have hxk : ∀ k, ((C k).d n (n + 1)).hom (limVal x k) = 0 := fun k => by
    rw [← limVal_d, hx]
    rfl
  -- a preimage at every level
  have pre : ∀ k, ∃ y : (C k).X i, ((C k).d i n).hom y = limVal x k :=
    fun k => hex k i n hin _ (hxk k)
  -- correction step
  have corr : ∀ k (yk : (C k).X i), ((C k).d i n).hom yk = limVal x k →
      ∃ y : (C (k + 1)).X i, ((C (k + 1)).d i n).hom y = limVal x (k + 1) ∧
        ((t k).f i).hom y = yk := by
    intro k yk hyk
    obtain ⟨y', hy'⟩ := pre (k + 1)
    have hz : ((C k).d i (i + 1)).hom (((t k).f i).hom y' - yk) = 0 := by
      have e : i + 1 = n := hin
      subst e
      rw [map_sub, hyk, ← ConcreteCategory.comp_apply, (t k).comm, ConcreteCategory.comp_apply,
        hy', limVal_compat x k, sub_self]
    obtain ⟨w, hw⟩ := hex k (i - 1) i (by omega) _ hz
    obtain ⟨w', rfl⟩ := hsurj k (i - 1) w
    refine ⟨y' - ((C (k + 1)).d (i - 1) i).hom w', ?_, ?_⟩
    · rw [map_sub, hy', ← ConcreteCategory.comp_apply, (C (k + 1)).d_comp_d, sub_eq_self]
      rfl
    · rw [map_sub, ← ConcreteCategory.comp_apply, ← (t k).comm, ConcreteCategory.comp_apply, hw,
        sub_sub_cancel]
  choose next hnext1 hnext2 using corr
  -- the compatible family of preimages
  let ys : ∀ k, {y : (C k).X i // ((C k).d i n).hom y = limVal x k} := fun k =>
    Nat.rec ⟨(pre 0).choose, (pre 0).choose_spec⟩
      (fun k yk => ⟨next k yk.1 yk.2, hnext1 k yk.1 yk.2⟩) k
  refine ⟨(⟨fun k => (ys k).1, fun k => hnext2 k (ys k).1 (ys k).2⟩ : limSub C t i), ?_⟩
  refine limVal_ext fun k => ?_
  exact (ys k).2

end Limit

end ZInQ.Manuscript.RC.Even.E5

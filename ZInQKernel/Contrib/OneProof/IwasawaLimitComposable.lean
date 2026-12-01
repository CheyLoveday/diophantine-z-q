module

public import ZInQKernel.Contrib.OneProof.IwasawaLimitExact
public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Lane L3: inverse limits of exact sequences given as composable arrows of abelian groups

The canonical K16 sequences of the coefficient-reduction lane are objects of
`ComposableArrows AddCommGrpCat 2`, with transition maps morphisms of composable arrows. This file
turns a sequence `L k` of such objects with transitions `t k : L (k + 1) ⟶ L k` into three
`ℤ`-linear inverse systems (`caTrans`) with maps of systems (`caFirst`, `caSecond`), and proves
(`ca_lim_exact`, for the limit maps `caLimFirst`, `caLimSecond`): if every `L k` is exact and every first term `(L k).obj' 0` is finite, then
the inverse limit sequence is exact at the limit of the middle terms. This is lane L3a's
`seqLim_exact_of_finite` with `R = ℤ`.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ZInQ.Manuscript.RC.IwasawaLimit

universe u

variable (L : ℕ → ComposableArrows AddCommGrpCat.{u} 2) (t : ∀ k, L (k + 1) ⟶ L k)

/-- The `ℤ`-linear transition maps of the `i`-th terms. -/
def caTrans (i : ℕ) (hi : i ≤ 2) (k : ℕ) : (L (k + 1)).obj' i hi →ₗ[ℤ] (L k).obj' i hi :=
  (ComposableArrows.app' (t k) i hi).hom.toIntLinearMap

/-- The first maps `(L k).obj' 0 → (L k).obj' 1`, as `ℤ`-linear maps. -/
def caFirst (k : ℕ) : (L k).obj' 0 →ₗ[ℤ] (L k).obj' 1 :=
  ((L k).map' 0 1).hom.toIntLinearMap

/-- The second maps `(L k).obj' 1 → (L k).obj' 2`, as `ℤ`-linear maps. -/
def caSecond (k : ℕ) : (L k).obj' 1 →ₗ[ℤ] (L k).obj' 2 :=
  ((L k).map' 1 2).hom.toIntLinearMap

theorem caFirst_isSeqHom :
    IsSeqHom (caTrans L t 0 (by omega)) (caTrans L t 1 (by omega)) (caFirst L) := by
  intro k x
  have h := congrArg (fun φ => φ.hom x) (ComposableArrows.naturality' (t k) 0 1)
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h
  exact h.symm

theorem caSecond_isSeqHom :
    IsSeqHom (caTrans L t 1 (by omega)) (caTrans L t 2 (by omega)) (caSecond L) := by
  intro k x
  have h := congrArg (fun φ => φ.hom x) (ComposableArrows.naturality' (t k) 1 2)
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h
  exact h.symm

/-- Exactness of a composable pair of abelian groups, as `Function.Exact` of the `ℤ`-linear maps. -/
theorem caFirst_caSecond_exact {k : ℕ} (hex : (L k).Exact) :
    Function.Exact (caFirst L k) (caSecond L k) := by
  have h0 : ((L k).sc hex.toIsComplex 0).Exact := hex.exact 0
  rw [ShortComplex.ab_exact_iff] at h0
  have hz : (L k).map' 0 1 ≫ (L k).map' 1 2 = 0 := hex.toIsComplex.zero' 0 1 2
  intro y
  constructor
  · intro hy
    exact h0 y hy
  · rintro ⟨x, rfl⟩
    have := congrArg (fun φ => φ.hom x) hz
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_zero,
      AddMonoidHom.zero_apply] at this
    simp only [caFirst, caSecond, AddMonoidHom.coe_toIntLinearMap]
    exact this

/-- The limit of the first maps. -/
def caLimFirst :=
  seqLimMap (caTrans L t 0 (by omega)) (caTrans L t 1 (by omega)) (caFirst L)
    (caFirst_isSeqHom L t)

/-- The limit of the second maps. -/
def caLimSecond :=
  seqLimMap (caTrans L t 1 (by omega)) (caTrans L t 2 (by omega)) (caSecond L)
    (caSecond_isSeqHom L t)

/-- **The limit of exact composable pairs with finite first terms is exact.** -/
theorem ca_lim_exact (hex : ∀ k, (L k).Exact) (hfin : ∀ k, Finite ((L k).obj' 0)) :
    Function.Exact (caLimFirst L t) (caLimSecond L t) := by
  have hE : ∀ k, Function.Exact (caFirst L k) (caSecond L k) := fun k =>
    caFirst_caSecond_exact L (hex k)
  exact seqLim_exact_of_finite (R := ℤ) (A := fun k => (L k).obj' 0)
    (B := fun k => (L k).obj' 1) (C := fun k => (L k).obj' 2) (caTrans L t 0 (by omega))
    (caTrans L t 1 (by omega)) (caTrans L t 2 (by omega)) (caFirst L) (caSecond L)
    (caFirst_isSeqHom L t) (caSecond_isSeqHom L t) hfin hE

end ZInQ.Manuscript.RC.IwasawaLimit

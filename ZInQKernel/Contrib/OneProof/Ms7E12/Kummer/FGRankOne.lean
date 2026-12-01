import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A finitely generated abelian group of rank one

`exists_generator_of_fg_rank_one`: a finitely generated abelian group `G` with
`Module.rank ℤ G = 1` has an element `P` of infinite order modulo torsion that generates `G`
modulo torsion: every `R` has `k (R − b P) = 0` for some `b : ℤ` and `k > 0`. It is read off the
structure theorem `AddCommGroup.equiv_free_prod_directSum_zmod`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E12

open DirectSum

/-- A finite direct sum of finite cyclic groups is finite. PROVED. -/
theorem finite_directSum_zmod {ι : Type} [Fintype ι] (p e : ι → ℕ) (hp : ∀ i, (p i).Prime) :
    Finite (⨁ i : ι, ZMod (p i ^ e i)) := by
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  exact Finite.of_equiv _ (DirectSum.linearEquivFunOnFintype ℤ ι
    (fun i => ZMod (p i ^ e i))).toEquiv.symm

/-- **The generator of a finitely generated group of rank one, modulo torsion.** PROVED. -/
theorem exists_generator_of_fg_rank_one {G : Type} [AddCommGroup G] [AddGroup.FG G]
    (hr : Module.rank ℤ G = 1) :
    ∃ P : G, (∀ (z : ℤ) (k : ℕ), 0 < k → k • (z • P) = 0 → z = 0) ∧
      ∀ R : G, ∃ (b : ℤ) (k : ℕ), 0 < k ∧ k • (R - b • P) = 0 := by
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have := finite_directSum_zmod p e hp
  set T := ⨁ i : ι, ZMod (p i ^ e i)
  have htors : ∀ t : T, 0 < addOrderOf t ∧ addOrderOf t • t = 0 :=
    fun t => ⟨addOrderOf_pos t, addOrderOf_nsmul_eq_zero t⟩
  -- `n ≤ 1`: the free part embeds
  let ι₀ : (Fin n →₀ ℤ) →ₗ[ℤ] G :=
    f.symm.toIntLinearEquiv.toLinearMap ∘ₗ LinearMap.inl ℤ (Fin n →₀ ℤ) T
  have hinj : Function.Injective ι₀ := by
    intro x y hxy
    have := congrArg (fun g => (f g).1) hxy
    simpa [ι₀] using this
  have hle : Module.rank ℤ (Fin n →₀ ℤ) ≤ Module.rank ℤ G := LinearMap.rank_le_of_injective ι₀ hinj
  rw [rank_finsupp_self, Cardinal.mk_fin, Cardinal.lift_natCast, hr] at hle
  have hn1 : n ≤ 1 := by exact_mod_cast hle
  -- `n ≠ 0`: otherwise every element is torsion
  have hn0 : n ≠ 0 := by
    intro hn
    subst hn
    have h0 : Module.rank ℤ G = 0 := by
      rw [rank_eq_zero_iff]
      intro x
      refine ⟨(addOrderOf (f x).2 : ℤ), by exact_mod_cast (htors (f x).2).1.ne', ?_⟩
      apply f.injective
      rw [map_zsmul, map_zero, natCast_zsmul]
      refine Prod.ext ?_ (htors (f x).2).2
      exact Subsingleton.elim _ _
    rw [h0] at hr
    exact zero_ne_one hr
  have hn : n = 1 := by omega
  subst hn
  refine ⟨f.symm (Finsupp.single 0 1, 0), ?_, ?_⟩
  · intro z k hk hz
    have h1 := congrArg (fun g => (f g).1 0) hz
    simp only [map_nsmul, map_zsmul, AddEquiv.apply_symm_apply, Prod.smul_mk, smul_zero,
      Prod.fst_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h1
    rcases (smul_eq_zero.mp h1) with h | h
    · omega
    · exact h
  · intro R
    refine ⟨(f R).1 0, addOrderOf (f R).2, (htors (f R).2).1, ?_⟩
    apply f.injective
    rw [map_nsmul, map_sub, map_zsmul, AddEquiv.apply_symm_apply, (map_zero f : f 0 = 0)]
    refine Prod.ext (Finsupp.ext fun i => ?_) ?_
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp
    · simp

end ZInQ.Contrib.OneProof.Ms7E12

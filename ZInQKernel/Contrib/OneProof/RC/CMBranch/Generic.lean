import Mathlib

/-! All but finitely many members of the family `Σ_k x^k β_k + x^(m+1) α` (`x ∈ ℕ`) generate a field
that contains `α`, when every `β_k` lies in the simple algebraic extension `F⟮α⟯`. -/

open Polynomial IntermediateField

namespace ZInQ.Manuscript.RC.CMBranch

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [CharZero F]

/-- The family member at `x`. -/
def genericMember (α : L) (m : ℕ) (β : Fin (m + 1) → L) (x : ℕ) : L :=
  (∑ k : Fin (m + 1), (x : L) ^ (k : ℕ) * β k) + (x : L) ^ (m + 1) * α

/-- Lagrange weights: for `m + 2` distinct naturals there are weights `w` with
`Σ_i w_i x_i^k = δ_{k, m+1}` for every `k ≤ m + 1`. -/
theorem exists_lagrange_weights {m : ℕ} (s : Finset ℕ) (hs : s.card = m + 2) :
    ∃ w : ℕ → F, ∀ k ≤ m + 1,
      ∑ i ∈ s, w i * (i : F) ^ k = if k = m + 1 then 1 else 0 := by
  classical
  refine ⟨fun i => (Lagrange.basis s (fun i : ℕ => (i : F)) i).coeff (m + 1), fun k hk => ?_⟩
  have hinj : Set.InjOn (fun i : ℕ => (i : F)) ↑s := fun a _ b _ h => Nat.cast_injective h
  have hdeg : ((X : F[X]) ^ k).degree < ↑s.card := by
    rw [degree_X_pow, hs]
    exact_mod_cast (by omega : k < m + 2)
  have h := Lagrange.eq_interpolate hinj hdeg
  have hc := congrArg (fun p : F[X] => p.coeff (m + 1)) h
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, eval_pow, eval_X,
    coeff_X_pow] at hc
  rw [show (if k = m + 1 then (1 : F) else 0) = if m + 1 = k then 1 else 0 by
    by_cases hkm : k = m + 1 <;> simp [hkm, eq_comm]]
  rw [hc]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- If `m + 2` distinct family members lie in an intermediate field, so does `α`. -/
theorem mem_of_genericMember_mem {α : L} {m : ℕ} {β : Fin (m + 1) → L}
    (M : IntermediateField F L) (s : Finset ℕ) (hs : s.card = m + 2)
    (hmem : ∀ x ∈ s, genericMember α m β x ∈ M) : α ∈ M := by
  classical
  obtain ⟨w, hw⟩ := exists_lagrange_weights (F := F) s hs
  have hβ (k : Fin (m + 1)) : ∑ i ∈ s, algebraMap F L (w i) * ((i : L) ^ (k : ℕ) * β k) = 0 := by
    have hk := hw k (by omega)
    simp only [show (k : ℕ) ≠ m + 1 by omega, ↓reduceIte] at hk
    calc ∑ i ∈ s, algebraMap F L (w i) * ((i : L) ^ (k : ℕ) * β k)
        = algebraMap F L (∑ i ∈ s, w i * (i : F) ^ (k : ℕ)) * β k := by
          rw [map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow, map_natCast]; ring
      _ = 0 := by rw [hk, map_zero, zero_mul]
  have hα : ∑ i ∈ s, algebraMap F L (w i) * ((i : L) ^ (m + 1) * α) = α := by
    have hk := hw (m + 1) le_rfl
    simp only [↓reduceIte] at hk
    calc ∑ i ∈ s, algebraMap F L (w i) * ((i : L) ^ (m + 1) * α)
        = algebraMap F L (∑ i ∈ s, w i * (i : F) ^ (m + 1)) * α := by
          rw [map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow, map_natCast]; ring
      _ = α := by rw [hk, map_one, one_mul]
  have key : α = ∑ i ∈ s, w i • genericMember α m β i := by
    simp only [genericMember, Algebra.smul_def, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm, hα, Finset.sum_eq_zero fun k _ => hβ k, zero_add]
  rw [key]
  exact M.sum_mem fun i hi => M.smul_mem (hmem i hi)

/-- **Generic generation.** For `α` integral over `F` and `β_k ∈ F⟮α⟯`, the set of naturals `x` for
which `α ∉ F⟮Σ x^k β_k + x^(m+1) α⟯` is finite. -/
theorem finite_bad_generic (α : L) (hα : IsIntegral F α) (m : ℕ) (β : Fin (m + 1) → L)
    (hβ : ∀ k, β k ∈ F⟮α⟯) :
    {x : ℕ | α ∉ F⟮genericMember α m β x⟯}.Finite := by
  classical
  let E := F⟮α⟯
  have hle (x : ℕ) : F⟮genericMember α m β x⟯ ≤ E := by
    rw [adjoin_simple_le_iff]
    refine add_mem (sum_mem fun k _ => mul_mem (pow_mem (_root_.natCast_mem E x) _) (hβ k))
      (mul_mem (pow_mem (_root_.natCast_mem E x) _) (mem_adjoin_simple_self F α))
  have : FiniteDimensional F E := adjoin.finiteDimensional hα
  have : Finite (IntermediateField F E) :=
    Field.finite_intermediateField_of_exists_primitive_element F E
      (Field.exists_primitive_element F E)
  let φ : ℕ → IntermediateField F E := fun x => (F⟮genericMember α m β x⟯).restrict (hle x)
  let bad := {x : ℕ | α ∉ F⟮genericMember α m β x⟯}
  have hsub : bad ⊆ ⋃ M : IntermediateField F E, {x | x ∈ bad ∧ φ x = M} := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨φ x, hx, rfl⟩
  refine (Set.finite_iUnion fun M => ?_).subset hsub
  by_contra hinf
  obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m + 2)
  have hne : t.Nonempty := by
    rw [← Finset.card_pos, htc]
    omega
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀bad := (ht hx₀).1
  apply hx₀bad
  apply mem_of_genericMember_mem (F⟮genericMember α m β x₀⟯) t htc
  intro x hx
  have hφ : φ x = φ x₀ := (ht hx).2.trans (ht hx₀).2.symm
  have hfield : F⟮genericMember α m β x⟯ = F⟮genericMember α m β x₀⟯ := by
    have := congrArg IntermediateField.lift hφ
    simpa only [φ, lift_restrict] using this
  rw [← hfield]
  exact mem_adjoin_simple_self F _

end ZInQ.Manuscript.RC.CMBranch

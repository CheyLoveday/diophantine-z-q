import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Data.ZMod.Units

/-!
# `Γ₀(N) = Γ₁(N) · Γ₀(N')` for `N ∣ N'`

Every `γ ∈ Γ₀(N)` is `γ₁ γ'` with `γ₁ ∈ Γ₁(N)`, `γ' ∈ Γ₀(N')`, and `γ'` has the same lower-right
entry as `γ` modulo `N`. The lower-right entry of `γ'` is a lift to a unit modulo `N'` of the class
of `d` modulo `N` (`ZMod.unitsMap_surjective`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppE.IW

open CongruenceSubgroup
open scoped MatrixGroups

theorem exists_Gamma1_mul_Gamma0 {N N' : ℕ} [NeZero N'] (hNN' : N ∣ N') {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) :
    ∃ γ₁ ∈ Gamma1 N, ∃ γ' ∈ Gamma0 N', γ = γ₁ * γ' ∧
      ((γ' 1 1 : ℤ) : ZMod N) = ((γ 1 1 : ℤ) : ZMod N) := by
  classical
  -- `d` is a unit modulo `N`
  have hc : ((γ 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact this
  have hdN : ((γ 0 0 : ℤ) : ZMod N) * ((γ 1 1 : ℤ) : ZMod N) = 1 := by
    have := congrArg (fun x : ℤ => (x : ZMod N)) hdet
    simp only [Int.cast_sub, Int.cast_mul, hc, mul_zero, sub_zero, Int.cast_one] at this
    exact this
  let u : (ZMod N)ˣ := ⟨((γ 1 1 : ℤ) : ZMod N), ((γ 0 0 : ℤ) : ZMod N),
    by rw [mul_comm]; exact hdN, hdN⟩
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hNN' u
  -- an integer lift `d'` of `v`, coprime to `N'`
  set d' : ℤ := ((v : ZMod N').val : ℤ)
  have hd'v : ((d' : ℤ) : ZMod N') = v := by simp [d']
  have hcop : IsCoprime d' (N' : ℤ) := by
    have h1 : Nat.Coprime (v : ZMod N').val N' := ZMod.val_coe_unit_coprime v
    exact Nat.isCoprime_iff_coprime.mpr h1
  obtain ⟨a', b'', hab⟩ := hcop
  -- `γ' = (a' -b''; N' d')`
  let γ' : SL(2, ℤ) := ⟨!![a', -b''; (N' : ℤ), d'], by
    rw [Matrix.det_fin_two_of]
    linear_combination hab⟩
  have hγ' : γ' ∈ Gamma0 N' := by
    rw [Gamma0_mem]
    simp [γ']
  have hd'N : ((d' : ℤ) : ZMod N) = ((γ 1 1 : ℤ) : ZMod N) := by
    have h2 : ZMod.castHom hNN' (ZMod N) ((d' : ℤ) : ZMod N') = ((d' : ℤ) : ZMod N) := by
      simp
    have h3 : ZMod.castHom hNN' (ZMod N) (v : ZMod N') = (u : ZMod N) := by
      rw [← hv]
      rfl
    rw [← h2, hd'v, h3]
  have hN0 : ((N' : ℤ) : ZMod N) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (N' : ℤ) N).mpr (Int.natCast_dvd_natCast.mpr hNN')
  have ha'N : ((a' : ℤ) : ZMod N) * ((d' : ℤ) : ZMod N) = 1 := by
    have := congrArg (fun x : ℤ => (x : ZMod N)) hab
    simp only [Int.cast_add, Int.cast_mul, hN0, mul_zero, add_zero, Int.cast_one] at this
    exact this
  -- the explicit inverse `γ'' = (d' b''; -N' a')`
  let γ'' : SL(2, ℤ) := ⟨!![d', b''; -(N' : ℤ), a'], by
    rw [Matrix.det_fin_two_of]
    linear_combination hab⟩
  have hinv : γ'' * γ' = 1 := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [γ'', γ'] <;> first | linear_combination hab | ring
  refine ⟨γ * γ'', ?_, γ', hγ', by rw [mul_assoc, hinv, mul_one], by simpa [γ'] using hd'N⟩
  rw [Gamma1_mem]
  have e00 : ((γ * γ'') 0 0 : ℤ) = γ 0 0 * d' + γ 0 1 * (-(N' : ℤ)) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  have e11 : ((γ * γ'') 1 1 : ℤ) = γ 1 0 * b'' + γ 1 1 * a' := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  have e10 : ((γ * γ'') 1 0 : ℤ) = γ 1 0 * d' + γ 1 1 * (-(N' : ℤ)) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  have hN0' : (N' : ZMod N) = 0 := by exact_mod_cast hN0
  rw [e00, e11, e10]
  push_cast
  rw [hc, hN0', hd'N]
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_zero, mul_zero, add_zero]
    exact hdN
  · rw [zero_mul, zero_add, mul_comm, ← hd'N]
    exact ha'N
  · simp

import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.StageSystem

/-!
# The stage form of one system of class representatives

For a system `ζ` of representatives and coefficients `c_z`, the function
`g = ∑_z φ(c_z χ(ζ z)) Θ_{W_z}` built from `exists_system` (`system_form`):

* has the q-expansion `∑_n (∑_z φ(c_z χ(ζ z)) φ(c_{ζ z}(m n))) qⁿ`;
* is a form of weight `3/2` and level `4 N'` for every even character `ψ` modulo `4 N'` with
  `ψ(d) = (m/d) α(d)` (`α` the stage character), where the primes of `4 N'` lie in `Σ`;
* has vanishing coefficients when `α(-1) = -1` (the weights are odd under `y ↦ -y`).
-/

noncomputable section

open Complex
open scoped MatrixGroups UpperHalfPlane

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Contrib.OneProof.Ms3HalfWeight
open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.Eichler ZInQ.Manuscript.RC.ThetaJoin

/-- The weights of a level set sum to zero when they are odd under `y ↦ -y`. -/
theorem finsum_qform_eq_zero_of_odd (ell : ℕ) (hell : 0 < ell) (c : ℤ) (W : ℤ × ℤ × ℤ → ℂ)
    (hodd : ∀ y, W (-y) = -W y) :
    ∑ᶠ (y : ℤ × ℤ × ℤ) (_ : y ∈ {y | qform ell y = c}), W y = 0 := by
  set s := {y : ℤ × ℤ × ℤ | qform ell y = c}
  have hq : ∀ y, qform ell (-y) = qform ell y := by
    intro y; simp only [qform, Prod.fst_neg, Prod.snd_neg]; ring
  have himg : (fun y : ℤ × ℤ × ℤ => -y) '' s = s := by
    ext y
    simp only [Set.mem_image, s, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [hq]; exact hx
    · intro hy; exact ⟨-y, by rw [hq]; exact hy, neg_neg y⟩
  have h := finsum_mem_image (f := W) (s := s) (g := fun y => -y) (neg_injective.injOn)
  rw [himg] at h
  have h2 : ∑ᶠ (y : ℤ × ℤ × ℤ) (_ : y ∈ s), W (-y) = -∑ᶠ (y : ℤ × ℤ × ℤ) (_ : y ∈ s), W y := by
    rw [finsum_mem_congr rfl (fun y _ => hodd y),
      finsum_mem_neg_distrib _ (finite_qform ell hell c)]
  rw [h2] at h
  linear_combination h / 2

variable {O : Type} [CommRing O] [Nontrivial O] {ell N : ℕ} [Fact ell.Prime] (h : ell % 4 = 3)
  (hN : 0 < N) (C : LevelRoots O N) (m : ℕ) (hne : 2 * m * N * ell ≠ 0) (φ : O →+* ℂ)
  {X : Type} [Fintype X]

/-- The coefficient of `qⁿ` of the stage series for a system of representatives. -/
def systemCoeff (χ : FiniteUnits (levelOrder ell h N hN) →* Oˣ) (cz : X → O)
    (ζ : X → FiniteUnits (levelOrder ell h N hN)) (n : ℕ) : ℂ :=
  ∑ z, φ (cz z * (χ (ζ z) : O)) *
    φ (coefficientAt (schwartzPhase C m hne) (localFactor h C m) (ζ z) (m * n))

/-- **The stage form of one system.** -/
theorem system_form (χ : FiniteUnits (levelOrder ell h N hN) →* Oˣ) (cz : X → O)
    (ζ : X → FiniteUnits (levelOrder ell h N hN)) (Sg : Finset Prime)
    (hpl : ∀ q ∈ exceptionalPlaces m N ell hne, q ∈ Sg)
    (hSg : ∀ q, q ∉ Sg → ¬ q.val ∣ N ∧ ∀ z, (ζ z).val q ∈ localUnits (levelOrder ell h N hN) q) :
    ∃ (N' : ℕ) (g : ℍ → ℂ), 0 < N' ∧ stageModulus m N ell ∣ 4 * N' ∧
      (∀ p : ℕ, p.Prime → p ∣ 4 * N' → ∃ q ∈ Sg, q.val = p) ∧
      HasQSeries g (systemCoeff h hN C m hne φ χ cz ζ) ∧
      (stageChar C m hne φ (-1) = -1 → ∀ n, systemCoeff h hN C m hne φ χ cz ζ n = 0) ∧
      ∀ ψ : DirichletCharacter ℂ (4 * N'), ψ (-1) = 1 →
        (∀ d : ℤ, 0 < d → IsCoprime d ((4 * N' : ℕ) : ℤ) →
          ψ (d : ZMod (4 * N')) = (jacobiSym m d.toNat : ℂ) *
            stageChar C m hne φ (d : ZMod (stageModulus m N ell))) →
        ∃ G : Wt32 N' ψ, G.toFun = g := by
  classical
  have hell : 0 < ell := (Fact.out : ell.Prime).pos
  obtain ⟨D, Mp, W, hD, hMp, hLM, hKM, hprimes, hper, hsc, hcoef⟩ :=
    exists_system h hN C m hne φ ζ Sg hpl hSg
  have _ : NeZero Mp := ⟨hMp.ne'⟩
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact absurd (by rw [h0]; ring) hne
    · exact h0
  set L : ℕ := 4 * D ^ 2 * m with hLdef
  have hL : 0 < L := by positivity
  set K := stageModulus m N ell with hKdef
  set c' : X → ℂ := fun z => φ (cz z * (χ (ζ z) : O)) with hc'
  set α : ℕ → ℂ := fun n => stageChar C m hne φ (n : ZMod K) with hα
  have hLMp : L ∣ Mp := hLM
  set N' := sysLevel ell L Mp with hN'def
  have hN' : 0 < N' := sysLevel_pos hell hL hLMp
  have hMpN : Mp ∣ N' := ⟨_, rfl⟩
  have hKN : K ∣ 4 * N' := dvd_trans hKM (dvd_trans hMpN (dvd_mul_left _ _))
  refine ⟨N', fun τ => sysTheta ell L Mp c' W τ, hN', hKN, ?_, ?_, ?_, ?_⟩
  · -- the primes of the level
    intro p hp hpd
    have hplace : p ∣ 2 * m * N * ell → ∃ q ∈ Sg, q.val = p := fun hd =>
      ⟨⟨p, hp⟩, hpl _ ((mem_exceptionalPlaces m N ell hne _).2 hd), rfl⟩
    have hMpL : Mp / L ∣ Mp := Nat.div_dvd_of_dvd hLMp
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h4 | h4
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h4))
      exact hplace ⟨m * N * ell, by rw [this]; ring⟩
    · rw [hN'def] at h4
      unfold sysLevel at h4
      rcases (Nat.Prime.dvd_mul hp).1 h4 with h5 | h5
      · exact hprimes p hp h5
      · have hell' : p ∣ ell → ∃ q ∈ Sg, q.val = p := fun he => hplace (dvd_trans he
          ⟨2 * m * N, by ring⟩)
        rcases (Nat.Prime.dvd_mul hp).1 h5 with h6 | h6
        · rcases (Nat.Prime.dvd_mul hp).1 h6 with h7 | h7
          · exact hprimes p hp (dvd_trans h7 hMpL)
          · rcases (Nat.Prime.dvd_mul hp).1 h7 with h8 | h8
            · exact hell' h8
            · exact hprimes p hp (dvd_trans h8 hMpL)
        · rcases (Nat.Prime.dvd_mul hp).1 h6 with h8 | h8
          · exact hell' h8
          · exact hprimes p hp (dvd_trans h8 hMpL)
  · -- the q-expansion
    have hq := hasQSeries_sysTheta hell hL hLMp c' W hper
    convert hq using 2 with n
    unfold systemCoeff
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [hcoef z n]
  · -- the odd case
    intro hodd n
    unfold systemCoeff
    refine Finset.sum_eq_zero (fun z _ => ?_)
    rw [← hcoef z n]
    have hneg : ∀ y, W z (-y) = -W z y := by
      intro y
      have hcop : Nat.Coprime (Mp - 1) Mp := by
        have h1 : Mp - 1 + 1 = Mp := Nat.sub_add_cancel hMp
        rw [Nat.coprime_comm, ← h1]
        exact Nat.coprime_self_add_left.2 (Nat.coprime_one_left _) |>.symm |>.symm
      have h1 := hsc z (Mp - 1) hcop y
      have h2 : ((Mp - 1 : ℕ) : ℤ) • y = -y + (Mp : ℤ) • y := by
        rw [Nat.cast_sub hMp, Nat.cast_one, sub_smul, one_smul]; abel
      rw [h2, hper z (-y) y] at h1
      have h3 : ((Mp - 1 : ℕ) : ZMod K) = -1 := by
        rw [Nat.cast_sub hMp, Nat.cast_one]
        obtain ⟨k, hk⟩ := hKM
        rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_sub]
      rw [h1, h3, hodd, neg_one_mul]
    rw [finsum_qform_eq_zero_of_odd ell hell _ (W z) hneg, mul_zero]
  · -- the forms
    intro ψ heven hψ
    refine ⟨sysWt32 hell hL hLMp c' W hper α (fun z n hn y => hsc z n hn y) ψ heven ?_, rfl⟩
    intro d hd hcop
    rw [hψ d hd hcop]
    -- the Jacobi symbols
    have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
    have hcopL : IsCoprime ((2 * D : ℕ) : ℤ) (d.toNat : ℤ) := by
      rw [hdn]
      apply IsCoprime.symm
      apply IsCoprime.of_isCoprime_of_dvd_right hcop
      exact Int.natCast_dvd_natCast.2 (dvd_trans ⟨2 * D * m, by rw [hLdef]; ring⟩
        (dvd_trans hLMp (dvd_trans hMpN (dvd_mul_left _ _))))
    have hJ : jacobiSym (L : ℤ) d.toNat = jacobiSym m d.toNat := by
      rw [hLdef, show ((4 * D ^ 2 * m : ℕ) : ℤ) = ((2 * D : ℕ) : ℤ) ^ 2 * m by push_cast; ring,
        jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.sq_one (by
          rw [Int.isCoprime_iff_gcd_eq_one] at hcopL; exact hcopL), one_mul]
    rw [hJ]
    congr 1
    simp only [hα]
    rw [ZMod.natCast_val, ZMod.cast_intCast hKM]

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

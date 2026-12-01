import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlKatoData

/-! # The family level of the retained class is independent of the constituent

`famLevelPNat fam x |h_x| = |h_x| · ∏_{q ∈ support, q ∤ h_x} q` (the level of lane (d)'s retained class
`ctrlyF`) is `∏_{q ∈ fam.support} q` for every `x`, because `h_x` is squarefree
(`famLevel_eq_prod_support`, `famLevelPNat_eq_famRad`). So the family Kato class at the level `famRad fam`
specializes, at every constituent, to the class at the level used by `ctrlyF`.
-/

noncomputable section

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar

namespace ZInQ.Manuscript.RC.Even.AppE

/-- The squarefree level `∏_{q ∈ fam.support} q` of the family. -/
def famRad {N : ℕ} (fam : BinaryFamily N) : ℕ+ :=
  ⟨∏ q ∈ fam.support, q, Finset.prod_pos fun q hq => by
    simp only [BinaryFamily.support, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
    obtain ⟨y, hy⟩ := hq
    exact (Nat.prime_of_mem_primeFactors hy).pos⟩

theorem famLevel_eq_prod_support {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    ((famLevelPNat fam x (ctrlCharOddLevel (fam.h x) (fam.sqfree x).ne_zero) : ℕ+) : ℕ) =
      ∏ q ∈ fam.support, q := by
  have hsq : Squarefree (fam.h x).natAbs := Int.squarefree_natAbs.mpr (fam.sqfree x)
  have h1 : (fam.h x).natAbs = ∏ q ∈ (fam.h x).natAbs.primeFactors, q :=
    (Nat.prod_primeFactors_of_squarefree hsq).symm
  have hsub : (fam.h x).natAbs.primeFactors = fam.support.filter (fun q : ℕ => (q : ℤ) ∣ fam.h x) := by
    ext q
    simp only [Finset.mem_filter, BinaryFamily.support, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hq
      refine ⟨⟨x, hq⟩, ?_⟩
      exact Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hq)
    · rintro ⟨⟨y, hy⟩, hd⟩
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hy, Int.natCast_dvd.mp hd,
        Int.natAbs_ne_zero.mpr (fam.sqfree x).ne_zero⟩
  change (ctrlCharOddLevel (fam.h x) _ : ℕ) * ∏ q ∈ unusedPrimes fam.support (fam.h x), q = _
  rw [ctrlCharOddLevel_coe, h1, hsub, unusedPrimes, Finset.prod_filter_mul_prod_filter_not]

/-- **The level of `ctrlyF` is `famRad fam`, for every constituent.** -/
theorem famLevelPNat_eq_famRad {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    famLevelPNat fam x (ctrlCharOddLevel (fam.h x) (fam.sqfree x).ne_zero) = famRad fam :=
  PNat.eq (famLevel_eq_prod_support fam x)

end ZInQ.Manuscript.RC.Even.AppE

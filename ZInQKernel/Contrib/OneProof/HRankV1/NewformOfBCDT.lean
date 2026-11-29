import ZInQKernel.Contrib.OneProof.HRankV1.Interfaces
import ZInQKernel.Contrib.OneProof.HRankTwist.BCDTPrint
import ZInQKernel.Contrib.RC53Assist.BCDTPrint.Descent

set_option autoImplicit false

/-!
# hRank V1, Phase 1: `NewformOfBCDT` from Theorem A of Breuil–Conrad–Diamond–Taylor

`newformOfBCDT_holds` proves the package statement `NewformOfBCDT` (a weight-two newform of
trivial character whose prime coefficients are those of `E` outside a finite set) from the print
`HRankTwist.BCDT.BCDTThmAPrinted` (Theorem A of Breuil–Conrad–Diamond–Taylor, read with condition
(2) of their Introduction).

Route, for an elliptic curve `E/ℚ`:

1. the print gives a level `N` and an eigenform `f` on `Γ₁(N)` with `L(E, s) = L(f, s)` on a
   right half-plane;
2. uniqueness of Dirichlet coefficients gives `c_n(f) = a_n(E)` for every `n ≥ 1`
   (`coeff_eq_of_eq_cuspLSeries`);
3. by Dirichlet's theorem on primes in progressions every diamond operator fixes `f`
   (`mem_cuspFormCharSpace_one_of_eigen`), so `f` is a cusp form on `Γ₀(N)` with the same
   `q`-expansion (`cuspFormCharSpaceOneEquiv`);
4. the arithmetic Hecke bridge and the old/new decomposition give a newform `g` of level `M ∣ N`,
   trivial character, with `a_p(g) = a_p(E)` for all primes outside a finite set
   (`exists_newform_almost_all_prime_coeff`).

The print here is the restatement in `HRankTwist/BCDTPrint`, whose four definitions have the same
bodies as those of the original statement in `RC53Assist/BCDTPrint`; the two statements agree by
unfolding (`bcdtThmAPrinted_original`).
-/

namespace ZInQ.Manuscript.PoleS12.HRankV1

open UpperHalfPlane HeckeRing.GL2

/-- The restated print `HRankTwist.BCDT.BCDTThmAPrinted` is, by unfolding, the original statement
`RC53Assist.BCDTPrint.BCDTThmAPrinted`: the four definitions have identical bodies. -/
theorem bcdtThmAPrinted_original (h : HRankTwist.BCDT.BCDTThmAPrinted) :
    ZInQ.Contrib.RC53Assist.BCDTPrint.BCDTThmAPrinted :=
  h

/-- **`NewformOfBCDT` from the original statement of Theorem A.** For an elliptic curve `E/ℚ`,
the eigenform of condition (2) has the coefficients of `E` and trivial nebentypus, hence lives on
`Γ₀(N)`; Li's newform theory then gives a newform of level dividing `N`, trivial character and
the prime coefficients of `E` outside a finite set. -/
theorem newformOfBCDT_of_printed (h : ZInQ.Contrib.RC53Assist.BCDTPrint.BCDTThmAPrinted) :
    NewformOfBCDT := by
  intro E hE
  obtain ⟨N, hN, f, ⟨hf0, heig⟩, σ, hL⟩ := h E hE
  have hf := ZInQ.Contrib.RC53Assist.BCDTPrint.coeff_eq_of_eq_cuspLSeries E hf0 hL
  have hmem :=
    ZInQ.Contrib.RC53Assist.BCDTPrint.mem_cuspFormCharSpace_one_of_eigen E hE f hf heig
  set g₀ := TauCeti.cuspFormCharSpaceOneEquiv N 2 ⟨f, hmem⟩ with hg₀def
  have hg₀ : ⇑g₀ = ⇑f := TauCeti.coe_cuspFormCharSpaceOneEquiv_apply _
  have hg₀coeff : ∀ n : ℕ, 0 < n → (qExpansion 1 g₀).coeff n = (E.LFunction n : ℂ) := by
    intro n hn
    rw [show qExpansion 1 g₀ = qExpansion 1 f from congrArg (qExpansion 1) hg₀]
    exact hf n hn
  obtain ⟨M, hM, g, -, hχ, S, hS⟩ :=
    ZInQ.Contrib.RC53Assist.NewformGlueG0.exists_newform_almost_all_prime_coeff E hE N
      (Nat.pos_of_ne_zero (NeZero.ne N)) g₀ hg₀coeff
  exact ⟨M, hM, g, hχ, S, hS⟩

/-- **`NewformOfBCDT` holds**, from the restated print of Breuil–Conrad–Diamond–Taylor's
Theorem A (`HRankTwist.BCDT.BCDTThmAPrinted`). -/
theorem newformOfBCDT_holds (h : HRankTwist.BCDT.BCDTThmAPrinted) : NewformOfBCDT :=
  newformOfBCDT_of_printed (bcdtThmAPrinted_original h)

end ZInQ.Manuscript.PoleS12.HRankV1

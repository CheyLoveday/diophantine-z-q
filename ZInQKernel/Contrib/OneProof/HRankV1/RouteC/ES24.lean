import ZInQKernel.Contrib.OneProof.HRankV1.Interfaces
import ZInQKernel.Contrib.OneProof.HRankV1.Curve

/-!
# Route C: the newform of level 24 (print row) and the consumed form at the curves `E_l`

* `ES24` (PRINT): there is a newform `f` of weight `2`, level `24` and trivial character whose
  coefficients are the Dirichlet coefficients of `L(E₁, s)` at every `n > 0`, for
  `E₁ = curve 1 : y² = x³ + 2x² - 3x = x(x - 1)(x + 3)` (the model `[0, 2, 0, -3, 0]`; under
  `x ↦ x + 1` it is `[0, -1, 0, -4, 4]`, Cremona's 24A1). Ligozat, *Courbes modulaires de genre
  1*, Thm 2.2.3 (p. 18): `L(X₀(24), s) = D(f₂₄, s)`, with the local factors at the primes of bad
  reduction of p. 17 and the Euler product of `D(f, s)` at every prime (2.1.3.1); `X₀(24)` is
  `E₁` (Fricke, read as a textbook dictionary).
* `NewformOfCurves` (definition): the form of `NewformOfBCDT` that the hRank skeleton consumes,
  at the curves `E_l = curve l` with `0 < l`, `l` squarefree and `l ≡ 11 (mod 12)`: a newform of
  weight `2` and trivial character whose prime coefficients are those of `E_l` outside a finite
  set.
* `newformOfCurves_of_newformOfBCDT` (PROVED): `NewformOfBCDT` gives `NewformOfCurves`.

Kinds: definitions (`ES24` a print row) and PROVED.
-/

namespace ZInQ.Manuscript.PoleS12.HRankV1

open HeckeRing.GL2

/-- **PRINT (Ligozat, *Courbes modulaires de genre 1*, Thm 2.2.3, p. 18, with the bad-prime
factors of p. 17 and the Euler product 2.1.3.1).** There is a newform `f` of weight `2`, level
`24` and trivial character whose coefficients are those of `L(E₁, s)` at every `n > 0`, for
`E₁ = curve 1 = [0, 2, 0, -3, 0]` (Cremona 24A1). Kind: definition (a proposition). -/
def ES24 : Prop :=
  ∃ f : Newform 24 2, f.χ = 1 ∧
    ∀ n : ℕ, 0 < n → coeffN f n = (((curve (1 : ℚ)).LFunction n : ℤ) : ℂ)

/-- **The consumed form of `NewformOfBCDT` at the curves `E_l`**: for `0 < l`, `l` squarefree and
`l ≡ 11 (mod 12)`, a newform of weight `2` and trivial character whose prime coefficients are
those of `E_l = curve l` outside a finite set. Kind: definition (a proposition). -/
def NewformOfCurves : Prop :=
  ∀ l : ℕ, 0 < l → Squarefree l → l % 12 = 11 →
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S →
        coeffN g p = (((curve (l : ℚ)).LFunction p : ℤ) : ℂ)

/-- **`NewformOfBCDT` gives `NewformOfCurves`** (the curves `E_l` are elliptic for `0 < l`).
PROVED. -/
theorem newformOfCurves_of_newformOfBCDT (h : NewformOfBCDT) : NewformOfCurves :=
  fun _ hl _ _ => h _ (curve_isElliptic hl)

end ZInQ.Manuscript.PoleS12.HRankV1

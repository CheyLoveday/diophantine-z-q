import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.ES24

/-!
# Route C+: the Atkin–Li twist row (statement only)

* `kronTwo D`: the value at `2` of the quadratic character of `ℚ(√D)` for odd `D`: `0` if
  `D ≡ 3 (mod 4)` (`2` ramifies), `1` if `D ≡ 1 (mod 8)`, `-1` if `D ≡ 5 (mod 8)` (the Kronecker
  symbol `(D/2)`).
* `kronChar D n`: the quadratic character of `ℚ(√D)` at `n > 0` (the Kronecker symbol of the
  field discriminant, `D` or `4D`): `kronTwo D ^ v₂(n) · (D/m)` with `m` the odd part of `n` and
  `(D/m)` the Jacobi symbol.
* `AtkinLiTwistNewform` (PRINT, proposed): the twist of a newform of level `24` and trivial
  character by the quadratic character of `ℚ(√D)`, `D` odd, squarefree and prime to `3`, is a
  newform of trivial character (of some level), coefficient by coefficient at every `n > 0`.
  Atkin–Li, *Twists of newforms and pseudo-eigenvalues of W-operators*, Invent. Math. 48 (1978),
  Theorem 3.1, Theorem 3.2 and Corollary 3.1, with `F_χ = Σ a(n) χ(n) xⁿ` (p. 227).

Kinds: definitions; the row is a proposition, nothing here asserts it.
-/

namespace ZInQ.Manuscript.PoleS12.HRankV1.RouteC

open HeckeRing.GL2

/-- The Kronecker symbol `(D/2)` for odd `D`: `0` if `D ≡ 3 (mod 4)`, else `±1` by `D mod 8`. -/
def kronTwo (D : ℤ) : ℤ :=
  if D % 4 = 3 then 0 else if D % 8 = 1 then 1 else -1

/-- The quadratic character of `ℚ(√D)` (odd `D`) at `n`: `(D/2)^{v₂ n}` times the Jacobi symbol
of `D` at the odd part of `n`. -/
def kronChar (D : ℤ) (n : ℕ) : ℤ :=
  kronTwo D ^ padicValNat 2 n * jacobiSym D (n / 2 ^ padicValNat 2 n)

/-- **PRINT (proposed; Atkin–Li, Invent. Math. 48 (1978), Thm 3.1, Thm 3.2, Cor 3.1, p. 227 for
`F_χ`).** For a newform `f` of weight `2`, level `24` and trivial character, and every odd
squarefree `D` prime to `3`, there is a newform `h` of weight `2` and trivial character, at some
level, with `aₙ(h) = χ_D(n) aₙ(f)` for every `n > 0`, `χ_D` the quadratic character of `ℚ(√D)`.
(`3 ∤ D`: the twist does not touch the multiplicative prime `3` of the level `24`.) -/
def AtkinLiTwistNewform : Prop :=
  ∀ f : Newform 24 2, f.χ = 1 →
    ∀ D : ℤ, Squarefree D → Odd D → ¬ (3 : ℤ) ∣ D →
      ∃ (M : ℕ) (_ : NeZero M) (h : Newform M 2), h.χ = 1 ∧
        ∀ n : ℕ, 0 < n → coeffN h n = ((kronChar D n : ℤ) : ℂ) * coeffN f n

/-- The form GZ (`HRankTwist.GZThm73NonTorsionAtLevel`) consumes, at the curves `E_l`. -/
def AllNNewformOfCurves : Prop :=
  ∀ l : ℕ, 0 < l → Squarefree l → l % 12 = 11 →
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      ∀ n : ℕ, 0 < n → coeffN g n = (((ZInQ.Manuscript.curve (l : ℚ)).LFunction n : ℤ) : ℂ)

/-- The bridge to be proved after route C's edition (statement only). -/
def AtkinLiBridgeGoal : Prop := ES24 → AtkinLiTwistNewform → AllNNewformOfCurves

end ZInQ.Manuscript.PoleS12.HRankV1.RouteC

#check @ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AtkinLiTwistNewform
#check @ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AtkinLiBridgeGoal
#print ZInQ.Manuscript.PoleS12.HRankV1.RouteC.kronChar
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.RouteC.AtkinLiBridgeGoal

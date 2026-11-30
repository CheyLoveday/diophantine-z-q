import ZInQKernel.Contrib.OneProof.RC.Even.EllE1JInvariant
import ZInQKernel.Contrib.OneProof.K16EllNoCM

/-! # `E₁ : y² = x(x − 1)(x + 3)` has no complex multiplication, from Hasse's integrality of class invariants

`EllNoCMOpen` (`End_{ℚ̄}(E₁) = ℤ`, `K16EllNoCM`) from ONE printed leaf and a proof. This is an alternative to
the Momose route (`EllE1NoCMPrinted`), whose leaf is printed without proof; it does not use potentially good
reduction.

## The printed leaf

H. Hasse, *Neue Begründung der komplexen Multiplikation. Erster Teil*, J. reine angew. Math. 157 (1927),
115–139:
* p. 117, (1)–(3): `g₂ = 60 Σ′ (n₁w₁ + n₂w₂)⁻⁴`, `g₃ = 140 Σ′ (n₁w₁ + n₂w₂)⁻⁶`, `Δ = g₂³ − 27g₃²`,
  `j(w₁, w₂) = 2⁶3³ g₂³/Δ` (the standard normalization).
* Satz 8, p. 121 (verbatim): "Die absoluten Klasseninvarianten j(𝔣) von Ω sind ganze algebraische Zahlen."
  Here Ω is an imaginary quadratic field and 𝔣 runs over its absolute ideal classes (p. 120: j(𝔣) = j(a₁, a₂)
  for a basis a₁, a₂ of an ideal 𝔞 ∈ 𝔣), i.e. the classes of the maximal order. Proof on p. 121.
* Satz 7, p. 120 (verbatim): "Die Invariantengleichung J_m(t; w₁, w₂) ist ein Polynom J_m(t, j(w₁, w₂)) in t und
  j(w₁, w₂) mit ganzen rationalen Koeffizienten", where J_m(t; w₁, w₂) = ∏_{ν=1}^{ψ(m)} (t − j(M_ν(w₁, w₂))) over
  the primitive integral transformations M_ν of determinant m (so J_m is monic in t). Proof on pp. 120–121.
* The proofs of Satz 7 and Satz 8 rest on Hasse's §1 (Sätze 1–5, the q-expansion facts), which p. 117
  presents "in kurzer Skizze" without proof.

`HasseCMIntegralE1` states the consequence used, narrowly: at `E₁ = ellWa 1`, if `E₁` has complex
multiplication then `j(E₁)`, as a complex number, is an algebraic integer.

## From the hypothesis to Hasse's statement (labelled, not formalized)

1. **TauCeti's endomorphisms** (TRANSCRIPTION, as for Momose, `EllE1NoCMPrinted` (i)): `¬ EllNoCMOpen` gives an
   isogeny endomorphism `f` of `E₁` over `ℚ̄` (TauCeti's `Isogeny.Hom`) that is not `n • id`; it is read as an
   endomorphism of the algebraic curve `E₁/ℚ̄` other than `[n]`.
2. **Base change to `ℂ`** (our step, as Momose (ii)): along `ℚ̄ ⊆ ℂ`, `f` stays an endomorphism other than `[n]`.
3. **Algebraic ⇒ holomorphic** (our step): a regular map of curves over `ℂ` is holomorphic, so `f` is a holomorphic
   self-map of `E₁(ℂ)` fixing `O`. Only this direction is used (Milne, EC2, p. 100, asserts both directions without
   proof).
4. **Uniformization and multipliers** (Milne, *Elliptic Curves*, 2nd ed.): Thm 3.10, p. 96, "Every elliptic curve E
   over ℂ is isomorphic to E(Λ) for some lattice Λ" (argument printed; it uses V, 2.2, j: ℍ → ℂ surjective, whose
   q-expansion inputs are recalled from Serre 1973, VII); Prop 3.7 (p. 95) and Cor 3.9 (p. 96), `ℂ/Λ ≅ E(Λ)(ℂ)` as
   Riemann surfaces and groups (proved); Prop 3.3 (p. 94), holomorphic maps `ℂ/Λ → ℂ/Λ′` fixing `0` are `[z] ↦ [αz]`
   with `αΛ ⊆ Λ′` (proved); p. 96, `j(Λ) = 1728 g₄(Λ)³/(g₄(Λ)³ − 27 g₆(Λ)²)`. So `f` is `[z] ↦ [αz]` with `α ∉ ℤ`,
   `αΛ ⊆ Λ`, and `j(E₁) = j(Λ)` (`j` is invariant under change of model).
5. **The order** (our step): `α ∉ ℤ`, `αΛ ⊆ Λ` makes `α` imaginary quadratic and `𝒪 := {β : βΛ ⊆ Λ}` an order of
   conductor `f` in `Ω = ℚ(α)`. The sublattice `Λ ⊂ 𝒪_Ω Λ` has cyclic quotient of order `f`, so `Λ` is the image of a
   basis of `𝒪_Ω Λ` under a primitive integral transformation of determinant `f`; hence `j(Λ)` is a root of
   `J_f(t, j(𝒪_Ω Λ))`, monic in `t` with coefficients in `ℤ[j(𝒪_Ω Λ)]` (Satz 7), and `j(𝒪_Ω Λ)` is an algebraic
   integer (Satz 8: `𝒪_Ω Λ` is homothetic to an ideal of `Ω`). So `j(E₁) = j(Λ)` is an algebraic integer. For
   `f = 1`, Satz 8 applies directly.

## PROVED

* `not_isIntegral_ellWa_one_j`: `j(E₁) = 35152/9` (`ellWa_one_j`) is not an algebraic integer in `ℂ` (`ℤ` is
  integrally closed in `ℚ`, and `j(E₁)` is not an integer, `ellWa_one_j_not_int`).
* `ellNoCMOpen_of_hasse`: `HasseCMIntegralE1 → EllNoCMOpen`.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open WeierstrassCurve ZInQ.Contrib.K16KatoTwist

/-- **`j(E₁)` is not an algebraic integer** (PROVED): `j(E₁) = 35152/9 ∈ ℚ ∖ ℤ`, and a rational algebraic
integer is an integer. -/
theorem not_isIntegral_ellWa_one_j :
    ¬ IsIntegral ℤ ((@WeierstrassCurve.j ℚ _ (ellWa 1) (ellWa_isElliptic one_ne_zero) : ℚ) : ℂ) := by
  intro h
  rw [← eq_ratCast (algebraMap ℚ ℂ), isIntegral_algebraMap_iff] at h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ellWa_one_j_not_int ⟨n, by rw [← hn, eq_intCast]⟩

/-- **Hasse, Crelle 157 (1927), Satz 7 and Satz 8, at `E₁`** (PRINTED leaf; see the module docstring for the
verbatim statements and the steps from `¬ EllNoCMOpen` to Hasse's statement): if `E₁` has complex
multiplication, then `j(E₁)` is an algebraic integer. -/
def HasseCMIntegralE1 : Prop :=
  ¬ EllNoCMOpen →
    IsIntegral ℤ ((@WeierstrassCurve.j ℚ _ (ellWa 1) (ellWa_isElliptic one_ne_zero) : ℚ) : ℂ)

/-- **`EllNoCMOpen` from Hasse's printed theorems** (PROVED). -/
theorem ellNoCMOpen_of_hasse (h : HasseCMIntegralE1) : EllNoCMOpen := by
  by_contra hn
  exact not_isIntegral_ellWa_one_j (h hn)

end ZInQ.Manuscript.RC.Even

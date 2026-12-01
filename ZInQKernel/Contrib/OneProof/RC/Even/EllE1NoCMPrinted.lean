import ZInQKernel.Contrib.OneProof.RC.Even.EllE1JInvariant
import ZInQKernel.Contrib.OneProof.K16EllNoCM
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # `E₁ : y² = x(x − 1)(x + 3)` has no complex multiplication, from Momose's printed theorem

`EllNoCMOpen` (`End_{ℚ̄}(E₁) = ℤ`, `K16EllNoCM`) from ONE printed leaf and a proof.

## The printed leaf

F. Momose, *Isogenies of prime degree over number fields*, Compositio Math. 97 (1995), p. 346
(verbatim): "The elliptic curves with complex multiplication have everywhere potentially good
reduction." The setting (pp. 329–330) is elliptic curves "defined over algebraic number fields", with
complex multiplication meaning complex multiplication by an order `𝒪` of an imaginary quadratic field.
Momose gives no proof there and defines neither term.

`MomoseCMPotGoodE1` states this narrowly: at `E₁ = ellWa 1` and at the prime `3` only.

## TRANSCRIPTIONS (labelled, not formalized)

* **Potentially good reduction.** `PotGoodAt E p` (defined concretely): for some number field `K` and some
  valuation subring `A` of `K` in which `p` is not a unit (a place of `K` above `p`), `E ⊗ K` is isomorphic
  over `K` to a Weierstrass curve with coefficients in `A` and discriminant a unit of `A`. That is, `E`
  acquires good reduction over a finite extension at a place above `p`. Reading Momose's undefined
  "potentially good reduction" as this (the standard notion) is our step.
* **Complex multiplication.** The leaf's hypothesis is `¬ EllNoCMOpen`: some endomorphism of `E₁` over
  `ℚ̄`, in TauCeti's isogeny form, is not multiplication by an integer. Reading this as "complex
  multiplication" in Momose's sense uses three steps, none formalized here:
  (i) TauCeti's `Isogeny.Hom` endomorphisms are the usual `End_{ℚ̄}(E₁)`;
  (ii) `End_{ℚ̄}(E₁) ⊆ End_ℂ(E₁)`;
  (iii) the classification printed in Milne, *Elliptic Curves* (2nd ed.), III §3, p. 100, main text:
  "Therefore, the endomorphism ring of an elliptic curve E over ℂ is
  either ℤ or an order in an imaginary quadratic field ℚ[√−d]. In the second case, we say that the curve
  E has complex multiplication."

## PROVED

* **`not_potGoodAt_ellWa_one_three`**: `E₁` never acquires good reduction above `3`. If `C • W_K = E₁_K`,
  then `208 = u⁻⁴ c₄(W)` and `2304 = u⁻¹² Δ(W)`, so `208³ Δ(W) = 2304 c₄(W)³`. With
  `t = c₄(W)³ Δ(W)⁻¹ ∈ A` this gives `8998912 = 2304 t` in `A`, hence `1 = 3 (768 t − 2999637)`, so `3`
  would be a unit of `A`. (This is `v₃(j(E₁)) = −2 < 0`, `EllE1JInvariant`.) Cross-check, not used:
  Milne, EC2, pp. 60–61, "good and nodal reduction are not changed by a field extension", with
  `E₁` nodal at `3` (`EllE1Reduction3`).
* **`ellNoCMOpen_of_printed`**: `MomoseCMPotGoodE1 → EllNoCMOpen`.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open WeierstrassCurve ZInQ.Contrib.K16KatoTwist

/-- **Potentially good reduction at `p`** (concrete; reading it as Momose's notion is a TRANSCRIPTION):
over some number field `K`, at some place `A` of `K` above `p`, `E ⊗ K` is isomorphic to a Weierstrass
curve over `A` with unit discriminant. -/
def PotGoodAt (E : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (A : ValuationSubring K),
    ¬ IsUnit ((p : ℤ) : A) ∧ ∃ (W : WeierstrassCurve A) (C : VariableChange K),
      C • W.map (algebraMap A K) = E.baseChange K ∧ IsUnit W.Δ

/-- **`E₁` has no potentially good reduction at `3`** (PROVED). -/
theorem not_potGoodAt_ellWa_one_three : ¬ PotGoodAt (ellWa 1) 3 := by
  rintro ⟨K, _, _, A, h3, W, C, hC, hΔ⟩
  have hinj : Function.Injective (algebraMap A K) := Subtype.val_injective
  have hc := congrArg WeierstrassCurve.c₄ hC
  have hd := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_c₄, map_c₄, baseChange, map_c₄, ellWa_one_c₄] at hc
  rw [variableChange_Δ, map_Δ, baseChange, map_Δ, ellWa_one_Δ] at hd
  set v : K := ((C.u⁻¹ : Kˣ) : K)
  set c : K := algebraMap A K W.c₄
  set d : K := algebraMap A K W.Δ
  have hc' : v ^ 4 * c = 208 := by rw [hc]; norm_num
  have hd' : v ^ 12 * d = 2304 := by rw [hd]; norm_num
  have key : (208 : K) ^ 3 * d = 2304 * c ^ 3 := by
    rw [← hc', ← hd']
    ring
  set δ : Aˣ := hΔ.unit
  have hδ : algebraMap A K (↑δ⁻¹ : A) * d = 1 := by
    have hdδ : d = algebraMap A K (δ : A) := by rw [IsUnit.unit_spec]
    rw [hdδ, ← map_mul, Units.inv_mul, map_one]
  set t : A := W.c₄ ^ 3 * ↑δ⁻¹
  have ht : (8998912 : A) = 2304 * t := by
    apply hinj
    have e : algebraMap A K (2304 * t) = 2304 * c ^ 3 * algebraMap A K (↑δ⁻¹ : A) := by
      simp only [t, map_mul, map_pow, map_ofNat]
      ring
    rw [e, map_ofNat, ← key]
    linear_combination (-(208 : K) ^ 3) * hδ
  apply h3
  refine IsUnit.of_mul_eq_one (768 * t - 2999637) ?_
  push_cast
  linear_combination (-1 : A) * ht

/-- **Momose, Compositio Math. 97 (1995), p. 346, at `E₁` and `3`** (PRINTED leaf; see the module
docstring for the verbatim statement and the two TRANSCRIPTIONs): if `E₁` has complex multiplication,
it has potentially good reduction at `3`. -/
def MomoseCMPotGoodE1 : Prop :=
  ¬ EllNoCMOpen → PotGoodAt (ellWa 1) 3

/-- **`EllNoCMOpen` from Momose's printed theorem** (PROVED). -/
theorem ellNoCMOpen_of_printed (h : MomoseCMPotGoodE1) : EllNoCMOpen := by
  by_contra hn
  exact not_potGoodAt_ellWa_one_three (h hn)

end ZInQ.Manuscript.RC.Even

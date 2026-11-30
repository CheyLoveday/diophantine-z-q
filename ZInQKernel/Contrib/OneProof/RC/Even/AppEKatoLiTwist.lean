import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteATwist

/-!
# App E: the sign of a quadratic twist from Li's Theorem 8

`AtkinLiTwistSign` (`AppEKatoRouteATwist`) is derived here from a leaf in the exact printed form of Li's
Theorem 8, read for curves.

* `RootNumberAtC E N w`: `RootNumberAt` with a complex constant `w`; `rootNumberAt_of_rootNumberAtC`.
* `liChi D₀`: the quadratic character of `(ℤ/D₀)ˣ` with values in `ℂ`
  (`quadraticChar (ZMod D₀)` composed with `ℤ → ℂ`).
* **`LiTwistRootNumber`** (LEAF): for `E` with root number `w` at level `N` and a prime `D₀ ≡ 1 mod 4`
  not dividing `N`, the twist `E^{D₀}` has the complex constant
  `C_χ = w · (g(χ)/g(χ̄)) · χ(−N)` at level `N D₀²`, for `χ = liChi D₀` and the Gauss sums
  `g(χ) = Σ_{y mod D₀} χ(y) e^{2πiy/D₀}` (`gaussSum χ ZMod.stdAddChar`).
* `liChi_gaussSum_div`: `g(χ)/g(χ̄) = 1` (`χ` is quadratic, so `χ̄ = χ`, and `g(χ) ≠ 0` by `gaussSum_sq`).
* `liChi_neg_eq_jacobiSym`: `χ(−N) = (−N / D₀)`.
* **`atkinLiTwistSign_of_li : LiTwistRootNumber → AtkinLiTwistSign`** (PROVED).

## The leaf and its readings

`LiTwistRootNumber` is Li, *Newforms and functional equations*, Math. Ann. 212 (1975), Theorem 8, p. 306
(proof printed, pp. 304–306): for `F ∈ C_ε(M, 1)` with `F = C₁ i^k F|K|H_M`, condition (A),
`Λ_χ(s) = C_χ M^{k/2−s} Λ̃_χ(k − s)`, holds for every primitive `χ` of conductor `f_χ` prime to `M`, with
`C_χ = C₁ · (g(χ)/g(χ̄)) · χ(−M) · ε(f_χ)`. The reading for curves uses the following, each stated in a
cited source:

1. **Hecke's equivalence**, behind Li's condition (A) (Li p. 304 says "It is known"): Hecke, *Über die
   Bestimmung Dirichletscher Reihen durch ihre Funktionalgleichung*, Math. Ann. 112 (1936), §§1–2,
   pp. 664–672 (Hauptsatz p. 672; the Mellin-transform proof pp. 670–671).
2. **The normalization `w = C₁` at `k = 2`**: Hecke's signature `{λ, k, γ}` (p. 665) at `λ = √N`, with Li's
   slash conventions (p. 286) and `H_N = (0 −1; N 0)` (p. 296), gives `γ = λ_N i^k`; at `k = 2`,
   `w = γ = −λ_N = C₁`. For real coefficients `F|K = F`, and the `M^{k/2−s}` of (A) together with the
   `(m/2π)^s` of `Λ_χ` is the completed `L`-function `completedL (N D₀²)` of the twist. Li's (A) reads
   `Λ_χ(s) = C_χ Λ̃_χ(k − s)`, `RootNumberAt` reads `Λ(2 − s) = w Λ(s)`; for the quadratic `χ` here
   `g(χ) = g(χ̄)` and `C_χ = ±1`, so the two orientations agree.
3. **`L(E^{D₀}, s) = L(f_E ⊗ χ, s)`**: BCDT gives the newform `f_E` of level `N` for `E`, and strong
   multiplicity one (Li, Thm. 5, p. 298, proof pp. 298–300) identifies the twist's newform.
4. **The exact level `N D₀²`**: Atkin–Li, Invent. Math. 48 (1978), Prop. 3.1, p. 227 (proof pp. 227–228)
   puts `f_E ⊗ χ` in level `N D₀²`, and Li, Thm. 9, p. 308 (newform criterion) makes it a newform there.
5. **`ε` trivial**: BCDT's `f_E` has trivial character (`Γ₀(N)`), so `ε(f_χ) = 1` and `C₁` is `f_E`'s sign.

Atkin–Li's p. 228 twist statement ("We state without proofs") is not used.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.CloudB3RC53

/-- **`E` has complex root number `w` at level `N`**: `RootNumberAt` with `w ∈ ℂ`. -/
def RootNumberAtC (E : WeierstrassCurve ℚ) (N : ℕ) (w : ℂ) : Prop :=
  0 < N ∧ ∃ F : ℂ → ℂ, IsLContinuation E F ∧
    ∀ s : ℂ, 0 < s.re → s.re < 2 → completedL N F (2 - s) = w * completedL N F s

/-- An integer complex root number is a root number (PROVED). -/
theorem rootNumberAt_of_rootNumberAtC {E : WeierstrassCurve ℚ} {N : ℕ} {w : ℤ}
    (h : RootNumberAtC E N (w : ℂ)) : RootNumberAt E N w :=
  h

/-- The quadratic character mod `D₀` with complex values. -/
def liChi (D₀ : ℕ) [Fact D₀.Prime] : MulChar (ZMod D₀) ℂ :=
  (quadraticChar (ZMod D₀)).ringHomComp (Int.castRingHom ℂ)

/-- **Li's Theorem 8 for quadratic twists of curves** (LEAF: Li, Math. Ann. 212 (1975), Thm. 8, p. 306,
read for curves; see the module docstring for the readings): for `E` with root number `w` at level `N`
and a prime `D₀ ≡ 1 mod 4` not dividing `N`, `E^{D₀}` has the constant
`w · (g(χ)/g(χ̄)) · χ(−N)` at level `N D₀²`, `χ = liChi D₀`. -/
def LiTwistRootNumber : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) (w : ℤ), RootNumberAt E N w →
    ∀ (D₀ : ℕ) [Fact D₀.Prime], D₀ % 4 = 1 → ¬ D₀ ∣ N →
      RootNumberAtC (qtwist E ((D₀ : ℤ) : ℚ)) (N * D₀ ^ 2)
        ((w : ℂ) * (gaussSum (liChi D₀) ZMod.stdAddChar / gaussSum (liChi D₀)⁻¹ ZMod.stdAddChar) *
          liChi D₀ (-(N : ZMod D₀)))

section Compute

variable (D₀ : ℕ) [Fact D₀.Prime]

theorem liChi_isQuadratic : (liChi D₀).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod D₀)).comp _

theorem liChi_inv : (liChi D₀)⁻¹ = liChi D₀ :=
  (liChi_isQuadratic D₀).inv

theorem liChi_ne_one (hD₀ : D₀ ≠ 2) : liChi D₀ ≠ 1 := by
  have hc : ringChar (ZMod D₀) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp (quadraticChar_ne_one hc)
  refine MulChar.ne_one_iff.mpr ⟨a, ?_⟩
  rw [liChi, MulChar.ringHomComp_apply]
  intro h1
  apply ha
  have h2 : ((quadraticChar (ZMod D₀) (a : ZMod D₀) : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    rw [Int.cast_one]
    exact h1
  exact_mod_cast h2

theorem liChi_neg_one_ne_zero : liChi D₀ (-1) ≠ 0 := by
  intro h0
  have h1 : liChi D₀ ((-1) * (-1)) = liChi D₀ (-1) * liChi D₀ (-1) := map_mul _ _ _
  rw [neg_one_mul, neg_neg, map_one, h0, zero_mul] at h1
  exact one_ne_zero h1

theorem liChi_gaussSum_ne_zero (hD₀ : D₀ ≠ 2) : gaussSum (liChi D₀) ZMod.stdAddChar ≠ 0 := by
  intro h
  have h2 := gaussSum_sq (liChi_ne_one D₀ hD₀) (liChi_isQuadratic D₀) (ZMod.isPrimitive_stdAddChar D₀)
  rw [h, zero_pow two_ne_zero, ZMod.card] at h2
  exact mul_ne_zero (liChi_neg_one_ne_zero D₀) (Nat.cast_ne_zero.mpr (Fact.out : D₀.Prime).ne_zero) h2.symm

/-- `g(χ)/g(χ̄) = 1` for the quadratic `χ` (PROVED). -/
theorem liChi_gaussSum_div (hD₀ : D₀ ≠ 2) :
    gaussSum (liChi D₀) ZMod.stdAddChar / gaussSum (liChi D₀)⁻¹ ZMod.stdAddChar = 1 := by
  rw [liChi_inv, div_self (liChi_gaussSum_ne_zero D₀ hD₀)]

/-- `χ(−N) = (−N / D₀)` (PROVED). -/
theorem liChi_neg_eq_jacobiSym (N : ℕ) :
    liChi D₀ (-(N : ZMod D₀)) = (jacobiSym (-(N : ℤ)) D₀ : ℂ) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simp only [liChi, legendreSym, MulChar.ringHomComp_apply, Int.coe_castRingHom, Int.cast_neg, Int.cast_natCast]

end Compute

/-- **`AtkinLiTwistSign` from Li's Theorem 8** (PROVED). -/
theorem atkinLiTwistSign_of_li (h : LiTwistRootNumber) : AtkinLiTwistSign := by
  intro E _ N w hw D₀ hD₀ hD₀4 hND₀
  have : Fact D₀.Prime := ⟨hD₀⟩
  have hD₀2 : D₀ ≠ 2 := by
    rintro rfl
    norm_num at hD₀4
  have hC := h E N w hw D₀ hD₀4 hND₀
  rw [liChi_gaussSum_div D₀ hD₀2, mul_one, liChi_neg_eq_jacobiSym] at hC
  apply rootNumberAt_of_rootNumberAtC
  push_cast
  exact hC

end ZInQ.Manuscript.RC.Even.ExpStar

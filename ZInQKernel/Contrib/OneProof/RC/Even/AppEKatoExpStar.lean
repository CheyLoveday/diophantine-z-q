import ZInQKernel.Contrib.OneProof.K16KatoZeta
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.Complex.Exponential

/-!
# App E, lane (d): Kato's Theorems 9.7 and 6.6 on the data of the zeta system

The witness of Appendix E is a newform representation `W : KatoNewformRep E'` with a zeta system
`Z : KatoZetaSystem W M`. This file states, on the de Rham / dual-exponential fields of `Z`, the two printed
results that App E uses for (K12)–(K13) (tex 7119–7146), specialised to `k = 2`, `p = 2`, `F = ℚ`,
`λ = (2)`, `F_λ = ℚ₂`, and `ξ ∈ SL₂(ℤ)`:

* `KatoThm9_7 Z` — Kato, Astérisque 295, Theorem 9.7, p. 189;
* `KatoThm6_6 Z` — Kato, Theorem 6.6 (1), second display, p. 163, with `(u, v)` from (4.2.4), p. 143.

The side conditions are those of (8.1.2)–(8.1.3), p. 180 and (5.1.1), p. 152, (5.2.1)–(5.2.2), p. 153.
For `k = 2` the printed conditions "1 ⩽ r ⩽ k − 1, and at least one of r, r′ is k − 1" (9.7) and
"1 ⩽ r′ ⩽ k − 1" (8.1.2) force `r = r′ = 1` (TRANSCRIPTION), which is what tex 7166–7168 uses; so the
fields `Z.zloc m c d ξ S` and `Z.zdR m c d ξ S` are `_{c,d}z_m^{(2)}(f, 1, 1, ξ, S)` (localized) and
`_{c,d}z_m(f, 1, 1, ξ, S)`.

Conventions (TRANSCRIPTION, ours): `σ_b ∈ Gal(ℚ(ζ_m)/ℚ)` is `ζ ↦ ζ^b`; the complex period map
`per_f` is extended to `S(f) ⊗ ℚ(ζ_m)` through an embedding `ι : ℚ(ζ_m) → ℂ` sending the chosen primitive
root to `e^{2πi/m}`; `( )^±` is the part of `ℂ ⊗ V_ℚ(f)` on which `ι_B` (complex conjugation on the Betti
side) acts by `±1`; and `Z.LS S m χ` is `L_S(f, χ, 1)`. The identification `L_S(f*, χ, 1) = L_S(f, χ, 1)`
(`f* = Σ ā_n qⁿ = f` for rational `a_n`, Kato 6.5) is not a convention: it is PROVED in lane (e)'s module
`AppEKatoDualCoeff`.
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular Polynomial TensorProduct

/-- The chosen primitive `m`-th root of unity of `ℚ(ζ_m)`. -/
def cycZeta (m : ℕ) [NeZero m] : CyclotomicField m ℚ := by
  have _inst : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne m⟩
  have _inst2 : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  exact IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)

/-- `σ_b ∈ Gal(ℚ(ζ_m)/ℚ)`, `ζ ↦ ζ^b`, for `b ∈ (ℤ/m)^×`. -/
def cycSigma (m : ℕ) [NeZero m] (b : (ZMod m)ˣ) : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ := by
  have _inst : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne m⟩
  have _inst2 : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  exact (IsCyclotomicExtension.autEquivPow (CyclotomicField m ℚ)
    (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne m)))).symm b

section System

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- `per_f` extended to `S(f) ⊗ ℚ(ζ_m)` through an embedding `ι : ℚ(ζ_m) → ℂ`:
`x ⊗ y ↦ ι(y) · per_f(x)`. -/
def perC (Z : KatoZetaSystem W M) (m : ℕ) (ι : CyclotomicField m ℚ →ₐ[ℚ] ℂ) :
    TensorProduct ℚ Z.Sf (CyclotomicField m ℚ) →ₗ[ℚ] TensorProduct ℚ ℂ Z.VB :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun x y => (ι y) • Z.perf x)
    (fun x x' y => by rw [map_add, smul_add])
    (fun c x y => by rw [map_smul, smul_comm])
    (fun x y y' => by rw [map_add, add_smul])
    (fun c x y => by rw [map_rat_smul ι c y, smul_assoc]))

/-- The `±`-part of `ℂ ⊗ V_ℚ(f)` for the sign `ε = ±1`: `x^ε = (x + ε · ι_B x) / 2`, where `ι_B`
acts on the Betti factor (a `ℂ`-linear map). -/
def pmPart (Z : KatoZetaSystem W M) (ε : ℂ) :
    TensorProduct ℚ ℂ Z.VB →ₗ[ℂ] TensorProduct ℚ ℂ Z.VB :=
  (1 / 2 : ℂ) • (LinearMap.id + ε • LinearMap.baseChange ℂ Z.ιB)

/-- The side conditions (5.1.1) for `ξ ∈ SL₂(ℤ)`: "S is a non-empty finite set of prime numbers containing
prime(mN)". -/
def SideS (W : KatoNewformRep E') (m : ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ (∀ q ∈ S, q.Prime) ∧ (m * W.N).primeFactors ⊆ S

/-- **Kato, Theorem 9.7, p. 189** (`k = 2`, `r = r′ = 1`, `p = 2`, `F_λ = ℚ₂`). Verbatim: "Theorem 9.7. — Let
the notation be as in (8.1.3). Assume 1 ⩽ r ⩽ k − 1, and at least one of r, r′ is k − 1. Let F, λ, F_λ be
as in 8.3. Then the map exp*_f : H¹(ℚ(ζ_m) ⊗ ℚ_p, V_{F_λ}(f)(k − r)) → S(f) ⊗_F F_λ ⊗ ℚ(ζ_m) sends the
image of _{c,d}z_m^{(p)}(f, r, r′, ξ, S) to _{c,d}z_m(f, r, r′, ξ, S) ∈ S(f) ⊗ ℚ(ζ_m) ⊂ S(f) ⊗_F F_λ ⊗
ℚ(ζ_m). This follows from Thm. 9.6."
(8.1.2)–(8.1.3), p. 180: "… where N, m ⩾ 1, ξ, S are as in (5.1.1), p ∈ S, and r, r′, c, d are integers
satisfying 1 ⩽ r′ ⩽ k − 1, prime(cd) ∩ S = ∅, (cd, 6) = 1, (d, N) = 1. (8.1.3) _{c,d}z_m^{(p)}(f, r, r′,
ξ, S) ∈ H¹(ℤ[1/p, ζ_m], V_{O_λ}(f)(k − r)) where m ⩾ 1, f … is a normalized newform …, ξ, S, r, r′, c, d
are as in (8.1.2)". -/
def KatoThm9_7 (Z : KatoZetaSystem W M) : Prop :=
  ∀ (m : ℕ) (c d : ℤ) (ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : Finset ℕ),
    1 ≤ m → SideS W m S → 2 ∈ S → Disjoint (c * d).natAbs.primeFactors S →
      Int.gcd (c * d) 6 = 1 → Int.gcd d W.N = 1 →
        Z.expStarF m (Z.zloc m c d ξ S) = (1 : ℚ_[2]) ⊗ₜ[ℚ] Z.zdR m c d ξ S

/-- **Kato, Theorem 6.6 (1), second display, p. 163** (`k = 2`, `r = r′ = 1`, `ξ ∈ SL₂(ℤ)`). Verbatim:
"Theorem 6.6. — Let ξ, S be as in (5.1.1). Let χ : (ℤ/m)^× → ℂ^× be a character. … Next let r, r′, c, d be
integers satisfying (5.2.1) (5.2.2). In the case ξ ∈ SL₂(ℤ), assume c ≡ d ≡ 1 mod N. Let ± = (−1)^{k−r−1}
χ(−1) and let u, v ∈ ℤ be as in (4.2.4). Then Σ_{b∈(ℤ/m)^×} χ(b) per_f(σ_b(_{c,d}z_m(f, r, r′, ξ, S)))^± =
L_S(f*, χ, r) · (2πi)^{k−r−1} · γ^± where … γ = (c² − c^u χ̄(c))(d² − d^v χ̄(d))δ(f, r′, ξ) in the case
ξ ∈ SL₂(ℤ)." (5.2.2), p. 153: "prime(cd) ∩ S = ∅, and (d, N) = 1." (4.2.4), p. 143: "(u, v) = (r + 2 − k, r)
if r′ = k − 1, (k − r′, r′) if r = k − 1." At `k = 2`, `r = r′ = 1`: `± = χ(−1)`, `(u, v) = (1, 1)`,
`(2πi)^{k−r−1} = 1`. (The misprint "δ(f, r, r′, a(A))" of the source is in the case `ξ = a(A)`, not used.)
The embedding `ι` is any one sending the chosen primitive root to `e^{2πi/m}` (the statement is the same
for all such `ι`). -/
def KatoThm6_6 (Z : KatoZetaSystem W M) : Prop :=
  ∀ (m : ℕ) [NeZero m] (ξ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : Finset ℕ) (c d : ℤ)
    (χ : DirichletCharacter ℂ m) (ι : CyclotomicField m ℚ →ₐ[ℚ] ℂ),
    ι (cycZeta m) = Complex.exp (2 * Real.pi * Complex.I / m) →
    SideS W m S → Disjoint (c * d).natAbs.primeFactors S → Int.gcd d W.N = 1 →
      c ≡ 1 [ZMOD W.N] → d ≡ 1 [ZMOD W.N] →
        ∑ b : (ZMod m)ˣ, χ b • pmPart Z (χ (-1))
            (perC Z m ι (LinearMap.lTensor Z.Sf (cycSigma m b).toLinearMap (Z.zdR m c d ξ S))) =
          Z.LS S m χ • pmPart Z (χ (-1))
            ((((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ (c : ZMod m))) *
                ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ (d : ZMod m)))) •
              ((1 : ℂ) ⊗ₜ[ℚ] Z.δ ξ))

end System

end ZInQ.Manuscript.RC.Even.ExpStar

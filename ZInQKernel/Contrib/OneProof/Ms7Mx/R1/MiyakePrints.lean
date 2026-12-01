import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Three printed statements on the eigenvalue `a(q)` at a prime of the level, in print form

`OggThm3` and `OggThm4` are direct instances of printed theorems; `LiNewformFE` restates a claim
of the running text (see below). All are written with the print's own operators on functions on
the upper half plane.

* A. P. Ogg, *On the eigenvalues of Hecke operators*, Math. Ann. 179 (1969) 101–108. Notation
  (p. 101): for a real matrix of positive determinant, `f|(a b; c d)(τ) = (cτ + d)^{-k} f((aτ +
  b)/(cτ + d))`; `M(k, N, ε)` is the space of modular forms for `Γ₀(N)` of weight `k` and
  character `ε`, i.e. `f|(a b; c d) = ε(d) f` on `Γ₀(N)`, holomorphic and regular at the cusps;
  `H_N = (0 -1; N 0)`. For `p ∣ N`, `T(p^e) = (p^e)^{k-1} ∑_{l mod p^e} (1 0; 0 p^e) U^l` (p. 107,
  proof of Theorem 4), where `U = (1 1; 0 1)`, so that `(1 0; 0 p^e) U^l = (1 l; 0 p^e)`; `T_p` for
  `p ∣ N` is `T(p)` (p. 102). The operator `K` is `f|K(τ) = \overline{f(-τ̄)}` (p. 106).
  - `OggThm3`: Theorem 3, p. 105.
  - `OggThm4`: Theorem 4, p. 107.
* W.-C. W. Li, *Newforms and functional equations*, Math. Ann. 212 (1975) 285–315. Notation
  (p. 285): `F|(a b; c d)(τ) = (ad - bc)^{k/2} (cτ + d)^{-k} F((aτ + b)/(cτ + d))`; `C_ε(M, 1)`
  is the space of cusp forms for `Γ₁(M)` of weight `k` with `F|(a b; c d) = ε(d) F` on `Γ₀(M)`;
  `F|T_p` has the expansion `∑ (ε(p) p^{k-1} a(n/p) + a(np)) z^n` for `p ∤ M` (p. 287); a newform
  is a nonzero form of `C_ε⁺(M, 1)` (the orthogonal complement of the space `C_ε⁻(M, 1)` spanned
  by oldforms) which is a common eigenform of all `T_p` with `p ∤ M`, normalized if `a(1) = 1`
  (p. 294); `F|H_M = F|(0 -1; M 0)` (p. 296).
  - `LiNewformFE`: the statement on p. 296, "Now let `F` be a normalized newform in `C_ε(M, 1)`.
    The above discussion tells us `F|K` is a normalized newform in `C_ε̄(M, 1)` and `F|H_M = γ F|K`
    for some constant `γ`", in its second clause. It is a claim in running text, not a numbered
    theorem. Its reasons (pp. 292–296): multiplicity one in `C_ε⁺(M, 1)` (from Theorem 2,
    p. 292); `K` maps `C_ε⁺(M, 1)` onto `C_ε̄⁺(M, 1)` and `C_ε⁻(M, 1)` onto `C_ε̄⁻(M, 1)`, and so
    does `H_M`; `T_p` commutes with `K`; `H_M T_p = ε̄(p) T_p H_M`; and `ε̄(p) λ_p = λ̄_p`.
    The final adapter does not use this statement: the functional equation is proved from the
    Fricke involution instead.

The space `C_ε⁺(M, 1)` is read as the intersection of the character space with the new subspace
`TauCeti.cuspFormsNew M k`, the orthogonal complement of the span of the level raises from the
proper divisor levels.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R1

open UpperHalfPlane CongruenceSubgroup Matrix
open scoped ComplexConjugate MatrixGroups

/-- The print's slash, `f|(a b; c d)(τ) = (cτ + d)^{-k} f((aτ + b)/(cτ + d))` (Ogg, p. 101), for
a real matrix of positive determinant. -/
def oggSlash (k : ℤ) (a b c d : ℝ) (f : ℍ → ℂ) : ℍ → ℂ := fun τ =>
  ((c : ℂ) * τ + d) ^ (-k) * f (UpperHalfPlane.ofComplex (((a : ℂ) * τ + b) / ((c : ℂ) * τ + d)))

/-- Ogg's `T(n) = n^{k-1} ∑_{l mod n} (1 l; 0 n)` on functions (p. 107, at `n = p^e`). -/
def oggT (k : ℤ) (n : ℕ) (f : ℍ → ℂ) : ℍ → ℂ := fun τ =>
  (n : ℂ) ^ (k - 1) * ∑ l : Fin n, oggSlash k 1 (l : ℝ) 0 (n : ℝ) f τ

/-- Ogg's `H_N = (0 -1; N 0)` acting by the slash of p. 101. -/
def oggH (k : ℤ) (N : ℕ) (f : ℍ → ℂ) : ℍ → ℂ := oggSlash k 0 (-1) (N : ℝ) 0 f

/-- The operator `K`: `f|K(τ) = \overline{f(-τ̄)}` (Ogg, p. 106; Li, p. 296). -/
def oggK (f : ℍ → ℂ) : ℍ → ℂ := fun τ =>
  conj (f (UpperHalfPlane.ofComplex (-(conj (τ : ℂ)))))

/-- Ogg's space `M(k, N, ε)`: the function of a modular form for `Γ₁(N)` of weight `k` with
`f|(a b; c d) = ε(d) f` for `(a b; c d) ∈ Γ₀(N)`. -/
def OggM (k : ℤ) (N : ℕ) (ε : DirichletCharacter ℂ N) (f : ℍ → ℂ) : Prop :=
  (∃ F : ModularForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k, ⇑F = f) ∧
    ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N →
      oggSlash k ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) f =
        ε ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ZMod N) • f

/-- **Ogg, Math. Ann. 179 (1969), Theorem 3, p. 105** (PRINT). "Let `p² ∣ N`, and `f ∈ M(k, N,
ε)`, `f ∉ M(k, N/p, ε)`, with `f|T_p = c_p·f`. Then `c_p = 0` if and only if `ε` is a character
modulo `N/p`." Here `f ∉ M(k, N/p, ε)` is: `f ≠ 0`, and `f` is not the function of a form of
level `N/p` whose character `ε'` modulo `N/p` induces `ε`. -/
def OggThm3 : Prop :=
  ∀ (k : ℤ) (N p : ℕ) [NeZero N] (_ : p.Prime) (hpN : p ∣ N) (ε : DirichletCharacter ℂ N)
    (f : ℍ → ℂ) (c : ℂ), 0 < k → p ^ 2 ∣ N → OggM k N ε f → f ≠ 0 →
    (¬ ∃ ε' : DirichletCharacter ℂ (N / p),
      ε = DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hpN) ε' ∧ OggM k (N / p) ε' f) →
    oggT k p f = c • f → (c = 0 ↔ ε.FactorsThrough (N / p))

/-- **Ogg, Math. Ann. 179 (1969), Theorem 4, p. 107** (PRINT). "If `N = p^e M`, `e > 0`, `p ∤ M`,
and `ε` is not a character modulo `M`, then `T(p^e) H_N T(p^e) = p^{k-1} T(p^{e-1}) H_N T(p^{e-1})`
on `M(k, N, ε)`." Operators act on the right: `f|T H T` is `T` applied first. -/
def OggThm4 : Prop :=
  ∀ (k : ℤ) (N p e M : ℕ) [NeZero N] (_ : p.Prime) (ε : DirichletCharacter ℂ N), 0 < k →
    N = p ^ e * M → 0 < e → ¬ p ∣ M → ¬ ε.FactorsThrough M →
    ∀ f : ℍ → ℂ, OggM k N ε f →
      oggT k (p ^ e) (oggH k N (oggT k (p ^ e) f)) =
        ((p : ℂ) ^ (k - 1)) • oggT k (p ^ (e - 1)) (oggH k N (oggT k (p ^ (e - 1)) f))

/-- Li's slash, `F|(a b; c d)(τ) = (ad - bc)^{k/2} (cτ + d)^{-k} F((aτ + b)/(cτ + d))` (p. 285),
for a real matrix of positive determinant. -/
def liSlash (k : ℤ) (a b c d : ℝ) (f : ℍ → ℂ) : ℍ → ℂ := fun τ =>
  (((a * d - b * c : ℝ) : ℂ) ^ ((k : ℂ) / 2)) * ((c : ℂ) * τ + d) ^ (-k) *
    f (UpperHalfPlane.ofComplex (((a : ℂ) * τ + b) / ((c : ℂ) * τ + d)))

/-- Li's `H_M = (0 -1; M 0)` (p. 296). -/
def liH (k : ℤ) (M : ℕ) (f : ℍ → ℂ) : ℍ → ℂ := liSlash k 0 (-1) (M : ℝ) 0 f

/-- The `n`-th Fourier coefficient at `∞` of a cusp form of level `Γ₁(M)`. -/
def coeffAt {M : ℕ} {k : ℤ} (F : CuspForm ((Gamma1 M).map (SpecialLinearGroup.mapGL ℝ)) k)
    (n : ℕ) : ℂ :=
  PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 F)

/-- **A normalized newform in `C_ε(M, 1)`** (Li, pp. 285, 287, 294): `F` lies in `C_ε(M, 1)`
(`F|γ = ε(d) F` on `Γ₀(M)`, Li's slash), in `C_ε⁺(M, 1)` (read as the new subspace), is normalized
(`a(1) = 1`), and is a common eigenform of all `T_p`, `p ∤ M`, in the coefficient form of p. 287:
`ε(p) p^{k-1} a(n/p) + a(np) = λ_p a(n)` for all `n ≥ 1` (with `a(n/p) = 0` if `p ∤ n`). -/
def LiNormalizedNewform (k : ℤ) (M : ℕ) [NeZero M] (ε : DirichletCharacter ℂ M)
    (F : CuspForm ((Gamma1 M).map (SpecialLinearGroup.mapGL ℝ)) k) : Prop :=
  (∀ γ : SL(2, ℤ), γ ∈ Gamma0 M →
      liSlash k ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) ⇑F =
        ε ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ZMod M) • ⇑F) ∧
    F ∈ TauCeti.cuspFormsNew M k ∧ coeffAt F 1 = 1 ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ M → ∃ lam : ℂ, ∀ n : ℕ, 1 ≤ n →
      (if p ∣ n then ε (p : ZMod M) * (p : ℂ) ^ (k - 1) * coeffAt F (n / p) else 0) +
        coeffAt F (n * p) = lam * coeffAt F n

/-- **Li, Math. Ann. 212 (1975), p. 296** (running text, not a numbered theorem): a normalized
newform `F` in `C_ε(M, 1)` satisfies `F|H_M = γ F|K` for some constant `γ`. -/
def LiNewformFE : Prop :=
  ∀ (k : ℤ) (M : ℕ) [NeZero M] (ε : DirichletCharacter ℂ M)
    (F : CuspForm ((Gamma1 M).map (SpecialLinearGroup.mapGL ℝ)) k),
    0 < k → LiNormalizedNewform k M ε F → ∃ γ : ℂ, liH k M ⇑F = γ • oggK ⇑F

end ZInQ.Contrib.OneProof.Ms7Mx.R1

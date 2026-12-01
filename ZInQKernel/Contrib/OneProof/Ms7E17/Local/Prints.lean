import ZInQKernel.Contrib.OneProof.Ms7E17.Local.CartierDual
import ZInQKernel.Contrib.OneProof.Ms7E17.Local.DualCount

/-!
# Milne, *Arithmetic Duality Theorems*, Ch. I, §2: Theorem 2.1, Corollary 2.3, Theorem 2.8

The three printed local statements, for a finite extension `F` of `ℚ_p` (a nonarchimedean local
field of characteristic zero, the case used) and a finite discrete `G_F`-module `M`, with
`H^r(G_F, M)` the cohomology of continuous inhomogeneous cochains (Milne's definition), here
`contCohomology ℤ G_F M r`.

J. S. Milne, *Arithmetic Duality Theorems*, second edition (BookSurge, 2006), Ch. I, §2.
Standing conventions of §2 (p. 26): `K` is a nonarchimedean local field with ring of integers `R`,
`G = Gal(K^s/K)`, and `M^D = Hom(M, K^{s×})`.

* `MilneADT_I_2_1_printed` — **Theorem 2.1 (p. 27)**, the cohomology clause: "The groups
  `Ext^r_G(M, K^{s×})` and `H^r(G, M)` are finite for all `r` if `M` is of finite order prime to
  `char(K)`." (Only the `H^r` clause is stated.)
* `MilneADT_I_2_3_printed` — **Corollary 2.3 (p. 28)**: "cup-product defines isomorphisms
  `H^r(G, M^D) → H^{2−r}(G, M)^*` for all `r ≥ 1`, and an isomorphism (of compact groups)
  `H^0(G, M^D)^∧ → H^2(G, M)^*`." Stated for finite `M`; then `H^0(G, M^D)` is finite and its
  profinite completion is itself. `A^* = Hom(A, ℚ/ℤ)`, and `H^r = 0` for `r < 0`. The statement
  records that these groups are isomorphic; it does not name the cup-product map.
* `MilneADT_I_2_8_printed` — **Theorem 2.8 (p. 31)**: "Let `M` be a finite `G`-module of order
  `m` relatively prime to `char(K)`. Then `χ(G, M) = (R : mR)^{-1}`", with
  `χ(G, M) = [H^0(G, M)][H^2(G, M)]/[H^1(G, M)]` (p. 31). Here `R` is the ring of integers of `F`,
  the integral closure of `ℤ_p` in `F`.

The sentence of p. 31 preceding Theorem 2.8 ("… finite for all `r` and zero for `r ≥ 2`") is not
used: its vanishing bound is a misprint (Corollary 2.3 gives `H²(G, M) ≅ H⁰(G, M^D)^*`, in general
nonzero); the vanishing for `r > 2` is derived from Corollary 2.3 instead.

Kind: definitions (three printed statements).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex

section Hz

variable (F : Type) [Field F] (M : Type) [AddCommGroup M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M]

/-- **`H^r(G_F, M)` for `r ∈ ℤ`**: continuous cochain cohomology in degrees `r ≥ 0`, and `0` in
negative degrees. -/
def Hz : ℤ → Type
  | Int.ofNat n => contCohomology ℤ (Field.absoluteGaloisGroup F) M n
  | Int.negSucc _ => PUnit

instance instAddCommGroupHz : ∀ r : ℤ, AddCommGroup (Hz F M r)
  | Int.ofNat n => inferInstanceAs (AddCommGroup (contCohomology ℤ (Field.absoluteGaloisGroup F) M n))
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

/-- In nonnegative degree, `Hz` is `contCohomology`. -/
theorem Hz_ofNat (n : ℕ) :
    Hz F M (n : ℤ) = contCohomology ℤ (Field.absoluteGaloisGroup F) M n := rfl

/-- In negative degree, `Hz` is trivial. -/
theorem subsingleton_Hz_neg (r : ℤ) (hr : r < 0) : Subsingleton (Hz F M r) := by
  match r, hr with
  | Int.negSucc _, _ => exact inferInstanceAs (Subsingleton PUnit)

end Hz

/-- **PRINT — Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I, Theorem 2.1 (p. 27)**, the
cohomology clause, for a finite extension `F` of `ℚ_p` and a finite discrete `G_F`-module `M`:
the groups `H^r(G_F, M)` are finite for all `r`. -/
def MilneADT_I_2_1_printed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    (M : Type) [AddCommGroup M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
    [Finite M], ∀ r : ℕ, Finite (contCohomology ℤ (Field.absoluteGaloisGroup F) M r)

/-- **PRINT — Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I, Corollary 2.3 (p. 28)**
(local duality), for a finite extension `F` of `ℚ_p` and a finite discrete `G_F`-module `M`, with
`M^D = Hom(M, K^{s×})` (`CDual F M`), `A^* = Hom(A, ℚ/ℤ)` and `H^r = 0` for `r < 0`:
`H^r(G, M^D) ≅ H^{2−r}(G, M)^*` for all `r ≥ 1`, and `H^0(G, M^D) ≅ H^2(G, M)^*` (for finite `M`
the profinite completion of the finite group `H^0(G, M^D)` is itself). The print says that cup
product defines these isomorphisms; the statement here records that the groups are isomorphic. -/
def MilneADT_I_2_3_printed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    (M : Type) [AddCommGroup M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
    [Finite M],
    letI := CDual.continuousSMul (F := F) (M := M)
    (∀ r : ℕ, 1 ≤ r → Nonempty (Hz F (CDual F M) (r : ℤ) ≃+ PDual (Hz F M (2 - (r : ℤ))))) ∧
      Nonempty (Hz F (CDual F M) 0 ≃+ PDual (Hz F M 2))

/-- The ring of integers `R` of a finite extension `F` of `ℚ_p`: the integral closure of `ℤ_p`
in `F`. -/
abbrev padicIntegers (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] : Type :=
  letI : Algebra ℤ_[p] F := Algebra.compHom F (algebraMap ℤ_[p] ℚ_[p])
  integralClosure ℤ_[p] F

/-- **PRINT — Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I, Theorem 2.8 (p. 31)** (the
local Euler–Poincaré characteristic), for a finite extension `F` of `ℚ_p` with ring of integers
`R` and a finite discrete `G_F`-module `M` of order `m`:
`[H⁰(G, M)][H²(G, M)]/[H¹(G, M)] = (R : mR)^{-1}`. -/
def MilneADT_I_2_8_printed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    (M : Type) [AddCommGroup M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
    [Finite M],
    ((Nat.card (contCohomology ℤ (Field.absoluteGaloisGroup F) M 0) : ℚ) *
        Nat.card (contCohomology ℤ (Field.absoluteGaloisGroup F) M 2)) /
        Nat.card (contCohomology ℤ (Field.absoluteGaloisGroup F) M 1) =
      ((Nat.card (padicIntegers p F ⧸ Ideal.span {((Nat.card M : ℕ) : padicIntegers p F)}) :
        ℚ))⁻¹

end ZInQ.Contrib.OneProof.Ms7E17

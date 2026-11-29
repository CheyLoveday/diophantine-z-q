import ZInQKernel.Contrib.OneProof.HRankTwist.LocalChiFinite
import ZInQKernel.Contrib.OneProof.HRankTwist.UnramifiedCharLim

/-!
# The unramified character of `DDTThm31ae` (e): both sentences

Darmon–Diamond–Taylor, *Fermat's Last Theorem* (2007 revision), Theorem 3.1 (e), p. 86: "Let `χ`
denote the unramified character `G_p → (K')^×` satisfying `χ(Frob_p) = a_p`." The row `DDTThm31ae`
states, for every prime `p ≠ ℓ` with `p ∥ N`, the existence of a continuous
`χ : GQp p →* (PadicAlgCl ℓ)ˣ`, trivial on `inertiaSet`, with `χ(σ) = ιL(α_p)` at every
`IsLocalArithFrob` element. This file proves that clause in both cases.

* `existsChi_of_norm_eq_one`: the clause for any `u` with `‖u‖ = 1` in place of `ιL (α p)`
  (`UnramCharLim.exists_unramifiedChar_of_norm_eq_one`).
* `DDTThm31ae_existsChi_of_dvd_conductor` (second sentence of (e), `p ∣ cond ψ`): from the printed
  DDT Theorem 1.27 (c), p. 34, read at every complex embedding by DDT Proposition 1.32, p. 38
  (`DDTThm127cAt`), and the integrality of `α_p` (`DDTCoeffIntegralAt`, DDT pp. 29, 32 and 38):
  `|ι(α_p)| = √p` at every `ι`, so `‖ιL(α_p)‖ = 1`
  (`UnramCharLim.norm_algebraMap_eq_one_of_forall_norm_eq_sqrt`, `ℓ ≠ p`).
* `DDTThm31ae_existsChi_forall`: the clause for every prime `p ≠ ℓ` with `p ∥ N`, in the row's
  quantifier form, from DDT Theorem 1.27 (b) and (c) and integrality at every prime; the case
  `p ∤ cond ψ` is `LocalChiFinite.DDTThm31ae_existsChi_of_not_dvd_conductor`.
-/

set_option autoImplicit false

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankTwist.LocalChiGeneral

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane
open ZInQ.Manuscript.PoleS12.HRankTwist.Local ZInQ.Manuscript.PoleS12.HRankTwist.LocalChi
  ZInQ.Manuscript.PoleS12.HRankTwist.LocalChiFinite

/-- **The existence clause of `DDTThm31ae` (e) for a unit `u`.** For primes `p`, `ℓ` and
`u ∈ ℚ̄_ℓ` with `‖u‖ = 1`, there is a continuous `χ : G_{ℚ_p} → ℚ̄_ℓ^×`, trivial on `inertiaSet`,
with `χ(σ) = u` at every arithmetic Frobenius `σ` (`IsLocalArithFrob`). -/
theorem existsChi_of_norm_eq_one (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (u : PadicAlgCl ℓ)
    (hu : ‖u‖ = 1) :
    ∃ χ : GQp p →* (PadicAlgCl ℓ)ˣ, Continuous χ ∧
      (∀ σ ∈ (inertiaSet : Set (GQp p)), χ σ = 1) ∧
      ∀ σ : GQp p, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = u := by
  obtain ⟨χ, hc, hI, hF⟩ := UnramCharLim.exists_unramifiedChar_of_norm_eq_one (p := p) u hu
  exact ⟨χ, hc, fun σ hσ => hI σ hσ, fun σ hσ => hF σ hσ⟩

/-- **PRINTED INPUTS: DDT Theorem 1.27 (c), p. 34, at `f` and `p`, read at every complex
embedding by DDT Proposition 1.32, p. 38.** Darmon–Diamond–Taylor, *Fermat's Last Theorem*,
Theorem 1.27 (c), p. 34: "If `p` divides `N_f` and `p` does not divide `N_f/N_χ` then
`|a_p| = √p`." Proposition 1.32, p. 38: "if σ ∈ Gal(Q̄/Q) is any Galois automorphism, then the
Fourier series f^σ obtained by applying σ to the Fourier coefficients is a newform in
S2(M, χ^σ)".

Reading: `N_f = N` is the level of `f`, `N_χ` the conductor of its character
(`f.dirichletLift.conductor`), and `a_p` is the `p`-th coefficient. By Proposition 1.32 every
Galois conjugate `f^σ` is again a newform of level `N`, with character `χ^σ` (whose conductor is
`N_χ`), and its `p`-th coefficient is `σ(a_p)`; Theorem 1.27 (c) applied to `f^σ` gives
`|σ(a_p)| = √p`. Every complex embedding `ι` of `ℚ̄` is the fixed one composed with some `σ`, so
the statement is `|ι(α_p)| = √p` for every embedding `ι : ℚ̄ → ℂ`. Here `α_p` is the row's
algebraic coefficient (`ιC(α_p) = a_p(f)`). This hypothesis matches the print only together with
the row's `hα : ∀ n, ιC (α n) = a_n(f)`, which `DDTThm31ae_existsChi_forall` carries. -/
def DDTThm127cAt {N : ℕ} [NeZero N] (f : Newform N 2) (α : ℕ → Qbar) (p : ℕ) : Prop :=
  p ∣ N → ¬ p ∣ N / f.dirichletLift.conductor →
    ∀ ι : Qbar →ₐ[ℚ] ℂ, ‖ι (α p)‖ = Real.sqrt p

/-- **PRINTED INPUT: integrality of the coefficients (DDT pp. 29, 32 and 38).** The `p`-th
coefficient `α_p` is an algebraic integer. DDT p. 38, in the proof of Theorem 1.31: "the λ_n are
algebraic integers in some finite extension K of Q", for a system of eigenvalues `{λ_n}` of the
Hecke operators `T_n`. DDT p. 29: `a_n(f) = a₁(f) λ(T_n)` for an eigenform `f`; DDT p. 32: the
lattice `Λ` is stable under all Hecke operators `T_n`. Together, for the normalized newform
(`a₁ = 1`), `a_n` is such an eigenvalue, hence integral over `ℤ`. This hypothesis matches the
print only together with the row's `hα : ∀ n, ιC (α n) = a_n(f)`, which
`DDTThm31ae_existsChi_forall` carries. -/
def DDTCoeffIntegralAt (α : ℕ → Qbar) (p : ℕ) : Prop :=
  IsIntegral ℤ (α p)

/-- If `p ∥ N` and `p` divides the conductor `N_χ`, then `p ∤ N / N_χ`. -/
theorem not_dvd_div_conductor {N : ℕ} [NeZero N] (f : Newform N 2) {p : ℕ}
    (hp2 : ¬ p ^ 2 ∣ N) (hpc : p ∣ f.dirichletLift.conductor) :
    ¬ p ∣ N / f.dirichletLift.conductor := by
  intro h
  have hcN := DirichletCharacter.conductor_dvd_level f.dirichletLift
  apply hp2
  rw [← Nat.mul_div_cancel' hcN, sq]
  exact Nat.mul_dvd_mul hpc h

/-- **R4 `DDTThm31ae` (e), existence of `χ`, second sentence (`p ∣ cond ψ`).** Let `f` be a newform
of weight `2` and level `N`, `ℓ` a prime, `ιL : ℚ̄ → ℚ̄_ℓ` an embedding, `α_n ∈ ℚ̄` the row's
coefficients, and `p ≠ ℓ` a prime with `p ∥ N` that divides the conductor of the character of `f`.
Assume DDT Theorem 1.27 (c), p. 34, at `f` and `p`, read at every complex embedding by DDT
Proposition 1.32, p. 38 (`DDTThm127cAt`), and the integrality of `α_p` (`DDTCoeffIntegralAt`, DDT
pp. 29, 32 and 38). Then the existence clause of `DDTThm31ae` (e) holds exactly as stated in the
row.

Proof: `p ∤ N / N_χ`, so `|ι(α_p)| = √p` at every `ι`. Hence `‖ιL(α_p)‖ = 1`, since `ℓ ≠ p` and
`α_p` is an algebraic integer, and `existsChi_of_norm_eq_one` applies. The embedding `ιC` and the
binder `hα` of the row are not needed for the proof; they are needed to read the two hypotheses
as the print, and `DDTThm31ae_existsChi_forall` carries them. -/
theorem DDTThm31ae_existsChi_of_dvd_conductor
    (N : ℕ) [NeZero N] (f : Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime]
    (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ) (α : ℕ → Qbar)
    (p : ℕ) [Fact p.Prime] (hpℓ : p ≠ ℓ) (hpN : p ∣ N) (hp2 : ¬ p ^ 2 ∣ N)
    (hpc : p ∣ f.dirichletLift.conductor) (h127c : DDTThm127cAt f α p)
    (hint : DDTCoeffIntegralAt α p) :
    ∃ χ : GQp p →* (PadicAlgCl ℓ)ˣ, Continuous χ ∧
      (∀ σ ∈ (inertiaSet : Set (GQp p)), χ σ = 1) ∧
      ∀ σ : GQp p, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = ιL (α p) := by
  have habs := h127c hpN (not_dvd_div_conductor f hp2 hpc)
  have hu : ‖ιL (α p)‖ = 1 :=
    UnramCharLim.norm_algebraMap_eq_one_of_forall_norm_eq_sqrt (Ne.symm hpℓ) ιL hint habs
  exact existsChi_of_norm_eq_one p ℓ (ιL (α p)) hu

/-- **R4 `DDTThm31ae` (e), existence of `χ`, in the row's quantifier form.** For the row's data
(`f`, `ℓ`, `ιC`, `ιL`, `α` with `ιC(α_n) = a_n(f)`), assume at every prime DDT Theorem 1.27 (b)
(`LocalChi.DDTThm127bAt`, p. 34), DDT Theorem 1.27 (c) read at every complex embedding by DDT
Proposition 1.32 (`DDTThm127cAt`, pp. 34 and 38), and the integrality of `α_p`
(`DDTCoeffIntegralAt`, pp. 29, 32 and 38). Then
for every prime `p ≠ ℓ` with `p ∥ N` the existence clause of `DDTThm31ae` (e) holds: the first
sentence (`p ∤ cond ψ`) by `LocalChiFinite.DDTThm31ae_existsChi_of_not_dvd_conductor`, the second
(`p ∣ cond ψ`) by `DDTThm31ae_existsChi_of_dvd_conductor`. -/
theorem DDTThm31ae_existsChi_forall
    (N : ℕ) [NeZero N] (f : Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime]
    (ιC : Qbar →ₐ[ℚ] ℂ) (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ) (α : ℕ → Qbar)
    (hα : ∀ n : ℕ, ιC (α n) = (qExpansion 1 f.toCuspForm).coeff n)
    (h127b : ∀ p : ℕ, p.Prime → DDTThm127bAt f p)
    (h127c : ∀ p : ℕ, p.Prime → DDTThm127cAt f α p)
    (hint : ∀ p : ℕ, p.Prime → DDTCoeffIntegralAt α p) :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ ℓ → p ∣ N → ¬ p ^ 2 ∣ N →
      ∃ χ : GQp p →* (PadicAlgCl ℓ)ˣ, Continuous χ ∧
        (∀ σ ∈ (inertiaSet : Set (GQp p)), χ σ = 1) ∧
        ∀ σ : GQp p, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = ιL (α p) := by
  intro p _ hpℓ hpN hp2
  by_cases hpc : p ∣ f.dirichletLift.conductor
  · exact DDTThm31ae_existsChi_of_dvd_conductor N f ℓ ιL α p hpℓ hpN hp2 hpc
      (h127c p Fact.out) (hint p Fact.out)
  · exact DDTThm31ae_existsChi_of_not_dvd_conductor N f ℓ ιC ιL α hα p hpN hp2 hpc
      (h127b p Fact.out)

end ZInQ.Manuscript.PoleS12.HRankTwist.LocalChiGeneral

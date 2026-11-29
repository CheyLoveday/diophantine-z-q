import ZInQKernel.Contrib.OneProof.HRankTwist.LocalPrints
import ZInQKernel.Contrib.OneProof.HRankTwist.UnramifiedSign

/-!
# The unramified character of `DDTThm31ae` (e) when `a_p = ±1`

Darmon–Diamond–Taylor, *Fermat's Last Theorem* (2007 revision), Theorem 3.1 (e), p. 86: "Let `χ`
denote the unramified character `G_p → (K')^×` satisfying `χ(Frob_p) = a_p`." The row
`DDTThm31ae` states the existence of such a `χ` as the clause
`∃ χ : GQp p →* (PadicAlgCl ℓ)ˣ, Continuous χ ∧ (∀ σ ∈ inertiaSet, χ σ = 1) ∧
  ∀ σ, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = ιL (α p)`.
This file proves that clause, with the row's own definitions, when `ιL (α p) = ±1`.

* `existsChi_of_eq_one_or_eq_neg_one`: the clause with any `u = ±1` in place of `ιL (α p)`.
* `DDTThm127bAt`: the printed input DDT Theorem 1.27 (b), p. 34, as a proposition (a hypothesis
  here, never asserted).
* `DDTThm31ae_existsChi_of_trivial_nebentypus`: the clause for a newform with trivial nebentypus
  and `p ∥ N`, from `DDTThm127bAt`. Then `a_p² = χ₀(p) = 1`, hence `α_p ^ 2 = 1` and
  `ιL (α p) = ±1`; this is the first sentence of (e) (`p ∤ cond ψ`) in the case used by `hRank`.

The character itself is built in `UnramifiedSign` from the definitions alone: inertia and the
arithmetic Frobenius enter through the residue action (DDT p. 50), which the row reads as
`inertiaSet` (`‖σ x - x‖ < 1` for `‖x‖ ≤ 1`) and `IsLocalArithFrob` (`‖σ x - x ^ p‖ < 1` for
`‖x‖ ≤ 1`). No statement about `G_{𝔽_p} ≅ Ẑ` or the surjectivity of `G_{ℚ_p} → G_{𝔽_p}` is used.
-/

set_option autoImplicit false

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankTwist.LocalChi

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane
open ZInQ.Manuscript.PoleS12.HRankTwist.Local

/-- **The existence clause of `DDTThm31ae` (e) for `u = ±1`.** For primes `p`, `ℓ` and
`u ∈ ℚ̄_ℓ` with `u = 1` or `u = -1` there is a continuous character `χ : G_{ℚ_p} → ℚ̄_ℓ^×`, trivial
on `inertiaSet`, with `χ(σ) = u` at every arithmetic Frobenius `σ` (`IsLocalArithFrob`). For
`u = -1`, `χ(σ) = 1` exactly when `σ` fixes the root `β` of `UnramSign.exists_quadratic_generator`
(a remark, not used: equivalently, when the residue action of `σ` fixes `𝔽_{p²}`). -/
theorem existsChi_of_eq_one_or_eq_neg_one (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (u : PadicAlgCl ℓ) (hu : u = 1 ∨ u = -1) :
    ∃ χ : GQp p →* (PadicAlgCl ℓ)ˣ, Continuous χ ∧
      (∀ σ ∈ (inertiaSet : Set (GQp p)), χ σ = 1) ∧
      ∀ σ : GQp p, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = u := by
  obtain ⟨χ, hc, hI, hF⟩ :=
    UnramSign.exists_unramifiedChar_of_eq_one_or_eq_neg_one (p := p) u hu
  exact ⟨χ, hc, fun σ hσ => hI σ hσ, fun σ hσ => hF σ hσ⟩

/-- **PRINTED INPUT (a hypothesis, not asserted)**, Darmon–Diamond–Taylor, *Fermat's Last
Theorem* (2007 revision), Theorem 1.27 (b), p. 34: "If `p ∥ N_f` and `p` does not divide `N_χ`
then `a_p² = χ₀(p)` where `χ₀` is the primitive character associated to `χ`." Read for the
newform `f` (Tau Ceti `Newform N 2`) and the prime `p`: `N_f = N`; `χ` is the character of `f`,
`f.dirichletLift` (the nebentypus `f.χ` extended by zero; the row's reading step (ix) checks that
this is DDT's `ψ_f` and not its inverse); `N_χ` is its conductor and `χ₀` its primitive
character (Mathlib's `DirichletCharacter.conductor` and `primitiveCharacter`); `a_p` is the
`p`-th `q`-expansion coefficient of `f`; `p ∥ N` is `p ∣ N` and `p² ∤ N`. -/
def DDTThm127bAt {N : ℕ} [NeZero N] (f : Newform N 2) (p : ℕ) : Prop :=
  p ∣ N → ¬ p ^ 2 ∣ N → ¬ p ∣ f.dirichletLift.conductor →
    (qExpansion 1 f.toCuspForm).coeff p ^ 2 = f.dirichletLift.primitiveCharacter p

/-- A newform with trivial nebentypus has a character of conductor `1`. -/
theorem conductor_dirichletLift_eq_one {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k)
    (hψ : f.χ = 1) : f.dirichletLift.conductor = 1 := by
  have h1 : f.dirichletLift = 1 := by
    refine MulChar.ext fun a => ?_
    rw [Newform.dirichletLift_def, MulChar.ofUnitHom_coe, hψ, MonoidHom.one_apply, Units.val_one,
      MulChar.one_apply_coe]
  rw [h1]
  exact DirichletCharacter.conductor_one

/-- Under DDT Theorem 1.27 (b) (`DDTThm127bAt`), a newform with trivial nebentypus and `p ∥ N`
has `a_p² = 1`. -/
theorem coeff_sq_eq_one_of_trivial_nebentypus {N : ℕ} [NeZero N] (f : Newform N 2) (p : ℕ)
    [Fact p.Prime] (hpN : p ∣ N) (hp2 : ¬ p ^ 2 ∣ N) (hψ : f.χ = 1)
    (h127b : DDTThm127bAt f p) : (qExpansion 1 f.toCuspForm).coeff p ^ 2 = 1 := by
  have hcond := conductor_dirichletLift_eq_one f hψ
  have hsub : Subsingleton (ZMod f.dirichletLift.conductor) := ZMod.subsingleton_iff.2 hcond
  have hpc : ¬ p ∣ f.dirichletLift.conductor := by
    rw [hcond]
    exact (Fact.out : p.Prime).not_dvd_one
  rw [h127b hpN hp2 hpc, Subsingleton.elim (p : ZMod f.dirichletLift.conductor) 1, map_one]

/-- **R4 `DDTThm31ae` (e), existence of `χ`, trivial nebentypus.** Let `f` be a newform of weight
`2` and level `N` with trivial nebentypus (`f.χ = 1`), `ℓ` a prime, `ιC : ℚ̄ → ℂ`,
`ιL : ℚ̄ → ℚ̄_ℓ` embeddings and `α_n ∈ ℚ̄` with `ιC(α_n) = a_n(f)` (the row's data), and `p` a
prime with `p ∥ N`. Assume the printed DDT Theorem 1.27 (b), p. 34, at `f` and `p`
(`DDTThm127bAt`). Then the existence clause of `DDTThm31ae` (e) holds exactly as stated in the
row: there is a continuous `χ : G_{ℚ_p} → ℚ̄_ℓ^×`, trivial on `inertiaSet`, with
`χ(σ) = ιL(α_p)` at every arithmetic Frobenius `σ`.

Proof: the conductor of the trivial character is `1`, so `p` does not divide it and its primitive
character is the trivial character modulo `1`; Theorem 1.27 (b) gives `a_p² = 1`. Since `ιC` is
injective, `α_p² = 1`, so `ιL(α_p) = ±1` and `existsChi_of_eq_one_or_eq_neg_one` applies. The
hypothesis `p ≠ ℓ` of the row is not needed. -/
theorem DDTThm31ae_existsChi_of_trivial_nebentypus
    (N : ℕ) [NeZero N] (f : Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime]
    (ιC : Qbar →ₐ[ℚ] ℂ) (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ) (α : ℕ → Qbar)
    (hα : ∀ n : ℕ, ιC (α n) = (qExpansion 1 f.toCuspForm).coeff n)
    (p : ℕ) [Fact p.Prime] (hpN : p ∣ N) (hp2 : ¬ p ^ 2 ∣ N) (hψ : f.χ = 1)
    (h127b : DDTThm127bAt f p) :
    ∃ χ : GQp p →* (PadicAlgCl ℓ)ˣ, Continuous χ ∧
      (∀ σ ∈ (inertiaSet : Set (GQp p)), χ σ = 1) ∧
      ∀ σ : GQp p, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = ιL (α p) := by
  have hap := coeff_sq_eq_one_of_trivial_nebentypus f p hpN hp2 hψ h127b
  have hα2 : α p ^ 2 = 1 := by
    have h1 : ιC (α p ^ 2) = ιC 1 := by rw [map_pow, hα p, hap, map_one]
    exact (ιC : Qbar →+* ℂ).injective h1
  have hu : ιL (α p) * ιL (α p) = 1 := by rw [← map_mul, ← sq, hα2, map_one]
  exact existsChi_of_eq_one_or_eq_neg_one p ℓ (ιL (α p)) (mul_self_eq_one_iff.1 hu)

/-- **The clause in the row's quantifier form**, trivial nebentypus: for every prime `p ≠ ℓ` with
`p ∥ N` at which DDT Theorem 1.27 (b) holds, the existence clause of `DDTThm31ae` (e). -/
theorem DDTThm31ae_existsChi_forall_of_trivial_nebentypus
    (N : ℕ) [NeZero N] (f : Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime]
    (ιC : Qbar →ₐ[ℚ] ℂ) (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ) (α : ℕ → Qbar)
    (hα : ∀ n : ℕ, ιC (α n) = (qExpansion 1 f.toCuspForm).coeff n) (hψ : f.χ = 1)
    (h127b : ∀ p : ℕ, p.Prime → DDTThm127bAt f p) :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ ℓ → p ∣ N → ¬ p ^ 2 ∣ N →
      ∃ χ : GQp p →* (PadicAlgCl ℓ)ˣ, Continuous χ ∧
        (∀ σ ∈ (inertiaSet : Set (GQp p)), χ σ = 1) ∧
        ∀ σ : GQp p, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = ιL (α p) :=
  fun p _ _ hpN hp2 => DDTThm31ae_existsChi_of_trivial_nebentypus N f ℓ ιC ιL α hα p hpN hp2
    hψ (h127b p Fact.out)

end ZInQ.Manuscript.PoleS12.HRankTwist.LocalChi

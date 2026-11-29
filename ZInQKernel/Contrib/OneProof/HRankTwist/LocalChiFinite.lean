import ZInQKernel.Contrib.OneProof.HRankTwist.LocalChi
import ZInQKernel.Contrib.OneProof.HRankTwist.UnramifiedChar

/-!
# The unramified character of `DDTThm31ae` (e), first sentence, every nebentypus

Darmon–Diamond–Taylor, *Fermat's Last Theorem* (2007 revision), Theorem 3.1 (e), p. 86: "Let `χ`
denote the unramified character `G_p → (K')^×` satisfying `χ(Frob_p) = a_p`. If `p` does not divide
the conductor of `ψ`, then …". This file proves the existence clause of the row `DDTThm31ae`
for every prime `p ∥ N` that does not divide the conductor of the nebentypus `ψ`:

`∃ χ : GQp p →* (PadicAlgCl ℓ)ˣ, Continuous χ ∧ (∀ σ ∈ inertiaSet, χ σ = 1) ∧
  ∀ σ, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = ιL (α p)`.

* `existsChi_of_pow_eq_one`: the clause for any `u ∈ ℚ̄_ℓ` of finite order in place of `ιL (α p)`.
* `primitiveCharacter_pow_totient_eq_one`: `χ₀(p) ^ φ(N_χ) = 1` when `p ∤ N_χ`.
* `DDTThm31ae_existsChi_of_not_dvd_conductor`: the clause from the printed DDT Theorem 1.27 (b),
  p. 34 (`LocalChi.DDTThm127bAt`, a hypothesis): `a_p² = χ₀(p)` is a root of unity, hence so is
  `ιL(α_p)`, and `UnramChar.exists_unramifiedChar_of_pow_eq_one` applies.
* `DDTThm31ae_existsChi_forall_of_not_dvd_conductor`: the same for every such `p`.

The character is `χ(σ) = ιL(α_p) ^ e(σ)`, where `σ` acts on `𝔽_{p^m}` as the `e(σ)`-th power of
Frobenius (`m` the order of `ιL(α_p)`); it is built in `UnramifiedChar` from the definitions of
`inertiaSet` and `IsLocalArithFrob` alone (no `G_{𝔽_p} ≅ Ẑ`, no surjectivity onto `G_{𝔽_p}`).
-/

set_option autoImplicit false

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankTwist.LocalChiFinite

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane
open ZInQ.Manuscript.PoleS12.HRankTwist.Local ZInQ.Manuscript.PoleS12.HRankTwist.LocalChi

/-- **The existence clause of `DDTThm31ae` (e) for `u` of finite order.** For primes `p`, `ℓ` and
`u ∈ ℚ̄_ℓ` with `u ^ k = 1`, `k > 0`, there is a continuous `χ : G_{ℚ_p} → ℚ̄_ℓ^×`, trivial on
`inertiaSet`, with `χ(σ) = u` at every arithmetic Frobenius `σ` (`IsLocalArithFrob`). -/
theorem existsChi_of_pow_eq_one (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (u : PadicAlgCl ℓ)
    {k : ℕ} (hk : 0 < k) (hu : u ^ k = 1) :
    ∃ χ : GQp p →* (PadicAlgCl ℓ)ˣ, Continuous χ ∧
      (∀ σ ∈ (inertiaSet : Set (GQp p)), χ σ = 1) ∧
      ∀ σ : GQp p, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = u := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hk.ne'] at hu
    exact zero_ne_one hu
  have hU : (Units.mk0 u hu0) ^ k = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hu, Units.val_one])
  obtain ⟨χ, hc, hI, hF⟩ :=
    UnramChar.exists_unramifiedChar_of_pow_eq_one (p := p) (Units.mk0 u hu0) hk hU
  exact ⟨χ, hc, fun σ hσ => hI σ hσ, fun σ hσ => by rw [hF σ hσ, Units.val_mk0]⟩

/-- When `p` does not divide the conductor `N_χ` of the character of `f`, the value `χ₀(p)` of its
primitive character is a root of unity: `χ₀(p) ^ φ(N_χ) = 1` (Euler: `p ^ φ(N_χ) ≡ 1 mod N_χ`). -/
theorem primitiveCharacter_pow_totient_eq_one {N : ℕ} [NeZero N] (f : Newform N 2) (p : ℕ)
    [Fact p.Prime] (hpc : ¬ p ∣ f.dirichletLift.conductor) :
    f.dirichletLift.primitiveCharacter p ^ f.dirichletLift.conductor.totient = 1 := by
  have hcop : p.Coprime f.dirichletLift.conductor :=
    (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpc
  have h1 : ((p ^ f.dirichletLift.conductor.totient : ℕ) : ZMod f.dirichletLift.conductor) =
      ((1 : ℕ) : ZMod f.dirichletLift.conductor) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient hcop)
  rw [Nat.cast_pow, Nat.cast_one] at h1
  rw [← map_pow, h1, map_one]

/-- **R4 `DDTThm31ae` (e), existence of `χ`, first sentence (`p ∤ cond ψ`), every nebentypus.**
Let `f` be a newform of weight `2` and level `N`, `ℓ` a prime, `ιC : ℚ̄ → ℂ`, `ιL : ℚ̄ → ℚ̄_ℓ`
embeddings and `α_n ∈ ℚ̄` with `ιC(α_n) = a_n(f)` (the row's data), and `p` a prime with `p ∥ N`
that does not divide the conductor of the character of `f`. Assume the printed DDT Theorem 1.27
(b), p. 34, at `f` and `p` (`LocalChi.DDTThm127bAt`). Then the existence clause of `DDTThm31ae` (e)
holds exactly as stated in the row.

Proof: Theorem 1.27 (b) gives `a_p² = χ₀(p)`, and `χ₀(p) ^ t = 1` for `t = φ(N_χ)`; since `ιC` is
injective, `α_p ^ (2t) = 1`, hence `ιL(α_p) ^ (2t) = 1`, and `existsChi_of_pow_eq_one` applies. The
row's hypothesis `p ≠ ℓ` is not needed. -/
theorem DDTThm31ae_existsChi_of_not_dvd_conductor
    (N : ℕ) [NeZero N] (f : Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime]
    (ιC : Qbar →ₐ[ℚ] ℂ) (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ) (α : ℕ → Qbar)
    (hα : ∀ n : ℕ, ιC (α n) = (qExpansion 1 f.toCuspForm).coeff n)
    (p : ℕ) [Fact p.Prime] (hpN : p ∣ N) (hp2 : ¬ p ^ 2 ∣ N)
    (hpc : ¬ p ∣ f.dirichletLift.conductor) (h127b : DDTThm127bAt f p) :
    ∃ χ : GQp p →* (PadicAlgCl ℓ)ˣ, Continuous χ ∧
      (∀ σ ∈ (inertiaSet : Set (GQp p)), χ σ = 1) ∧
      ∀ σ : GQp p, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = ιL (α p) := by
  have hc0 : 0 < f.dirichletLift.conductor :=
    Nat.pos_of_dvd_of_pos (DirichletCharacter.conductor_dvd_level _)
      (Nat.pos_of_ne_zero (NeZero.ne N))
  have ht : 0 < f.dirichletLift.conductor.totient := Nat.totient_pos.2 hc0
  have hap := h127b hpN hp2 hpc
  have hα2 : α p ^ (2 * f.dirichletLift.conductor.totient) = 1 := by
    have h1 : ιC (α p ^ (2 * f.dirichletLift.conductor.totient)) = ιC 1 := by
      rw [map_pow, hα p, pow_mul, hap, primitiveCharacter_pow_totient_eq_one f p hpc, map_one]
    exact (ιC : Qbar →+* ℂ).injective h1
  have hu : ιL (α p) ^ (2 * f.dirichletLift.conductor.totient) = 1 := by
    rw [← map_pow, hα2, map_one]
  exact existsChi_of_pow_eq_one p ℓ (ιL (α p)) (by omega) hu

/-- **The first sentence in the row's quantifier form**: for every prime `p ≠ ℓ` with `p ∥ N`
that does not divide the conductor of the character of `f`, given DDT Theorem 1.27 (b) at every
prime, the existence clause of `DDTThm31ae` (e). -/
theorem DDTThm31ae_existsChi_forall_of_not_dvd_conductor
    (N : ℕ) [NeZero N] (f : Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime]
    (ιC : Qbar →ₐ[ℚ] ℂ) (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ) (α : ℕ → Qbar)
    (hα : ∀ n : ℕ, ιC (α n) = (qExpansion 1 f.toCuspForm).coeff n)
    (h127b : ∀ p : ℕ, p.Prime → DDTThm127bAt f p) :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ ℓ → p ∣ N → ¬ p ^ 2 ∣ N →
      ¬ p ∣ f.dirichletLift.conductor →
      ∃ χ : GQp p →* (PadicAlgCl ℓ)ˣ, Continuous χ ∧
        (∀ σ ∈ (inertiaSet : Set (GQp p)), χ σ = 1) ∧
        ∀ σ : GQp p, IsLocalArithFrob p σ → (χ σ : PadicAlgCl ℓ) = ιL (α p) :=
  fun p _ _ hpN hp2 hpc => DDTThm31ae_existsChi_of_not_dvd_conductor N f ℓ ιC ιL α hα p hpN hp2
    hpc (h127b p Fact.out)

end ZInQ.Manuscript.PoleS12.HRankTwist.LocalChiFinite

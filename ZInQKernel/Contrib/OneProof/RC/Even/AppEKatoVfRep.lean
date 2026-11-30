import ZInQKernel.Contrib.OneProof.K16KatoDSNode

set_option autoImplicit false

/-!
# Kato's `V(f)` as an abstract representation

`KatoVfRep Nf a` packages Kato's `V_{F_λ}(f)` (λ = 2, `F_λ = ℚ₂`) for a weight-2 newform of level
`Nf` with rational coefficients `a`, with the properties used downstream: the Frobenius polynomial
at good primes, continuity, irreducibility, and Kato's lattice `V_{O_λ}(f)`.

`KatoVfRep.toRep₀` turns it into the abstract newform representation `KatoNewformRep₀ E'` of an
elliptic curve `E'`, given that the coefficients are the Frobenius traces of `E'` at good primes;
level, coefficients, space and representation are kept by definition.
-/

namespace ZInQ.Manuscript.RC.Even.ExpStar

open Polynomial ZInQ.Contrib.K16KatoDS

/-- Kato's `V_{F_λ}(f)` (Kato §6.3, p. 161; λ = 2, `F_λ = ℚ₂` since the coefficients are
rational) for a weight-2 newform of level `Nf` with coefficients `a`, with the properties used:
the Frobenius polynomial (Kato (14.10.3), p. 240), irreducibility (Kato 13.4 (iv), p. 226), and
Kato's lattice `V_{O_λ}(f)` (Kato (8.1.3), p. 180). -/
structure KatoVfRep (Nf : ℕ) (a : ℕ → ℤ) : Type 1 where
  V : Type
  [acg : AddCommGroup V]
  [modQ : Module ℚ_[2] V]
  [modZ : Module ℤ_[2] V]
  [tower : IsScalarTower ℤ_[2] ℚ_[2] V]
  [fin : FiniteDimensional ℚ_[2] V]
  finrank_eq : Module.finrank ℚ_[2] V = 2
  ρ : KatoGal →* V →ₗ[ℚ_[2]] V
  frob₀ : ∀ (q : ℕ) (hq : Nat.Prime q), ¬ q ∣ 2 * Nf →
    ∀ (σ : KatoGal) (𝔓 : Ideal KatoOk) (hσ : IsGalArithFrobAtP σ 𝔓 q),
      katoDetOneMinus (katoFrobOnInv ρ hq.pos hσ) =
        1 - C ((a q : ℤ) : ℚ_[2]) * X + C (katoEps Nf q * (q : ℚ_[2])) * X ^ 2
  continuous_ρ : KatoRepContinuous ρ
  irred : ∀ (W : Submodule ℚ_[2] V), (∀ (σ : KatoGal), ∀ v ∈ W, ρ σ v ∈ W) → W = ⊥ ∨ W = ⊤
  T : Submodule ℤ_[2] V
  T_fg : T.FG
  T_span : Submodule.span ℚ_[2] (T : Set V) = ⊤
  T_stable : ∀ (σ : KatoGal), ∀ v ∈ T, ρ σ v ∈ T

attribute [local instance] KatoVfRep.acg KatoVfRep.modQ KatoVfRep.modZ KatoVfRep.tower
  KatoVfRep.fin

/-- Kato's `V(f)` as an abstract newform representation of `E'`, given that its coefficients are
the Frobenius traces of `E'` at good primes. -/
def KatoVfRep.toRep₀ {Nf : ℕ} {a : ℕ → ℤ} {E' : WeierstrassCurve ℚ} (Vf : KatoVfRep Nf a)
    (hNf : 0 < Nf)
    (ha : ∀ (Wz : WeierstrassCurve ℤ), Wz.map (Int.castRingHom ℚ) = E' →
      ∀ (p : ℕ), Nat.Prime p → ¬ (p : ℤ) ∣ Wz.Δ → a p = ellTraceOfFrob Wz p) :
    KatoNewformRep₀ E' where
  V := Vf.V
  acg := Vf.acg
  modQ := Vf.modQ
  modZ := Vf.modZ
  tower := Vf.tower
  fin := Vf.fin
  finrank_eq := Vf.finrank_eq
  ρ := Vf.ρ
  N := Nf
  N_pos := hNf
  a := a
  frob₀ := Vf.frob₀
  a_good := ha
  continuous_ρ := Vf.continuous_ρ
  irred := Vf.irred

section toRep₀

variable {Nf : ℕ} {a : ℕ → ℤ} {E' : WeierstrassCurve ℚ} (Vf : KatoVfRep Nf a) (hNf : 0 < Nf)
  (ha : ∀ (Wz : WeierstrassCurve ℤ), Wz.map (Int.castRingHom ℚ) = E' →
    ∀ (p : ℕ), Nat.Prime p → ¬ (p : ℤ) ∣ Wz.Δ → a p = ellTraceOfFrob Wz p)

theorem KatoVfRep.toRep₀_V : (Vf.toRep₀ hNf ha).V = Vf.V := rfl

theorem KatoVfRep.toRep₀_ρ : (Vf.toRep₀ hNf ha).ρ = Vf.ρ := rfl

theorem KatoVfRep.toRep₀_N : (Vf.toRep₀ hNf ha).N = Nf := rfl

theorem KatoVfRep.toRep₀_a : (Vf.toRep₀ hNf ha).a = a := rfl

theorem KatoVfRep.toRep₀_modZ :
    (Vf.toRep₀ hNf ha).modZ = Vf.modZ := rfl

end toRep₀

end ZInQ.Manuscript.RC.Even.ExpStar

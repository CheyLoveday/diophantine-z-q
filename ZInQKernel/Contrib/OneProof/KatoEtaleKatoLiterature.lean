import ZInQKernel.Contrib.OneProof.RC.Even.KatoLambdaRing
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Kato's finiteness and rank statements, stated once

Literature statements from K. Kato, *p-adic Hodge theory and values of zeta functions of modular
forms*, Astérisque 295 (2004), §12.2, p. 220, for `p = 2` and `ℤ₂[[G_∞]] = ℤ₂[Δ][[T]] = KatoLam`
(§12.1, p. 219). They are hypotheses (structures of `Prop`s), not theorems; each field quotes the
source. They are stated for a family `H q` of `KatoLam`-modules, to be instantiated with Kato's
`𝐇^q(T) = lim_n H^q(ℤ[ζ_{p^n}, 1/p], T)` (inverse limit along traces; `H^q(R, T) = lim_n H^q(R, T/p^n)`
with `j_*` coefficients, §8.2, pp. 180–181), and `Hloc q` with `𝐇^q_loc(T) = lim_n H^q(ℚ_p(ζ_{p^n}), T)`.

Setting, p. 220: "12.2. Let T be a finitely generated ℤ_p-module endowed with a continuous action of
Gal(ℚ̄/ℚ) which is unramified at almost all prime numbers. We denote for q ∈ ℤ 𝐇^q(T) =
lim←_n H^q(ℤ[ζ_{p^n}, 1/p], T) where H^q is the étale cohomology as in 8.2, and the inverse limit is
taken with respect to trace maps. The following are known:"

No hypothesis `p` odd occurs in §12.1–12.2 ("We fix a prime number p.").

`rkT` and `rkTminus` stand for `rank_{ℤ_p}(T)` and `rank_{ℤ_p}(T⁻)`, where `T^±` is the part of `T` on
which complex conjugation acts by `±1`.

Kato's hypotheses on `T` are kept explicit: the literal statements are `KatoProp1221 T ρ H`,
`KatoProp1222 T ρ H r`, `KatoProp1223 T ρ Hloc r` (hypotheses `KatoGlobalTHyp` / `KatoLocalTHyp` imply
the conclusions `Kato1221` / `Kato1222` / `Kato1223`), so no Prop claims more than Kato prints.

Torsion of `𝐇²` is NOT transcribed from Theorem 13.4 (which is conditional on an Euler system with
nonvanishing zeta elements, outside this development); it enters as the single named hypothesis
`KatoH2Torsion` (see its docstring). -/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even

/-- The dimension of the localization of a `KatoLam`-module at a prime `𝔮` over the residue field
`KatoLam_𝔮` (a field when `𝔮` has height `0`). -/
abbrev katoLitDim (𝔮 : Ideal KatoLam) [𝔮.IsPrime] (N : Type) [AddCommGroup N] [Module KatoLam N] :
    ℕ :=
  Module.finrank (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl N)

/-- A `ℤ₂`-module `T` with an action `ρ` of a profinite Galois group `G`, continuous in Kato's sense:
for every `n` and `t`, the elements acting trivially on `t` modulo `2ⁿ T` form an open set. -/
def KatoContinuous {G : Type} [Group G] [TopologicalSpace G] (T : Type) [AddCommGroup T]
    [Module ℤ_[2] T] (ρ : G →* (T →ₗ[ℤ_[2]] T)) : Prop :=
  ∀ (n : ℕ) (t : T), IsOpen {σ : G | ∃ u : T, ρ σ t - t = (2 ^ n : ℤ_[2]) • u}

/-- "Unramified at almost all prime numbers": there is a finite set `S` of primes such that, for
every prime `p ∉ S` and every prime `P` of the integral closure of `ℤ` in `Ω` above `p`, the inertia
group of `P` (automorphisms acting trivially modulo `P`) acts trivially on `T`. -/
def KatoUnramAlmostAll (Ω : Type) [Field Ω] [Algebra ℚ Ω] (T : Type) [AddCommGroup T]
    [Module ℤ_[2] T] (ρ : (Ω ≃ₐ[ℚ] Ω) →* (T →ₗ[ℤ_[2]] T)) : Prop :=
  ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S →
    ∀ P : Ideal (integralClosure ℤ Ω), P.IsPrime →
      P.comap (algebraMap ℤ (integralClosure ℤ Ω)) = Ideal.span {(p : ℤ)} →
      ∀ σ : Ω ≃ₐ[ℚ] Ω, (∀ x : integralClosure ℤ Ω, (⟨σ x, by
          obtain ⟨x, hx⟩ := x
          exact (IsIntegral.map (σ.toAlgHom.restrictScalars ℤ) hx)⟩ :
            integralClosure ℤ Ω) - x ∈ P) → ρ σ = 1

/-- Kato's global hypotheses on `T` (p. 220): "a finitely generated ℤ_p-module endowed with a
continuous action of Gal(ℚ̄/ℚ) which is unramified at almost all prime numbers", with `Ω` an
algebraic closure of `ℚ` and the Krull topology on `Gal(Ω/ℚ)`. -/
structure KatoGlobalTHyp (Ω : Type) [Field Ω] [Algebra ℚ Ω] (T : Type) [AddCommGroup T]
    [Module ℤ_[2] T] (ρ : (Ω ≃ₐ[ℚ] Ω) →* (T →ₗ[ℤ_[2]] T)) : Prop where
  fg : Module.Finite ℤ_[2] T
  cont : KatoContinuous T ρ
  unram : KatoUnramAlmostAll Ω T ρ

/-- Kato's local hypotheses on `T` for (12.2.3): "a finitely generated ℤ_p-module endowed with a
continuous action of Gal(ℚ̄_p/ℚ_p)", with `Ω₂` an algebraic closure of `ℚ_[2]`. -/
structure KatoLocalTHyp (Ω₂ : Type) [Field Ω₂] [Algebra ℚ_[2] Ω₂] (T : Type) [AddCommGroup T]
    [Module ℤ_[2] T] (ρ : (Ω₂ ≃ₐ[ℚ_[2]] Ω₂) →* (T →ₗ[ℤ_[2]] T)) : Prop where
  fg : Module.Finite ℤ_[2] T
  cont : KatoContinuous T ρ

/-- **Kato (12.2.1)**, p. 220: "𝐇^q(T) = 0 if q ≠ 1, 2 and 𝐇¹(T) and 𝐇²(T) are finitely generated
ℤ_p[[G_∞]]-modules." -/
structure Kato1221 (H : ℕ → Type) [∀ q, AddCommGroup (H q)] [∀ q, Module KatoLam (H q)] : Prop where
  vanish : ∀ q, q ≠ 1 → q ≠ 2 → Subsingleton (H q)
  fg_one : Module.Finite KatoLam (H 1)
  fg_two : Module.Finite KatoLam (H 2)

/-- **Kato (12.2.2)**, p. 220: "For any prime ideal 𝔮 of ℤ_p[[G_∞]] of height 0 (so ℤ_p[[G_∞]]_𝔮 is a
field), dim(𝐇¹(T)_𝔮) − dim(𝐇²(T)_𝔮) = rank_{ℤ_p}(T⁻) where T^± is the part of T on which the complex
conjugation acts by ±1. ([Ta2, Thm. 2.2], [Pe3, §1.3])." -/
structure Kato1222 (H : ℕ → Type) [∀ q, AddCommGroup (H q)] [∀ q, Module KatoLam (H q)]
    (rkTminus : ℕ) : Prop where
  euler : ∀ (𝔮 : Ideal KatoLam) [𝔮.IsPrime], 𝔮.height = 0 →
    (katoLitDim 𝔮 (H 1) : ℤ) - katoLitDim 𝔮 (H 2) = rkTminus

/-- **Kato (12.2.3)**, p. 220: "On the other hand, for a finitely generated ℤ_p-module T endowed with
a continuous action of Gal(ℚ̄_p/ℚ_p), let 𝐇^q_loc(T) = lim←_n H^q(ℚ_p(ζ_{p^n}), T). Then the following
are known: (12.2.3) 𝐇^q_loc(T) = 0 if q ≠ 1, 2, 𝐇¹_loc(T) and 𝐇²_loc(T) are finitely generated
ℤ_p[[G_∞]]-modules, and dim(𝐇¹_loc(T)_𝔮) = rank_{ℤ_p}(T), dim(𝐇²_loc(T)_𝔮) = 0 for any prime ideal
𝔮 of ℤ_p[[G_∞]] of height 0." -/
structure Kato1223 (Hloc : ℕ → Type) [∀ q, AddCommGroup (Hloc q)] [∀ q, Module KatoLam (Hloc q)]
    (rkT : ℕ) : Prop where
  vanish : ∀ q, q ≠ 1 → q ≠ 2 → Subsingleton (Hloc q)
  fg_one : Module.Finite KatoLam (Hloc 1)
  fg_two : Module.Finite KatoLam (Hloc 2)
  dim_one : ∀ (𝔮 : Ideal KatoLam) [𝔮.IsPrime], 𝔮.height = 0 → katoLitDim 𝔮 (Hloc 1) = rkT
  dim_two : ∀ (𝔮 : Ideal KatoLam) [𝔮.IsPrime], 𝔮.height = 0 → katoLitDim 𝔮 (Hloc 2) = 0

/-- **(12.2.1), literal form**: Kato's hypotheses on `T` imply the conclusions, for `H q = 𝐇^q(T)`. -/
def KatoProp1221 (Ω : Type) [Field Ω] [Algebra ℚ Ω] (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
    (ρ : (Ω ≃ₐ[ℚ] Ω) →* (T →ₗ[ℤ_[2]] T)) (H : ℕ → Type) [∀ q, AddCommGroup (H q)]
    [∀ q, Module KatoLam (H q)] : Prop :=
  KatoGlobalTHyp Ω T ρ → Kato1221 H

/-- **(12.2.2), literal form**, with `rkTminus = rank_{ℤ_p}(T⁻)`. -/
def KatoProp1222 (Ω : Type) [Field Ω] [Algebra ℚ Ω] (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
    (ρ : (Ω ≃ₐ[ℚ] Ω) →* (T →ₗ[ℤ_[2]] T)) (H : ℕ → Type) [∀ q, AddCommGroup (H q)]
    [∀ q, Module KatoLam (H q)] (rkTminus : ℕ) : Prop :=
  KatoGlobalTHyp Ω T ρ → Kato1222 H rkTminus

/-- **(12.2.3), literal form**, with `rkT = rank_{ℤ_p}(T)` and `Hloc q = 𝐇^q_loc(T)`. -/
def KatoProp1223 (Ω₂ : Type) [Field Ω₂] [Algebra ℚ_[2] Ω₂] (T : Type) [AddCommGroup T]
    [Module ℤ_[2] T] (ρ : (Ω₂ ≃ₐ[ℚ_[2]] Ω₂) →* (T →ₗ[ℤ_[2]] T)) (Hloc : ℕ → Type)
    [∀ q, AddCommGroup (Hloc q)] [∀ q, Module KatoLam (Hloc q)] (rkT : ℕ) : Prop :=
  KatoLocalTHyp Ω₂ T ρ → Kato1223 Hloc rkT

/-- **Torsion of `𝐇²` (named hypothesis, held).** Kato, Theorem 13.4, p. 226, concludes "(1) 𝐇²(T) is
a torsion Λ-module." under "Assume the following (i) Z_𝔮 ≠ 0 for any prime ideal 𝔮 of Λ of height 0.
…" (conditions (i)–(v) on an Euler system for `(T, L, Σ)`). For the zeta Euler system it is supplied
by Kato 13.4 (1) together with 13.7; that input is held, so here it is a hypothesis. -/
def KatoH2Torsion (H : ℕ → Type) [∀ q, AddCommGroup (H q)] [∀ q, Module KatoLam (H q)] : Prop :=
  Module.IsTorsion KatoLam (H 2)

section Transfer

open TensorProduct

/-- A non-zero-divisor of `KatoLam` has nonzero augmentation `δ ↦ 1`: if `katoAug x = 0` then
`(1 + δ) x = 0` with `1 + δ ≠ 0`. -/
theorem katoLit_katoAug_ne_zero {x : KatoLam} (hx : x ∈ nonZeroDivisors KatoLam) : katoAug x ≠ 0 := by
  intro h
  have h1 : katoSum * x = 0 := katoSum_mul_eq_zero h
  have h2 : katoSum = 0 := (mem_nonZeroDivisors_iff.mp hx).2 katoSum h1
  have h3 := congrArg PowerSeries.constantCoeff katoAug_katoSum
  rw [h2, map_zero, map_ofNat] at h3
  exact two_ne_zero h3.symm

variable (R : Type) [CommRing R] [Algebra KatoLam R]

/-- Finite generation passes to `R ⊗ -`. -/
theorem katoLit_finite_baseChange (X : Type) [AddCommGroup X] [Module KatoLam X]
    [Module.Finite KatoLam X] : Module.Finite R (R ⊗[KatoLam] X) :=
  inferInstance

omit [Algebra KatoLam R] in
/-- Finite generation passes along linear isomorphisms (used with the `e₊` identification). -/
theorem katoLit_finite_of_equiv {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] (e : X ≃ₗ[R] Y) [Module.Finite R X] : Module.Finite R Y :=
  Module.Finite.equiv e

/-- Torsion passes to `R ⊗ -` when non-zero-divisors of `KatoLam` map to non-zero-divisors of `R`
(for `R` a domain this is `katoLit_katoAug_ne_zero` when `algebraMap` factors through `katoAug`
injectively). -/
theorem katoLit_torsion_baseChange (hR : ∀ x ∈ nonZeroDivisors KatoLam,
      algebraMap KatoLam R x ∈ nonZeroDivisors R)
    (X : Type) [AddCommGroup X] [Module KatoLam X] (hX : Module.IsTorsion KatoLam X) :
    Module.IsTorsion R (R ⊗[KatoLam] X) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨⟨a, ha⟩, hax⟩ := hX (x := x)
    refine ⟨⟨algebraMap KatoLam R a, hR a ha⟩, ?_⟩
    change algebraMap KatoLam R a • (r ⊗ₜ[KatoLam] x) = 0
    rw [algebraMap_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul]
    change r ⊗ₜ[KatoLam] (a • x) = 0
    rw [show a • x = (⟨a, ha⟩ : nonZeroDivisors KatoLam) • x from rfl, hax, TensorProduct.tmul_zero]
  | add z w hz hw =>
    obtain ⟨⟨a, ha⟩, hza⟩ := hz
    obtain ⟨⟨b, hb⟩, hwb⟩ := hw
    refine ⟨⟨a * b, mul_mem ha hb⟩, ?_⟩
    change (a * b) • (z + w) = 0
    rw [smul_add, mul_comm a b, mul_smul, mul_comm b a, mul_smul]
    change b • (a • z) + a • (b • w) = 0
    change b • ((⟨a, ha⟩ : nonZeroDivisors R) • z) + a • ((⟨b, hb⟩ : nonZeroDivisors R) • w) = 0
    rw [hza, hwb, smul_zero, smul_zero, add_zero]

omit [Algebra KatoLam R] in
/-- Torsion passes along linear isomorphisms. -/
theorem katoLit_torsion_of_equiv {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] (e : X ≃ₗ[R] Y) (hX : Module.IsTorsion R X) : Module.IsTorsion R Y := by
  intro y
  obtain ⟨a, ha⟩ := hX (x := e.symm y)
  refine ⟨a, ?_⟩
  have := congrArg e ha
  rw [map_zero] at this
  change e ((a : R) • e.symm y) = 0 at this
  rwa [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply] at this

end Transfer

end ZInQ.Manuscript.RC.KatoSupport

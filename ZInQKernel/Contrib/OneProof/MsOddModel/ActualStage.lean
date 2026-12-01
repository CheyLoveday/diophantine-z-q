import ZInQKernel.Contrib.OneProof.MsOddModel.StageMap
import ZInQKernel.Contrib.OneProof.MsOddModel.Phases

/-!
# The finite stage and its integral lift at an actual theta stage

Tex 8462–8621, 9112–9113, 9638–9668. An actual theta stage `st` (a `StageAt` of App G) carries its
local weight data `st.weights` (local functions, norm characters, the scaling character and its
frames at every good prime). The finite-precision stage of App F and its characteristic-zero lift
are the stage and lift of these data, transported along the inclusion `ι` of the character ring
into the coefficient ring of the constituent model (`MsOddModel.PMLocal.map`).

Definitions:
* `actualS ι st` : the finite stage `pmStage` of the mapped data, over `𝒪_coef / 2^M`;
* `actualE ι st` : its lift `pmLift`.

PROVED stage-model fields at `st`:
* `actualS_m` (the field `hm`): the index is the `m` of the stage, `= -h_*` at the actual stage;
* `actualE_H` (the field `hH`): the lift's theta coefficients are the images under `ι` of the
  theta coefficients of `st.visibility`, the actual stage;
* `actualE_zero` (the field `zero`): the lift vanishes at index zero;
* `actualE_phase` (the field `hphase`, at the good primes of the stage): the phase character
  `η(p) = s(p) (-m/p)` is a two-power root of unity;
* `actualS_ap` : the elliptic coefficients of the stage are those of the stage's geometry.

Reductions of the remaining stage-side fields to statements about the actual stage alone (no
constituent model enters):
* `sieve_of_supportVanish`, `off_of_offFilterVanish`, `extend_of_oddFilterCoeff` (PROVED);
* `extra_index_dvd` (PROVED): an index on the intrinsic odd filter outside the admissible rows
  is divisible by a prime of the fixed support `W.S` (the enlarged support of tex 2027–2029).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsOddModel

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Visibility

section Stage

variable {O O' : Type} [CommRing O] [CommRing O'] (ι : O →+* O')
variable {N M : ℕ} {hN : 0 < N} {m : ℤ} (st : O7Actual.StageAt O N M hN m)

/-- **The finite stage at the actual stage `st`** (definition). -/
abbrev actualS : AppF.ThetaStage (Odd.StageRing O' M) :=
  O12StageVal.pmStage st.G st.d st.L (PMLocal.map ι st.weights)

/-- **The integral lift of the finite stage at `st`** (definition). -/
abbrev actualE : ThetaCoeff.Lift (actualS ι st) :=
  O12StageVal.pmLift st.G st.d st.L (PMLocal.map ι st.weights) st.u st.hu

/-- The field `hm` (PROVED). -/
theorem actualS_m : ((actualS ι st).m : ℤ) = m := st.m_eq

/-- The field `hH` (PROVED): the theta coefficients of the lift are the images of those of the
actual stage. -/
theorem actualE_H (x : ℕ) :
    (actualE ι st).H x = ι (thetaCoeff st.visibility (x : ℚ)) :=
  pmLift_map_H ι st.G st.d st.L st.weights st.u st.hu (x : ℚ)

/-- The lift's coefficient at `n` is the image of the actual theta coefficient at `m n`
(PROVED). -/
theorem actualE_aθ (n : ℕ) :
    (actualE ι st).aθ n = ι (thetaCoeff st.visibility ((st.weights.m * n : ℕ) : ℚ)) :=
  actualE_H ι st _

/-- The field `zero` (PROVED, `pmLift_zero`). -/
theorem actualE_zero : (actualE ι st).aθ 0 = 0 :=
  O12StageVal.pmLift_zero _ _ _ _ _ _

/-- The elliptic coefficients of the stage are those of its geometry (PROVED, `rfl`). -/
theorem actualS_ap : (actualS ι st).ap = st.ap := rfl

/-- Good primes of the stage (PROVED, `rfl`). -/
theorem actualS_good (p : ℕ) : (actualS ι st).Good p ↔ p.Prime ∧ p ∉ st.weights.support :=
  Iff.rfl

/-- The quadratic symbol at a good prime squares to one (PROVED). -/
theorem jacobi_sq_one {R : Type*} [CommRing R] {a : ℤ} {p : ℕ} (h : a.gcd p = 1) :
    ((jacobiSym a p : ℤ) : R) ^ 2 ^ 1 = 1 := by
  rcases jacobiSym.eq_one_or_neg_one h with h1 | h1 <;> simp [h1]

/-- The field `hphase` at the good primes of the stage (PROVED): `η(p) = s(p) · (-m/p)` with
`s(p)` of two-power order and `(-m/p) = ±1` since `p ∤ m`. -/
theorem actualE_phase (p : ℕ) (hp : (actualS ι st).Good p) :
    ∃ k : ℕ, (actualE ι st).η p ^ 2 ^ k = 1 := by
  obtain ⟨hpp, hps⟩ := hp
  change ∃ k : ℕ, ι (st.weights.η p) ^ 2 ^ k = 1
  rw [st.weights.ηGood p hpp hps, map_mul, map_intCast]
  refine twoPower_mul ?_ ⟨1, jacobi_sq_one ?_⟩
  · obtain ⟨k, hk⟩ := st.weights.sOrder p hpp hps
    exact ⟨k, by rw [← map_pow, hk, map_one]⟩
  · have hm : ¬ p ∣ st.weights.m := st.weights.goodM p hpp hps
    rw [Int.neg_gcd, Int.gcd_natCast_natCast]
    exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hm))

/-- **Integral support at the support primes** (statement about the actual stage): the theta
coefficient of `st` vanishes at `m n` whenever `n` is divisible by a prime of the support of the
local data (tex 9474–9481: forced at `2, N, h_*, ℓ₀` by the local Schwartz support and the
extraction at `|h_*|`, and imposed at every sieve prime by the zero-or-retain Fourier sieve). -/
def SupportVanish : Prop :=
  ∀ p : ℕ, p.Prime → p ∈ st.weights.support → ∀ n : ℕ, p ∣ n →
    thetaCoeff st.visibility ((st.weights.m * n : ℕ) : ℚ) = 0

/-- The field `sieve` from `SupportVanish` (PROVED). -/
theorem sieve_of_supportVanish (h : SupportVanish st) :
    ∀ p, p.Prime → ¬ (actualS ι st).Good p → ∀ n, p ∣ n → (actualE ι st).aθ n = 0 := by
  intro p hp hng n hpn
  have hs : p ∈ st.weights.support := by
    by_contra hs
    exact hng ⟨hp, hs⟩
  rw [actualE_aθ, h p hp hs n hpn, map_zero]

end Stage

section Filter

variable {ℓ : ℕ} {W : Wiring.WData ℓ} (D : AddressGenuine.LabelData W)

/-- **The extra indices of the intrinsic odd filter** (PROVED): an index on the intrinsic odd
filter that is not an admissible row is divisible by a prime of the fixed support `W.S`. These
are the indices excluded only by the enlarged support (tex 2027–2029, 10594–10596). -/
theorem extra_index_dvd (θ : ℕ) (d : ℤ) (ho : D.oddAdmissible θ d) (hw : ¬ W.admissible θ d) :
    ∃ p ∈ W.S, p.Prime ∧ (p : ℤ) ∣ d := by
  by_contra h
  push Not at h
  exact hw ((D.oddAdmissible_iff θ d fun p hp hpp => h p hp hpp).mp ho)

variable {O O' : Type} [CommRing O] [CommRing O'] (ι : O →+* O')
variable (T : ThetaSide W.toRCData O)

/-- **(O.7) at the extra indices of the intrinsic odd filter** (statement about the theta side
alone, tex 2027–2029, 9481–9483, 10594–10596): at every squarefree index on the intrinsic odd
filter that is not an admissible row, the actual theta coefficient at `-h_* n` is congruent modulo
`2^{M_θ}` to a two-power root of unity times `a_θ(n)`. -/
def OddFilterCoeff (θ : ℕ) : Prop :=
  ∀ n : ℕ, Squarefree n → D.oddAdmissible θ n → ¬ W.admissible θ n →
    ∃ ζ : O, (∃ k : ℕ, ζ ^ (2 ^ k : ℕ) = 1) ∧
      (2 : O) ^ W.Mθ θ ∣ ζ * (W.aθ θ n : O) - thetaCoeff (T.S θ) ((-W.hstar * (n : ℤ) : ℤ) : ℚ)

/-- **Vanishing off the intrinsic odd filter** (statement about the theta side alone, tex
2530–2532, 9092, 9702–9704): at every squarefree index off the intrinsic odd filter, the actual
theta coefficient at `-h_* n` is divisible by `2^{M_θ}`. -/
def OffFilterVanish (θ : ℕ) : Prop :=
  ∀ n : ℕ, Squarefree n → ¬ D.oddAdmissible θ n →
    (2 : O) ^ W.Mθ θ ∣ thetaCoeff (T.S θ) ((-W.hstar * (n : ℤ) : ℤ) : ℚ)

variable {N : ℕ} {hN : 0 < N} {θ : ℕ}

/-- The lift's coefficient at `n` is the image of the actual coefficient at `-h_* n`, when the
theta side's stage is `st` (PROVED). -/
theorem actualE_aθ_hstar (st : O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar))
    (hS : ∀ x : ℚ, thetaCoeff (T.S θ) x = thetaCoeff st.visibility x) (n : ℕ) :
    (actualE ι st).aθ n = ι (thetaCoeff (T.S θ) ((-W.hstar * (n : ℤ) : ℤ) : ℚ)) := by
  rw [actualE_aθ, hS]
  congr 1
  have h : ((st.weights.m * n : ℕ) : ℤ) = -W.hstar * (n : ℤ) := by
    rw [Nat.cast_mul, st.m_eq]
  rw [← h]
  norm_cast

/-- The field `off` from `OffFilterVanish` (PROVED). -/
theorem off_of_offFilterVanish (st : O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar))
    (hS : ∀ x : ℚ, thetaCoeff (T.S θ) x = thetaCoeff st.visibility x) (h : OffFilterVanish D T θ) :
    ∀ n : ℕ, Squarefree n → ¬ D.oddAdmissible θ n → (actualS ι st).aθ n = 0 := by
  intro n hn ho
  rw [← (actualE ι st).aθ_reduce, actualE_aθ_hstar ι T st hS]
  obtain ⟨c, hc⟩ := h n hn ho
  rw [hc, map_mul, map_pow, map_ofNat, ThetaCoeff.stageReduction, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- The field `extend` from `OddFilterCoeff` (PROVED), by the same computation as
`StageModel.comparison` on the admissible rows. -/
theorem extend_of_oddFilterCoeff (st : O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar))
    (hS : ∀ x : ℚ, thetaCoeff (T.S θ) x = thetaCoeff st.visibility x) (h : OddFilterCoeff D T θ) :
    ∀ n : ℕ, Squarefree n → D.oddAdmissible θ n → ¬ W.admissible θ n →
      ∃ ζ : O', (∃ k : ℕ, ζ ^ (2 ^ k : ℕ) = 1) ∧
        (actualS ι st).aθ n =
          ThetaCoeff.stageReduction O' (W.Mθ θ) (ζ * (W.aθ θ n : O')) := by
  intro n hn ho hw
  obtain ⟨ζ, ⟨k, hk⟩, hc⟩ := h n hn ho hw
  refine ⟨ι ζ, ⟨k, by rw [← map_pow, hk, map_one]⟩, ?_⟩
  rw [← (actualE ι st).aθ_reduce, actualE_aθ_hstar ι T st hS]
  apply sub_eq_zero.mp
  rw [← map_sub, ThetaCoeff.stageReduction, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  have hc' := map_dvd ι hc
  rw [map_sub, map_mul, map_pow, map_ofNat, map_intCast] at hc'
  have e : ι (thetaCoeff (T.S θ) ((-W.hstar * (n : ℤ) : ℤ) : ℚ)) - ι ζ * (W.aθ θ n : O') =
      -(ι ζ * (W.aθ θ n : O') - ι (thetaCoeff (T.S θ) ((-W.hstar * (n : ℤ) : ℤ) : ℚ))) := by ring
  rw [e]
  exact (dvd_neg).mpr hc'

end Filter

end ZInQ.Manuscript.RC.MsOddModel

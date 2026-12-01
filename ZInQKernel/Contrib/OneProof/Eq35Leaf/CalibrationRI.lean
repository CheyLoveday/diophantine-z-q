import ZInQKernel.Contrib.OneProof.Eq35Leaf.Pinned
import ZInQKernel.Contrib.OneProof.RC.Wiring.Central

/-!
**Theorem 5.3: the calibration (4.6) at the ring instances `(h, k')`**

Proposition `ex:arith-central-calibration` (tex 3987–4141) read at the ring instances `(h, k')` of
Proposition `ex:sec7-genus-lower` (tex 2418–2446), where the (3.5) leaves ask for it (their (4.6)
conjunct, tex 3987–4047, 5197–5202).

**The port.** `CalibrationModel D vL G₀ Fam x` (the remaining inputs of (4.6) at an address `x` of
a final family, for the companion `D.kfin`) is restated as `CalibrationModelRI W vL G₀ h k' u`
over the data `W`, a twist `h`, a companion `k'` and a coordinate `u ∈ Frac Λ`: every field is the
field of `CalibrationModel` with `Fam.h x ↦ h` and `D.kfin ↦ k'`, and the field `hvprim` is stated
for every `u_h ∈ Λ[1/2]` with image `u` in `Frac Λ`, at its central specialization. No field is
discharged; every field keeps the kind and owner it has in the table of `CalibrationModel`. In
particular the printed inputs stay inputs: Cassels' isogeny invariance in Milne's form (`hmilne`,
Milne ADT I.7.3), Edixhoven's component count (`hB`, Edixhoven Thm 5.3), the finiteness of the
Tate–Shafarevich groups at a known simple zero (`shaA_ne`, `shaB_ne`, Kolyvagin); modularity
(BCDT), which the analytic hypotheses presuppose, is neither used nor discharged here. The
determinant multiplicativity
`hvprim` (tex 4058–4080) is Elliot's step and stays an input.

At a ring instance the analytic hypotheses of the proposition hold by definition:
`ord_{s=1} L(E^{(h)}, s) = 1` is a hypothesis of the ring instance, and `L(E^{(hk')}, 1) ≠ 0` is the
last clause of `IsRoughCompanion`.

PROVED:
* `eq46_of_calibrationModelRI`: a `CalibrationModelRI W vL G₀ h k' u` with `0 ≤ vL` gives the
  (4.6) conjunct of the (3.5) leaves at `(h, k')` and `u`, with `C₀ = 2 v₂L + 2 G₀ + 5` (the proof
  of `calibrationTarget_of_inputs`, at the ring instance);
* `Eq35InputsPinnedCalWith`: the pinned leaf with its (4.6) conjunct replaced by calibration models
  at the datum's coordinates, and `Eq35InputsPinnedCalWith.toPinnedWith`, hence
  `eq35Target_of_inputsPinnedCal` (through `Eq35InputsPinned`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Wiring.Eq35Leaf

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring
  Module CategoryTheory Filter
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.RC53Assist.OuterRealization (RetainedInstanceModel RetainedOuterModels
  RetainedOuterSwitchData IsGenuineTwoTermModel)

attribute [local instance] Nat.fact_prime_two

/-- **The remaining inputs of (4.6) at a ring instance** (Proposition
`ex:arith-central-calibration`, tex 3987–4141, at `(h, k')`): the fields of `CalibrationModel`
with the twist `h` and the companion `k'` (the isogenous pair `𝒜 = Res_{K/ℚ}(E^{(h)}_K)`,
`ℬ = E^{(h)} × E^{(hk')}`), and the regularity-with-valuation clause `hvprim` for the coordinate
`u` (every `u_h ∈ Λ[1/2]` with image `u`). Fields, kinds and owners as in the table of
`CalibrationModel`. Kind: definition. -/
structure CalibrationModelRI {ℓ : ℕ} (W : WData ℓ) (vL G₀ : ℤ) (h k' : ℤ)
    (u : FractionRing Lambda) : Type where
  /-- `|Ш(𝒜)[2^∞]|` -/
  shaA : ℕ
  /-- `|Ш(ℬ)[2^∞]|` -/
  shaB : ℕ
  /-- `|𝒜(ℚ)_tors[2^∞]|` -/
  tA : ℕ
  /-- `|ℬ(ℚ)_tors[2^∞]|` -/
  tB : ℕ
  /-- finiteness of `Ш(𝒜)` -/
  shaA_ne : shaA ≠ 0
  /-- finiteness of `Ш(ℬ)` -/
  shaB_ne : shaB ≠ 0
  /-- `𝒜` has torsion -/
  tA_ne : tA ≠ 0
  /-- `ℬ` has torsion -/
  tB_ne : tB ≠ 0
  /-- the finite set of primes carrying the component numbers -/
  Scomp : Finset ℕ
  /-- the component numbers of `𝒜` -/
  cA : ℕ → ℕ
  /-- the component numbers of `ℬ` -/
  cB : ℕ → ℕ
  /-- `t_p = dim_{𝔽₂} E[2]^{Fr_p}` -/
  tp : ℕ → ℕ
  /-- the companion primes are among them -/
  hTS : k'.natAbs.primeFactors ⊆ Scomp
  /-- component numbers are positive -/
  hcpos : ∀ p ∈ Scomp, 0 < cA p
  /-- cancellation away from the companion primes -/
  hcancel : ∀ p ∈ Scomp, p ∉ k'.natAbs.primeFactors → cA p = cB p
  /-- the Weil restriction has connected special fiber at a companion prime -/
  hA1 : ∀ p ∈ k'.natAbs.primeFactors, cA p = 1
  /-- Edixhoven at a companion prime -/
  hB : ∀ p ∈ k'.natAbs.primeFactors, cB p = 2 ^ tp p
  /-- `t_p ≤ 2` -/
  htp : ∀ p ∈ k'.natAbs.primeFactors, tp p ≤ 2
  /-- the index `I` of `φ : 𝒜 → ℬ` (tex 4082–4084) -/
  alpha : ℤ
  /-- the index `J` of `ψ : ℬ → 𝒜` (tex 4085–4086) -/
  beta : ℤ
  /-- `IJ = 2` -/
  hIJ : alpha * beta = 2
  /-- the regulator of `𝒜`, a real number -/
  RegA : ℝ
  /-- the regulator of `ℬ`, a real number -/
  RegB : ℝ
  /-- the height adjunction on generators: `α Reg_ℬ = β Reg_𝒜` -/
  hadj : (alpha : ℝ) * RegB = (beta : ℝ) * RegA
  /-- `φ^*ω_ℬ = a ω_𝒜` -/
  aPull : ℤ
  /-- `ψ^*ω_𝒜 = b ω_ℬ` -/
  bPull : ℤ
  /-- `ab = 4` -/
  hab : aPull * bPull = 4
  /-- `|coker φ_ℝ|` -/
  gam : ℕ
  /-- `|ker φ_ℝ|` -/
  kap : ℕ
  /-- both at most four -/
  hgam : 1 ≤ gam ∧ gam ≤ 4
  /-- both at most four -/
  hkap : 1 ≤ kap ∧ kap ≤ 4
  /-- the Néron period of `𝒜` -/
  OmA : ℝ
  /-- nonzero regulator -/
  hRegA : RegA ≠ 0
  /-- nonzero period -/
  hOmA : OmA ≠ 0
  /-- the rational period ratio `Ω_ℬ/Ω_𝒜` -/
  rhoOm : ℚ
  /-- the real change of variables -/
  hcv : (|aPull| : ℝ) * OmA = ((kap : ℝ) / gam) * ((rhoOm : ℝ) * OmA)
  /-- Cassels' isogeny invariance in Milne's form (Milne ADT I.7.3), at the real regulators -/
  hmilne : Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
    (∏ p ∈ Scomp, cA p) (∏ p ∈ Scomp, cB p) RegA RegB OmA ((rhoOm : ℝ) * OmA)
  /-- `s_ℬ = s(h) + s(hk')` -/
  hsB : ((padicValNat 2 shaB : ℕ) : ℤ) = sFun ℓ h + sFun ℓ (h * k')
  /-- the rational torsion of `ℬ` is bounded by `G₀` -/
  hgB : ((padicValNat 2 tB : ℕ) : ℤ) ≤ G₀
  /-- the moving prime `r_i` -/
  rmov : ℤ
  /-- its trace `a_{r_i}` -/
  amov : ℤ
  /-- the quadratic sign `χ_h(r_i)` -/
  chimov : ℤ
  /-- the moving exponent `B_i` -/
  Bexp : ℕ
  /-- `χ = ±1` -/
  hchi : chimov = 1 ∨ chimov = -1
  /-- `m_i = a_{r_i} − 2χ ≠ 0` -/
  hmne : amov - 2 * chimov ≠ 0
  /-- `r_i ≡ 1 (mod 2^{B_i})` -/
  hrmov : (2 : ℤ) ^ Bexp ∣ rmov - 1
  /-- `v₂ m_i < B_i` -/
  hBexp : padicValInt 2 (amov - 2 * chimov) < Bexp
  /-- the coordinate is regular at the centre with the computed valuation (determinant
  multiplicativity in the support triangles, tex 4058–4080; Elliot's step) -/
  hvprim : ∀ uh : LambdaHalf, lambdaHalfToFrac uh = u →
    v2 (centralSpecialization uh) =
      ((primValuation (W.jrc h k') vL ((padicValInt 2 (amov - 2 * chimov) : ℕ) : ℤ)
        ((padicValNat 2 tA : ℕ) : ℤ) ((padicValNat 2 shaA : ℕ) : ℤ)
        ((padicValInt 2 (rmov + 1 - chimov * amov) : ℕ) : ℤ) ((omega h : ℕ) : ℤ) :
          ℤ) : WithTop ℤ)

variable {ℓ : ℕ} {W : WData ℓ}

/-- **(4.6) at a ring instance from a calibration model** (tex 3987–4141): the (4.6) conjunct of
the (3.5) leaves at `(h, k')` and the coordinate `u`, with the uniform error bound
`C₀ = 2 v₂L + 2 G₀ + 5` of `Central.calibration_46` (the proof of `calibrationTarget_of_inputs`,
at the ring instance). Kind: PROVED (from the model). -/
theorem eq46_of_calibrationModelRI {vL G₀ h k' : ℤ} {u : FractionRing Lambda} (hvL : 0 ≤ vL)
    (M : CalibrationModelRI W vL G₀ h k' u) :
    ∀ uh : LambdaHalf, lambdaHalfToFrac uh = u →
      ∃ (t : ℕ → ℕ) (err : ℤ), (∀ p, t p ≤ 2) ∧ |err| ≤ 2 * vL + 2 * G₀ + 5 ∧
        v2 (centralSpecialization uh) =
          ((2 * W.jrc h k' - 4 * (omega h : ℤ) - sFun ℓ h - sFun ℓ (h * k') -
            ∑ p ∈ k'.natAbs.primeFactors, (t p : ℤ) + err : ℤ) : WithTop ℤ) := by
  intro uh huh
  have hcB : ∀ p ∈ M.Scomp, 0 < M.cB p := by
    intro p hp
    by_cases hpT : p ∈ k'.natAbs.primeFactors
    · rw [M.hB p hpT]; positivity
    · rw [← M.hcancel p hp hpT]; exact M.hcpos p hp
  have hCA : (∏ p ∈ M.Scomp, M.cA p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (M.hcpos p hp).ne'
  have hCB : (∏ p ∈ M.Scomp, M.cB p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hcB p hp).ne'
  have hprodcast : ((((∏ p ∈ M.Scomp, M.cB p) : ℕ) : ℚ) / (((∏ p ∈ M.Scomp, M.cA p) : ℕ) : ℚ)) =
      (∏ p ∈ M.Scomp, (M.cB p : ℚ)) / ∏ p ∈ M.Scomp, (M.cA p : ℚ) := by
    push_cast
    rfl
  have hvC : padicValRat 2 ((((∏ p ∈ M.Scomp, M.cB p) : ℕ) : ℚ) /
      (((∏ p ∈ M.Scomp, M.cA p) : ℕ) : ℚ)) = ∑ p ∈ k'.natAbs.primeFactors, (M.tp p : ℤ) := by
    rw [hprodcast]
    exact Central.padicValRat_component_ratio M.hTS M.cA M.cB M.tp M.hcpos M.hcancel M.hA1 M.hB
  have hper := Central.padicValRat_period_ratio (ΩB := (M.rhoOm : ℝ) * M.OmA) M.hOmA
    (Central.pullback_values M.hab) M.hgam M.hkap M.hcv
  have hρΩeq : M.rhoOm = (((M.aPull.natAbs * M.gam : ℕ) : ℚ) / M.kap) := by
    have h1 := hper.1
    rw [mul_div_assoc, div_self M.hOmA, mul_one] at h1
    exact_mod_cast h1
  have hΩ : |padicValRat 2 M.rhoOm| ≤ 4 := by rw [hρΩeq]; exact hper.2
  have hρΩ0 : M.rhoOm ≠ 0 := by
    rw [hρΩeq]
    have haP : M.aPull ≠ 0 := by
      intro h0'
      have hab := M.hab
      rw [h0', zero_mul] at hab
      exact absurd hab (by norm_num)
    have hgam := M.hgam
    have hkap := M.hkap
    have h1 : (M.aPull.natAbs * M.gam : ℕ) ≠ 0 :=
      Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr haP) (by omega)
    have h2 : (M.kap : ℚ) ≠ 0 := by
      have : M.kap ≠ 0 := by omega
      exact_mod_cast this
    exact div_ne_zero (by exact_mod_cast h1) h2
  obtain ⟨hMilne, hReg⟩ := Central.milne_valuation_form_of_adjunction M.hIJ M.hadj M.shaA_ne
    M.shaB_ne M.tA_ne M.tB_ne hCA hCB M.hRegA M.hOmA hρΩ0 M.hmilne
  have hvN : ((padicValInt 2 (M.rmov + 1 - M.chimov * M.amov) : ℕ) : ℤ) =
      ((padicValInt 2 (M.amov - 2 * M.chimov) : ℕ) : ℤ) := by
    exact_mod_cast Central.padicValInt_movingNorm M.hchi M.hmne M.hrmov M.hBexp
  have hprim : primValuation (W.jrc h k') vL
      ((padicValInt 2 (M.amov - 2 * M.chimov) : ℕ) : ℤ) ((padicValNat 2 M.tA : ℕ) : ℤ)
      ((padicValNat 2 M.shaA : ℕ) : ℤ)
      ((padicValInt 2 (M.rmov + 1 - M.chimov * M.amov) : ℕ) : ℤ) ((omega h : ℕ) : ℤ) =
      (W.jrc h k' + vL + ((padicValInt 2 (M.amov - 2 * M.chimov) : ℕ) : ℤ)) +
        (W.jrc h k' + vL + ((padicValInt 2 (M.amov - 2 * M.chimov) : ℕ) : ℤ)) +
        (Central.diskContribution 1 ((padicValNat 2 M.tA : ℕ) : ℤ) +
          Central.diskContribution 2 ((padicValNat 2 M.shaA : ℕ) : ℤ) +
          Central.diskContribution 3 ((padicValNat 2 M.tA : ℕ) : ℤ)) +
        (2 * Central.diskContribution 2
            ((padicValInt 2 (M.rmov + 1 - M.chimov * M.amov) : ℕ) : ℤ) +
          ((omega h : ℕ) : ℤ) * (2 * Central.diskContribution 2 2)) := rfl
  obtain ⟨hcal, hcalbd⟩ := Central.calibration_46 (G₀ := G₀) hprim hvN hMilne M.hsB hvC hReg hΩ
    ⟨Int.natCast_nonneg _, M.hgB⟩ hvL
  refine ⟨fun p => min (M.tp p) 2, 2 * vL + 2 * ((padicValNat 2 M.tB : ℕ) : ℤ) -
    padicValRat 2 (2 / (M.alpha : ℚ) ^ 2) - padicValRat 2 M.rhoOm, fun p => min_le_right _ _,
    hcalbd, ?_⟩
  have hsum : ∑ p ∈ k'.natAbs.primeFactors, ((min (M.tp p) 2 : ℕ) : ℤ) =
      ∑ p ∈ k'.natAbs.primeFactors, ((M.tp p : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun p hp => by rw [min_eq_left (M.htp p hp)]
  rw [M.hvprim uh huh, hcal, hsum]

variable (W)

/-- **The pinned (3.5) leaf with the calibration models at the ring instances** (tex 3987–4141,
4909–5202): as `Eq35InputsPinnedWith W Reg`, with its (4.6) conjunct replaced by two constants
`0 ≤ v₂L`, `G₀` and a `CalibrationModelRI W vL G₀ h k' (D.uprim r)` at every ring instance
`r = (h, k')`, at the coordinate defined by the datum. Kind: definition. -/
def Eq35InputsPinnedCalWith (Reg : ℤ → ℤ → FractionRing Lambda → Prop) : Prop :=
  ∃ (D : RingInstanceDatum W) (vL G₀ : ℤ), 0 ≤ vL ∧
    (∀ r : RingInstance W, Reg r.h r.k (D.uprim r)) ∧
    (∀ r : RingInstance W, Nonempty (CalibrationModelRI W vL G₀ r.h r.k (D.uprim r))) ∧
    ∀ A : ℕ, ∃ (Pl : Type)
      (T : RetainedOuterModels OO (FractionRing OO) (CompanionPair W A) Pl),
      (∀ l, T.nOf l ≤ eq51Cap ℓ A l.length) ∧
      (∀ i l, IsGenuineTwoTermModel (T.model i l).M) ∧
      (∀ i : CompanionPair W A,
        (⟨T.nOf [], T.model i []⟩ : Σ n, RetainedInstanceModel OO (FractionRing OO) n) =
          ⟨D.n i.toRingInstance, D.X i.toRingInstance⟩) ∧
      ∀ inst : ℕ → CompanionPair W A,
        RetainedOuterSwitchData (Filter.hyperfilter ℕ) (2 : OO) T inst

variable {W}

/-- **The calibration models give the pinned form** (`eq46_of_calibrationModelRI` at every ring
instance, `C₀ = 2 v₂L + 2 G₀ + 5`). Kind: PROVED. -/
theorem Eq35InputsPinnedCalWith.toPinnedWith {Reg : ℤ → ℤ → FractionRing Lambda → Prop}
    (hin : Eq35InputsPinnedCalWith W Reg) : Eq35InputsPinnedWith W Reg := by
  obtain ⟨D, vL, G₀, hvL, hreg, hcal, hout⟩ := hin
  exact ⟨D, 2 * vL + 2 * G₀ + 5, hreg,
    fun r => eq46_of_calibrationModelRI hvL (hcal r).some, hout⟩

/-- **(3.5) from the pinned leaf with calibration models** (faithful-pin regularity; through
`Eq35InputsPinned`, `eq35Target_of_inputsPinned`). Kind: PROVED (from the inputs). -/
theorem eq35Target_of_inputsPinnedCal
    (hin : Eq35InputsPinnedCalWith W fun h k u => RegularityInputsILP ℓ h k u) :
    Eq35Target W :=
  eq35Target_of_inputsPinned hin.toPinnedWith

end ZInQ.Manuscript.RC.Wiring.Eq35Leaf

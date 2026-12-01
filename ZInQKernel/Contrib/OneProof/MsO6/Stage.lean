import ZInQKernel.Contrib.OneProof.ThetaSide.StageCore

/-!
# The recurrence (O.6) at the actual theta stage

Manuscript: `diophantine_zq.tex`, Appendix F (`app:odd-source`), Proposition `ex:app-theta-form`,
paragraph "All-index recurrence and its phases" (tex 9039–9098), and the support statement of
Proposition `ex:app-coefficient-rules` (tex 9471–9480).

The actual stage `Φ.stage θ` carries its local weights `F = (Φ.stage θ).weights`: the support
`F.support` (the primes of `2 m N ℓ₀`), the character `F.η` (`η = η_B χ_{h_*}` of (O.5); its
root-character part contains the division-prime factor `(·/ℓ₀)`, tex 8551–8556, 8593–8596,
8903–8906), the Brandt neighbour frames and the Hecke identity of `P_M`. The repository proves the
neighbour computation of the manuscript for exactly these data (`O12StageVal.pmLift_recur`,
`O12StageVal.pmLift_zero`). This file transports them to `stageCoeff`, the coefficient function
consumed by `StageRecurrence.core`.

## Pinned values

* `o6Supp Φ θ := (Φ.stage θ).weights.support` (the coefficient support `S` of stage `θ`);
* `o6Eta Φ θ := (Φ.stage θ).weights.η`, as a completely multiplicative function.

The character depends on the stage through `ℓ₀`, as in the manuscript. The interface
`StageRecurrence` of `ThetaSide/StageCore.lean` takes one character `eta` for every stage; the
consumer `Wiring.oddStageSource_of_leaves` takes a stage-indexed family. The stage-indexed form is
`O6Leaves` below; see `o6Core` and `o6OddStageSource`.

## Results

* `two_mem_o6Supp` (PROVED): `2 ∈ S`.
* `stageCoeff_eq_aθ` (PROVED): `stageCoeff` is the reduction of the coefficient `aθ` of the
  repository's Brandt lift of the stage.
* `o6_recur` (PROVED): (O.6) at every good prime and every index, with `ε = (-1/q)`.
* `o6_zero` (PROVED): `a_M(0) = 0`.
* `o6Core`, `o6OddStageSource` (PROVED from `O6Leaves`): the stage cores and the valid odd stages,
  with the pinned character and support; the remaining inputs are `ap_mod`, `support`,
  `support_adm`.
-/

noncomputable section

open Filter
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower

namespace ZInQ.Manuscript.RC.ThetaBound

namespace ThetaSideFaithful

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithful I s)

/-- The Brandt lift of the actual stage `θ` (definition): the repository's lift of the stage
data `(G, d, L, F, u)` of `Φ.stage θ`. Its geometric stage is `Φ.theta.S θ` (`o6Lift_geom`). -/
abbrev o6Lift (θ : ℕ) :=
  O12StageVal.pmLift (Φ.stage θ).G (Φ.stage θ).d (Φ.stage θ).L (Φ.stage θ).weights
    (Φ.stage θ).u (Φ.stage θ).hu

/-- The geometric stage of the lift is the theta stage of `Φ` (PROVED, `rfl`). -/
theorem o6Lift_geom (θ : ℕ) : (Φ.o6Lift θ).geom = Φ.theta.S θ := rfl

/-- The Hecke eigenvalues of the actual stage are those of `Φ` (PROVED, `rfl`). -/
theorem stage_ap (θ : ℕ) : (Φ.stage θ).ap = Φ.ap := rfl

/-- **The coefficient support of stage `θ`** (definition, manuscript value): the support of the
local weights of the actual stage. -/
def o6Supp (θ : ℕ) : Finset ℕ := (Φ.stage θ).weights.support

/-- **The character `η = η_B χ_{h_*}` of stage `θ`** (definition, manuscript value), as a
completely multiplicative function: the character of the local weights of the actual stage. -/
def o6Eta (θ : ℕ) : ℕ →* Φ.Coeff where
  toFun := (Φ.stage θ).weights.η
  map_one' := (Φ.stage θ).weights.ηOne
  map_mul' := (Φ.stage θ).weights.ηMul

theorem o6Eta_apply (θ n : ℕ) : Φ.o6Eta θ n = (Φ.stage θ).weights.η n := rfl

/-- **`2 ∈ S`** (PROVED): the local weights exclude two from the good primes. -/
theorem two_mem_o6Supp (θ : ℕ) : 2 ∈ Φ.o6Supp θ := by
  by_contra h
  exact (Φ.stage θ).weights.neTwo 2 Nat.prime_two h rfl

/-- The good primes of the pinned support are the good primes of the Brandt stage (PROVED). -/
theorem good_iff (θ q : ℕ) :
    Good Φ.o6Supp θ q ↔
      (O12StageVal.pmStage (Φ.stage θ).G (Φ.stage θ).d (Φ.stage θ).L (Φ.stage θ).weights).Good q :=
  Iff.rfl

/-- **The coefficient function is the reduced Brandt coefficient** (PROVED):
`a_M(n) = H_M(m n) mod 2^M`, with `m = -h_*` read from the local weights. -/
theorem stageCoeff_eq_aθ (θ n : ℕ) :
    Φ.stageCoeff θ n = ThetaCoeff.stageReduction Φ.Coeff (W.Mθ θ) ((Φ.o6Lift θ).aθ n) := by
  have hm : ((Φ.stage θ).weights.m : ℤ) = -W.hstar := (Φ.stage θ).m_eq
  have hz : (-W.hstar * (n : ℤ) : ℤ) = (((Φ.stage θ).weights.m * n : ℕ) : ℤ) := by
    push_cast
    rw [hm]
  have harg : (((-W.hstar * (n : ℤ) : ℤ)) : ℚ) =
      (((Φ.stage θ).weights.m * n : ℕ) : ℚ) := by
    rw [hz]
    push_cast
    rfl
  unfold stageCoeff ThetaCoeff.Lift.aθ ThetaCoeff.Lift.H
  rw [harg]
  rfl

/-- The coefficient function, as a function (PROVED). -/
theorem stageCoeff_eq_aθ' (θ : ℕ) :
    Φ.stageCoeff θ = fun n => ThetaCoeff.stageReduction Φ.Coeff (W.Mθ θ) ((Φ.o6Lift θ).aθ n) :=
  funext (Φ.stageCoeff_eq_aθ θ)

/-- **(O.6) at every good prime and every index** (PROVED): for `q ∉ S`, for some
`ε ∈ {±1}` (the proof takes `ε = (-1/q)`, `ψ/η = χ_{-1}`),
`a_M(q² n) = η(q) (a_q - ε (-n/q)) a_M(n) - q η(q)² a_M(n/q²)`
modulo `2^M`. From the repository's Brandt-neighbour computation `O12StageVal.pmLift_recur`
(tex 9039–9090). -/
theorem o6_recur (θ q : ℕ) (hq : Good Φ.o6Supp θ q) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      @Odd.RecAt (Odd.StageRing Φ.Coeff (W.Mθ θ)) _ q ⟨hq.1⟩ (Φ.etaAt (Φ.o6Eta θ) θ q) ε
        (Φ.ap q) (Φ.stageCoeff θ) := by
  have : Fact q.Prime := ⟨hq.1⟩
  have h := O12StageVal.pmLift_recur (Φ.stage θ).G (Φ.stage θ).d (Φ.stage θ).L
    (Φ.stage θ).weights (Φ.stage θ).u (Φ.stage θ).hu (p := q) hq
  refine ⟨legendreSym q (-1), ?_, ?_⟩
  · apply legendreSym.eq_one_or_neg_one
    intro h0
    have h1 : ((1 : ℤ) : ZMod q) = 0 := by
      have : ((-1 : ℤ) : ZMod q) = -((1 : ℤ) : ZMod q) := by push_cast; ring
      rw [this, neg_eq_zero] at h0
      exact h0
    have : (1 : ZMod q) = 0 := by exact_mod_cast h1
    exact one_ne_zero this
  · rw [Φ.stageCoeff_eq_aθ' θ]
    exact h

/-- **`a_M(0) = 0`** (PROVED): from `O12StageVal.pmLift_zero` (the local support excludes the
zero vector, tex 9092). -/
theorem o6_zero (θ : ℕ) : Φ.stageCoeff θ 0 = 0 := by
  rw [Φ.stageCoeff_eq_aθ θ 0]
  have h := O12StageVal.pmLift_zero (Φ.stage θ).G (Φ.stage θ).d (Φ.stage θ).L
    (Φ.stage θ).weights (Φ.stage θ).u (Φ.stage θ).hu
  rw [h, map_zero]

/-- **The remaining inputs of the stage cores at the pinned character and support**: the
congruence `a_q ≡ q + 1 (mod 4)`, the vanishing at indices not prime to `S`, and the vanishing at
squarefree parameters outside the admissible set. -/
structure O6Leaves : Prop where
  /-- `a_q ≡ q + 1 (mod 4)` at every good prime. -/
  ap_mod : ∀ θ q, Good Φ.o6Supp θ q → Φ.ap q ≡ q + 1 [ZMOD 4]
  /-- The coefficients vanish at indices not prime to `S`. -/
  support : ∀ θ n q, q ∈ n.primeFactors → q ∈ Φ.o6Supp θ → Φ.stageCoeff θ n = 0
  /-- A squarefree parameter outside the admissible set has coefficient zero. -/
  support_adm : ∀ θ (D : ℕ), Squarefree D → ¬ W.admissible θ (D : ℤ) → Φ.stageCoeff θ D = 0

namespace O6Leaves

variable {Φ} (Lv : Φ.O6Leaves)

include Lv in
/-- **The stage core (O.6) at the actual stage, with the pinned character and support**
(PROVED from `O6Leaves`; `recur`, `zero`, `odd`, `prime`, `mul`, `one` are proved). -/
theorem o6Core (θ : ℕ) :
    Odd.OddStageCore Φ.Coeff (W.Mθ θ) (Φ.etaAt (Φ.o6Eta θ) θ) (Good Φ.o6Supp θ)
      (fun n => W.admissible θ n) Φ.ap (Φ.stageCoeff θ) := by
  unfold Odd.OddStageCore
  exact
    { prime := fun q hq => hq.1
      odd := fun q hq => by
        rcases hq.1.eq_two_or_odd' with h | h
        · exact absurd (h ▸ Φ.two_mem_o6Supp θ) hq.2
        · exact (Int.odd_coe_nat q).mpr h
      ap_mod := fun q hq => Lv.ap_mod θ q hq
      recur := fun q hq => Φ.o6_recur θ q hq
      zero := Φ.o6_zero θ
      support := fun n ⟨q, hqn, hng⟩ => by
        refine Lv.support θ n q hqn ?_
        by_contra hS
        exact hng ⟨Nat.prime_of_mem_primeFactors hqn, hS⟩
      support_adm := fun D hD hadm => Lv.support_adm θ D hD hadm
      mul := fun x y => by simp only [etaAt, map_mul]
      one := by simp only [etaAt, map_one] }

include Lv in
/-- **The valid odd stages at the actual stage, with the pinned character and support**
(PROVED from `O6Leaves` and the consumer's other inputs): the conclusion of
`Wiring.oddStageSource_of_leaves` for the coefficient function of `Φ.theta.S θ`, its phase, and the
cores `o6Core`, on the data with `aθ` bound after staging. -/
theorem o6OddStageSource {A : ℕ} {CE CR Cper Cdet : ℤ}
    (h33 : F3At (boundData s (StageKummer.level ℓ)) A CE)
    (h34 : Gz34CompAt (boundData s (StageKummer.level ℓ)) Cper)
    (h35 : Eq35At (boundData s (StageKummer.level ℓ)) A CR)
    (hvis : VisAt (boundData s (StageKummer.level ℓ)) Cdet)
    (hPrep : PreparedGlue (boundData s (StageKummer.level ℓ)))
    (hmin : OddMinimumTarget (boundData s (StageKummer.level ℓ)))
    (hM : Tendsto W.Mθ (W.stages : Filter ℕ) atTop) (WU R : ℕ) (hR : 2 ≤ R) :
    ∀ᶠ θ in (W.stages : Filter ℕ), Odd.OddStageSource Φ.Coeff WU R (W.Mθ θ)
      (boundData s (StageKummer.level ℓ)).δo (Φ.etaAt (Φ.o6Eta θ) θ) (Good Φ.o6Supp θ)
      (fun n => W.admissible θ n) Φ.ap (Φ.stageCoeff θ) :=
  oddStageSource_of_leaves (boundData s (StageKummer.level ℓ)) h33 h34 h35 hvis hPrep hmin hM
    Φ.Coeff (fun θ => Φ.etaAt (Φ.o6Eta θ) θ) (Good Φ.o6Supp) Φ.ap Φ.stageCoeff Lv.o6Core
    Φ.stagePhase Φ.stage_phase WU R hR

end O6Leaves

end ThetaSideFaithful

end ZInQ.Manuscript.RC.ThetaBound

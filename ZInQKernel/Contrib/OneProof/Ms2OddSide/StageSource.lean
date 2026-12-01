import ZInQKernel.Contrib.OneProof.Ms2OddSide.Sieve

/-!
# The stage-indexed recurrence interface and the valid odd stages

Manuscript `diophantine_zq.tex`, Proposition `ex:app-theta-form` (tex 9039–9098), Proposition
`ex:app-coefficient-rules` (tex 9471–9481) and the odd minimum (tex 10151–10200).

The interface `ThetaSideFaithful.StageRecurrence eta supp` of `ThetaSide.StageCore` takes one
character `eta` for every stage. The manuscript's character `η = η_B χ_{h_*}` contains the
division-prime factor `(·/ℓ₀)` (tex 8551–8556, 8593–8596, 8906) and so depends on the stage;
the consumer `Wiring.oddStageSource_of_leaves` takes a stage-indexed character. This file states
the interface in the stage-indexed form and for an arbitrary coefficient function, so that it
covers the sieved stage of `Ms2OddSide.Sieve`:

* `StageRecurrenceη Φ eta supp a` (structure): the fields of `StageRecurrence` with `eta θ` at
  stage `θ`, the coefficient function `a θ`, and the phase relation (O.7) for `a`;
* `StageRecurrenceη.core` (PROVED): `Odd.OddStageCore` at every stage;
* `StageRecurrenceη.oddStageSource` (PROVED): the conclusion of `Wiring.oddStageSource_of_leaves`;
* `StageRecurrenceη.toStageRecurrence` (PROVED): the original single-character interface, when
  the character is constant and the coefficient function is the actual one;
* `stageRecurrenceη_sieved` (PROVED): the interface for the sieved actual stage, with the
  manuscript's stage character `o6Eta` and the enlarged support, from `ApBridge`;
* `oddStageSource_sieved` (PROVED): the valid odd stages of the sieved actual stage;
* `oddStageSource_sieved_thetaLeavesE` (PROVED): the same at the theta side of the refined leaves,
  with `ApBridge` discharged (`ℓ` admissible, `ModularNewform`).

The attained minimum `OddMinimumTarget` of the consumer is the field `δo` being the least element
of `depthSet`; at the canonical final datum the post leaves are stated for exactly that `δ`
(`Ms2OddSide.Minimum`).
-/

noncomputable section

open Filter
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility

namespace ZInQ.Manuscript.RC.Ms2OddSide

open ThetaBound

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithful I s)

/-- **The stage-indexed recurrence interface** for a coefficient function `a`, a stage-indexed
character `eta` and stage supports `supp`. -/
structure StageRecurrenceη (eta : ℕ → ℕ →* Φ.Coeff) (supp : ℕ → Finset ℕ)
    (a : (θ : ℕ) → ℕ → Odd.StageRing Φ.Coeff (W.Mθ θ)) : Prop where
  /-- `2 ∈ S`. -/
  two_mem : ∀ θ, 2 ∈ supp θ
  /-- `a_q ≡ q + 1 (mod 4)` at every good prime. -/
  ap_mod : ∀ θ q, ThetaSideFaithful.Good supp θ q → Φ.ap q ≡ q + 1 [ZMOD 4]
  /-- (O.6) at every good prime, with the character of the stage. -/
  recur : ∀ θ q (hq : ThetaSideFaithful.Good supp θ q), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    @Odd.RecAt (Odd.StageRing Φ.Coeff (W.Mθ θ)) _ q ⟨hq.1⟩ (Φ.etaAt (eta θ) θ q) ε (Φ.ap q) (a θ)
  /-- `a_M(0) = 0`. -/
  zero : ∀ θ, a θ 0 = 0
  /-- The coefficients vanish at indices not prime to `S`. -/
  support : ∀ θ n q, q ∈ n.primeFactors → q ∈ supp θ → a θ n = 0
  /-- A squarefree parameter outside the admissible rows has coefficient zero. -/
  support_adm : ∀ θ (D : ℕ), Squarefree D → ¬ W.admissible θ (D : ℤ) → a θ D = 0
  /-- The phase relation (O.7) on the admissible rows. -/
  phase : ∀ θ (Dn : ℕ), Squarefree Dn → (boundData s (StageKummer.level ℓ)).admissible θ (Dn : ℤ) →
    a θ Dn = Ideal.Quotient.mk (Ideal.span {(2 : Φ.Coeff) ^ W.Mθ θ})
      (Φ.stagePhase θ Dn * ((boundData s (StageKummer.level ℓ)).aθ θ (Dn : ℤ) : Φ.Coeff))

namespace StageRecurrenceη

variable {Φ} {eta : ℕ → ℕ →* Φ.Coeff} {supp : ℕ → Finset ℕ}
  {a : (θ : ℕ) → ℕ → Odd.StageRing Φ.Coeff (W.Mθ θ)} (Rc : StageRecurrenceη Φ eta supp a)

include Rc in
/-- **The stage core (O.6) at every stage** (PROVED from the fields). -/
theorem core (θ : ℕ) :
    Odd.OddStageCore Φ.Coeff (W.Mθ θ) (Φ.etaAt (eta θ) θ) (ThetaSideFaithful.Good supp θ)
      (fun n => W.admissible θ n) Φ.ap (a θ) := by
  unfold Odd.OddStageCore
  exact
    { prime := fun q hq => hq.1
      odd := fun q hq => by
        rcases hq.1.eq_two_or_odd' with h | h
        · exact absurd (h ▸ Rc.two_mem θ) hq.2
        · exact (Int.odd_coe_nat q).mpr h
      ap_mod := fun q hq => Rc.ap_mod θ q hq
      recur := fun q hq => Rc.recur θ q hq
      zero := Rc.zero θ
      support := fun n ⟨q, hqn, hng⟩ => by
        refine Rc.support θ n q hqn ?_
        by_contra hS
        exact hng ⟨Nat.prime_of_mem_primeFactors hqn, hS⟩
      support_adm := fun D hD hadm => Rc.support_adm θ D hD hadm
      mul := fun x y => by simp only [ThetaSideFaithful.etaAt, map_mul]
      one := by simp only [ThetaSideFaithful.etaAt, map_one] }

include Rc in
/-- **The valid odd stages** (PROVED from the fields and the consumer's other inputs, at the
data with `aθ` bound after staging). -/
theorem oddStageSource {A : ℕ} {CE CR Cper Cdet : ℤ}
    (h33 : F3At (boundData s (StageKummer.level ℓ)) A CE)
    (h34 : Gz34CompAt (boundData s (StageKummer.level ℓ)) Cper)
    (h35 : Eq35At (boundData s (StageKummer.level ℓ)) A CR)
    (hvis : VisAt (boundData s (StageKummer.level ℓ)) Cdet)
    (hPrep : PreparedGlue (boundData s (StageKummer.level ℓ)))
    (hmin : OddMinimumTarget (boundData s (StageKummer.level ℓ)))
    (hM : Tendsto W.Mθ (W.stages : Filter ℕ) atTop) (WU R : ℕ) (hR : 2 ≤ R) :
    ∀ᶠ θ in (W.stages : Filter ℕ), Odd.OddStageSource Φ.Coeff WU R (W.Mθ θ)
      (boundData s (StageKummer.level ℓ)).δo (Φ.etaAt (eta θ) θ) (ThetaSideFaithful.Good supp θ)
      (fun n => W.admissible θ n) Φ.ap (a θ) :=
  oddStageSource_of_leaves (boundData s (StageKummer.level ℓ)) h33 h34 h35 hvis hPrep hmin hM
    Φ.Coeff (fun θ => Φ.etaAt (eta θ) θ) (ThetaSideFaithful.Good supp) Φ.ap a Rc.core
    Φ.stagePhase Rc.phase WU R hR

include Rc in
/-- **The original interface** (PROVED): with a constant character and the actual coefficient
function, `StageRecurrenceη` gives `StageRecurrence`. -/
theorem toStageRecurrence {e : ℕ →* Φ.Coeff} (he : ∀ θ, eta θ = e)
    (ha : ∀ θ, a θ = Φ.stageCoeff θ) : Φ.StageRecurrence e supp where
  two_mem := Rc.two_mem
  ap_mod := Rc.ap_mod
  recur := fun θ q hq => by
    obtain ⟨ε, hε, hr⟩ := Rc.recur θ q hq
    rw [he θ, ha θ] at hr
    exact ⟨ε, hε, hr⟩
  zero := fun θ => ha θ ▸ Rc.zero θ
  support := fun θ n q h1 h2 => ha θ ▸ Rc.support θ n q h1 h2
  support_adm := fun θ D h1 h2 => ha θ ▸ Rc.support_adm θ D h1 h2

end StageRecurrenceη

/-- **The stage-indexed interface for the actual stage from `O6Leaves`** (PROVED). -/
theorem stageRecurrenceη_of_o6Leaves (Lv : Φ.O6Leaves) :
    StageRecurrenceη Φ Φ.o6Eta Φ.o6Supp Φ.stageCoeff where
  two_mem := Φ.two_mem_o6Supp
  ap_mod := Lv.ap_mod
  recur := Φ.o6_recur
  zero := Φ.o6_zero
  support := Lv.support
  support_adm := Lv.support_adm
  phase := Φ.stage_phase

/-- **The stage-indexed interface for the sieved actual stage** (PROVED from `ApBridge`): the
character `o6Eta θ` of the stage, the enlarged support and the sieved coefficients. -/
theorem stageRecurrenceη_sieved (B : Φ.ApBridge) {Sunit : Finset ℕ}
    (hprepV : W.prepared = preparedSeparated Sunit W.S) (hunit : Sunit ⊆ W.S)
    (hSp : ∀ p ∈ W.S, p.Prime) :
    StageRecurrenceη Φ Φ.o6Eta (sievedSupp Φ) (sievedCoeff Φ Sunit) where
  two_mem := fun θ => Finset.mem_union_left _ (Φ.two_mem_o6Supp θ)
  ap_mod := fun θ q hq => (sievedCore Φ B hprepV hunit hSp θ).ap_mod q hq
  recur := fun θ q hq => (sievedCore Φ B hprepV hunit hSp θ).recur q hq
  zero := fun θ => (sievedCore Φ B hprepV hunit hSp θ).zero
  support := fun θ n q hqn hq => (sievedCore Φ B hprepV hunit hSp θ).support n
    ⟨q, hqn, fun hg => hg.2 hq⟩
  support_adm := fun θ D hD hadm => (sievedCore Φ B hprepV hunit hSp θ).support_adm D hD hadm
  phase := fun θ Dn hsf hD => sieved_phase Φ hprepV θ Dn hsf hD

/-- **The valid odd stages of the sieved actual stage** (PROVED from `ApBridge` and the
consumer's other inputs). -/
theorem oddStageSource_sieved (B : Φ.ApBridge) {Sunit : Finset ℕ}
    (hprepV : W.prepared = preparedSeparated Sunit W.S) (hunit : Sunit ⊆ W.S)
    (hSp : ∀ p ∈ W.S, p.Prime) {A : ℕ} {CE CR Cper Cdet : ℤ}
    (h33 : F3At (boundData s (StageKummer.level ℓ)) A CE)
    (h34 : Gz34CompAt (boundData s (StageKummer.level ℓ)) Cper)
    (h35 : Eq35At (boundData s (StageKummer.level ℓ)) A CR)
    (hvis : VisAt (boundData s (StageKummer.level ℓ)) Cdet)
    (hPrep : PreparedGlue (boundData s (StageKummer.level ℓ)))
    (hmin : OddMinimumTarget (boundData s (StageKummer.level ℓ)))
    (hM : Tendsto W.Mθ (W.stages : Filter ℕ) atTop) (WU R : ℕ) (hR : 2 ≤ R) :
    ∀ᶠ θ in (W.stages : Filter ℕ), Odd.OddStageSource Φ.Coeff WU R (W.Mθ θ)
      (boundData s (StageKummer.level ℓ)).δo (Φ.etaAt (Φ.o6Eta θ) θ)
      (ThetaSideFaithful.Good (sievedSupp Φ) θ) (fun n => W.admissible θ n) Φ.ap
      (sievedCoeff Φ Sunit θ) :=
  (stageRecurrenceη_sieved Φ B hprepV hunit hSp).oddStageSource h33 h34 h35 hvis hPrep hmin hM
    WU R hR

/-- **The valid odd stages of the sieved actual stage at the refined leaves** (PROVED, `ℓ`
admissible, `ModularNewform`): `ApBridge` is `apBridge_thetaLeavesE`. -/
theorem oddStageSource_sieved_thetaLeavesE {P : Prints} {hMN : PrintsAnalytic.ModularNewform}
    {hℓ : 0 < ℓ} {hr : ∃ c : ℚ, (c : ℂ) = I.κ} {sel : ∀ D, W.prepared D → (I.selG D).isSome}
    (hadm : Adm ℓ) (Λ : MsThetaCM.ThetaLeavesE P hMN hℓ I s hr sel) {Sunit : Finset ℕ}
    (hprepV : W.prepared = preparedSeparated Sunit W.S) (hunit : Sunit ⊆ W.S)
    (hSp : ∀ p ∈ W.S, p.Prime) {A : ℕ} {CE CR Cper Cdet : ℤ}
    (h33 : F3At (boundData s (StageKummer.level ℓ)) A CE)
    (h34 : Gz34CompAt (boundData s (StageKummer.level ℓ)) Cper)
    (h35 : Eq35At (boundData s (StageKummer.level ℓ)) A CR)
    (hvis : VisAt (boundData s (StageKummer.level ℓ)) Cdet)
    (hPrep : PreparedGlue (boundData s (StageKummer.level ℓ)))
    (hmin : OddMinimumTarget (boundData s (StageKummer.level ℓ)))
    (hM : Tendsto W.Mθ (W.stages : Filter ℕ) atTop) (WU R : ℕ) (hR : 2 ≤ R) :
    ∀ᶠ θ in (W.stages : Filter ℕ), Odd.OddStageSource Λ.toThetaLeaves.toFaithful.Coeff WU R
      (W.Mθ θ) (boundData s (StageKummer.level ℓ)).δo
      (Λ.toThetaLeaves.toFaithful.etaAt (Λ.toThetaLeaves.toFaithful.o6Eta θ) θ)
      (ThetaSideFaithful.Good (sievedSupp Λ.toThetaLeaves.toFaithful) θ)
      (fun n => W.admissible θ n) (MsThetaCM.aqE ℓ)
      (sievedCoeff Λ.toThetaLeaves.toFaithful Sunit θ) :=
  oddStageSource_sieved _ (apBridge_thetaLeavesE hadm Λ) hprepV hunit hSp h33 h34 h35 hvis
    hPrep hmin hM WU R hR

end ZInQ.Manuscript.RC.Ms2OddSide

import ZInQKernel.Contrib.OneProof.Ms4Final.Rep
import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Embed

/-!
# Base zero at a chain slot from the address package alone (lane E9)

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376), the retained
boundary (4.5) of Lemma `ex:arith-central-specialization` (tex 3895–3968), the fixed orientations
at `N` (tex 2914–2936) and the one fixed nonprincipal ultrafilter (tex 4401–4406).

The fixed-orientation construction of base zero (lane MS4: the orientation class taken by
`U`-many retained stages, the specified point, the coherence at those stages, the fibre inputs
and the stage data of (4.5), the repaired central fibre from the stage maps) is typed over a
global pinned package. Every step reads the package only through its coefficient datum, the
family's ultrafilter and moving character, and the address package at the address `0`. Here the
same constructions are re-edited over an address package `A` at the address `0` (no global
package), so they apply at a chain slot of the slot package of lane MS6.

* `exists_retainedL`, `retainedTL`, `retainedIL`, `discr_eqL`, `splitsIn_twoNL`,
  `coprime_level_discrL`, `level_ne_zeroL`, `neZero_twoNL` (PROVED / definitions);
* `movingPrime_factsL`, `hr6L`, `hrsL` (PROVED from `InputsOver k Ψ` and `A`);
* `E2AnchorPinL`, `E2AnchorPinL.stage_fullAnchor` (definition, PROVED);
* `stageOrientL` … `majStagesL` (definitions and PROVED, same proofs);
* `repPinL` (definition): the repaired data and its pin from the stage inputs;
* **`BaseZeroInputs4L A hcomp hM`** (data): the fields of `Ms4Final.BaseZeroInputs4` over `A`;
* **`BaseZeroInputs4L.toSlotModel`** (definition): the slot model of lane MS6 at the chain slot.

Kinds: definitions, data and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E9

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Contrib.OneProof.MsHeegnerStages ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Limits (ulimVec ulimMat MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms2Heegner (E2TraceCoherence GrossHeegnerOrbitOrientation InputsOver
  splitsIn_of_unitSquareAt ne_three_of_goodAt jacobiSym_eq_one_of_frob StageJInputs
  fibreStageInputsOfE2 heegnerDataSqrt_of_staged jCycleOf)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (BaseZeroRepair BaseZeroPin baseZeroRealization
  tiedLift tiedLift_cycle tiedLift_inj tiedLift_represent)
open ZInQ.Contrib.OneProof.MsLemma88 (centralKummerDims_of_realization)
open ZInQ.Contrib.OneProof.Ms3Coherence (OrientedAtOne exists_orientedAtOne datum_normRelations
  e2TraceCoherence_of_oriented admissible_of_anchor split_of_anchor)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect StageMapsInput StageInverseInput
  baseZeroRepair_of_stage baseZeroPin_of_stage)
open ZInQ.Contrib.OneProof.Ms4Final (orientedAtOne_of_modEq stagesOfFibresOn)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (AddrSlot)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (BaseZeroSlotModel)
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-! ### A retained stage of the address `0`, and the field -/

/-- **Some stage `t + 1` is retained at the address `0`** (PROVED: the retained stages are
`U`-many, hence nonempty, and positive). -/
theorem exists_retainedL (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI) :
    ∃ t : ℕ, t + 1 ∈ A.Gs := by
  obtain ⟨s, hs⟩ := A.Q.hG.exists
  have hpos := A.Q.pre.hpos s hs
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  exact ⟨t, hs⟩

/-- One retained stage of the address `0` (definition: a choice). -/
def retainedTL (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI) : ℕ :=
  Classical.choose (exists_retainedL A)

theorem retainedTL_mem (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI) :
    retainedTL A + 1 ∈ A.Gs :=
  Classical.choose_spec (exists_retainedL A)

/-- The lane-E2 inputs of that stage (definition). -/
def retainedIL (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI) :
    E2ChainInputsS A.P (retainedTL A) :=
  A.I _ (retainedTL_mem A)

/-- **`D_K = k`** over the coefficient field (PROVED: `K = ℚ(√k)` of the presentation and the
companion conditions of a retained stage; tex 2595–2603, 2720). -/
theorem discr_eqL (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI) :
    discr C.K = W.toRCData.kfin :=
  discr_of_sqrt A.P.hr A.P.hgen (retainedIL A).hk0 (retainedIL A).hksq (retainedIL A).hk4

/-- **The primes of `2N` split in the coefficient field** (PROVED from the seven companion
conjuncts; tex 2595–2603, 2720–2722). -/
theorem splitsIn_twoNL (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hcomp : CompanionFactSeven W.toRCData) {q : ℕ} (hq : q.Prime)
    (hqN : q ∣ 2 * newformLevel (Ecurve ℓ)) : CST.SplitsIn C.K q :=
  splitsIn_of_unitSquareAt A.P.hr A.P.hgen hcomp.1 hcomp.2.2.2.2.2.1 hq
    (hcomp.2.2.2.2.2.2 q hq hqN)

/-- **`(N, D_K) = 1`** (PROVED; tex 2595–2603, 2720–2722). -/
theorem coprime_level_discrL (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hcomp : CompanionFactSeven W.toRCData) :
    Nat.Coprime (newformLevel (Ecurve ℓ)) (discr C.K).natAbs := by
  rw [discr_eqL A]
  refine Nat.coprime_of_dvd fun q hq hqN hqk => ?_
  have hsq := hcomp.2.2.2.2.2.2 q hq (Dvd.dvd.mul_left hqN 2)
  exact hsq.1 (Int.natCast_dvd.2 hqk)

/-- **The level is nonzero** (PROVED; tex 2595–2603). -/
theorem level_ne_zeroL (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hcomp : CompanionFactSeven W.toRCData) : newformLevel (Ecurve ℓ) ≠ 0 := by
  intro h0
  have hc := coprime_level_discrL A hcomp
  rw [h0, Nat.coprime_zero_left] at hc
  rw [discr_eqL A] at hc
  have hk0 := (retainedIL A).hk0
  have hk4 := (retainedIL A).hk4
  rcases Int.natAbs_eq W.toRCData.kfin with h | h <;> rw [hc] at h <;> omega

/-- `2N ≠ 0` as an instance argument (PROVED). -/
theorem neZero_twoNL (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hcomp : CompanionFactSeven W.toRCData) : NeZero (2 * newformLevel (Ecurve ℓ)) :=
  ⟨Nat.mul_ne_zero two_ne_zero (level_ne_zeroL A hcomp)⟩

/-! ### The moving primes -/

omit [(Ecurve ℓ).IsElliptic] in
/-- **The moving prime at a stage: `r ≠ 2`, `r ≠ 3`, `r ∤ N`, `r ∤ k` and `(k / r) = 1`**
(tex 2920–2921, 3677). PROVED from `InputsOver k Ψ`. -/
theorem movingPrime_factsL (hM : InputsOver W.toRCData.kfin Ψ) (s : ℕ) :
    Ψ.r s ≠ 2 ∧ Ψ.r s ≠ 3 ∧ ¬ Ψ.r s ∣ newformLevel (Ecurve ℓ) ∧
      ¬ (Ψ.r s : ℤ) ∣ W.toRCData.kfin ∧ jacobiSym W.toRCData.kfin (Ψ.r s) = 1 := by
  obtain ⟨hp, h2, hgood, hSexc, g, hg, hfix⟩ := Ψ.r_good s
  obtain ⟨hDk, hex⟩ := hM s
  have hrk : ¬ (Ψ.r s : ℤ) ∣ W.toRCData.kfin := fun h => hSexc (hex _ hp h)
  have hsq : (Ψ.I s).sqrtD ^ 2 = algebraMap ℚ _ (W.toRCData.kfin : ℚ) := by
    rw [(Ψ.I s).sqrtD_sq, hDk]
  exact ⟨h2, ne_three_of_goodAt hgood,
    fun h => Ψ.r_not_twoN s (h.trans (dvd_mul_left _ _)), hrk,
    jacobiSym_eq_one_of_frob hsq hp h2 hrk hg hfix⟩

/-- **The moving primes are outside `6 N D_K`** (PROVED; tex 2920–2921). -/
theorem hr6L (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hM : InputsOver W.toRCData.kfin Ψ) :
    ∀ s, ¬ Ψ.r s ∣ 6 * newformLevel (Ecurve ℓ) * (discr C.K).natAbs := by
  intro s hdvd
  obtain ⟨h2, h3, hN, hk, -⟩ := movingPrime_factsL hM s
  have hp := Ψ.r_prime s
  rw [discr_eqL A] at hdvd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h6N | hkd
  · rcases (Nat.Prime.dvd_mul hp).mp h6N with h6 | hN'
    · have h6' : Ψ.r s ∣ 2 * 3 := h6
      rcases (Nat.Prime.dvd_mul hp).mp h6' with h | h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
    · exact hN hN'
  · exact hk (Int.natCast_dvd.mpr hkd)

/-- **The moving primes split in `K`**, `(D_K / r) = 1` (PROVED; tex 3566, 3677, 3912–3916). -/
theorem hrsL (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hM : InputsOver W.toRCData.kfin Ψ) :
    ∀ s, jacobiSym (discr C.K) (Ψ.r s) = 1 := by
  intro s
  rw [discr_eqL A]
  exact (movingPrime_factsL hM s).2.2.2.2

/-! ### The pin of the stage inputs -/

/-- **The pin of the stage Heegner inputs to the anchor** (tex 2914–2921, 3912–3916): at every
retained stage `t + 1` of the address package, the base conductor is `r_{t+1}` and the
parametrization, complex embedding and identification are the given ones. Kind: definition
(`Prop`). -/
structure E2AnchorPinL (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K) :
    Prop where
  /-- the base conductor of the stage `t + 1` is the moving prime `r_{t+1}` -/
  d_eq : ∀ t (h : t + 1 ∈ A.Gs), (A.I t h).d = Ψ.r (t + 1)
  /-- the stage's parametrization is the anchor's -/
  cp_eq : ∀ t (h : t + 1 ∈ A.Gs), (A.I t h).cp = cp
  /-- the stage's complex embedding is the anchor's -/
  emb_eq : ∀ t (h : t + 1 ∈ A.Gs), (A.I t h).emb = emb
  /-- the stage's identification of the algebraic closures is the anchor's -/
  κ_eq : ∀ t (h : t + 1 ∈ A.Gs), (A.I t h).κ = κ

section Stages

variable {A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI} {cp : CSTParam (Ecurve ℓ)}
  {emb : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}

/-- **Under the pin, lane E2's datum of the stage is anchored by the triple** (PROVED). -/
theorem E2AnchorPinL.stage_fullAnchor (hP : E2AnchorPinL A cp emb κ) (t : ℕ)
    (h : t + 1 ∈ A.Gs) : FullAnchor (Ecurve ℓ) C.K cp emb κ (A.I t h).datum := by
  have hA := (A.I t h).anchor
  rw [hP.cp_eq t h, hP.emb_eq t h, hP.κ_eq t h] at hA
  exact hA

/-- **The orientation of a stage datum at conductor one** (definition: a choice). -/
def stageOrientL (pin : E2AnchorPinL A cp emb κ) (t : ℕ) (h : t + 1 ∈ A.Gs) : ℤ :=
  Classical.choose (exists_orientedAtOne (pin.stage_fullAnchor t h))

theorem stageOrientL_spec (pin : E2AnchorPinL A cp emb κ) (t : ℕ) (h : t + 1 ∈ A.Gs) :
    OrientedAtOne C.K cp emb (stageOrientL pin t h) (A.I t h).datum :=
  Classical.choose_spec (exists_orientedAtOne (pin.stage_fullAnchor t h))

/-- **The class `mod 2N` of the orientation of the stage `s`** (definition; `0` off the retained
stages). -/
def orientClassL (pin : E2AnchorPinL A cp emb κ) : ℕ → ZMod (2 * newformLevel (Ecurve ℓ))
  | 0 => 0
  | t + 1 => if h : t + 1 ∈ A.Gs then
      ((stageOrientL pin t h : ℤ) : ZMod (2 * newformLevel (Ecurve ℓ))) else 0

theorem orientClassL_succ (pin : E2AnchorPinL A cp emb κ) {t : ℕ} (h : t + 1 ∈ A.Gs) :
    orientClassL pin (t + 1) =
      ((stageOrientL pin t h : ℤ) : ZMod (2 * newformLevel (Ecurve ℓ))) := by
  simp only [orientClassL, h, ↓reduceDIte]

/-- **The orientation class taken by `U`-many stages** (PROVED: the image of an ultrafilter in a
finite set is principal; tex 2914–2917, 4401–4406). -/
theorem exists_majClassL (hcomp : CompanionFactSeven W.toRCData)
    (pin : E2AnchorPinL A cp emb κ) :
    ∃ c : ZMod (2 * newformLevel (Ecurve ℓ)), ∀ᶠ s in (U : Filter ℕ), orientClassL pin s = c := by
  have := neZero_twoNL A hcomp
  obtain ⟨c, hc⟩ := Ultrafilter.eq_pure_of_finite (U.map (orientClassL pin))
  refine ⟨c, ?_⟩
  have h : ({c} : Set (ZMod (2 * newformLevel (Ecurve ℓ)))) ∈ U.map (orientClassL pin) := by
    rw [hc]
    exact Ultrafilter.mem_pure.2 rfl
  exact Ultrafilter.mem_map.1 h

/-- The class taken by `U`-many stages (definition: a choice). -/
def majClassL (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPinL A cp emb κ) :
    ZMod (2 * newformLevel (Ecurve ℓ)) :=
  Classical.choose (exists_majClassL hcomp pin)

theorem majClassL_spec (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPinL A cp emb κ) :
    ∀ᶠ s in (U : Filter ℕ), orientClassL pin s = majClassL hcomp pin :=
  Classical.choose_spec (exists_majClassL hcomp pin)

/-- **The retained stages of the fixed orientation** (definition). -/
def majSetL (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPinL A cp emb κ) : Set ℕ :=
  {s | s ∈ A.Gs ∧ orientClassL pin s = majClassL hcomp pin}

theorem majSetL_subset (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPinL A cp emb κ) :
    majSetL hcomp pin ⊆ A.Gs :=
  fun _ hs => hs.1

/-- **They are `U`-many** (PROVED). -/
theorem majSetL_eventually (hcomp : CompanionFactSeven W.toRCData)
    (pin : E2AnchorPinL A cp emb κ) : ∀ᶠ s in (U : Filter ℕ), s ∈ majSetL hcomp pin :=
  (A.Q.hG).and (majClassL_spec hcomp pin)

/-- One stage of the fixed orientation (definition: a choice). -/
def baseSL (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPinL A cp emb κ) : ℕ :=
  Classical.choose (majSetL_eventually hcomp pin).exists

theorem baseSL_mem (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPinL A cp emb κ) :
    baseSL hcomp pin ∈ majSetL hcomp pin :=
  Classical.choose_spec (majSetL_eventually hcomp pin).exists

/-- Its index `t` with `s = t + 1` (definition). -/
def baseTL (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPinL A cp emb κ) : ℕ :=
  baseSL hcomp pin - 1

theorem baseTL_succ (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPinL A cp emb κ) :
    baseTL hcomp pin + 1 = baseSL hcomp pin := by
  have := A.Q.pre.hpos _ (baseSL_mem hcomp pin).1
  unfold baseTL
  omega

theorem baseTL_mem (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPinL A cp emb κ) :
    baseTL hcomp pin + 1 ∈ A.Gs := by
  rw [baseTL_succ]
  exact (baseSL_mem hcomp pin).1

theorem baseTL_maj (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPinL A cp emb κ) :
    orientClassL pin (baseTL hcomp pin + 1) = majClassL hcomp pin := by
  rw [baseTL_succ]
  exact (baseSL_mem hcomp pin).2

/-- **The anchor of the datum of that stage** (PROVED). -/
theorem majAnchorL (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPinL A cp emb κ) :
    FullAnchor (Ecurve ℓ) C.K cp emb κ (A.I _ (baseTL_mem hcomp pin)).datum :=
  pin.stage_fullAnchor _ (baseTL_mem hcomp pin)

/-- **The specified point** `P = Tr_{H_1/K} y_1` of the stage datum of the fixed orientation
(tex 2915–2917, 3904, 4345). Definition. -/
def majPointL (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPinL A cp emb κ) :
    ((Ecurve ℓ).baseChange C.K).toAffine.Point :=
  anchorBasePoint (majAnchorL hcomp pin)

/-- **The split-norm stages of the specified point at the moving primes** ((4.1) at `(1, r_s)`,
tex 2924–2932, 3912–3916). Definition. -/
def majStageL (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (pin : E2AnchorPinL A cp emb κ) (s : ℕ) : SplitNormStage (majPointL hcomp pin) :=
  haveI := movingPrime_neZero Ψ s
  splitNormStageOfAnchor (datum_normRelations _) (majAnchorL hcomp pin) (Ψ.r s)
    (admissible_of_anchor (majAnchorL hcomp pin) (Ψ.r_prime s) (hr6L A hM s))
    (split_of_anchor (majAnchorL hcomp pin) (hrsL A hM s))

/-- **A stage of the fixed orientation has the orientation of the base stage's datum**
(PROVED: equal classes `mod 2N`). -/
theorem base_orientedL (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPinL A cp emb κ)
    {t : ℕ} (hs : t + 1 ∈ majSetL hcomp pin) :
    OrientedAtOne C.K cp emb (stageOrientL pin t hs.1) (A.I _ (baseTL_mem hcomp pin)).datum := by
  have h1 : orientClassL pin (t + 1) =
      ((stageOrientL pin t hs.1 : ℤ) : ZMod (2 * newformLevel (Ecurve ℓ))) :=
    orientClassL_succ pin hs.1
  have h2 : orientClassL pin (baseTL hcomp pin + 1) =
      ((stageOrientL pin _ (baseTL_mem hcomp pin) : ℤ) :
        ZMod (2 * newformLevel (Ecurve ℓ))) :=
    orientClassL_succ pin (baseTL_mem hcomp pin)
  have heq : ((stageOrientL pin _ (baseTL_mem hcomp pin) : ℤ) :
      ZMod (2 * newformLevel (Ecurve ℓ))) = ((stageOrientL pin t hs.1 : ℤ) :
        ZMod (2 * newformLevel (Ecurve ℓ))) := by
    rw [← h1, ← h2, hs.2, baseTL_maj]
  rw [ZMod.intCast_eq_intCast_iff] at heq
  refine orientedAtOne_of_modEq (stageOrientL_spec pin _ (baseTL_mem hcomp pin)) ?_
  have hc : ((2 * newformLevel (Ecurve ℓ) : ℕ) : ℤ) = 2 * (newformLevel (Ecurve ℓ) : ℤ) := by
    push_cast
    ring
  rw [hc] at heq
  exact heq

/-- **The stage coherence at the stages of the fixed orientation** (tex 2914–2936, 3912–3916).
PROVED from the pin, the norm relations, the printed orientation leaf and `(N, D_K) = 1`. -/
theorem majStage_coherentL (hcomp : CompanionFactSeven W.toRCData)
    (hM : InputsOver W.toRCData.kfin Ψ) (pin : E2AnchorPinL A cp emb κ)
    (gross : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ) {t : ℕ}
    (hs : t + 1 ∈ majSetL hcomp pin) :
    E2TraceCoherence t (A.I t hs.1) (majStageL hcomp hM pin (t + 1)).W := by
  have := movingPrime_neZero Ψ (t + 1)
  exact e2TraceCoherence_of_oriented (A.I t hs.1)
    (pin.cp_eq t hs.1) (pin.emb_eq t hs.1) (pin.κ_eq t hs.1) (datum_normRelations _)
    (majAnchorL hcomp pin) gross (coprime_level_discrL A hcomp)
    (stageOrientL_spec pin t hs.1) (base_orientedL hcomp pin hs) (pin.d_eq t hs.1)
    (Ψ.r_prime (t + 1)) (hr6L A hM (t + 1)) (hrsL A hM (t + 1))

/-- **The stage inputs at a stage of the fixed orientation** (tex 3912–3916). Definition. -/
def majJL (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (pin : E2AnchorPinL A cp emb κ)
    (gross : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ) (t : ℕ)
    (hs : t + 1 ∈ majSetL hcomp pin) :
    StageJInputs A.I A.Q.pre (majStageL hcomp hM pin (t + 1)) t hs.1 :=
  Ms2Heegner.StageJInputs.ofCycle A.I A.Q.pre (majStageL hcomp hM pin (t + 1)) t hs.1
    (majStage_coherentL hcomp hM pin gross hs)
    (jCycleOf F.h_zero A.I hs.1 (majPointL hcomp pin))

/-- **The fibre inputs of (4.5) at a stage `t + 1` of the fixed orientation** (tex 3912–3919,
2857–2880). Definition. -/
def majFibreSuccL (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (pin : E2AnchorPinL A cp emb κ)
    (gross : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ) (t : ℕ)
    (hs : t + 1 ∈ majSetL hcomp pin) :
    FibreStageInputs (majPointL hcomp pin) 1 A.Q.pre hs.1 :=
  fibreStageInputsOfE2 F.h_zero A.I A.Q.pre hs.1 (majStageL hcomp hM pin (t + 1))
    (majJL hcomp hM pin gross t hs).hcoh
    (Ms2Heegner.FibreStageInputs.honto_proved A.Q.pre hs.1)
    (Ms2Heegner.FibreStageInputs.hinj_proved A.Q.pre hs.1)
    (majJL hcomp hM pin gross t hs).jG (majJL hcomp hM pin gross t hs).jU
    (majJL hcomp hM pin gross t hs).jL (majJL hcomp hM pin gross t hs).hjG
    (majJL hcomp hM pin gross t hs).hjU (majJL hcomp hM pin gross t hs).hj
    (majJL hcomp hM pin gross t hs).hjcls (majJL hcomp hM pin gross t hs).jay
    (majJL hcomp hM pin gross t hs).hjay

/-- **The fibre inputs of (4.5) at the stages of the fixed orientation** (definition): at `t + 1`
by `majFibreSuccL`; the stage `0` is not retained. -/
def majFibreL (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (pin : E2AnchorPinL A cp emb κ)
    (gross : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ) :
    ∀ s (hs : s ∈ majSetL hcomp pin), FibreStageInputs (majPointL hcomp pin) 1
      A.Q.pre (majSetL_subset hcomp pin hs)
  | 0, hs => (lt_irrefl 0 (A.Q.pre.hpos 0 hs.1)).elim
  | t + 1, hs => majFibreSuccL hcomp hM pin gross t hs

/-- Their split-norm stages are `majStageL` (PROVED). -/
theorem majFibre_SL (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (pin : E2AnchorPinL A cp emb κ)
    (gross : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ) :
    ∀ s (hs : s ∈ majSetL hcomp pin), (majFibreL hcomp hM pin gross s hs).S =
      majStageL hcomp hM pin s
  | 0, hs => (lt_irrefl 0 (A.Q.pre.hpos 0 hs.1)).elim
  | _ + 1, _ => rfl

/-- **The stage data of (4.5) at the fixed orientation** (tex 3912–3921, 4401–4406):
`stagesOfFibresOn` at the stages of the fixed orientation, with `L = 1`. Definition. -/
def majStagesL (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ)
    (pin : E2AnchorPinL A cp emb κ)
    (gross : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ) :
    PackageStages45 A.Q.pre.mats U (majPointL hcomp pin) :=
  stagesOfFibresOn A.Q.pre U (majSetL_subset hcomp pin) (majSetL_eventually hcomp pin) 1
    one_ne_zero (majStageL hcomp hM pin) (majFibreL hcomp hM pin gross)
    (majFibre_SL hcomp hM pin gross)

end Stages

/-! ### The repaired central fibre from the stage maps -/

/-- **The repaired data and their pin from the stage inputs** (tex 3895–3986, 5315–5353):
`baseZeroRepair_of_stage`, `baseZeroPin_of_stage` at the staged chains of `A`. Definition. -/
def repPinL (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (S : Set (HeightOneSpectrum (𝓞 C.K)))
    (hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n))
    (hP : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      KummerPerfect S (curveOver ℓ C.K) hFull)
    (I : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      StageMapsInput A.Q C.K S hFull)
    (J : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
      StageInverseInput hP I) :
    (rep : BaseZeroRepair A.Q ‹_› C.K S hFull) × BaseZeroPin A.Q ‹_› C.K S hFull rep :=
  haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
  ⟨baseZeroRepair_of_stage J ‹_›, baseZeroPin_of_stage J ‹_›⟩

/-! ### The inputs over the address package -/

/-- **The base-zero inputs at the fixed orientation over an address package at `0`**
(tex 4330–4376, 3895–3986, 2914–2936, 5315–5353): exactly the fields of
`Ms4Final.BaseZeroInputs4`, read over `A`, its coefficient datum, the family's ultrafilter and
moving character. Kind: definition (data). -/
structure BaseZeroInputs4L (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOver W.toRCData.kfin Ψ) : Type 1 where
  /-- the common modular parametrization data of the stage inputs -/
  cp : CSTParam (Ecurve ℓ)
  /-- the common complex embedding of the stage inputs -/
  emb : Qbar →ₐ[ℚ] ℂ
  /-- the common identification of the algebraic closures -/
  κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K
  /-- the stage inputs use `d = r_{t+1}` and `(cp, emb, κ)` (tex 2914–2921) -/
  stagePin : E2AnchorPinL A cp emb κ
  /-- PRINT (UNREAD): Gross, *Heegner points on X₀(N)*, 1984, §1–§3 -/
  gross : GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ
  /-- the support of the Kummer complex (tex 4005–4018) -/
  S : Set (HeightOneSpectrum (𝓞 C.K))
  /-- full `2`-power torsion over `K_S` -/
  hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ C.K)
  /-- S1: the perfectness of `C_K` and its cohomology shape (tex 5261–5262, 5285–5312) -/
  kp : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
    KummerPerfect S (curveOver ℓ C.K) hFull
  /-- S2: the stage comparisons at the retained stages (tex 3933–3938, 3951–3968, 5315–5335) -/
  sm : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
    StageMapsInput A.Q C.K S hFull
  /-- S2: the homotopy inverses of the genuine composites (tex 5315–5353) -/
  si : haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
    StageInverseInput kp sm
  /-- `dim H⁰(K₀) = 0` -/
  dim0 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K S hFull).homology 0) = 0
  /-- `dim H¹(K₀) = 1` -/
  dim1 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K S hFull).homology 1) = 1
  /-- `dim H²(K₀) = 1` -/
  dim2 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K S hFull).homology 2) = 1
  /-- `dim H³(K₀) = 0` -/
  dim3 : Module.finrank ℚ_[2] ((kummerK0 ‹_› C.K S hFull).homology 3) = 0
  /-- the limit Kummer coordinates of the stages of the fixed orientation are a central cycle of
  class `e₁(c_K(P))` for the realization of the produced repaired data (tex 3961–3968) -/
  hjay : ∃ hc : toQ (ulimVec U (majStagesL hcomp hM stagePin gross).jay) ∈
      LinearMap.ker (centralFibreOf A.Q).d1.mulVecLin,
    (Submodule.Quotient.mk ⟨_, hc⟩ : matH1 (centralFibreOf A.Q)) =
      (baseZeroRealization A.Q ‹_› C.K S hFull (repPinL A S hFull kp sm si).1).e1
        (ratKummer ‹_› C.K S hFull hdiv (majPointL hcomp stagePin))

/-- **The slot model of lane MS6 at the chain slot of `A` from the inputs** (tex 4330–4376): the
derivation of `Ms4Final.BaseZeroInputsO.toModel` composed with `BaseZeroInputs4.toO`, over `A`:
the specified point `majPointL`, its conductor-one Heegner data from its anchor, the central
comparison and `ι` from the repaired realization, the stages `majStagesL` and `hkappa` from
`hjay`. Definition. -/
def BaseZeroInputs4L.toSlotModel {A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI}
    {hcomp : CompanionFactSeven W.toRCData} {hM : InputsOver W.toRCData.kfin Ψ}
    (M : BaseZeroInputs4L A hcomp hM) (hne : (unusedAt F 0).Nonempty) :
    BaseZeroSlotModel C (AddrSlot.chain A hne).toLimitSTE where
  P := majPointL hcomp M.stagePin
  heegner := heegnerDataSqrt_of_staged ‹_› (majAnchorL hcomp M.stagePin) A.P.hr A.P.hgen
    (retainedIL A).hk0 (retainedIL A).hksq (retainedIL A).hk4 (retainedIL A).hk3
    (fun _ hq hqN => splitsIn_twoNL A hcomp hq (Dvd.dvd.mul_left hqN 2))
    (splitsIn_twoNL A hcomp Nat.prime_two (dvd_mul_right 2 _))
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := centralKummerDims_of_realization M.dim0 M.dim1 M.dim2 M.dim3
    (baseZeroRealization A.Q ‹_› C.K M.S M.hFull (repPinL A M.S M.hFull M.kp M.sm M.si).1)
  iota := tiedLift _
    (baseZeroRealization A.Q ‹_› C.K M.S M.hFull (repPinL A M.S M.hFull M.kp M.sm M.si).1).e1
  hcyc := tiedLift_cycle _
    (baseZeroRealization A.Q ‹_› C.K M.S M.hFull (repPinL A M.S M.hFull M.kp M.sm M.si).1).e1
  hiota := tiedLift_inj _
    (baseZeroRealization A.Q ‹_› C.K M.S M.hFull (repPinL A M.S M.hFull M.kp M.sm M.si).1).e1
  stages := majStagesL hcomp hM M.stagePin M.gross
  hkappa := by
    obtain ⟨hc, hcls⟩ := M.hjay
    exact tiedLift_represent _ (baseZeroRealization A.Q ‹_› C.K M.S M.hFull
      (repPinL A M.S M.hFull M.kp M.sm M.si).1).e1 _ _ hc hcls

end ZInQ.Contrib.OneProof.Ms7E9

import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Joint.NoChain

/-!
# Joint witness (B): the core family with scaled start pins

At an address with no unused prime, the primitive coordinate of the core family
`Ms71Final.Conj.coreFamily6_ofGapsMS71 … noChain` is that of the no-chain core
(`core_uP_noChain`). With the no-chain cores `Ms7Mx.E9.noChainProducer … pins`, scaling the pins
at the address by `t ∈ Λ` scales the coordinate by `t` (`core_uP_scalePins`). The `t`-expansions
transport: `IsTExpansion u U → IsTExpansion (t·u) (t·U)`, the expansion is unique, and its central
value is multiplied by `t(0)`.

* **`core_uP_noChain`**, **`core_uP_scalePins`** (PROVED);
* `isTExpansion_mul`, `isTExpansion_unique`, `central_lamIncl_mul` (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms4Repair ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (NoChainCore coreCoefK coreCharK idxDataK
  CoreFamily6)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (coreFamily6_ofGapsMS71 producer_hS2N producer_hN)
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (StartPin0 NoChainPrints noChainPresOf coreNCI noChainProducer
  hsplitProved)
open scoped PowerSeries.WithPiTopology

section TExp

/-- The coefficient map `Λ → ℚ₂[[t]]` is injective. PROVED. -/
theorem lamIncl_injective : Function.Injective lamIncl :=
  PowerSeries.map_injective _ (fun _ _ h => Subtype.ext h)

/-- **Multiplying by `t ∈ Λ` multiplies the `t`-expansion.** PROVED. -/
theorem isTExpansion_mul (t : Uniform.Lambda) {u : FracLam} {U : PowerSeries ℚ_[2]}
    (h : IsTExpansion u U) : IsTExpansion (lamToF t * u) (lamIncl t * U) := by
  obtain ⟨a, b, hb, h1, h2⟩ := h
  refine ⟨t * a, b, hb, ?_, ?_⟩
  · rw [mul_assoc, h1, map_mul]
  · rw [mul_assoc, h2, map_mul]

/-- **The `t`-expansion is unique.** PROVED. -/
theorem isTExpansion_unique {u : FracLam} {U U' : PowerSeries ℚ_[2]} (h : IsTExpansion u U)
    (h' : IsTExpansion u U') : U = U' := by
  obtain ⟨a, b, hb, h1, h2⟩ := h
  obtain ⟨a', b', hb', h1', h2'⟩ := h'
  have hab : a * b' = a' * b := by
    apply IsFractionRing.injective Uniform.Lambda FracLam
    rw [map_mul, map_mul, ← h1, ← h1']
    ring
  have hbb : lamIncl (b * b') ≠ 0 := by
    rw [Ne, ← map_zero lamIncl]
    exact fun e => mul_ne_zero hb hb' (lamIncl_injective e)
  apply mul_right_cancel₀ hbb
  calc U * lamIncl (b * b') = lamIncl a * lamIncl b' := by rw [map_mul, ← mul_assoc, h2]
    _ = lamIncl (a' * b) := by rw [← map_mul, hab]
    _ = U' * lamIncl (b * b') := by rw [map_mul, ← h2', map_mul]; ring

/-- The central value of `t · U` is `t(0) · U(0)`. PROVED. -/
theorem central_lamIncl_mul (t : Uniform.Lambda) (U : PowerSeries ℚ_[2]) :
    central (lamIncl t * U) = (PowerSeries.constantCoeff (R := ℤ_[2]) t : ℚ_[2]) * central U := by
  unfold central
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rfl

end TExp

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
  (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
  (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
  (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
  (h51 : MilneADT_I_5_1_totallyComplex)
  (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
  (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
  (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1))
  (E : ZInQ.Contrib.OneProof.Ms7E10.ChainsE10 milne
    (h410OfGD hGD) h51 h23 hlcd hloc hglob (producer_hS2N bcdt D₀ kSel) (producer_hN hM) ccl
    (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj))
  (σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty),
    letI := pkg2_elliptic hadm.1
    (Fin ((ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreMDK (h410OfGD hGD) h51 milne h23 hlcd
        hloc hglob hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
        hc hU (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 0)
        ⊕ Unit) ⊕
      Fin ((ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreMDK (h410OfGD hGD) h51 milne h23 hlcd
        hloc hglob hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
        hFa hc hU (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r
        2) ≃
    Fin ((ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreMDK (h410OfGD hGD) h51 milne h23 hlcd
        hloc hglob hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
        hc hU (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 1)
        ⊕
      (Fin ((ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreMDK (h410OfGD hGD) h51 milne h23 hlcd
        hloc hglob hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
        hFa hc hU (ZInQ.Contrib.OneProof.Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r
        3) ⊕ Unit))

/-- **At an address with no unused prime, the primitive coordinate of the core family is that of
its no-chain core.** PROVED. -/
theorem core_uP_noChain
    (noChain : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (h0 : unusedAt F x = ∅) :
    (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB
      noChain).uP ℓ h hadm hcf F hFa hc x =
      letI := pkg2_elliptic hadm.1
      (noChain ℓ h hadm hcf F hFa hc x h0).uP := by
  have hU : ¬ (unusedAt F x).Nonempty := Finset.not_nonempty_iff_eq_empty.mpr h0
  unfold CoreFamily6.uP coreFamily6_ofGapsMS71 Ms7Final.Conj.coreFamily6_ofGapsMS7
    Ms7E10.coreFamily6_ofE10 Ms6Final.EmptyChain.coreFamily6_ofGaps
  rw [dite_eq_right_of_eq_false (eq_false hU)]
  rfl

/-- The start pins with the pins at every address scaled by `t` there. Definition. -/
def scaledPins
    (pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s)
    (t : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ → LamI) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s :=
  fun ℓ h hadm hcf F hFa hc x h0 =>
    letI := pkg2_elliptic hadm.1
    scalePins (pins ℓ h hadm hcf F hFa hc x h0) (t ℓ h hadm hcf F hFa hc x h0)

/-- **Scaling the start pins at a no-chain address by `t` scales the primitive coordinate of the
core family there by `t`.** PROVED. -/
theorem core_uP_scalePins
    (pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s)
    (t : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ → LamI)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (h0 : unusedAt F x = ∅) :
    (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB
      (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd
        hloc hglob) ccl hsplitProved (scaledPins bcdt hM pins t))).uP ℓ h hadm hcf F hFa hc x =
      lamToF (t ℓ h hadm hcf F hFa hc x h0) *
        (coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E
          σB (noChainProducer bcdt hM (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncPrints hGD h51 milne h23
            hlcd hloc hglob) ccl hsplitProved pins)).uP ℓ h hadm hcf F hFa hc x := by
  rw [core_uP_noChain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0,
    core_uP_noChain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0]
  have := pkg2_elliptic hadm.1
  exact noChainCoreOf_uP_scalePins _ _ _ _ _ _ _ _ _ _

end ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint

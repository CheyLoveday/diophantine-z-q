import ZInQKernel.Contrib.OneProof.Ms2AppE.FamilyScalar
import ZInQKernel.Contrib.OneProof.Ms2AppE.SelmerConeGenuine
import ZInQKernel.Contrib.OneProof.Ms2AppE.PlacePartition
import ZInQKernel.Contrib.OneProof.Ms2AppE.LocalFG
import ZInQKernel.Contrib.OneProof.Ms2AppE.CoeffBound
import ZInQKernel.Contrib.OneProof.Ms2AppE.RealPlace
import ZInQKernel.Contrib.OneProof.Ms2AppE.CentralModelFinal

/-!
# (3.2) at the fixed level from the genuine App. E chain

Manuscript Proposition `ex:sec7-even-scalar`, (3.2) (tex 1832–1844, 1938–1946), proved in
Appendix E: Propositions `ex:app-kato-system` (K1)–(K3) (tex 6846–7361), `ex:app-even-scalar`
(E.3)–(E.5) (tex 7367–7611) and `ex:app-central-calibration` (E.6)–(E.8) (tex 7614–7787).

`evenScalar32_of_genuine` proves `EvenScalar32 E N L` — the tree's statement of (3.2) for the
binary families at the curve's own level `N` — from `AppEGenuineInputs E N L`, whose fields are
the printed leaves already in the tree, the remaining local leaves of (E.8), and the statements
isolated in this directory. Every quantity of (E.7)/(E.8) is a genuine object:

* `v₂ u_h(0)` is the valuation of the central value of the family scalar
  (`FamilyDeterminantScalar`), identified with the determinant valuation `vuCentral` of the central
  positive complex, so `WedgeDeterminantContribution` holds
  (`wedgeDeterminantContribution_of_central`);
* `v_free(z)`, `v₂ exp* z` and `e₂` are `vfree`, `vexp`, `e₂` of `ExpStarGenuine.lean` for the
  retained class `z = zRet` and the functional `ex_τ` of clause R2, so `ExpStarValuation` holds
  (`expStarValuation_genuine`);
* `v₂ L_*(h)` is `padicValRat 2 (L.Lstar h)` and (K3) holds for `zRet` (`katoK3Estimate_genuine`);
* `ℓ H²(C_Sel) = s(h)` (`central_calibration_genuine`, from `SelConeDataGenuine`);
* the places of `S` are split into unused, active and fixed ones (`PlacePartition.lean`).

The zero clause `u_h(0) = 0 ↔ L_*(h) = 0` at corank zero (tex 1842–1843, 7778–7779) is PROVED from
`FamilyDeterminantScalar`, the zero clause of (K3) and `FreeLocInjective`.

The consumers: `EvenScalar32` is the input of `evenLowerBound_of_evenScalar32` ((E.9)) and of the
even upper bound (`EvenUpperRC11Inputs`, clause (3.2), in `RC/Wiring/EvenUpper3.lean`), which
gates the leaf `even_upper`. `evenScalar32_of_genuine` replaces the abstract route
`AppEFromKato`/`KatoZetaLeaf` (`RC/Even/KatoBridge.lean`).

Kinds: a structure of inputs (each field documented with its kind) and PROVED theorems.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open NumberField IsDedekindDomain Module
open ZInQ.Manuscript.MsAppELengths ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.LambdaCoef

/-- The two-adic valuation of the central Euler factor at an unused prime,
`v₂(q + 1 − χ_h(q) a_q) = v₂ #E^h(𝔽_q)` (tex 7202–7203, 7764). -/
def vEuler (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
    (x : Fin fam.b → ZMod 2) (q : ℕ) : ℤ :=
  (padicValInt 2 ((q : ℤ) + 1 - centChar fam hN x q * E.LFunction q) : ℤ)

/-- **The inputs of the genuine App. E chain** for the curve `E`, its level `N` and the
normalization `L` of the central values. Kinds:
* PRINT (leaves already in the tree, unchanged): `P`, `recip` (Kato's clause R2,
  `KatoRecipCentral`), `D` (the multiplier `F_E`, `FEData`), `milne415` (Milne ADT I Cor. 4.15),
  `milne23` (Milne ADT I Cor. 2.3), `weil` (the Weil pairing at finite level), `milne21` (Milne ADT
  I Thm. 2.1 in degree one, which gives `LocLimFG` by `locLimFG_proof`), `milne410` (the tree's
  `MilneADT_I_4_10_rat`, used for the finite free model of `C_h⁺`);
* GLUE / fixed local data (tex 7767–7771): `fullTorsion` (`E[2^∞] ⊆ E(ℚ_S)`, Néron–Ogg–Shafarevich),
  `finLoc` (finiteness of `E^h(ℚ_v)[2^∞]`), `unusedLocal` (`g_q = v₂ #E^h(𝔽_q)` at unused good
  primes), `activeLocal` (`g_v = 2` at active good primes), `gBound`, `fixedBound` (the fixed local
  types have fixed bounds);
* ISOLATED in this directory: `twist`
  (`TwistCentralComparisonAll`), `freeLoc` (`FreeLocInjective`), `selCone`
  (`NekovarPoitouTateSelCone`), `realTors` (`RealTwistedTorsionStructure`, which gives
  `RealInvariantGenerator`; `RealH1KilledByTwo` is proved), `rankTwo` (`CentralRationalRankTwo`,
  which with `milne410` gives `CentralPosModelExists`),
  `scalar` (`FamilyDeterminantScalar`). -/
structure AppEGenuineInputs (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) (hN : N ≠ 0)
    (L : CentralNormalization E) where
  P : KatoRetainedPrint E N
  recip : KatoRecipCentral P
  D : FEData E N
  twist : TwistCentralComparisonAll E N L
  fullTorsion : ∀ fam : BinaryFamily N, HasFullTwoTorsion ℚ (familyPlaces fam) E
  finLoc : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (v : HeightOneSpectrum (𝓞 ℚ)),
    Finite (H0Dloc E fam hN x v)
  milne415 : ∀ fam : BinaryFamily N, MilneADTI415All (familyPlaces fam)
  milne23 : ∀ v : HeightOneSpectrum (𝓞 ℚ), MilneADTI23 v
  weil : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (v : HeightOneSpectrum (𝓞 ℚ)),
    WeilPairingPrint E fam hN x v
  milne21 : MilneADT_I_2_1_H1 placeTwo
  freeLoc : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (ι : CentralComparison E fam hN x (famLocType fam x)), CorankZero E (fam.h x) →
    FreeLocInjective ι
  selCone : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (ι : CentralComparison E fam hN x (famLocType fam x)), CorankZero E (fam.h x) →
    NekovarPoitouTateSelCone ι (famPlaceSet fam) (placeTwo_mem_famPlaceSet fam hN)
  realTors : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
    RealTwistedTorsionStructure E fam hN x
  milne410 : ZInQ.Contrib.MsAppEPerfect.MilneADT_I_4_10_rat
  rankTwo : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero E (fam.h x) →
    CentralModel.CentralRationalRankTwo E fam hN x
  unusedLocal : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero E (fam.h x) →
    UnusedGoodLocal E fam hN x (UPl fam x)
      (fun v => vEuler E fam hN x (Rat.HeightOneSpectrum.natGenerator v))
  activeLocal : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero E (fam.h x) →
    ActiveGoodLocal E fam hN x (ActPl fam x)
  gBound : ∃ G : ℤ, ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
    ((gG E fam hN x).toNat : ℤ) ≤ G
  fixedBound : ∃ B : ℤ, ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
    ∑ v ∈ RmPl fam, ((gv E fam hN x v).toNat : ℤ) ≤ B
  scalar : FamilyDeterminantScalar E N hN D P milne415 (fun fam x => finLoc fam x placeTwo)

/-- `|#Act − ω(h)| ≤ ω(N)` for the active places. PROVED. -/
theorem card_ActPl_omega {N : ℕ} (hN : N ≠ 0) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    |((ActPl fam x).card : ℤ) - (omega (fam.h x) : ℤ)| ≤ (N.primeFactors.card : ℤ) := by
  rw [card_ActPl fam x hN]
  have h1 := card_active_le_omega (fam.h x) N
  have h2 := omega_le_card_active_add (fam.h x) hN
  rw [abs_le]
  constructor <;> omega

/-- (K3) on the places of `S`: the ℕ-indexed estimate transported along `natGenerator`. -/
theorem katoK3Estimate_places {N : ℕ} (hN : N ≠ 0) {fam : BinaryFamily N}
    {x : Fin fam.b → ZMod 2} {f : ℕ → ℤ} {vexp vL εrec CE : ℤ}
    (h : KatoK3Estimate (unusedPrimes fam.support (fam.h x)) f vexp vL εrec CE) :
    KatoK3Estimate (UPl fam x) (fun v => f (Rat.HeightOneSpectrum.natGenerator v)) vexp vL εrec
      CE := by
  refine ⟨?_, h.2⟩
  rw [h.1, sum_UPl fam x hN f]

/-- **(3.2) at the fixed level from the genuine App. E chain** (Proposition
`ex:sec7-even-scalar`, tex 1832–1844, 1938–1946; Appendix E, tex 6846–7787). PROVED from
`AppEGenuineInputs`. -/
theorem evenScalar32_of_genuine {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} (hN : N ≠ 0)
    {L : CentralNormalization E} (I : AppEGenuineInputs E N hN L) : EvenScalar32 E N L := by
  classical
  -- (K3): one family of functionals `ex_τ` and one constant `C_E`
  obtain ⟨ex, CE, hinj, hK3⟩ :=
    katoK3Estimate_genuine I.recip I.D L (lFunctionCoeffBound_proof E) I.twist
  -- generators of `L₂` at the four local types, and the bound on `e₂`
  have hgen : ∀ τ : LocType2, ∃ g : L2 E τ, Submodule.span ℤ_[2] {g} = ⊤ :=
    fun τ => l2_cyclic (locLimFG_proof E τ I.milne21) (hinj τ)
  choose g hg using hgen
  set B₂ : ℤ := ∑ τ : LocType2, |e₂ (ex τ) (g τ)| with hB₂def
  have hB₂ : ∀ τ, |e₂ (ex τ) (g τ)| ≤ B₂ := fun τ =>
    Finset.single_le_sum (f := fun τ => |e₂ (ex τ) (g τ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ τ)
  obtain ⟨G, hG⟩ := I.gBound
  obtain ⟨B, hB⟩ := I.fixedBound
  obtain ⟨Cev, hscal⟩ := I.scalar
  set W : ℤ := (N.primeFactors.card : ℤ) with hWdef
  refine ⟨Cev, (CE + 1 + 2 * G + 2 + B₂ + B + 2 * W).toNat, fun fam => ?_⟩
  have := I.fullTorsion fam
  obtain ⟨u, hint, hux⟩ := hscal fam
  -- the retained central class and its localization
  set zR : ∀ x : Fin fam.b → ZMod 2, HGlob E fam hN x 1 := fun x =>
    zRet E fam hN x I.D I.P (one_le_eRet N) (factorization_le_eRet N) with hzR
  have hzero : ∀ x, CorankZero E (fam.h x) →
      (zR x ∈ Submodule.torsion ℤ (HGlob E fam hN x 1) ↔ L.Lstar (fam.h x) = 0) := by
    intro x hcz
    rw [← (hK3 fam hN x (centralIdent E fam hN x)).1]
    constructor
    · exact fun h => not_hyp_of_torsion (centralIdent E fam hN x) (hinj _) h
    · intro h
      exact I.freeLoc fam x (centralIdent E fam hN x) hcz (zR x)
        ((L2.mk_eq_zero_iff E _ _).mpr h)
  refine ⟨u, hint, fun x hcz => ?_, fun x hcz hL => ?_⟩
  · -- the zero clause
    rw [(hux x hcz).1]
    exact hzero x hcz
  · -- the valuation clause, from (E.8)
    have : Finite (H0Dloc E fam hN x placeTwo) := I.finLoc fam x placeTwo
    set ι := centralIdent E fam hN x with hι
    set P₁ := @posConeOne E N fam hN x _ (I.milne415 fam) (I.finLoc fam x placeTwo) with hP₁
    obtain ⟨hz0, hk3⟩ := hK3 fam hN x ι
    obtain ⟨εrec, hk3⟩ := hk3 hL
    have hz1 : kumLoc ι (zR x) ∉ H1f E (famLocType fam x) := fun h => hL (hz0.mp h)
    obtain ⟨-, hfinlen, hX⟩ :=
      expStarValuation_genuine ι (hinj _) (I.freeLoc fam x ι hcz) (hg (famLocType fam x)) hz1
    have hzt : zR x ∉ Submodule.torsion ℤ (HGlob E fam hN x 1) := fun h =>
      hL ((hzero x hcz).mp h)
    obtain ⟨σ, ρ, _, _, ⟨M⟩⟩ :=
      CentralModel.centralPosModelExists_of_rank E fam hN x I.milne410 (I.rankTwo fam x hcz)
    obtain ⟨t, ht0, ht⟩ := realInvariantGenerator_proof E fam hN x (I.realTors fam x)
    obtain ⟨w, hw⟩ := exists_lift_two_smul P₁ (realH1KilledByTwo_proof E fam hN x) (zR x)
    have hW := wedgeDeterminantContribution_of_central P₁ M ht ht0 hzt hfinlen hw
      ((hux x hcz).2 σ ρ M t w ht hw)
    obtain ⟨Dsel⟩ := I.selCone fam x ι hcz
    have hpart := famPlaceSet_partition fam x hN
    obtain ⟨heq, hbd⟩ := central_calibration_genuine Dsel hcz (I.milne415 fam)
      (fun v _ => I.milne23 v) (fun v _ => I.weil fam x v) (fun v _ => I.finLoc fam x v)
      (UPl fam x) (ActPl fam x) (RmPl fam) hpart (disjoint_UPl_ActPl fam x)
      (disjoint_UPl_RmPl fam x) (disjoint_ActPl_RmPl fam x)
      (fun v => vEuler E fam hN x (Rat.HeightOneSpectrum.natGenerator v)) (ω := omega (fam.h x))
      hW hX (katoK3Estimate_places hN hk3) (I.unusedLocal fam x hcz) (I.activeLocal fam x hcz)
      (hG fam x) (hB₂ _) (hB fam x) (card_ActPl_omega hN fam x)
    rw [heq]
    calc _ ≤ CE + 1 + 2 * G + 2 + B₂ + B + 2 * W := by
          convert hbd using 2
          ring
      _ ≤ ((CE + 1 + 2 * G + 2 + B₂ + B + 2 * W).toNat : ℤ) := Int.self_le_toNat _

/-- **(E.9) from the genuine chain** (tex 7782–7786): with the forward rank-zero theorem and the
entire continuation of every `L(E^{(h)}, s)`, `v₂ L_*(h) ≥ 2ω(h) + s(h) − C`. PROVED from
`evenScalar32_of_genuine` and `evenLowerBound_of_evenScalar32`. -/
theorem evenLowerBound_of_genuine {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} (hN : N ≠ 0)
    {L : CentralNormalization E} (I : AppEGenuineInputs E N hN L) (hfwd : ForwardRankZero E)
    (hcont : ∀ h : ℤ, h ≠ 0 → ∃ F, ZInQ.Contrib.CloudB3RC53.IsLContinuation
      (ZInQ.Contrib.CloudB3RC53.qtwist E h) F) : EvenLowerBound E L :=
  evenLowerBound_of_evenScalar32 (evenScalar32_of_genuine hN I) hfwd hcont

end ZInQ.Manuscript.Ms2AppE

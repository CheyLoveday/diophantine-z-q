import ZInQKernel.Contrib.OneProof.MsAppELengths.PosConeProof
import ZInQKernel.Contrib.OneProof.MsAppELengths.LocalDualityLimitProof
import ZInQKernel.Contrib.OneProof.MsAppELengths.CentralCalibration

/-!
# (E.6)–(E.8) with the positive-cone sequences and local duality discharged

Manuscript App. E, Proposition `ex:app-central-calibration` (tex 7614–7779). Lane F proved
(E.6)–(E.8) on the genuine central objects from named inputs. Here the inputs

* `PosConeOne`, `PosConeTwo` (tex 7734–7741) are replaced by the constructed `posConeOne`,
  `posConeTwo` (long exact sequence of `posSES` at every precision, passed to the limit);
* `LocalDualityLimit v` (tex 7277–7300, 7634–7636) is replaced by the printed leaves
  `MilneADTI23 v` (Milne ADT I Cor. 2.3, READ) and `WeilPairingPrint … v` (Silverman AEC III.8.1,
  UNREAD), through `localDualityLimit_of_prints`;

and the headline theorems are re-proved as `e6_int_v2`, `k_eq_v2`, `pos_four_v2`,
`substitution_genuine_v2`, `e7_genuine_v2`, `central_calibration_v2`.

## The global Poitou–Tate input, stated

`SelConeData ι Sf h2` (lane F, `CentralSequences.lean`) is the exact sequence
`0 → L₂/J₂ → H²(C_Sel) → H²(ℚ_S, T) → ⊕_{v ∈ S_f} H²(ℚ_v, T) ⊕ H²(ℝ, T) → H⁰(ℚ, D)^∨ → 0`
with the genuine localization in the middle and the component at two of the last map given by
local duality and restriction; `SelConePrint` records that such data exist. Printed sources:
Nekovář, *Selmer complexes*, Astérisque 310 (2006), 5.7.1.4–5.7.1.7 (UNREAD) and Neukirch–
Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed. (2008), (8.6.10) (UNREAD). The Selmer
cone `C_Sel` is not built in the repository; `H²(C_Sel)` is the data field `X`.

Kinds: the stated Prop `SelConePrint` and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve Module
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Even ZInQ.Manuscript.AppEK1

variable {E : WeierstrassCurve ℚ} {N : ℕ} {fam : BinaryFamily N} {hN : N ≠ 0}
  {x : Fin fam.b → ZMod 2} [E.IsElliptic] {τ : LocType2} {ι : CentralComparison E fam hN x τ}
  {Sf : Finset (HeightOneSpectrum (𝓞 ℚ))} {h2 : placeTwo ∈ Sf}

variable (ι Sf h2) in
/-- **The global Poitou–Tate / Selmer-cone sequence of (E.6), stated** (tex 7697–7726):
the data `SelConeData ι Sf h2` exist. PRINT — UNREAD: Nekovář, Astérisque 310, 5.7.1.4–5.7.1.7;
Neukirch–Schmidt–Wingberg, 2nd ed., (8.6.10). -/
def SelConePrint : Prop := Nonempty (SelConeData ι Sf h2)

/-- `LocalDualityLimit` at every `v ∈ S_f` from the two printed leaves. -/
theorem localDualityLimit_all [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    (hMil : ∀ v ∈ Sf, MilneADTI23 v) (hWeil : ∀ v ∈ Sf, WeilPairingPrint E fam hN x v) :
    ∀ v ∈ Sf, LocalDualityLimit E fam hN x v :=
  fun v hv => localDualityLimit_of_prints E fam hN x v (hMil v hv) (hWeil v hv)

/-- **(E.6), v2**: `ℓH²_glob = s − i + Σ_{v∈S_f} g_v + r₂ − g`, with local duality from the printed
leaves. PROVED. -/
theorem e6_int_v2 [HasFullTwoTorsion ℚ (familyPlaces fam) E] (D : SelConeData ι Sf h2)
    (hMil : ∀ v ∈ Sf, MilneADTI23 v) (hWeil : ∀ v ∈ Sf, WeilPairingPrint E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v))
    (hs : length ℤ D.X ≠ ⊤) (hr2 : rR E fam hN x 2 ≠ ⊤) :
    ((lenH2glob E fam hN x).toNat : ℤ) =
      (length ℤ D.X).toNat - (iJ ι).toNat + ∑ v ∈ Sf, ((gv E fam hN x v).toNat : ℤ) +
        (rR E fam hN x 2).toNat - (gG E fam hN x).toNat :=
  e6_int D (localDualityLimit_all hMil hWeil) hfin hs hr2

variable (E fam hN x) in
/-- **`k = p₀ + a_s`, v2**, for the constructed positive cone. PROVED. -/
theorem k_eq_v2 (hM : MilneADTI415All (familyPlaces fam)) [Finite (H0Dloc E fam hN x placeTwo)] :
    kK E fam hN x = p₀ E fam hN x + aSat (posConeOne E fam hN x hM) :=
  k_eq _

/-- **The positive-cone four-term identity, v2**: `ℓ coker + ℓH²_glob = ℓH²(C_h⁺) + r₂`.
PROVED. -/
theorem pos_four_v2 (D : SelConeData ι Sf h2) (hM : MilneADTI415All (familyPlaces fam)) :
    length ℤ (cokerR E fam hN x) + lenH2glob E fam hN x =
      lenH2pos E fam hN x + rR E fam hN x 2 :=
  pos_four D (posConeTwo E fam hN x hM)

/-- **The substitution, v2** (tex 7656–7660, 7746–7750). PROVED from the remaining leaves. -/
theorem substitution_genuine_v2 [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    [Finite (H0Dloc E fam hN x placeTwo)] (D : SelConeData ι Sf h2)
    (hM : MilneADTI415All (familyPlaces fam))
    (hMil : ∀ v ∈ Sf, MilneADTI23 v) (hWeil : ∀ v ∈ Sf, WeilPairingPrint E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v))
    (hs : length ℤ D.X ≠ ⊤) (hr1 : rR E fam hN x 1 ≠ ⊤) (hr2 : rR E fam hN x 2 ≠ ⊤)
    (hT : GlobalH1TorsionLength E fam hN x) {vu vfree : ℤ}
    (hW : WedgeDeterminantContribution (posConeOne E fam hN x hM) vu vfree) :
    vu = 1 + vfree + (iJ ι).toNat - (length ℤ D.X).toNat -
      ∑ v ∈ Sf, ((gv E fam hN x v).toNat : ℤ) + 2 * (gG E fam hN x).toNat -
        (rR E fam hN x 1).toNat :=
  substitution_genuine D (posConeOne E fam hN x hM) (posConeTwo E fam hN x hM)
    (localDualityLimit_all hMil hWeil) hfin hs hr1 hr2 hT hW

/-- **(E.7), v2** (tex 7660–7665, 7751). PROVED from the remaining leaves. -/
theorem e7_genuine_v2 [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    [Finite (H0Dloc E fam hN x placeTwo)] (D : SelConeData ι Sf h2)
    (hM : MilneADTI415All (familyPlaces fam))
    (hMil : ∀ v ∈ Sf, MilneADTI23 v) (hWeil : ∀ v ∈ Sf, WeilPairingPrint E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v))
    (hs : length ℤ D.X ≠ ⊤) (hr1 : rR E fam hN x 1 ≠ ⊤) (hr2 : rR E fam hN x 2 ≠ ⊤)
    (hT : GlobalH1TorsionLength E fam hN x) {vu vfree vexp e₂ : ℤ}
    (hW : WedgeDeterminantContribution (posConeOne E fam hN x hM) vu vfree)
    (hX : ExpStarValuation ι vexp vfree e₂) :
    vu = vexp - (length ℤ D.X).toNat - ∑ v ∈ Sf, ((gv E fam hN x v).toNat : ℤ) +
      2 * (gG E fam hN x).toNat + 1 - (rR E fam hN x 1).toNat - e₂ :=
  e7_genuine D (posConeOne E fam hN x hM) (posConeTwo E fam hN x hM)
    (localDualityLimit_all hMil hWeil) hfin hs hr1 hr2 hT hW hX

open scoped Classical in
/-- **Proposition `ex:app-central-calibration`, (E.8), v2** (tex 7755–7776): with the
positive-cone sequences constructed and local duality from the printed leaves,
`v₂u(0) = v₂L_*(h) − 2ω(h) − s + ε_h`, `|ε_h| ≤ C_E + 1 + 2G + R₁ + B₂ + B + 2W`.
Kind: arithmetic assembly (an integer identity, PROVED): `vu`, `vexp`, `vL`, `e₂` and `ω`
are free integers, fixed only by the `Prop` leaves `WedgeDeterminantContribution`,
`ExpStarValuation`, `KatoK3Estimate` and the bounds. -/
theorem central_calibration_v2 [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    [Finite (H0Dloc E fam hN x placeTwo)] (D : SelConeData ι Sf h2)
    (hM : MilneADTI415All (familyPlaces fam))
    (hMil : ∀ v ∈ Sf, MilneADTI23 v) (hWeil : ∀ v ∈ Sf, WeilPairingPrint E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v))
    (hs : length ℤ D.X ≠ ⊤) (hr1 : rR E fam hN x 1 ≠ ⊤) (hr2 : rR E fam hN x 2 ≠ ⊤)
    (hT : GlobalH1TorsionLength E fam hN x)
    (U Act Rm : Finset (HeightOneSpectrum (𝓞 ℚ))) (hpart : Sf = U ∪ Act ∪ Rm)
    (hUA : Disjoint U Act) (hUR : Disjoint U Rm) (hAR : Disjoint Act Rm)
    (vE : HeightOneSpectrum (𝓞 ℚ) → ℤ) {vu vfree vexp e₂ vL εrec ω CE G R₁ B₂ B W : ℤ}
    (hW : WedgeDeterminantContribution (posConeOne E fam hN x hM) vu vfree)
    (hX : ExpStarValuation ι vexp vfree e₂)
    (hK3 : KatoK3Estimate U vE vexp vL εrec CE)
    (hU : UnusedGoodLocal E fam hN x U vE) (hAct : ActiveGoodLocal E fam hN x Act)
    (hG : ((gG E fam hN x).toNat : ℤ) ≤ G) (hR : ((rR E fam hN x 1).toNat : ℤ) ≤ R₁)
    (hB₂ : |e₂| ≤ B₂) (hB : ∑ v ∈ Rm, ((gv E fam hN x v).toNat : ℤ) ≤ B)
    (hω : |(Act.card : ℤ) - ω| ≤ W) :
    vu = vL - 2 * ω - (length ℤ D.X).toNat +
        (εrec + 1 + 2 * (gG E fam hN x).toNat - (rR E fam hN x 1).toNat - e₂ -
          ∑ v ∈ Rm, ((gv E fam hN x v).toNat : ℤ) + 2 * (ω - Act.card)) ∧
      |εrec + 1 + 2 * (gG E fam hN x).toNat - (rR E fam hN x 1).toNat - e₂ -
          ∑ v ∈ Rm, ((gv E fam hN x v).toNat : ℤ) + 2 * (ω - Act.card)| ≤
        CE + 1 + 2 * G + R₁ + B₂ + B + 2 * W :=
  central_calibration D (posConeOne E fam hN x hM) (posConeTwo E fam hN x hM)
    (localDualityLimit_all hMil hWeil) hfin hs hr1 hr2 hT U Act Rm hpart hUA hUR hAR vE
    hW hX hK3 hU hAct hG hR hB₂ hB hω

end ZInQ.Manuscript.MsAppELengths

import ZInQKernel.Contrib.OneProof.MsAppELengths.CentralCalibrationV2
import ZInQKernel.Contrib.OneProof.MsAppELengths.RealFiniteness
import ZInQKernel.Contrib.OneProof.MsAppELengths.GlobalTorsion

/-!
# (E.6)–(E.8), v3: the real-place finiteness inputs discharged

Manuscript App. E, tex 7614–7779. On top of `CentralCalibrationV2.lean`, the hypotheses
`r₁ = ℓH¹(ℝ, T) ≠ ⊤`, `r₂ = ℓH²(ℝ, T) ≠ ⊤` and the fixed bound `r₁ ≤ R₁` (tex 7767–7768) are
discharged by `rR_one_ne_top`, `rR_two_ne_top`, `rR_one_le_two` (`RealFiniteness.lean`: the
cohomology of `G_ℝ = {1, c}` with coefficients `E(ℚ_S)[2^i](χ_h)` has order at most four, so the
limit is finite with `r₁ ≤ 2`, `r₂ ≤ 2`). In `central_calibration_final` and `e7_genuine_final` the
leaf `GlobalH1TorsionLength` (tex 7648–7651) is discharged as well (`globalH1TorsionLength_proof`,
`GlobalTorsion.lean`: the torsion of `H¹(ℚ_S, T)` is `H⁰(ℚ, D)`, from the coefficient sequences
`0 → M_{2,i} → M_{2,n+i} → M_{2,n} → 0` passed to the limit). Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve Module
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Even ZInQ.Manuscript.AppEK1

variable {E : WeierstrassCurve ℚ} {N : ℕ} {fam : BinaryFamily N} {hN : N ≠ 0}
  {x : Fin fam.b → ZMod 2} [E.IsElliptic] {τ : LocType2} {ι : CentralComparison E fam hN x τ}
  {Sf : Finset (HeightOneSpectrum (𝓞 ℚ))} {h2 : placeTwo ∈ Sf}

theorem rR_one_toNat_le_two [HasFullTwoTorsion ℚ (familyPlaces fam) E] :
    ((rR E fam hN x 1).toNat : ℤ) ≤ 2 := by
  have h := rR_one_le_two E fam hN x
  have hne := rR_one_ne_top E fam hN x
  lift rR E fam hN x 1 to ℕ using hne with r hr
  simp only [ENat.toNat_natCast]
  exact_mod_cast h

open scoped Classical in
/-- **Proposition `ex:app-central-calibration`, (E.8), v3** (tex 7755–7776): with the
positive-cone sequences constructed, local duality from the printed leaves and the real-place
finiteness proved (`R₁ = 2`), `v₂u(0) = v₂L_*(h) − 2ω(h) − s + ε_h`,
`|ε_h| ≤ C_E + 1 + 2G + 2 + B₂ + B + 2W`.
Kind: arithmetic assembly (an integer identity, PROVED): `vu`, `vexp`, `vL`, `e₂` and `ω`
are free integers, fixed only by the `Prop` leaves `WedgeDeterminantContribution`,
`ExpStarValuation`, `KatoK3Estimate` and the bounds. -/
theorem central_calibration_v3 [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    [Finite (H0Dloc E fam hN x placeTwo)] (D : SelConeData ι Sf h2)
    (hM : MilneADTI415All (familyPlaces fam))
    (hMil : ∀ v ∈ Sf, MilneADTI23 v) (hWeil : ∀ v ∈ Sf, WeilPairingPrint E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v))
    (hs : length ℤ D.X ≠ ⊤)
    (hT : GlobalH1TorsionLength E fam hN x)
    (U Act Rm : Finset (HeightOneSpectrum (𝓞 ℚ))) (hpart : Sf = U ∪ Act ∪ Rm)
    (hUA : Disjoint U Act) (hUR : Disjoint U Rm) (hAR : Disjoint Act Rm)
    (vE : HeightOneSpectrum (𝓞 ℚ) → ℤ) {vu vfree vexp e₂ vL εrec ω CE G B₂ B W : ℤ}
    (hW : WedgeDeterminantContribution (posConeOne E fam hN x hM) vu vfree)
    (hX : ExpStarValuation ι vexp vfree e₂)
    (hK3 : KatoK3Estimate U vE vexp vL εrec CE)
    (hU : UnusedGoodLocal E fam hN x U vE) (hAct : ActiveGoodLocal E fam hN x Act)
    (hG : ((gG E fam hN x).toNat : ℤ) ≤ G)
    (hB₂ : |e₂| ≤ B₂) (hB : ∑ v ∈ Rm, ((gv E fam hN x v).toNat : ℤ) ≤ B)
    (hω : |(Act.card : ℤ) - ω| ≤ W) :
    vu = vL - 2 * ω - (length ℤ D.X).toNat +
        (εrec + 1 + 2 * (gG E fam hN x).toNat - (rR E fam hN x 1).toNat - e₂ -
          ∑ v ∈ Rm, ((gv E fam hN x v).toNat : ℤ) + 2 * (ω - Act.card)) ∧
      |εrec + 1 + 2 * (gG E fam hN x).toNat - (rR E fam hN x 1).toNat - e₂ -
          ∑ v ∈ Rm, ((gv E fam hN x v).toNat : ℤ) + 2 * (ω - Act.card)| ≤
        CE + 1 + 2 * G + 2 + B₂ + B + 2 * W :=
  central_calibration_v2 D hM hMil hWeil hfin hs (rR_one_ne_top E fam hN x)
    (rR_two_ne_top E fam hN x) hT U Act Rm hpart hUA hUR hAR vE hW hX hK3 hU hAct hG
    rR_one_toNat_le_two hB₂ hB hω

/-- **The cokernel formula, final** (tex 7648–7651, 7743–7745):
`ℓ coker(H¹_glob → H¹_ℝ) = r₁ − g + k − m`, with `GlobalH1TorsionLength` and `r₁ < ∞` proved.
PROVED. -/
theorem coker_int_final [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    [Finite (H0Dloc E fam hN x placeTwo)] :
    kK E fam hN x ≠ ⊤ ∧ length ℤ (cokerR E fam hN x) ≠ ⊤ ∧ mK E fam hN x ≠ ⊤ ∧
      ((length ℤ (cokerR E fam hN x)).toNat : ℤ) =
        (rR E fam hN x 1).toNat - (gG E fam hN x).toNat + (kK E fam hN x).toNat -
          (mK E fam hN x).toNat :=
  coker_int (globalH1TorsionLength_proof E fam hN x) inferInstance (rR_one_ne_top E fam hN x)

/-- **(E.7), final** (tex 7660–7665, 7751):
`v₂u(0) = v₂exp* z − s − Σ_v g_v + 2g + 1 − r₁ − e₂`, from the remaining leaves only. PROVED. -/
theorem e7_genuine_final [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    [Finite (H0Dloc E fam hN x placeTwo)] (D : SelConeData ι Sf h2)
    (hM : MilneADTI415All (familyPlaces fam))
    (hMil : ∀ v ∈ Sf, MilneADTI23 v) (hWeil : ∀ v ∈ Sf, WeilPairingPrint E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v))
    (hs : length ℤ D.X ≠ ⊤) {vu vfree vexp e₂ : ℤ}
    (hW : WedgeDeterminantContribution (posConeOne E fam hN x hM) vu vfree)
    (hX : ExpStarValuation ι vexp vfree e₂) :
    vu = vexp - (length ℤ D.X).toNat - ∑ v ∈ Sf, ((gv E fam hN x v).toNat : ℤ) +
      2 * (gG E fam hN x).toNat + 1 - (rR E fam hN x 1).toNat - e₂ :=
  e7_genuine_v2 D hM hMil hWeil hfin hs (rR_one_ne_top E fam hN x) (rR_two_ne_top E fam hN x)
    (globalH1TorsionLength_proof E fam hN x) hW hX

open scoped Classical in
/-- **Proposition `ex:app-central-calibration`, (E.8), final** (tex 7755–7776): with the
positive-cone sequences constructed, local duality from the printed leaves, the real-place
finiteness and the global torsion length proved, `v₂u(0) = v₂L_*(h) − 2ω(h) − s + ε_h`,
`|ε_h| ≤ C_E + 1 + 2G + 2 + B₂ + B + 2W`.
Kind: arithmetic assembly (an integer identity, PROVED): `vu`, `vexp`, `vL`, `e₂` and `ω`
are free integers, fixed only by the `Prop` leaves `WedgeDeterminantContribution`,
`ExpStarValuation`, `KatoK3Estimate` and the bounds. -/
theorem central_calibration_final [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    [Finite (H0Dloc E fam hN x placeTwo)] (D : SelConeData ι Sf h2)
    (hM : MilneADTI415All (familyPlaces fam))
    (hMil : ∀ v ∈ Sf, MilneADTI23 v) (hWeil : ∀ v ∈ Sf, WeilPairingPrint E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v))
    (hs : length ℤ D.X ≠ ⊤)
    (U Act Rm : Finset (HeightOneSpectrum (𝓞 ℚ))) (hpart : Sf = U ∪ Act ∪ Rm)
    (hUA : Disjoint U Act) (hUR : Disjoint U Rm) (hAR : Disjoint Act Rm)
    (vE : HeightOneSpectrum (𝓞 ℚ) → ℤ) {vu vfree vexp e₂ vL εrec ω CE G B₂ B W : ℤ}
    (hW : WedgeDeterminantContribution (posConeOne E fam hN x hM) vu vfree)
    (hX : ExpStarValuation ι vexp vfree e₂)
    (hK3 : KatoK3Estimate U vE vexp vL εrec CE)
    (hU : UnusedGoodLocal E fam hN x U vE) (hAct : ActiveGoodLocal E fam hN x Act)
    (hG : ((gG E fam hN x).toNat : ℤ) ≤ G)
    (hB₂ : |e₂| ≤ B₂) (hB : ∑ v ∈ Rm, ((gv E fam hN x v).toNat : ℤ) ≤ B)
    (hω : |(Act.card : ℤ) - ω| ≤ W) :
    vu = vL - 2 * ω - (length ℤ D.X).toNat +
        (εrec + 1 + 2 * (gG E fam hN x).toNat - (rR E fam hN x 1).toNat - e₂ -
          ∑ v ∈ Rm, ((gv E fam hN x v).toNat : ℤ) + 2 * (ω - Act.card)) ∧
      |εrec + 1 + 2 * (gG E fam hN x).toNat - (rR E fam hN x 1).toNat - e₂ -
          ∑ v ∈ Rm, ((gv E fam hN x v).toNat : ℤ) + 2 * (ω - Act.card)| ≤
        CE + 1 + 2 * G + 2 + B₂ + B + 2 * W :=
  central_calibration_v3 D hM hMil hWeil hfin hs (globalH1TorsionLength_proof E fam hN x)
    U Act Rm hpart hUA hUR hAR vE hW hX hK3 hU hAct hG hB₂ hB hω

end ZInQ.Manuscript.MsAppELengths

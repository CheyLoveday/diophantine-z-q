import ZInQKernel.Contrib.OneProof.MsAppELengths.CentralCalibrationV3
import ZInQKernel.Contrib.OneProof.RC.Even.EvenSource
import ZInQKernel.Contrib.OneProof.Ms2AppE.SelmerSha

/-!
# The Selmer cone `C_Sel` of App. E on genuine objects: `ℓ H²(C_Sel) = s(h)`

Manuscript App. E, proof of Proposition `ex:app-central-calibration` (`diophantine_zq.tex`
lines 7684–7730).

`MsAppELengths.SelConeData ι Sf h2` packages the cone / Poitou–Tate sequence (tex 7697–7729)
`0 → L₂/J₂ → H²(C_Sel) → H²_glob → ⊕_{v∈S_f} H²(ℚ_v,T) ⊕ H²(ℝ,T) → H⁰(ℚ,D)^∨ → 0`
with a free type `X` standing for `H²(C_Sel)`. The manuscript identifies (tex 7714–7723), at
corank zero, `H²(C_Sel) ≅ Sel_{2^∞}(E^h/ℚ)^∨`: the cone sequence is the orthogonal-Kummer
Poitou–Tate sequence (tex 7695–7706), whose second term is `Sel_{2^∞}(E^h/ℚ)^∨`. This file makes
`X` canonical:

* `H2Sel E fam x := CharacterModule (selmerTwoPower (qtwist E (fam.h x)))`, the Pontryagin dual
  `Hom(Sel_{2^∞}(E^h/ℚ), ℚ/ℤ)` of the genuine `2`-primary Selmer group of the quadratic twist
  `E^h = qtwist E h` (`SelmerTwoPower.lean`, `CloudB3RC53.Basic`). The coefficients of `HGlob` are
  `T₂E ⊗ χ_h`, which the manuscript identifies with `T₂(E^h)` (tex 7665: `T = T₂(E^h)`,
  `D = E^h[2^∞]`); that identification is part of the reading of the isolated statement below,
  it is not proved here.
* `SelConeDataGenuine ι Sf h2`: the data of `SelConeData` with `X := H2Sel E fam x`, and its
  conversion `SelConeDataGenuine.toSelConeData`.
* **Isolated gap** `NekovarPoitouTateSelCone ι Sf h2 : Prop := Nonempty (SelConeDataGenuine ι Sf h2)`:
  the existence of the exact cone sequence with `H²(C_Sel) = Sel_{2^∞}(E^h/ℚ)^∨`. This is the
  orthogonal-Kummer specialization of finite Poitou–Tate duality with the compact/discrete limits
  (Nekovář, *Selmer complexes*, Astérisque 310 (2006), 5.7.1.4–5.7.1.7, UNREAD), tex 7695–7729.
  `SelConeGenuine ι Sf h2` is the equivalent form "some `SelConeData` has `X ≃ Sel^∨`"
  (`selConeGenuine_iff`).

## Proved

* `length_H2Sel` : at `CorankZero E h` (and `E` elliptic, `h ≠ 0`),
  `ℓ_ℤ Sel_{2^∞}(E^h/ℚ)^∨ = s(h) = shaLen E h`, through `Sel_{2^∞} ≃ Ш[2^∞]`
  (`SelmerSha.lean`) and `ℓ_ℤ A^∨ = ℓ_ℤ A` (`MsAppELengths.length_characterModule`);
* `length_X_eq_shaLen`, `length_X_ne_top` : the same for `D.X` of any `SelConeData` with
  `D.X ≃ Sel^∨`, in particular for `D.toSelConeData`;
* `e6_genuine` : (E.6) with `ℓH²(C_Sel)` replaced by `s(h)`;
* `central_calibration_genuine`, `e7_genuine` : (E.8) and (E.7) of `CentralCalibrationV3.lean`
  with `(ℓ D.X).toNat` replaced by `s(h)` and the hypothesis `ℓ D.X ≠ ⊤` discharged, at
  corank zero, from a `SelConeDataGenuine`.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve Module
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Even ZInQ.Manuscript.AppEK1
  ZInQ.Manuscript.MsAppELengths ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53

/-! ### The quadratic twist is elliptic -/

/-- The discriminant of the quadratic twist: `Δ(E^d) = d⁶ Δ(E)`. -/
theorem qtwist_Δ (E : WeierstrassCurve ℚ) (d : ℚ) : (qtwist E d).Δ = d ^ 6 * E.Δ := by
  simp only [qtwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- **The quadratic twist `E^d` of an elliptic curve by `d ≠ 0` is elliptic.** -/
theorem isElliptic_qtwist (E : WeierstrassCurve ℚ) [E.IsElliptic] {d : ℚ} (hd : d ≠ 0) :
    (qtwist E d).IsElliptic :=
  ⟨by rw [qtwist_Δ]; exact (isUnit_iff_ne_zero.mpr (pow_ne_zero 6 hd)).mul E.isUnit_Δ⟩

/-! ### `ℓ Sel_{2^∞}(E^h/ℚ)^∨ = s(h)` at corank zero -/

/-- **`ℓ_ℤ Sel_{2^∞}(E^h/ℚ)^∨ = s(h)` at corank zero** (tex 7693–7694, 7714–7723), for `E`
elliptic and `h ≠ 0`. PROVED. -/
theorem length_characterModule_selmerTwoPower (E : WeierstrassCurve ℚ) [E.IsElliptic] {h : ℤ}
    (hh : h ≠ 0) (hcz : CorankZero E h) :
    length ℤ (CharacterModule (selmerTwoPower (qtwist E h))) = (shaLen E h : ℕ∞) := by
  have := isElliptic_qtwist E (Int.cast_ne_zero.mpr hh : (h : ℚ) ≠ 0)
  have := finite_selmerTwoPower_of_corankZero (qtwist E h) hcz
  have := finite_shaTwoPrimary (qtwist E h)
  rw [length_characterModule, (selmerShaEquiv (qtwist E h)).toIntLinearEquiv.length_eq,
    length_shaTwoPrimary]
  rfl

/-! ### The canonical `H²(C_Sel)` and the genuine cone data -/

variable {E : WeierstrassCurve ℚ} {N : ℕ} {fam : BinaryFamily N} {hN : N ≠ 0}
  {x : Fin fam.b → ZMod 2} [E.IsElliptic] {τ : LocType2}

variable (E fam x) in
/-- **`H²(C_Sel) := Sel_{2^∞}(E^h/ℚ)^∨`** (tex 7714–7723), `h = fam.h x`: the Pontryagin dual of
the genuine `2`-primary Selmer group of the quadratic twist `E^h`. -/
abbrev H2Sel : Type := CharacterModule (selmerTwoPower (qtwist E (fam.h x)))

/-- `fam.h x ≠ 0` (it is odd). -/
theorem famH_ne_zero : fam.h x ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := fam.odd x
  omega

/-- **`ℓ H²(C_Sel) = s(h)`** at corank zero. PROVED. -/
theorem length_H2Sel (hcz : CorankZero E (fam.h x)) :
    length ℤ (H2Sel E fam x) = (shaLen E (fam.h x) : ℕ∞) :=
  length_characterModule_selmerTwoPower E famH_ne_zero hcz

variable (ι : CentralComparison E fam hN x τ) (Sf : Finset (HeightOneSpectrum (𝓞 ℚ)))
  (h2 : placeTwo ∈ Sf)

/-- **The cone sequence of (E.6) with the canonical `H²(C_Sel)`** (tex 7697–7729):
`0 → L₂/J₂ → Sel_{2^∞}(E^h/ℚ)^∨ → H²_glob → ⊕_{v∈S_f} H²(ℚ_v,T) ⊕ H²(ℝ,T) → H⁰(ℚ,D)^∨ → 0`,
exact, with the genuine localization `locAll` in the middle and the component at two of the last
map the dual of `H⁰(ℚ,D) → H⁰(ℚ₂,D)` composed with local duality `e₂`. The fields are those of
`SelConeData` with `X := H2Sel E fam x`. -/
structure SelConeDataGenuine where
  α : L2modJ2 ι →ₗ[ℤ] H2Sel E fam x
  β : H2Sel E fam x →ₗ[ℤ] HGlob E fam hN x 2
  σ : LocSum E fam hN x Sf × HReal E fam hN x 2 →ₗ[ℤ] CharacterModule (H0D E fam hN x)
  e₂ : HLoc E fam hN x placeTwo 2 ≃ₗ[ℤ] CharacterModule (H0Dloc E fam hN x placeTwo)
  α_inj : Function.Injective α
  αβ : Function.Exact α β
  βloc : Function.Exact β (locAll E fam hN x Sf)
  locσ : Function.Exact (locAll E fam hN x Sf) σ
  σ_surj : Function.Surjective σ
  two : ∀ y, σ (single2 E fam hN x Sf h2 y, 0) =
    CharacterModule.dual (resD E fam hN x placeTwo).toIntLinearMap (e₂ y)

variable {ι Sf h2}

/-- The genuine cone data as `SelConeData`, with `X = H2Sel E fam x`. -/
def SelConeDataGenuine.toSelConeData (D : SelConeDataGenuine ι Sf h2) : SelConeData ι Sf h2 where
  X := H2Sel E fam x
  α := D.α
  β := D.β
  σ := D.σ
  e₂ := D.e₂
  α_inj := D.α_inj
  αβ := D.αβ
  βloc := D.βloc
  locσ := D.locσ
  σ_surj := D.σ_surj
  two := D.two

theorem SelConeDataGenuine.toSelConeData_X (D : SelConeDataGenuine ι Sf h2) :
    D.toSelConeData.X = H2Sel E fam x :=
  rfl

variable (ι Sf h2) in
/-- **Isolated gap (Poitou–Tate for the Selmer cone).** The exact cone sequence
`0 → L₂/J₂ → Sel_{2^∞}(E^h/ℚ)^∨ → H²_glob → ⊕_{v∈S_f} H²(ℚ_v,T) ⊕ H²(ℝ,T) → H⁰(ℚ,D)^∨ → 0`
exists, with the genuine localization `locAll` and the stated component at two
(`SelConeDataGenuine`). Source: the orthogonal-Kummer specialization of finite Poitou–Tate duality
followed by the compact/discrete limits, Nekovář, *Selmer complexes*, Astérisque 310 (2006),
5.7.1.4–5.7.1.7 (UNREAD); manuscript tex 7695–7729. Reading: the coefficients of `HGlob` are
`T₂E ⊗ χ_h`, identified with `T₂(E^h)` (tex 7665). What is missing in the repository: the Selmer
complex `C_Sel` with its local conditions (the derived Kummer maps at finite places, the bounded
real Kummer complex `U_ℝ`), the finite-level Poitou–Tate sequence, the Mittag-Leffler limit, and
the identification of the orthogonal Kummer conditions with the Selmer conditions of
`selmerTwoPower`. -/
def NekovarPoitouTateSelCone : Prop :=
  Nonempty (SelConeDataGenuine ι Sf h2)

variable (ι Sf h2) in
/-- **The cone `SelConeData` has `H²(C_Sel) ≃ Sel_{2^∞}(E^h/ℚ)^∨`** (the form of the gap with
the free `X` of `SelConeData`). Equivalent to `NekovarPoitouTateSelCone` (`selConeGenuine_iff`). -/
def SelConeGenuine : Prop :=
  ∃ D : SelConeData ι Sf h2, Nonempty (D.X ≃+ H2Sel E fam x)

theorem selConeGenuine_of_nekovar (h : NekovarPoitouTateSelCone ι Sf h2) :
    SelConeGenuine ι Sf h2 :=
  let ⟨D⟩ := h
  ⟨D.toSelConeData, ⟨AddEquiv.refl _⟩⟩

/-- **The two forms of the gap agree**: a `SelConeData` with `X ≃ Sel_{2^∞}(E^h/ℚ)^∨` transports
along the equivalence to a `SelConeDataGenuine`, and conversely. PROVED. -/
theorem selConeGenuine_iff : SelConeGenuine ι Sf h2 ↔ NekovarPoitouTateSelCone ι Sf h2 := by
  refine ⟨fun ⟨D, ⟨e⟩⟩ => ⟨?_⟩, selConeGenuine_of_nekovar⟩
  let eL := e.toIntLinearEquiv (modM := AddCommGroup.toIntModule _)
    (modM₂ := AddCommGroup.toIntModule _)
  exact
    { α := eL.toLinearMap ∘ₗ D.α
      β := D.β ∘ₗ eL.symm.toLinearMap
      σ := D.σ
      e₂ := D.e₂
      α_inj := eL.injective.comp D.α_inj
      αβ := fun y => by
        change D.β (eL.symm y) = 0 ↔ y ∈ Set.range (fun a => eL (D.α a))
        rw [D.αβ (eL.symm y)]
        constructor
        · rintro ⟨a, ha⟩
          exact ⟨a, by simp only [ha, LinearEquiv.apply_symm_apply]⟩
        · rintro ⟨a, rfl⟩
          exact ⟨a, by rw [LinearEquiv.symm_apply_apply]⟩
      βloc := fun z => by
        rw [D.βloc z]
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨eL a, by
            change D.β (eL.symm (eL a)) = D.β a
            rw [LinearEquiv.symm_apply_apply]⟩
        · rintro ⟨y, rfl⟩
          exact ⟨eL.symm y, rfl⟩
      locσ := D.locσ
      σ_surj := D.σ_surj
      two := D.two }

/-! ### `ℓ H²(C_Sel) = s(h)` for the cone data -/

/-- **`ℓ H²(C_Sel) = s(h)`** for any cone data whose `X` is `Sel_{2^∞}(E^h/ℚ)^∨`, at corank zero
(tex 7714–7723). PROVED. -/
theorem length_X_eq_shaLen (D : SelConeData ι Sf h2) (e : D.X ≃+ H2Sel E fam x)
    (hcz : CorankZero E (fam.h x)) : length ℤ D.X = (shaLen E (fam.h x) : ℕ∞) := by
  rw [e.toIntLinearEquiv.length_eq, length_H2Sel hcz]

/-- `ℓ H²(C_Sel) ≠ ⊤` at corank zero. PROVED. -/
theorem length_X_ne_top (D : SelConeData ι Sf h2) (e : D.X ≃+ H2Sel E fam x)
    (hcz : CorankZero E (fam.h x)) : length ℤ D.X ≠ ⊤ := by
  rw [length_X_eq_shaLen D e hcz]
  exact ENat.natCast_ne_top _

/-- `(ℓ H²(C_Sel)).toNat = s(h)` at corank zero. PROVED. -/
theorem length_X_toNat (D : SelConeData ι Sf h2) (e : D.X ≃+ H2Sel E fam x)
    (hcz : CorankZero E (fam.h x)) : (length ℤ D.X).toNat = shaLen E (fam.h x) := by
  rw [length_X_eq_shaLen D e hcz, ENat.toNat_natCast]

/-- **`ℓ H²(C_Sel) = s(h)`** for the genuine cone data, at corank zero. PROVED. -/
theorem SelConeDataGenuine.length_X (D : SelConeDataGenuine ι Sf h2)
    (hcz : CorankZero E (fam.h x)) :
    length ℤ D.toSelConeData.X = (shaLen E (fam.h x) : ℕ∞) :=
  length_H2Sel hcz

/-- Under the gap `SelConeGenuine` and at corank zero, some cone data has `ℓ H²(C_Sel) = s(h)`.
PROVED. -/
theorem exists_selConeData_length (h : SelConeGenuine ι Sf h2) (hcz : CorankZero E (fam.h x)) :
    ∃ D : SelConeData ι Sf h2, length ℤ D.X = (shaLen E (fam.h x) : ℕ∞) :=
  let ⟨D, ⟨e⟩⟩ := h
  ⟨D, length_X_eq_shaLen D e hcz⟩

/-! ### (E.6), (E.7), (E.8) with `s(h)` -/

/-- **(E.6) with `ℓH²(C_Sel) = s(h)`** (tex 7638–7642, 7722–7730):
`i + ℓH²_glob + g = s(h) + (Σ_{v∈S_f} g_v + r₂)`, at corank zero. PROVED from the genuine cone
data. -/
theorem e6_genuine (D : SelConeDataGenuine ι Sf h2)
    (hLD : ∀ v ∈ Sf, LocalDualityLimit E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v)) (hcz : CorankZero E (fam.h x)) :
    iJ ι + lenH2glob E fam hN x + gG E fam hN x =
      (shaLen E (fam.h x) : ℕ∞) + (∑ v ∈ Sf, gv E fam hN x v + rR E fam hN x 2) := by
  rw [← D.length_X hcz]
  exact e6_enat D.toSelConeData hLD hfin

/-- **(E.7), genuine** (tex 7655–7660, 7751): `v₂u(0) = v₂exp* z − s(h) − Σ_v g_v + 2g + 1 − r₁ − e₂`,
at corank zero, with `s(h)` the genuine `log₂ |Ш(E^h/ℚ)[2^∞]|`. PROVED from
`e7_genuine_final` and the genuine cone data. -/
theorem e7_genuine [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    [Finite (H0Dloc E fam hN x placeTwo)] (D : SelConeDataGenuine ι Sf h2)
    (hcz : CorankZero E (fam.h x))
    (hM : MilneADTI415All (familyPlaces fam))
    (hMil : ∀ v ∈ Sf, MilneADTI23 v) (hWeil : ∀ v ∈ Sf, WeilPairingPrint E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v)) {vu vfree vexp e₂ : ℤ}
    (hW : WedgeDeterminantContribution (posConeOne E fam hN x hM) vu vfree)
    (hX : ExpStarValuation ι vexp vfree e₂) :
    vu = vexp - shaLen E (fam.h x) - ∑ v ∈ Sf, ((gv E fam hN x v).toNat : ℤ) +
      2 * (gG E fam hN x).toNat + 1 - (rR E fam hN x 1).toNat - e₂ := by
  have h := e7_genuine_final D.toSelConeData hM hMil hWeil hfin
    (length_X_ne_top D.toSelConeData (AddEquiv.refl _) hcz) hW hX
  rwa [length_X_toNat D.toSelConeData (AddEquiv.refl _) hcz] at h

open scoped Classical in
/-- **Proposition `ex:app-central-calibration`, (E.8), genuine** (tex 7614–7621, 7755–7776): at a
corank-zero constituent, `v₂u(0) = v₂L_*(h) − 2ω(h) − s(h) + ε_h`,
`|ε_h| ≤ C_E + 1 + 2G + 2 + B₂ + B + 2W`, with `s(h) = log₂ |Ш(E^h/ℚ)[2^∞]|` the genuine
`shaLen E h` and `ℓH²(C_Sel) ≠ ⊤` proved. PROVED from `central_calibration_final` and the genuine
cone data (the remaining `Prop` leaves are those of `central_calibration_final`). -/
theorem central_calibration_genuine [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    [Finite (H0Dloc E fam hN x placeTwo)] (D : SelConeDataGenuine ι Sf h2)
    (hcz : CorankZero E (fam.h x))
    (hM : MilneADTI415All (familyPlaces fam))
    (hMil : ∀ v ∈ Sf, MilneADTI23 v) (hWeil : ∀ v ∈ Sf, WeilPairingPrint E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v))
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
    vu = vL - 2 * ω - shaLen E (fam.h x) +
        (εrec + 1 + 2 * (gG E fam hN x).toNat - (rR E fam hN x 1).toNat - e₂ -
          ∑ v ∈ Rm, ((gv E fam hN x v).toNat : ℤ) + 2 * (ω - Act.card)) ∧
      |εrec + 1 + 2 * (gG E fam hN x).toNat - (rR E fam hN x 1).toNat - e₂ -
          ∑ v ∈ Rm, ((gv E fam hN x v).toNat : ℤ) + 2 * (ω - Act.card)| ≤
        CE + 1 + 2 * G + 2 + B₂ + B + 2 * W := by
  have h := central_calibration_final D.toSelConeData hM hMil hWeil hfin
    (length_X_ne_top D.toSelConeData (AddEquiv.refl _) hcz) U Act Rm hpart hUA hUR hAR vE hW hX
    hK3 hU hAct hG hB₂ hB hω
  rwa [length_X_toNat D.toSelConeData (AddEquiv.refl _) hcz] at h

end ZInQ.Manuscript.Ms2AppE

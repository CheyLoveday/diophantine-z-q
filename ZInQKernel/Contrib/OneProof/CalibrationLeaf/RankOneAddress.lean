import ZInQKernel.Contrib.OneProof.CalibrationLeaf.LocalLengthsTied
import ZInQKernel.Contrib.CloudB3E2Norm.KcSelSplit
import ZInQKernel.Contrib.OneProof.RC.Wiring.KummerCorankOne

/-!
# The calibration leaf: rank one at an address

Proposition `ex:arith-central-calibration` (`diophantine_zq.tex`, tex 4005–4021: the integral
central first cohomology has rank one, from the universal-coefficient identification
`H¹(C_K) ⊗ ℚ₂/ℤ₂ ≅ Sel_{2^∞}(E/K)` and the forward theorems).

The field `rank_one` of the tied model is not a genuine input once `K = ℚ(√k)`: the tree proves it
(`centralRankOne_of_forward_ne_mw`) from the concrete Kummer coefficient comparison, which the tree
builds (`kcKummerCoefficientComparisonSigned`) from the finite-level Selmer description
`KcArithSelmerLevel`, whose two fields are the named inputs `KcSelOfLocFinite` and `KcLocOfSel`
(`kcArithSelmerLevel_of`). This file

* `centralRankOne_of_kc`: **rank one at an address** from `KcSelOfLocFinite`, `KcLocOfSel` (for the
  support of the genuine Kummer data and the central twist `E_{ℓh}`), the prints of the forward
  theorems and the analytic ranks `(1, 0)`. PROVED.
* `CalibrationModelUTCore.toUT`, `CalibrationInputsUTCore`, `calibrationInputsUT_of_core`,
  `calibrationTarget_of_core`: the tied leaf without `rank_one`, closed by the two named inputs.
  PROVED.
* **`KcSelOfLocFinite` from Milne I.3.8 and glue.**
  - `MilneADT_I_3_8_GoodReduction` (PRINT, UNREAD; locator below): `H¹(G/I, A(K^un)) = 0` for an
    abelian variety with good reduction over a local field, stated for an elliptic curve over a
    number field `K` with good reduction at a finite place `v`, over `K_v`, in cocycle form.
  - `localizedCocycle W v f`: the localization at `v` of a `1`-cochain `f` of `G_{K,S}` with values
    in `E(K_S)[2^m]`, `σ ↦ f(res_v σ)`, read in `E(K̄_v)` — the cocycle whose coboundary condition
    is `KcLocTriv` at the places of `S`. `localizedCocycle_mul` (a crossed homomorphism),
    `continuous_localizedCocycle`, `localizedCocycle_inertia` (it vanishes on the inertia group at
    every place outside `S`). PROVED.
  - `KcPlaceDictionary` (GLUE): every embedding `τ : ℚˢ → ℚ_pˢ` determines a place `w` of `K`
    above `p` such that the localization at `τ` of the inflated class vanishes once the localized
    cocycle at `w` is a coboundary (the comparison of the decomposition group at `τ` with the local
    Galois group at `w`, which the tree does not have).
  - `kcSelOfLocFinite_of_print`: `KcSelOfLocFinite` from the print, the dictionary and good
    reduction outside `S`. PROVED. At `w ∈ S` the coboundary is `KcLocTriv`; at `w ∉ S` it is the
    print, applied to the localized cocycle, which is unramified there.
  - `goodReduction_outside_support`: for the central twist and the support of the genuine Kummer
    data, good reduction outside the support. PROVED.
* **`KcLocOfSel` from a reading of Milne I.6.5 and glue.**
  - `MilneADT_I_6_5_FixedLevelReading` (READING, UNREAD; locator below): every class of
    `Sel_{2^m}(E/K)` is inflated from a `1`-cocycle of `G_{K,S}` with values in `E(K_S)[2^m]`.
  - `KcPlaceDictionaryS` (GLUE): the converse comparison at the places of `S`: each `v ∈ S` has an
    embedding `τ` above it such that the vanishing at `τ` of the localization of the inflated class
    makes the localized cocycle at `v` a coboundary.
  - `kcLocOfSel_of_reading`: `KcLocOfSel` from the reading and the dictionary. PROVED.
* `centralRankOne_of_prints`: rank one at an address from the print, the reading, the two
  dictionaries, and the forward theorems. PROVED.

Locators (none read for this file; the first is quoted in the tree at `KcSelOfLocFinite`):
* Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006), Ch. I, Proposition 3.8, pp. 46–47.
* Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006), Ch. I, Proposition 6.5, p. 75 (proof p. 76;
  the printed statement is for the primary-limit module `A(m)`; the fixed-level form here is a
  reading).

Kind: definitions and PROVED theorems, one PRINT (UNREAD), one READING (UNREAD), two GLUE
statements. Standard axioms.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.CalibrationLeaf

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Manuscript ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.DivisionPoints ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC53Assist.QuadraticDescent
open ZInQ.Manuscript.SelmerTwoPower (QpCompletion)
open ZInQ.Contrib.RC53Assist.DiskOrders.Limit (levelIncl selmerLevelK)
open ZInQ.Contrib.RC53Assist.Finiteness (cochainFun cochainFun_d continuous_cochainFun)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.CloudB3RC53 (Ecurve Prints AnalyticRank)
open ZInQ.Contrib.CloudB3E2.KcSplit (KcSelOfLocFinite KcLocOfSel kcArithSelmerLevel_of)
open ZInQ.Manuscript.RC.Wiring (CalibrationBookProps CalibrationTarget)

attribute [local instance] levTop continuousSMul_lev

/-! ### Rank one from the two named inputs -/

/-- **Rank one at an address** (tex 4005–4021), for `K = ℚ(√k)`, `k < 0`: from the two fields of
the finite-level Selmer description for the support of the genuine Kummer data and the central
twist `E_{ℓh}`, the forward theorems and `ord L(E^{(h)}) = 1`, `ord L(E^{(hk)}) = 0`. PROVED. -/
theorem centralRankOne_of_kc (Pr : Prints) (B : CalibrationBookProps) {k : ℤ} (hk : k < 0)
    {ℓ : ℕ} {h : ℤ} (G : GenuineKummerData (QuadraticField k) (Ecurve ℓ) h)
    (hsel : KcSelOfLocFinite k G.S (curve ((ℓ : ℚ) * h)))
    (hloc : KcLocOfSel k G.S (curve ((ℓ : ℚ) * h)))
    (h1 : AnalyticRank (Etw ℓ h) 1) (h0 : AnalyticRank (Etw ℓ (h * k)) 0) :
    Module.finrank ℤ_[2] ((compactCentralComplex G).homology 1) = 1 := by
  have : (curve ((ℓ : ℚ) * h)).IsElliptic :=
    curve_isElliptic_of_ne (mul_ne_zero_of_genuineKummerData G)
  exact centralRankOne_of_forward_ne_mw Pr B.milneLocalFiniteness B.milneGlobalFiniteness hk G
    (h2_of_genuine G)
    (kcKummerCoefficientComparisonSigned _ k G.S _ hk G.hSfin (h2_of_genuine G)
      (kcArithSelmerLevel_of k G.S _ hsel hloc)) h1 h0

/-! ### The tied leaf without `rank_one` -/

namespace CalibrationModelUTCore

variable {B : CalibrationBookProps} {ℓ : ℕ} {D : RCData ℓ} {hk : D.kfin < 0} {vL G₀ : ℤ}
  {Fam : Family} {x : Addr Fam.b}

/-- **The tied model from its core and the two named inputs.** Kind: definition (the field
`rank_one` PROVED by `centralRankOne_of_kc`). -/
def toUT (M : CalibrationModelUTCore B D hk vL G₀ Fam x) (Pr : Prints)
    (hsel : KcSelOfLocFinite D.kfin M.G.S (curve ((ℓ : ℚ) * Fam.h x)))
    (hloc : KcLocOfSel D.kfin M.G.S (curve ((ℓ : ℚ) * Fam.h x)))
    (h1 : AnalyticRank (Etw ℓ (Fam.h x)) 1) (h0 : AnalyticRank (Etw ℓ (Fam.h x * D.kfin)) 0) :
    CalibrationModelUT B D hk vL G₀ Fam x :=
  { M with rank_one := centralRankOne_of_kc Pr B hk M.G hsel hloc h1 h0 }

end CalibrationModelUTCore

/-- **The tied leaf without `rank_one`**, for `k < 0`. Kind: definition. -/
def CalibrationInputsUTCore {ℓ : ℕ} (D : RCData ℓ) (hk : D.kfin < 0) : Prop :=
  ∃ B : CalibrationBookProps, ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ Co Ce : ℤ, ∀ F : Family,
    D.FinalFamilyAt Co Ce F → ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
      AnalyticRank (Etw ℓ (F.h x * D.kfin)) 0 → Nonempty (CalibrationModelUTCore B D hk vL G₀ F x)

/-- **The tied leaf from its core and the two named inputs**, for every support and every
central twist. PROVED. -/
theorem calibrationInputsUT_of_core {ℓ : ℕ} {D : RCData ℓ} {hk : D.kfin < 0} (Pr : Prints)
    (hsel : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField D.kfin)))) (t : ℚ),
      KcSelOfLocFinite D.kfin S (curve t))
    (hloc : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField D.kfin)))) (t : ℚ),
      KcLocOfSel D.kfin S (curve t))
    (h : CalibrationInputsUTCore D hk) : CalibrationInputsUT D hk := by
  obtain ⟨B, vL, G₀, hvL, H⟩ := h
  exact ⟨B, vL, G₀, hvL, fun Co Ce F hF x h1 h0 =>
    (H Co Ce F hF x h1 h0).map fun M => M.toUT Pr (hsel _ _) (hloc _ _) h1 h0⟩

/-- **`RCSteps.calibration` from the tied leaf without `rank_one`** ((4.6), tex 3987–4141).
PROVED. -/
theorem calibrationTarget_of_core {ℓ : ℕ} {D : RCData ℓ} (Pr : Prints) (hℓ : 0 < ℓ)
    (hc : CompanionFacts D)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ))
    (hsel : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField D.kfin)))) (t : ℚ),
      KcSelOfLocFinite D.kfin S (curve t))
    (hloc : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField D.kfin)))) (t : ℚ),
      KcLocOfSel D.kfin S (curve t))
    (h : CalibrationInputsUTCore D hc.neg) : CalibrationTarget D :=
  calibrationTarget_of_UT Pr hℓ hc hN (calibrationInputsUT_of_core Pr hsel hloc h)

/-! ### Milne I.3.8 -/

/-- **PRINT (UNREAD) — Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I, Proposition 3.8
(pp. 46–47)**, the good-reduction case: for an abelian variety `A` with good reduction over a
nonarchimedean local field `K`, `H¹(G/I, A(K^un)) = 0`, `G = Gal(Kˢ/K)`, `I` the inertia group.

Stated for an elliptic curve `W` over a number field `K` with good reduction at a finite place `v`,
over `K_v`, in cocycle form: a continuous crossed homomorphism `c : G_{K_v} → W(K̄_v)` inflated from
`G/I` (it vanishes on `I = ker(G → Gal(K_v^un/K_v))`; its values are then `I`-fixed, i.e. in
`W(K_v^un)`) is the coboundary `σ ↦ σP − P` of an `I`-fixed point `P ∈ W(K_v^un)`. -/
def MilneADT_I_3_8_GoodReduction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (W : WeierstrassCurve K) [W.IsElliptic], HasGoodReductionAt W v →
    ∀ c : Gloc K v → PtAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K)),
      Continuous c → (∀ σ τ, c (σ * τ) = c σ + σ • c τ) → (∀ σ, urRes K v σ = 1 → c σ = 0) →
      ∃ P, (∀ ι, urRes K v ι = 1 → ι • P = P) ∧ ∀ σ, c σ = σ • P - P

/-! ### The localized cocycle -/

section Localized

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) {m : ℕ}

/-- **The localization at a place `v` of a `1`-cochain of `G_{K,S}` with values in `E(K_S)[2^m]`**,
read in `E(K̄_v)`: `σ ↦ f(res_v σ)`. At `v ∈ S` its coboundary condition is `KcLocTriv`. -/
def localizedCocycle (v : HeightOneSpectrum (𝓞 K))
    (f : (contCochains ℤ (GKS K S) (Lev K S W m)).X 1) :
    Gloc K v → PtAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K)) :=
  fun σ => compPt W v ((cochainFun f fun _ => locMap K S v σ : Lev K S W m) :
    (W.baseChange (KS K S)).toAffine.Point)

/-- The cocycle identity of a `1`-cocycle of `G_{K,S}`: `f(gh) = f(g) + g f(h)`. PROVED. -/
theorem cochainFun_mul {f : (contCochains ℤ (GKS K S) (Lev K S W m)).X 1}
    (hf : ((contCochains ℤ (GKS K S) (Lev K S W m)).d 1 2).hom f = 0) (g h : GKS K S) :
    cochainFun f (fun _ => g * h) = cochainFun f (fun _ => g) + g • cochainFun f (fun _ => h) := by
  have H := cochainFun_d f ![g, h]
  rw [hf, ZInQ.Contrib.RC53Assist.Finiteness.cochainFun_zero, Fin.sum_univ_two] at H
  have e0 : (fun i : Fin 1 => (![g, h] : Fin 2 → GKS K S) i.succ) = fun _ => h := by
    funext i; fin_cases i; rfl
  have e1 : (Fin.contractNth (0 : Fin 2) (· * ·) (![g, h] : Fin 2 → GKS K S)) = fun _ => g * h := by
    funext i; fin_cases i; rfl
  have e2 : (Fin.contractNth (1 : Fin 2) (· * ·) (![g, h] : Fin 2 → GKS K S)) = fun _ => g := by
    funext i; fin_cases i; rfl
  rw [e0, e1, e2] at H
  simp only [Matrix.cons_val_zero, Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_smul,
    one_smul, Fin.isValue] at H
  norm_num at H
  rw [← sub_eq_zero]
  calc _ = -((g • cochainFun f fun _ => h) + ((-cochainFun f fun _ => g * h) +
        cochainFun f fun _ => g)) := by abel
    _ = 0 := by rw [← H, neg_zero]

/-- A `1`-cocycle vanishes at the identity. PROVED. -/
theorem cochainFun_one {f : (contCochains ℤ (GKS K S) (Lev K S W m)).X 1}
    (hf : ((contCochains ℤ (GKS K S) (Lev K S W m)).d 1 2).hom f = 0) :
    cochainFun f (fun _ => (1 : GKS K S)) = 0 := by
  have H := cochainFun_mul W hf 1 1
  rw [one_mul, one_smul] at H
  exact add_eq_left.mp H.symm

/-- **The localized cocycle is a crossed homomorphism.** PROVED. -/
theorem localizedCocycle_mul (v : HeightOneSpectrum (𝓞 K))
    {f : (contCochains ℤ (GKS K S) (Lev K S W m)).X 1}
    (hf : ((contCochains ℤ (GKS K S) (Lev K S W m)).d 1 2).hom f = 0) (σ τ : Gloc K v) :
    localizedCocycle W v f (σ * τ) = localizedCocycle W v f σ + σ • localizedCocycle W v f τ := by
  unfold localizedCocycle
  rw [map_mul, cochainFun_mul W hf, AddSubgroup.coe_add, map_add, ← compPt_smul]
  rfl

/-- **The localized cocycle is continuous.** PROVED. -/
theorem continuous_localizedCocycle (v : HeightOneSpectrum (𝓞 K))
    (f : (contCochains ℤ (GKS K S) (Lev K S W m)).X 1) :
    Continuous (localizedCocycle W v f) := by
  have h1 : Continuous fun σ : Gloc K v => cochainFun f fun _ => locMap K S v σ :=
    (continuous_cochainFun f).comp (continuous_pi fun _ => (locMap K S v).continuous)
  exact (continuous_of_discreteTopology
    (f := fun y : Lev K S W m => compPt W v (y : (W.baseChange (KS K S)).toAffine.Point))).comp h1

/-- **Outside `S` the localized cocycle vanishes on inertia** (the classes of `G_{K,S}` are
unramified outside `S`). PROVED. -/
theorem localizedCocycle_inertia {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
    {f : (contCochains ℤ (GKS K S) (Lev K S W m)).X 1}
    (hf : ((contCochains ℤ (GKS K S) (Lev K S W m)).d 1 2).hom f = 0) (σ : Gloc K v)
    (hσ : urRes K v σ = 1) : localizedCocycle W v f σ = 0 := by
  unfold localizedCocycle
  rw [locMap_eq_one_of_urRes_eq_one K S v hv σ hσ, cochainFun_one W hf]
  exact map_zero _

/-- **At a place of `S`, `KcLocTriv` is the coboundary condition on the localized cocycle.**
PROVED. -/
theorem kcLocTriv_iff {f : (contCochains ℤ (GKS K S) (Lev K S W m)).X 1} :
    KcLocTriv W f ↔ ∀ v : Places K S, ∃ R, ∀ σ : Gloc K v.1,
      localizedCocycle W v.1 f σ = σ • R - R :=
  Iff.rfl

end Localized

/-! ### `KcSelOfLocFinite` from Milne I.3.8 -/

section Finite

variable (k : ℤ) (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (E : WeierstrassCurve ℚ)

/-- **GLUE — the place of an embedding.** Every embedding `τ : ℚˢ → ℚ_pˢ` determines a place `w`
of `K = ℚ(√k)` above `p` such that the localization at `τ` of the image in `H¹(G_K, E)` of the
inflation of a `1`-cocycle `f` of `G_{K,S}` vanishes as soon as the localized cocycle of `f` at `w`
is a coboundary: the decomposition group at `τ` is the local Galois group at `w` and the
coordinate map at `τ` is the completion at `w` (the comparison of the two local models of
`KcSelOfLocFinite`). Kind: definition (the statement; the named input). -/
def KcPlaceDictionary : Prop :=
  E.IsElliptic → k < 0 → S.Finite →
    (∀ v : HeightOneSpectrum (𝓞 (QuadraticField k)), (2 : 𝓞 (QuadraticField k)) ∈ v.asIdeal →
      v ∈ S) →
    (∀ n : ℕ, FullTorsion (QuadraticField k) S (E.baseChange (QuadraticField k)) (2 ^ n)) →
    ∀ (m : ℕ) (f : (contCochains ℤ (GKS (QuadraticField k) S)
        (Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m)).X 1)
      (hf : ((contCochains ℤ (GKS (QuadraticField k) S)
        (Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m)).d 1 2).hom f = 0)
      (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)),
      ∃ w : HeightOneSpectrum (𝓞 (QuadraticField k)),
        ((p : ℕ) : 𝓞 (QuadraticField k)) ∈ w.asIdeal ∧
        ((∃ R, ∀ σ : Gloc (QuadraticField k) w,
            localizedCocycle (E.baseChange (QuadraticField k)) w f σ = σ • R - R) →
          locK (sqrtK k) τ E (levelIncl (sqrtK k) E m
            (kerToH1 (k := ℤ) ⟨((ZInQ.Manuscript.RC.kcInfl k S E m).f 1).hom f,
              ZInQ.Manuscript.RC.kcInfl_mem_ker k S E hf⟩)) = 0)

/-- **`KcSelOfLocFinite` from Milne I.3.8**, the place dictionary and good reduction outside `S`.
At the place `w` of `τ`: if `w ∈ S`, the localized cocycle is a coboundary by `KcLocTriv`; if
`w ∉ S`, it is a continuous crossed homomorphism vanishing on inertia, hence a coboundary by the
print. PROVED. -/
theorem kcSelOfLocFinite_of_print (P : MilneADT_I_3_8_GoodReduction)
    (hD : KcPlaceDictionary k S E)
    (hGood : ∀ w ∉ S, HasGoodReductionAt (E.baseChange (QuadraticField k)) w) :
    KcSelOfLocFinite k S E := by
  intro hE hk hS h2 hF m f hf hloc p τ
  obtain ⟨w, -, himp⟩ := hD hE hk hS h2 hF m f hf p τ
  apply himp
  by_cases hw : w ∈ S
  · exact hloc ⟨w, hw⟩
  · obtain ⟨R, -, hR⟩ := P (QuadraticField k) w (E.baseChange (QuadraticField k)) (hGood w hw)
      (localizedCocycle (E.baseChange (QuadraticField k)) w f)
      (continuous_localizedCocycle _ w f) (localizedCocycle_mul _ w hf)
      (localizedCocycle_inertia _ hw hf)
    exact ⟨R, hR⟩

end Finite

/-! ### Good reduction outside the support -/

/-- **The central twist has good reduction outside the support of the genuine Kummer data**, when
the support contains the places above `3hℓ`: `E_{ℓh} = y² = x(x − hℓ)(x + 3hℓ)` over `K`. PROVED. -/
theorem goodReduction_outside_support {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {h : ℤ}
    (G : GenuineKummerData K (Ecurve ℓ) h)
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), ((3 * h * ℓ : ℤ) : 𝓞 K) ∈ v.asIdeal → v ∈ G.S) :
    ∀ w ∉ G.S, HasGoodReductionAt ((curve ((ℓ : ℚ) * h)).baseChange K) w := by
  intro w hw
  rw [← centralCurve_eq_curve_mul G, centralCurve_eq_curveEll G]
  have e : ((3 * h * ℓ : ℤ) : 𝓞 K) = 3 * ((h * ℓ : ℤ) : 𝓞 K) := by push_cast; ring
  have hnot : ((h * ℓ : ℤ) : 𝓞 K) ∉ w.asIdeal := fun hm =>
    hw (hS w (by rw [e]; exact w.asIdeal.mul_mem_left _ hm))
  have h3 : (3 : 𝓞 K) ∉ w.asIdeal := fun hm =>
    hw (hS w (by rw [e]; exact w.asIdeal.mul_mem_right _ hm))
  have h2 : (2 : 𝓞 K) ∉ w.asIdeal := fun hm => hw (h2_of_genuine G w hm)
  have hval : w.valuation K (algebraMap (𝓞 K) K ((h * ℓ : ℤ) : 𝓞 K)) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem w).mpr hnot
  have e2 : algebraMap (𝓞 K) K ((h * ℓ : ℤ) : 𝓞 K) = (h : K) * ℓ := by push_cast; simp
  rw [e2] at hval
  exact hasGoodReductionAt_curveEll w hval h2 h3

/-! ### `KcLocOfSel` from a reading of Milne I.6.5 -/

section Sel

variable (k : ℤ) (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (E : WeierstrassCurve ℚ)

/-- **READING (UNREAD) — Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I, Proposition 6.5
(p. 75; proof p. 76)**, at fixed level: for `S` finite containing the places above `2` and with
`E[2^∞] ⊂ E(K_S)` (so containing the places of bad reduction), every class of `Sel_{2^m}(E/K)` is
the inflation of a `1`-cocycle of `G_{K,S}` with values in `E(K_S)[2^m]`. The printed proposition
concerns the primary-limit module; the fixed-level form is a reading of its proof. Kind:
definition (the statement). -/
def MilneADT_I_6_5_FixedLevelReading : Prop :=
  E.IsElliptic → k < 0 → S.Finite →
    (∀ v : HeightOneSpectrum (𝓞 (QuadraticField k)), (2 : 𝓞 (QuadraticField k)) ∈ v.asIdeal →
      v ∈ S) →
    (∀ n : ℕ, FullTorsion (QuadraticField k) S (E.baseChange (QuadraticField k)) (2 ^ n)) →
    ∀ (m : ℕ) (c : TauCeti.ContCohomology.H1 (galK (sqrtK k)) (E.TorsionCoeff (2 ^ m))),
      c ∈ selmerLevelK (sqrtK k) E m →
      ∃ (f : (contCochains ℤ (GKS (QuadraticField k) S)
          (Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m)).X 1)
        (hf : ((contCochains ℤ (GKS (QuadraticField k) S)
          (Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m)).d 1 2).hom f = 0),
        kerToH1 (k := ℤ) ⟨((ZInQ.Manuscript.RC.kcInfl k S E m).f 1).hom f,
          ZInQ.Manuscript.RC.kcInfl_mem_ker k S E hf⟩ = c

/-- **GLUE — an embedding above each place of `S`.** Every place `v ∈ S` has an embedding
`τ : ℚˢ → ℚ_pˢ` above it such that, if the localization at `τ` of the image in `H¹(G_K, E)` of the
inflation of a `1`-cocycle `f` of `G_{K,S}` vanishes, the localized cocycle of `f` at `v` is a
coboundary (the converse comparison of the two local models). Kind: definition (the statement;
the named input). -/
def KcPlaceDictionaryS : Prop :=
  E.IsElliptic → k < 0 → S.Finite →
    (∀ v : HeightOneSpectrum (𝓞 (QuadraticField k)), (2 : 𝓞 (QuadraticField k)) ∈ v.asIdeal →
      v ∈ S) →
    (∀ n : ℕ, FullTorsion (QuadraticField k) S (E.baseChange (QuadraticField k)) (2 ^ n)) →
    ∀ (m : ℕ) (f : (contCochains ℤ (GKS (QuadraticField k) S)
        (Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m)).X 1)
      (hf : ((contCochains ℤ (GKS (QuadraticField k) S)
        (Lev (QuadraticField k) S (E.baseChange (QuadraticField k)) m)).d 1 2).hom f = 0)
      (v : Places (QuadraticField k) S),
      ∃ (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)),
        ((p : ℕ) : 𝓞 (QuadraticField k)) ∈ v.1.asIdeal ∧
        (locK (sqrtK k) τ E (levelIncl (sqrtK k) E m
            (kerToH1 (k := ℤ) ⟨((ZInQ.Manuscript.RC.kcInfl k S E m).f 1).hom f,
              ZInQ.Manuscript.RC.kcInfl_mem_ker k S E hf⟩)) = 0 →
          ∃ R, ∀ σ : Gloc (QuadraticField k) v.1,
            localizedCocycle (E.baseChange (QuadraticField k)) v.1 f σ = σ • R - R)

/-- **`KcLocOfSel` from the reading of Milne I.6.5 and the dictionary at `S`.** A Selmer class is
inflated from a cocycle `f` of `G_{K,S}` (the reading); its image in `H¹(G_K, E)` lies in `Ш`, so
its localization vanishes at every embedding, and the dictionary makes `f` locally trivial at
every place of `S`. PROVED. -/
theorem kcLocOfSel_of_reading (hR : MilneADT_I_6_5_FixedLevelReading k S E)
    (hD : KcPlaceDictionaryS k S E) : KcLocOfSel k S E := by
  intro hE hk hS h2 hF m c hc
  obtain ⟨f, hf, hfc⟩ := hR hE hk hS h2 hF m c hc
  refine ⟨f, hf, fun v => ?_, hfc⟩
  obtain ⟨p, τ, -, himp⟩ := hD hE hk hS h2 hF m f hf v
  apply himp
  rw [hfc]
  exact ((mem_shaK (r := sqrtK k)).1 hc).1 p τ

end Sel

/-! ### Rank one from the printed leaves -/

/-- **Rank one at an address from Milne I.3.8, the reading of Milne I.6.5 and the two place
dictionaries** (tex 4005–4021), with the forward theorems and the analytic ranks. PROVED. -/
theorem centralRankOne_of_prints (Pr : Prints) (B : CalibrationBookProps) {k : ℤ} (hk : k < 0)
    {ℓ : ℕ} {h : ℤ} (G : GenuineKummerData (QuadraticField k) (Ecurve ℓ) h)
    (hS : ∀ v : HeightOneSpectrum (𝓞 (QuadraticField k)),
      ((3 * h * ℓ : ℤ) : 𝓞 (QuadraticField k)) ∈ v.asIdeal → v ∈ G.S)
    (P : MilneADT_I_3_8_GoodReduction)
    (hD : KcPlaceDictionary k G.S (curve ((ℓ : ℚ) * h)))
    (hR : MilneADT_I_6_5_FixedLevelReading k G.S (curve ((ℓ : ℚ) * h)))
    (hDS : KcPlaceDictionaryS k G.S (curve ((ℓ : ℚ) * h)))
    (h1 : AnalyticRank (Etw ℓ h) 1) (h0 : AnalyticRank (Etw ℓ (h * k)) 0) :
    Module.finrank ℤ_[2] ((compactCentralComplex G).homology 1) = 1 :=
  centralRankOne_of_kc Pr B hk G
    (kcSelOfLocFinite_of_print k G.S _ P hD (goodReduction_outside_support G hS))
    (kcLocOfSel_of_reading k G.S _ hR hDS) h1 h0

end ZInQ.Manuscript.RC.CalibrationLeaf

import ZInQKernel.Contrib.OneProof.MsAppELengths.CentralSequences
import ZInQKernel.Contrib.OneProof.MsAppELengths.CentralArithmetic

/-!
# Proposition `ex:app-central-calibration`: (E.6)–(E.8) on the genuine central objects

Manuscript App. E, tex 7614–7779. This file assembles the length identities proved in
`CentralSequences.lean` with the arithmetic of `CentralArithmetic.lean`.

## Leaves (named `Prop`s, inputs of the headline theorems)

* `GlobalH1TorsionLength` — `ℓ (H¹(ℚ_S, T))_tors = g` (used at tex 7648–7651: the torsion of
  global `H¹` is `H⁰(ℚ, D) = E^h(ℚ)[2^∞]`).
* `WedgeDeterminantContribution` — (E.4)/(E.4a) specialized at the centre: the wedge adds
  `a_s + 1 + v_free(z) − m` and the inverse determinant adds `p₀ − ℓH²(C_h⁺)`
  (tex 7656–7658, 7746–7748).
* `ExpStarValuation` — `v₂ exp* z = v_free(z) + i + e₂` (tex 7751).
* `KatoK3Estimate` — (K3) for the retained class:
  `v₂ exp* z = v₂L_*(h) + Σ_{q unused} v₂#E^h(𝔽_q) + ε_rec`, `|ε_rec| ≤ C_E` (tex 7755–7763).
* `UnusedGoodLocal` — `g_q = v₂#E^h(𝔽_q)` at unused good primes (tex 7764).
* `ActiveGoodLocal` — `g_v = 2` at active good primes (`E^h[2^∞]^{I_v} = E[2]`, tex 7765–7767).
* the fixed bounds for the remaining local types (tex 7767–7768) are explicit hypotheses
  `g ≤ G`, `r₁ ≤ R₁`, `|e₂| ≤ B₂`, `Σ_{Rm} g_v ≤ B`, `|#Act − ω(h)| ≤ W`; `g ≤ g₂` is PROVED
  (`gG_le_gv_two`, "global torsion by its injection at two").
* the sequence data `SelConeData`, `PosConeOne`, `PosConeTwo`, `LocalDualityLimit` and the
  finiteness of `E^h(ℚ_v)[2^∞]` (see `CentralSequences.lean`).

## Headline theorems

* `e6_int` — (E.6): `ℓH²_glob = s − i + Σ_v g_v + r₂ − g`, `s = ℓH²(C_Sel)`;
* `coker_int` — `ℓ coker(H¹_glob → H¹_ℝ) = r₁ − g + k − m`, and `k_int` — `k = p₀ + a_s`;
* `e7_genuine` — (E.7):
  `v₂u(0) = v₂exp* z − s − Σ_v g_v + 2g + 1 − r₁ − e₂`, through the substitution
  `v₂u(0) = 1 + v_free(z) + i − s − Σ_v g_v + 2g − r₁` (`substitution_genuine`);
* `central_calibration` — (E.8): `v₂u(0) = v₂L_*(h) − 2ω(h) − s + ε_h`, `|ε_h| ≤ C_loc`.
-/

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve Module
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.AppEK1

/-! ### `ℕ∞` bookkeeping -/

theorem enat_five {i H g s gs r : ℕ∞} (h : i + H + g = s + (gs + r)) (hs : s ≠ ⊤)
    (hgs : gs ≠ ⊤) (hr : r ≠ ⊤) :
    i ≠ ⊤ ∧ H ≠ ⊤ ∧ g ≠ ⊤ ∧
      (H.toNat : ℤ) = s.toNat - i.toNat + gs.toNat + r.toNat - g.toNat := by
  have hR : s + (gs + r) ≠ ⊤ := WithTop.add_ne_top.mpr ⟨hs, WithTop.add_ne_top.mpr ⟨hgs, hr⟩⟩
  rw [← h] at hR
  obtain ⟨hiH, hg⟩ := WithTop.add_ne_top.mp hR
  obtain ⟨hi, hH⟩ := WithTop.add_ne_top.mp hiH
  refine ⟨hi, hH, hg, ?_⟩
  lift i to ℕ using hi
  lift H to ℕ using hH
  lift g to ℕ using hg
  lift s to ℕ using hs
  lift gs to ℕ using hgs
  lift r to ℕ using hr
  norm_cast at h
  simp only [ENat.toNat_natCast]
  omega

theorem enat_coker {c gT m r k : ℕ∞} (h : c + gT + m = r + k) (hr : r ≠ ⊤) (hk : k ≠ ⊤) :
    c ≠ ⊤ ∧ gT ≠ ⊤ ∧ m ≠ ⊤ ∧
      (c.toNat : ℤ) = r.toNat - gT.toNat + k.toNat - m.toNat := by
  have hR : r + k ≠ ⊤ := WithTop.add_ne_top.mpr ⟨hr, hk⟩
  rw [← h] at hR
  obtain ⟨hcg, hm⟩ := WithTop.add_ne_top.mp hR
  obtain ⟨hc, hg⟩ := WithTop.add_ne_top.mp hcg
  refine ⟨hc, hg, hm, ?_⟩
  lift c to ℕ using hc
  lift gT to ℕ using hg
  lift m to ℕ using hm
  lift r to ℕ using hr
  lift k to ℕ using hk
  norm_cast at h
  simp only [ENat.toNat_natCast]
  omega

theorem enat_four {c H Hp r : ℕ∞} (h : c + H = Hp + r) (hc : c ≠ ⊤) (hH : H ≠ ⊤)
    (hr : r ≠ ⊤) : Hp ≠ ⊤ ∧ (c.toNat : ℤ) + H.toNat = Hp.toNat + r.toNat := by
  have hR : c + H ≠ ⊤ := WithTop.add_ne_top.mpr ⟨hc, hH⟩
  rw [h] at hR
  have hp := (WithTop.add_ne_top.mp hR).1
  refine ⟨hp, ?_⟩
  lift c to ℕ using hc
  lift H to ℕ using hH
  lift Hp to ℕ using hp
  lift r to ℕ using hr
  norm_cast at h
  simp only [ENat.toNat_natCast]
  omega

theorem enat_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) (hf : ∀ v ∈ s, f v ≠ ⊤) :
    (∑ v ∈ s, f v) ≠ ⊤ ∧ (∑ v ∈ s, f v).toNat = ∑ v ∈ s, (f v).toNat := by
  have h : ∑ v ∈ s, f v = ((∑ v ∈ s, (f v).toNat : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun v hv => (ENat.natCast_toNat (hf v hv)).symm
  rw [h]
  exact ⟨ENat.natCast_ne_top _, ENat.toNat_natCast _⟩

theorem length_ne_top_of_finite (A : Type) [AddCommGroup A] [Finite A] : length ℤ A ≠ ⊤ := by
  rw [length_eq_primeFactors]
  exact ENat.natCast_ne_top _

/-! ### The leaves -/

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **The torsion of global `H¹`** (tex 7648–7651): `ℓ (H¹(ℚ_S, T))_tors = g`, the torsion of
`H¹(ℚ_S, T)` being `H⁰(ℚ, D) = E^h(ℚ)[2^∞]`. -/
def GlobalH1TorsionLength : Prop := gTors E fam hN x = gG E fam hN x

/-- **`g ≤ g₂`**: global torsion injects into the torsion at two. PROVED. -/
theorem gG_le_gv_two : gG E fam hN x ≤ gv E fam hN x placeTwo :=
  length_le_of_injective (resD E fam hN x placeTwo).toIntLinearMap
    (resD_injective E fam hN x placeTwo)

variable {E fam hN x}

/-- **The wedge and inverse-determinant contributions** of (E.4)/(E.4a) at the centre
(tex 7656–7658, 7746–7748): `v₂u(0) = (a_s + 1 + v_free(z) − m) + (p₀ − ℓH²(C_h⁺))`, for the
real line `a` of the positive cone `P`. -/
def WedgeDeterminantContribution (P : PosConeOne E fam hN x) (vu vfree : ℤ) : Prop :=
  vu = ((aSat P).toNat + 1 + vfree - (mK E fam hN x).toNat) +
    ((p₀ E fam hN x).toNat - (lenH2pos E fam hN x).toNat)

/-- **`v₂ exp* z = v_free(z) + i + e₂`** (tex 7751), `e₂` the valuation of `exp*` on a generator
of `L₂`. -/
def ExpStarValuation [E.IsElliptic] {τ : LocType2} (ι : CentralComparison E fam hN x τ)
    (vexp vfree e₂ : ℤ) : Prop :=
  vexp = vfree + (iJ ι).toNat + e₂

/-- **(K3) for the retained class** (tex 7755–7763):
`v₂ exp* z = v₂L_*(h) + Σ_{q ∈ U} v₂#E^h(𝔽_q) + ε_rec`, `|ε_rec| ≤ C_E`. -/
def KatoK3Estimate {ι' : Type*} (U : Finset ι') (vE : ι' → ℤ) (vexp vL εrec CE : ℤ) : Prop :=
  vexp = vL + U.sum vE + εrec ∧ |εrec| ≤ CE

variable (E fam hN x) in
/-- **Unused good primes** (tex 7764): `g_q = v₂#E^h(𝔽_q)`. -/
def UnusedGoodLocal (U : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (vE : HeightOneSpectrum (𝓞 ℚ) → ℤ) : Prop :=
  ∀ q ∈ U, ((gv E fam hN x q).toNat : ℤ) = vE q

variable (E fam hN x) in
/-- **Active good primes** (tex 7765–7767): `g_v = 2`, since `E^h[2^∞]^{I_v} = E[2]`. -/
def ActiveGoodLocal (Act : Finset (HeightOneSpectrum (𝓞 ℚ))) : Prop :=
  ∀ v ∈ Act, ((gv E fam hN x v).toNat : ℤ) = 2

/-! ### (E.6) and the cokernel formula in integers -/

variable [E.IsElliptic] {τ : LocType2} {ι : CentralComparison E fam hN x τ}
  {Sf : Finset (HeightOneSpectrum (𝓞 ℚ))} {h2 : placeTwo ∈ Sf}

/-- **(E.6)** (tex 7634–7636): `ℓH²_glob = s − i + Σ_{v∈S_f} g_v + r₂ − g`, with
`s = ℓH²(C_Sel)`. PROVED from the cone sequence and local duality. -/
theorem e6_int (D : SelConeData ι Sf h2)
    (hLD : ∀ v ∈ Sf, LocalDualityLimit E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v))
    (hs : length ℤ D.X ≠ ⊤) (hr2 : rR E fam hN x 2 ≠ ⊤) :
    ((lenH2glob E fam hN x).toNat : ℤ) =
      (length ℤ D.X).toNat - (iJ ι).toNat + ∑ v ∈ Sf, ((gv E fam hN x v).toNat : ℤ) +
        (rR E fam hN x 2).toNat - (gG E fam hN x).toNat := by
  have hgv : ∀ v ∈ Sf, gv E fam hN x v ≠ ⊤ := fun v hv => by
    have := hfin v hv
    exact length_ne_top_of_finite _
  obtain ⟨hsum, hsumNat⟩ := enat_sum Sf (gv E fam hN x) hgv
  obtain ⟨-, -, -, h⟩ := enat_five (e6_enat D hLD hfin) hs hsum hr2
  rw [h, hsumNat]
  push_cast
  ring

omit [E.IsElliptic] in
/-- `k ≤ ℓ(H¹_glob)_tors`. PROVED. -/
theorem kK_le_gTors : kK E fam hN x ≤ gTors E fam hN x := by
  have h := length_le_of_injective (R := ℤ)
    (Submodule.inclusion (inf_le_right : Kker E fam hN x ⊓
      Submodule.torsion ℤ (HGlob E fam hN x 1) ≤ Submodule.torsion ℤ (HGlob E fam hN x 1)))
    (Submodule.inclusion_injective _)
  convert h using 2

omit [E.IsElliptic] in
/-- **The cokernel formula** (tex 7648–7651, 7743–7745):
`ℓ coker(H¹_glob → H¹_ℝ) = r₁ − g + k − m`. PROVED from `GlobalH1TorsionLength`. -/
theorem coker_int (hT : GlobalH1TorsionLength E fam hN x)
    (hfin2 : Finite (H0Dloc E fam hN x placeTwo)) (hr1 : rR E fam hN x 1 ≠ ⊤) :
    kK E fam hN x ≠ ⊤ ∧ length ℤ (cokerR E fam hN x) ≠ ⊤ ∧ mK E fam hN x ≠ ⊤ ∧
      ((length ℤ (cokerR E fam hN x)).toNat : ℤ) =
        (rR E fam hN x 1).toNat - (gG E fam hN x).toNat + (kK E fam hN x).toNat -
          (mK E fam hN x).toNat := by
  have hg : gG E fam hN x ≠ ⊤ := length_ne_top_of_finite _
  have hk : kK E fam hN x ≠ ⊤ := ne_top_of_le_ne_top (hT ▸ hg) kK_le_gTors
  obtain ⟨hc, -, hm, h⟩ := enat_coker (coker_enat E fam hN x) hr1 hk
  refine ⟨hk, hc, hm, ?_⟩
  rw [h, hT]

omit [E.IsElliptic] in
/-- **`k = p₀ + a_s`** in integers. PROVED. -/
theorem k_int (P : PosConeOne E fam hN x) (hk : kK E fam hN x ≠ ⊤) :
    ((kK E fam hN x).toNat : ℤ) = (p₀ E fam hN x).toNat + (aSat P).toNat := by
  have h := k_eq P
  rw [h] at hk ⊢
  obtain ⟨h1, h2⟩ := WithTop.add_ne_top.mp hk
  rw [ENat.toNat_add h1 h2]
  push_cast
  rfl

/-! ### (E.7) -/

/-- **The substitution** (tex 7656–7660, 7746–7750) on the genuine objects:
`v₂u(0) = 1 + v_free(z) + i − s − Σ_v g_v + 2g − r₁`; `m` and `a_s` cancel. PROVED from the
sequences and `WedgeDeterminantContribution`. -/
theorem substitution_genuine (D : SelConeData ι Sf h2) (P₁ : PosConeOne E fam hN x)
    (P₂ : PosConeTwo E fam hN x)
    (hLD : ∀ v ∈ Sf, LocalDualityLimit E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v))
    (hs : length ℤ D.X ≠ ⊤) (hr1 : rR E fam hN x 1 ≠ ⊤) (hr2 : rR E fam hN x 2 ≠ ⊤)
    (hT : GlobalH1TorsionLength E fam hN x) {vu vfree : ℤ}
    (hW : WedgeDeterminantContribution P₁ vu vfree) :
    vu = 1 + vfree + (iJ ι).toNat - (length ℤ D.X).toNat -
      ∑ v ∈ Sf, ((gv E fam hN x v).toNat : ℤ) + 2 * (gG E fam hN x).toNat -
        (rR E fam hN x 1).toNat := by
  have hfin2 : Finite (H0Dloc E fam hN x placeTwo) := hfin _ h2
  have hE6 := e6_int D hLD hfin hs hr2
  obtain ⟨hk, hc, -, hcok⟩ := coker_int hT hfin2 hr1
  have hkp := k_int P₁ hk
  have hgv : ∀ v ∈ Sf, gv E fam hN x v ≠ ⊤ := fun v hv => by
    have := hfin v hv
    exact length_ne_top_of_finite _
  obtain ⟨hsum, -⟩ := enat_sum Sf (gv E fam hN x) hgv
  obtain ⟨-, hH, -, -⟩ := enat_five (e6_enat D hLD hfin) hs hsum hr2
  obtain ⟨-, hpos⟩ := enat_four (pos_four D P₂) hc hH hr2
  exact central_substitution hE6 hcok hkp (by linarith [hpos]) hW

/-- **(E.7)** (tex 7660–7665, 7751): `v₂u(0) = v₂exp* z − s − Σ_v g_v + 2g + 1 − r₁ − e₂`.
PROVED from the sequences, `WedgeDeterminantContribution` and `ExpStarValuation`. -/
theorem e7_genuine (D : SelConeData ι Sf h2) (P₁ : PosConeOne E fam hN x)
    (P₂ : PosConeTwo E fam hN x)
    (hLD : ∀ v ∈ Sf, LocalDualityLimit E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v))
    (hs : length ℤ D.X ≠ ⊤) (hr1 : rR E fam hN x 1 ≠ ⊤) (hr2 : rR E fam hN x 2 ≠ ⊤)
    (hT : GlobalH1TorsionLength E fam hN x) {vu vfree vexp e₂ : ℤ}
    (hW : WedgeDeterminantContribution P₁ vu vfree) (hX : ExpStarValuation ι vexp vfree e₂) :
    vu = vexp - (length ℤ D.X).toNat - ∑ v ∈ Sf, ((gv E fam hN x v).toNat : ℤ) +
      2 * (gG E fam hN x).toNat + 1 - (rR E fam hN x 1).toNat - e₂ :=
  e7 (substitution_genuine D P₁ P₂ hLD hfin hs hr1 hr2 hT hW) hX

/-! ### (E.8) -/

open scoped Classical in
/-- **Proposition `ex:app-central-calibration`, (E.8)** (tex 7755–7776), on the genuine central
objects. `S_f = U ∪ Act ∪ Rm` (unused good, active good, remaining fixed local types).
`s = ℓH²(C_Sel)`. Then
`v₂u(0) = v₂L_*(h) − 2ω(h) − s + ε_h` with
`ε_h = ε_rec + 1 + 2g − r₁ − e₂ − Σ_{Rm} g_v + 2(ω(h) − #Act)` and
`|ε_h| ≤ C_E + 1 + 2G + R₁ + B₂ + B + 2W`.
Kind: arithmetic assembly (an integer identity, PROVED): `vu`, `vexp`, `vL`, `e₂` and `ω`
are free integers, fixed only by the `Prop` leaves `WedgeDeterminantContribution`,
`ExpStarValuation`, `KatoK3Estimate` and the bounds. -/
theorem central_calibration (D : SelConeData ι Sf h2) (P₁ : PosConeOne E fam hN x)
    (P₂ : PosConeTwo E fam hN x)
    (hLD : ∀ v ∈ Sf, LocalDualityLimit E fam hN x v)
    (hfin : ∀ v ∈ Sf, Finite (H0Dloc E fam hN x v))
    (hs : length ℤ D.X ≠ ⊤) (hr1 : rR E fam hN x 1 ≠ ⊤) (hr2 : rR E fam hN x 2 ≠ ⊤)
    (hT : GlobalH1TorsionLength E fam hN x)
    (U Act Rm : Finset (HeightOneSpectrum (𝓞 ℚ))) (hpart : Sf = U ∪ Act ∪ Rm)
    (hUA : Disjoint U Act) (hUR : Disjoint U Rm) (hAR : Disjoint Act Rm)
    (vE : HeightOneSpectrum (𝓞 ℚ) → ℤ) {vu vfree vexp e₂ vL εrec ω CE G R₁ B₂ B W : ℤ}
    (hW : WedgeDeterminantContribution P₁ vu vfree) (hX : ExpStarValuation ι vexp vfree e₂)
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
  e8 Sf U Act Rm hpart hUA hUR hAR (fun v => ((gv E fam hN x v).toNat : ℤ)) vE
    (e7_genuine D P₁ P₂ hLD hfin hs hr1 hr2 hT hW hX) hK3.1 hK3.2 hU hAct
    ⟨Nat.cast_nonneg _, hG⟩ ⟨Nat.cast_nonneg _, hR⟩ hB₂
    ⟨Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _, hB⟩ hω

end ZInQ.Manuscript.MsAppELengths

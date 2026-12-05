import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StartShapeSelmer

/-!
# Counts for residual Selmer complexes with Kummer, full and zero old conditions

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-residual-bound` (tex 4453–4648), the cone
(4.3) and its counts (tex 4519–4575), and the orthogonal conditions of the start pin
(tex 2810–2813, 3705–3711, 3837–3848).

The tree's `StartShape.residualSel_counts` gives Euler characteristic zero and
`2 · #{full places} ≤ h¹ − h⁰ + 2` for the residual Selmer complex of
`actualSelData hS W (j + 1) α c` whose old conditions are Kummer on a set `Kum` and full
elsewhere. The orthogonal complex `C_{∅^⊥}` of the start pin has the zero condition instead of the
full one off `Kum`. Here, for old conditions that are Kummer on `Kum`, zero on `Zer` and full on
the rest of `S₀` (unramified at the new places of `S`):

* `ses_h1_sub_h0_low`, **`selCx_h1_sub_h0_low`** (PROVED): along the cone sequence,
  `h¹ − h⁰ ≥ h⁰(L) − h⁰(G) − h⁰(U)`;
* `condRk_zero` (PROVED): the zero condition has no residual cohomology (a Kummer condition has
  `u⁰ ≤ 2`: `dKummer_u0_le` in `SPW.ModelsDT`, an input `hku0` here);
* **`residualSel_counts_KZ`** (PROVED from the named prints and the Kummer-place inputs):
  `h⁰ + h² = h¹ + h³` and `2 · #{zero places} ≤ h¹ − h⁰ + 2`.

Everything is generic in the character `α` and the support pair `S₀ ⊆ S`. Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open CategoryTheory IsLocalRing NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  gcxBaseChange)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt MilneADT_I_2_8 MilneADT_I_2_3_trivial)

/-! ### The lower bound along the cone sequence -/

section SES

variable {R : Type} [Field R] {S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ)}
  (hS : S.ShortExact)

include hS in
/-- **`h¹(X₂) − h⁰(X₂) ≥ h¹(X₁) − h⁰(X₃)`** along a short exact sequence with `H⁰(X₁) = 0`.
Kind: PROVED. -/
theorem ses_h1_sub_h0_low (h₁ : ∀ i, Module.Finite R (S.X₁.homology i))
    (h₂ : ∀ i, Module.Finite R (S.X₂.homology i)) (h₃ : ∀ i, Module.Finite R (S.X₃.homology i))
    (hlo : Subsingleton (S.X₁.homology 0)) :
    (Module.finrank R (S.X₁.homology 1) : ℤ) - Module.finrank R (S.X₃.homology 0) ≤
      (Module.finrank R (S.X₂.homology 1) : ℤ) - Module.finrank R (S.X₂.homology 0) := by
  have r0 : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  have r1 : (ComplexShape.up ℤ).Rel 0 1 := by simp
  have m0 := ses_middle hS 0
  have m1 := ses_middle hS 1
  have l0 := ses_left hS (-1) 0 r0
  have l1 := ses_left hS 0 1 r1
  have t0 := ses_right hS 0 1 r1
  have z : Module.finrank R (S.X₁.homology 0) = 0 := Module.finrank_zero_of_subsingleton
  omega

end SES

section SelField

variable {R : Type} [Field R] {D : SelData R}

/-- **The lower count of the Selmer complex**: `h¹ − h⁰ ≥ h⁰(L) − h⁰(G) − h⁰(U)`.
Kind: PROVED. -/
theorem selCx_h1_sub_h0_low (h : SelCountHyp D) :
    (Module.finrank R (D.L.toCC.homology 0) : ℤ) - Module.finrank R (D.G.toCC.homology 0) -
        Module.finrank R (D.U.toCC.homology 0) ≤
      (Module.finrank R ((selCx D).toCC.homology 1) : ℤ) -
        Module.finrank R ((selCx D).toCC.homology 0) := by
  have hS := coneSES_shortExact (selMap D)
  have hlo : Subsingleton ((coneSES (selMap D)).X₁.homology 0) := by
    exact subsingleton_shift 0 (-1) (by norm_num) h.L_neg
  have e := ses_h1_sub_h0_low hS h.finShift h.finCone h.finProd hlo
  change (Module.finrank R ((shiftDown D.L).toCC.homology 1) : ℤ) -
      Module.finrank R ((prodCx D.G D.U).toCC.homology 0) ≤
    (Module.finrank R ((coneCx (selMap D)).toCC.homology 1) : ℤ) -
      Module.finrank R ((coneCx (selMap D)).toCC.homology 0) at e
  have := h.finG 0
  have := h.finU 0
  rw [(selAssocHomology D 0).finrank_eq, (selAssocHomology D 1).finrank_eq,
    finrank_shift 1 0 (by norm_num), finrank_prodCx_homology] at e
  push_cast at e
  linarith

end SelField

/-! ### The per-place inputs -/

section General

open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts

attribute [local instance] acoefTop acoefTop_discrete

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (W : WeierstrassCurve K) [W.IsElliptic]
  (j : ℕ) (α : GKS K S₀ →* (Acoef (j + 1))ˣ) [IsOpenKer α]
  (c : ∀ v : Places K S, v.1 ∈ S₀ → CondAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)

/-- **The zero condition has no residual cohomology.** Kind: PROVED. -/
theorem condRk_zero (v : Places K S) (hv : v.1 ∈ S₀)
    (hU : (c v hv).U = (zeroAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v).U) (n : ℤ) :
    condRk hS W j α c v n = 0 := by
  unfold condRk
  rw [actualConditions_U_old hS W j α c v hv, hU]
  unfold resRank
  change Module.finrank (ResidueField (Acoef (j + 1)))
    ((gcxBaseChange (ResidueField (Acoef (j + 1)))
      (ZInQ.Manuscript.RC.SelmerComplex.zeroCx (Acoef (j + 1)))).toCC.homology n) = 0
  have := baseChange_homology_subsingleton_of_term (ResidueField (Acoef (j + 1)))
    (ZInQ.Manuscript.RC.SelmerComplex.zeroCx (Acoef (j + 1))) n
    (inferInstanceAs (Subsingleton PUnit))
  exact Module.finrank_zero_of_subsingleton

/-- The zero condition has finite residual cohomology. Kind: PROVED. -/
theorem condRk_zero_finite (v : Places K S) (hv : v.1 ∈ S₀)
    (hU : (c v hv).U = (zeroAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v).U) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) ((gcxBaseChange (ResidueField (Acoef (j + 1)))
      ((actualConditions hS W (j + 1) α c).U v)).toCC.homology n) := by
  rw [actualConditions_U_old hS W j α c v hv, hU]
  change Module.Finite (ResidueField (Acoef (j + 1)))
    ((gcxBaseChange (ResidueField (Acoef (j + 1)))
      (ZInQ.Manuscript.RC.SelmerComplex.zeroCx (Acoef (j + 1)))).toCC.homology n)
  have := baseChange_homology_subsingleton_of_term (ResidueField (Acoef (j + 1)))
    (ZInQ.Manuscript.RC.SelmerComplex.zeroCx (Acoef (j + 1))) n
    (inferInstanceAs (Subsingleton PUnit))
  exact Module.Finite.of_finite

open scoped Classical in
/-- **The per-place identities with zero conditions** (tex 4544–4573): `χ(U_v) − χ(K_v) = d_v`,
`u⁻¹ = 0`, `l⁰ = 2`, and `u⁰ ≤ 2`, with `u⁰ = 0` at the zero places. Kind: PROVED. -/
theorem condRk_place_KZ (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S₀)
    (Kum Zer : Set (HeightOneSpectrum (𝓞 K)))
    (hKum2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ Kum)
    (hKZ : ∀ v, v ∈ Kum → v ∉ Zer)
    (hzero : ∀ v hv, v.1 ∈ Zer →
      (c v hv).U = (zeroAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v).U)
    (hfull : ∀ v hv, v.1 ∉ Kum → v.1 ∉ Zer →
      (c v hv).U = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
    (hkt : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, n < 0 ∨ 1 < n → Subsingleton ((c v hv).U.X n))
    (hkc : ∀ v hv, v.1 ∈ Kum → KummerResidualCount (c v hv).U (twoDeg v.1))
    (hku0 : ∀ v hv, v.1 ∈ Kum → resRank (c v hv).U 0 ≤ 2)
    (hnew0 : ∀ v : Places K S, v.1 ∉ S₀ → condRk hS W j α c v 0 ≤ 2) (v : Places K S) :
    (((condRk hS W j α c v 0 : ℤ) - condRk hS W j α c v 1 + condRk hS W j α c v 2 -
        condRk hS W j α c v 3) - ((locRk hS W v 0 : ℤ) - locRk hS W v 1 + locRk hS W v 2)) =
        twoDeg v.1 ∧
      condRk hS W j α c v (-1) = 0 ∧ locRk hS W v 0 = 2 ∧
      condRk hS W j α c v 0 ≤ (if v.1 ∈ S₀ ∧ v.1 ∈ Zer then 0 else 2) := by
  obtain ⟨l0, l1, l2, l3, lm⟩ := locAtTriv_dims hS h28 h23 hlcd hWc hE2 v
  change locRk hS W v 0 = 2 at l0
  change locRk hS W v 1 = 4 + 2 * twoDeg v.1 at l1
  change locRk hS W v 2 = 2 at l2
  change locRk hS W v 3 = 0 at l3
  change locRk hS W v (-1) = 0 at lm
  have hd0 : v.1 ∉ Kum → twoDeg v.1 = 0 := fun hv =>
    twoDeg_of_not_mem fun h => hv (hKum2 v.1 h)
  by_cases hv : v.1 ∈ S₀
  · by_cases hK : v.1 ∈ Kum
    · have hc := hkc v hv hK
      unfold KummerResidualCount at hc
      have z : ∀ n : ℤ, n < 0 ∨ 1 < n → condRk hS W j α c v n = 0 := by
        intro n hn
        unfold condRk
        rw [actualConditions_U_old hS W j α c v hv]
        unfold resRank
        have := baseChange_homology_subsingleton_of_term (ResidueField (Acoef (j + 1))) _ n
          (hkt v hv hK n hn)
        exact Module.finrank_zero_of_subsingleton
      have u1 : condRk hS W j α c v 1 = condRk hS W j α c v 0 + twoDeg v.1 := by
        unfold condRk
        rw [actualConditions_U_old hS W j α c v hv]
        exact hc
      have u0 : condRk hS W j α c v 0 ≤ 2 := by
        unfold condRk
        rw [actualConditions_U_old hS W j α c v hv]
        exact hku0 v hv hK
      have u2 := z 2 (Or.inr (by norm_num))
      have u3 := z 3 (Or.inr (by norm_num))
      have um := z (-1) (Or.inl (by norm_num))
      have hif : ¬ (v.1 ∈ S₀ ∧ v.1 ∈ Zer) := fun h => hKZ v.1 hK h.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hif)]
      exact ⟨by omega, um, l0, u0⟩
    · have hd := hd0 hK
      by_cases hZ : v.1 ∈ Zer
      · have e : ∀ n, condRk hS W j α c v n = 0 :=
          condRk_zero hS W j α c v hv (hzero v hv hZ)
        have hif : v.1 ∈ S₀ ∧ v.1 ∈ Zer := ⟨hv, hZ⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hif)]
        have e0 := e 0
        have e1 := e 1
        have e2 := e 2
        have e3 := e 3
        exact ⟨by omega, e (-1), l0, by omega⟩
      · have e : ∀ n, condRk hS W j α c v n = locRk hS W v n :=
          condRk_full hS W j α c hT hM hE2 v hv (hfull v hv hK hZ)
        have hif : ¬ (v.1 ∈ S₀ ∧ v.1 ∈ Zer) := fun h => hZ h.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hif)]
        have e0 := e 0
        have e1 := e 1
        have e2 := e 2
        have e3 := e 3
        exact ⟨by omega, (e (-1)).trans lm, l0, by omega⟩
  · have hd : twoDeg v.1 = 0 := twoDeg_of_not_mem fun h => hv (h2 v.1 h)
    have : Finite (Mcoef K S₀ W (j + 1) α) := inferInstance
    have e01 : condRk hS W j α c v 0 = condRk hS W j α c v 1 := by
      unfold condRk
      rw [actualConditions_U_new hS W j α c v hv]
      exact urAt_residual_euler hS (j + 1) (Mcoef K S₀ W (j + 1) α) v hv
    have z : ∀ n : ℤ, n < 0 ∨ 1 < n → condRk hS W j α c v n = 0 := by
      intro n hn
      unfold condRk
      rw [actualConditions_U_new hS W j α c v hv]
      exact urAt_residual_zero hS (j + 1) (Mcoef K S₀ W (j + 1) α) v hv n hn
    have u2 := z 2 (Or.inr (by norm_num))
    have u3 := z 3 (Or.inr (by norm_num))
    have um := z (-1) (Or.inl (by norm_num))
    have hif : ¬ (v.1 ∈ S₀ ∧ v.1 ∈ Zer) := fun h => hv h.1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hif)]
    exact ⟨by omega, um, l0, hnew0 v hv⟩

/-- The sum of `if P then 0 else 2` over a finite type. Kind: PROVED. -/
theorem sum_ite_zero_two {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    ((∑ v, (if P v then 0 else 2 : ℕ) : ℕ) : ℤ) =
      2 * (Fintype.card ι : ℤ) - 2 * ((Finset.univ.filter P).card : ℤ) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, zero_add]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_univ] at h
  push_cast
  omega

/-- **The two counts with Kummer, full and zero old conditions** (tex 4519–4575, 3837–3848):
for the residual ranks `hⁿ` of `selCx (actualSelData hS W (j + 1) α c)`, `h⁰ + h² = h¹ + h³`
and `2 · #{zero places} ≤ h¹ − h⁰ + 2`. Kind: PROVED from the named prints and the hypotheses at
the Kummer places. -/
theorem residualSel_counts_KZ
    (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃)
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hK2 : Module.finrank ℚ K = 2) (hTC : IsTotallyComplex K) (hSfin : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S₀)
    (Kum Zer : Set (HeightOneSpectrum (𝓞 K)))
    (hKum2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ Kum)
    (hKZ : ∀ v, v ∈ Kum → v ∉ Zer)
    (hzero : ∀ v hv, v.1 ∈ Zer →
      (c v hv).U = (zeroAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v).U)
    (hfull : ∀ v hv, v.1 ∉ Kum → v.1 ∉ Zer →
      (c v hv).U = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
    (hkt : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, n < 0 ∨ 1 < n → Subsingleton ((c v hv).U.X n))
    (hkf : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1))) (c v hv).U).toCC.homology n))
    (hkc : ∀ v hv, v.1 ∈ Kum → KummerResidualCount (c v hv).U (twoDeg v.1))
    (hku0 : ∀ v hv, v.1 ∈ Kum → resRank (c v hv).U 0 ≤ 2)
    (hnew0 : ∀ v : Places K S, v.1 ∉ S₀ → condRk hS W j α c v 0 ≤ 2) :
    let r := fun n : ℤ => Module.finrank (ResidueField (Acoef (j + 1)))
      (residualCohomologyAt (selCx (actualSelData hS W (j + 1) α c)) n)
    r 0 + r 2 = r 1 + r 3 ∧
      2 * ({v : Places K S | v.1 ∈ S₀ ∧ v.1 ∈ Zer}.ncard : ℤ) ≤ (r 1 : ℤ) - r 0 + 2 := by
  classical
  intro r
  let _ : Fintype (Places K S) := hSfin.fintype
  have h2S : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S := fun v hv =>
    hS (h2 v hv)
  have hfin : ∀ v n, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        ((actualConditions hS W (j + 1) α c).U v)).toCC.homology n) := by
    intro v n
    by_cases hv : v.1 ∈ S₀
    · by_cases hK : v.1 ∈ Kum
      · rw [actualConditions_U_old hS W j α c v hv]; exact hkf v hv hK n
      · by_cases hZ : v.1 ∈ Zer
        · exact condRk_zero_finite hS W j α c v hv (hzero v hv hZ) n
        · exact condRk_full_finite hS W j α c hT hM hE2 hloc v hv (hfull v hv hK hZ) n
    · exact condRk_new_finite hS W j α c v hv n
  have place := condRk_place_KZ hS W j α c hT hM hE2 hWc h28 h23 hlcd h2 Kum Zer hKum2 hKZ
    hzero hfull hkt hkc hku0 hnew0
  have hzero' : ∀ {X : Type} [AddCommGroup X] [Module (ResidueField (Acoef (j + 1))) X]
      [Module.Finite (ResidueField (Acoef (j + 1))) X],
      Module.finrank (ResidueField (Acoef (j + 1))) X = 0 → Subsingleton X :=
    fun h => Module.finrank_zero_iff.mp h
  obtain ⟨g0, ge, g3, gm, -⟩ := globRk_facts h410 h51 hK2 hTC hSfin h2S
  have hyp : SelCountHyp (resData hS W j α c) := by
    refine ⟨resData_G_finite hS W j α c hT hM hE2 hglob hSfin h2S,
      resData_U_finite hS W j α c hfin, resData_L_finite hS W j α c hT hM hE2 hloc hSfin,
      ?_, ?_, ?_, ?_⟩
    · have := resData_G_finite hS W j α c hT hM hE2 hglob hSfin h2S (-1)
      exact hzero' ((resData_G hS W j α c hT hM hE2 hWc (-1)).trans gm)
    · have := resData_U_finite hS W j α c hfin (-1)
      exact hzero' ((resData_U hS W j α c hfin (-1)).trans
        (Finset.sum_eq_zero fun v _ => (place v).2.1))
    · have := resData_L_finite hS W j α c hT hM hE2 hloc hSfin (-1)
      exact hzero' ((resData_L hS W j α c hT hM hE2 hloc (-1)).trans (Finset.sum_eq_zero
        fun v _ => (locAtTriv_dims hS h28 h23 hlcd hWc hE2 v).2.2.2.2))
    · have := resData_L_finite hS W j α c hT hM hE2 hloc hSfin 3
      exact hzero' ((resData_L hS W j α c hT hM hE2 hloc 3).trans (Finset.sum_eq_zero
        fun v _ => (locAtTriv_dims hS h28 h23 hlcd hWc hE2 v).2.2.2.1))
  have hE := selCx_euler hyp
  have hH := selCx_h1_sub_h0_low hyp
  simp only [resData_G hS W j α c hT hM hE2 hWc, resData_U hS W j α c hfin,
    resData_L hS W j α c hT hM hE2 hloc] at hE hH
  -- the per-place sums
  have sE : ∑ v : Places K S, ((((condRk hS W j α c v 0 : ℤ) - condRk hS W j α c v 1 +
      condRk hS W j α c v 2 - condRk hS W j α c v 3) -
      ((locRk hS W v 0 : ℤ) - locRk hS W v 1 + locRk hS W v 2))) =
      ∑ v : Places K S, (twoDeg v.1 : ℤ) := Finset.sum_congr rfl fun v _ => (place v).1
  have hd : ∑ v : Places K S, (twoDeg v.1 : ℤ) = 2 := by exact_mod_cast sum_twoDeg hK2 h2S
  have sL0 : ∑ v : Places K S, locRk hS W v 0 = 2 * Fintype.card (Places K S) := by
    rw [Finset.sum_congr rfl fun v _ => (place v).2.2.1, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
  have sU0 : ∑ v : Places K S, condRk hS W j α c v 0 ≤
      ∑ v : Places K S, (if v.1 ∈ S₀ ∧ v.1 ∈ Zer then 0 else 2 : ℕ) :=
    Finset.sum_le_sum fun v _ => (place v).2.2.2
  have sI := sum_ite_zero_two (fun v : Places K S => v.1 ∈ S₀ ∧ v.1 ∈ Zer)
  have hcard : ({v : Places K S | v.1 ∈ S₀ ∧ v.1 ∈ Zer}.ncard : ℤ) =
      ((Finset.univ.filter fun v : Places K S => v.1 ∈ S₀ ∧ v.1 ∈ Zer).card : ℤ) := by
    rw [Set.ncard_eq_toFinset_card']
    congr 2
    ext v
    simp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at sE
  have e : ∀ n, r n = Module.finrank (ResidueField (Acoef (j + 1)))
      ((selCx (resData hS W j α c)).toCC.homology n) := residualSel_finrank hS W j α c
  have sU0' : ((∑ v : Places K S, condRk hS W j α c v 0 : ℕ) : ℤ) ≤
      ((∑ v : Places K S, (if v.1 ∈ S₀ ∧ v.1 ∈ Zer then 0 else 2 : ℕ) : ℕ) : ℤ) := by
    exact_mod_cast sU0
  have sL0' : ((∑ v : Places K S, locRk hS W v 0 : ℕ) : ℤ) =
      2 * (Fintype.card (Places K S) : ℤ) := by exact_mod_cast sL0
  push_cast at hE hH sE sU0' sL0' sI
  rw [e 0, e 1, e 2, e 3, hcard]
  constructor
  · have g3' : (globRk S 3 : ℤ) = 0 := by exact_mod_cast g3
    have : (Module.finrank (ResidueField (Acoef (j + 1)))
        ((selCx (resData hS W j α c)).toCC.homology 0) : ℤ) +
        Module.finrank (ResidueField (Acoef (j + 1)))
          ((selCx (resData hS W j α c)).toCC.homology 2) =
        Module.finrank (ResidueField (Acoef (j + 1)))
          ((selCx (resData hS W j α c)).toCC.homology 1) +
        Module.finrank (ResidueField (Acoef (j + 1)))
          ((selCx (resData hS W j α c)).toCC.homology 3) := by
      linarith
    exact_mod_cast this
  · have g0' : (globRk S 0 : ℤ) = 2 := by exact_mod_cast g0
    linarith

end General

end ZInQ.Contrib.OneProof.Ms7Mx.SPW

import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StartShapeStaged
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.PinnedCompare

/-!
# The residual counts of a Selmer complex with relaxed places

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-residual-bound` (the counts of tex 4519–4575,
the table of tex 4561–4573, rows "unramified, `w ∤ 2`" and "full, `w ∤ 2`") and tex 3470–3498,
4142–4146 (the reference conditions of the chain complexes).

The reference conditions of `stagedCx P s T` (`stagedRefCondsT`) are the presentation's old
conditions on `S₀ s`, the full condition at the places of the chain relaxed in `T` and the
unramified condition at the other places. The count `h⁰ + h² = h¹ + h³` of the reference complex
is proved in the tree at `T = ∅` (`StartShape.staged_counts`). It holds for every `T`: a relaxed
place `w` does not lie above `2`, and there the full condition is the whole local complex, of
residual Euler characteristic `h⁰ − h¹ + h² − h³ = 0` (`locAtTriv_dims`, from Milne I.2.8), the
same as that of the unramified condition it replaces.

* `relaxedConds`, `resDataR`, `condRkR` (definitions);
* **`relaxedSel_euler`** (PROVED from the named prints and the hypotheses at the Kummer places):
  `h⁰ + h² = h¹ + h³` for the residual cohomology of the Selmer complex with the places of `R`
  relaxed;
* **`stagedRefT_euler`** (PROVED from the prints and `StagedKummerResidualCount P`): the count
  for the reference complex of `stagedCx P (j + 1) T`;
* **`stagedT_heul`** (PROVED, the same inputs and distinct chain places): `h⁰ + h² = h¹ + h³` for
  `stagedCx P s T` at every stage, through `stagedRelaxedComparison_of_injective`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.MQ

open Filter CategoryTheory IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx selCx SelData)
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  gcxBaseChange)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (selDataBaseChange piBaseChangeHom
  piBaseChangeHom_bijective homologyIsoOfBijective)
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.GenuineInst
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.CloudB3E1Torsion (stW)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

attribute [local instance] acoefTop acoefTop_discrete

section General

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (W : WeierstrassCurve K) [W.IsElliptic]
  (j : ℕ) (α : GKS K S₀ →* (Acoef (j + 1))ˣ) [IsOpenKer α]
  (c : ∀ v : Places K S, v.1 ∈ S₀ → CondAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
  (R : Set (HeightOneSpectrum (𝓞 K)))

/-- **The conditions with the places of `R` relaxed**: full at the places of `R`, the given old
conditions on `S₀`, unramified elsewhere (tex 3470–3498). Kind: definition. -/
def relaxedConds : GaloisLocalConditions K S (Acoef (j + 1)) (MinS hS W (j + 1) α) :=
  ofCondAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α)
    (relaxedOutside hS (Acoef (j + 1)) (Mcoef K S₀ W (j + 1) α) R c)

/-- The residue-field base change of the relaxed Selmer data. Kind: definition. -/
def resDataR : SelData (ResidueField (Acoef (j + 1))) :=
  selDataBaseChange (ResidueField (Acoef (j + 1)))
    (galoisSelData K S (Acoef (j + 1)) (MinS hS W (j + 1) α) (relaxedConds hS W j α c R))

/-- The residual cohomology rank of the relaxed condition at a place. Kind: definition. -/
def condRkR (v : Places K S) (n : ℤ) : ℕ :=
  resRank ((relaxedConds hS W j α c R).U v) n

/-- Away from `R` the relaxed condition is the actual one. Kind: PROVED. -/
theorem relaxedConds_U_of_not_mem (v : Places K S) (hv : v.1 ∉ R) :
    (relaxedConds hS W j α c R).U v = (actualConditions hS W (j + 1) α c).U v := by
  change (relaxedOutside hS (Acoef (j + 1)) (Mcoef K S₀ W (j + 1) α) R c v).U =
    (urOutside hS (Acoef (j + 1)) (Mcoef K S₀ W (j + 1) α) c v).U
  unfold relaxedOutside
  rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]

/-- At a place of `R` the relaxed condition is the whole local complex. Kind: PROVED. -/
theorem relaxedConds_U_of_mem (v : Places K S) (hv : v.1 ∈ R) :
    (relaxedConds hS W j α c R).U v = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v := by
  change (relaxedOutside hS (Acoef (j + 1)) (Mcoef K S₀ W (j + 1) α) R c v).U = _
  unfold relaxedOutside
  rw [ite_eq_left_of_eq_true _ _ (eq_true hv)]
  rfl

/-- The global part of the relaxed data is that of the actual data. Kind: PROVED (`rfl`). -/
theorem resDataR_G_eq : (resDataR hS W j α c R).G = (resData hS W j α c).G :=
  rfl

/-- The local part of the relaxed data is that of the actual data. Kind: PROVED (`rfl`). -/
theorem resDataR_L_eq : (resDataR hS W j α c R).L = (resData hS W j α c).L :=
  rfl

theorem condRkR_of_not_mem (v : Places K S) (hv : v.1 ∉ R) (n : ℤ) :
    condRkR hS W j α c R v n = condRk hS W j α c v n := by
  unfold condRkR condRk
  rw [relaxedConds_U_of_not_mem hS W j α c R v hv]

theorem condRkR_of_mem (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) (v : Places K S) (hv : v.1 ∈ R) (n : ℤ) :
    condRkR hS W j α c R v n = locRk hS W v n := by
  unfold condRkR
  rw [relaxedConds_U_of_mem hS W j α c R v hv]
  exact (inflatedLocalResidualEquiv hS W j α hT hM hE2 v).finrank_homology n

/-- The residual cohomology of the relaxed conditions is finite. Kind: PROVED. -/
theorem relaxedConds_finite (hT : FullTorsion K S₀ W (2 ^ (j + 1)))
    (hM : FullTorsion K S₀ W (2 ^ j)) (hE2 : FullTorsion K S₀ W 2) (hloc : MilneLocalFiniteness)
    (hfinA : ∀ v n, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        ((actualConditions hS W (j + 1) α c).U v)).toCC.homology n)) (v : Places K S) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) ((gcxBaseChange (ResidueField (Acoef (j + 1)))
      ((relaxedConds hS W j α c R).U v)).toCC.homology n) := by
  by_cases hv : v.1 ∈ R
  · rw [relaxedConds_U_of_mem hS W j α c R v hv]
    have := locAt_finite hS W hloc v n
    have : Finite ((locAt K S (ZMod 2) (inflatedResidualModule hS W) v).toCC.homology n) :=
      Module.finite_of_finite (ZMod 2)
    have : Finite ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        (locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)).toCC.homology n) :=
      Finite.of_injective _ ((inflatedLocalResidualEquiv hS W j α hT hM hE2 v).homology n).injective
    exact Module.Finite.of_finite
  · rw [relaxedConds_U_of_not_mem hS W j α c R v hv]
    exact hfinA v n

/-- The condition part of the relaxed data. Kind: PROVED. -/
theorem resDataR_U [Fintype (Places K S)]
    (hfin : ∀ v n, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        ((relaxedConds hS W j α c R).U v)).toCC.homology n)) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) ((resDataR hS W j α c R).U.toCC.homology n) =
      ∑ v : Places K S, condRkR hS W j α c R v n := by
  classical
  refine ((homologyIsoOfBijective (piBaseChangeHom _ (relaxedConds hS W j α c R).U)
    (piBaseChangeHom_bijective _ _) n).toLinearEquiv.finrank_eq).trans ?_
  exact finrank_piCx_homology _ n (fun v => hfin v n)

theorem resDataR_U_finite [Fintype (Places K S)]
    (hfin : ∀ v n, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        ((relaxedConds hS W j α c R).U v)).toCC.homology n)) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) ((resDataR hS W j α c R).U.toCC.homology n) := by
  classical
  change Module.Finite (ResidueField (Acoef (j + 1))) ((gcxBaseChange _
    (piCx (relaxedConds hS W j α c R).U)).toCC.homology n)
  have := piCx_homology_finite (fun v => gcxBaseChange (ResidueField (Acoef (j + 1)))
    ((relaxedConds hS W j α c R).U v)) n (fun v => hfin v n)
  exact Module.Finite.equiv (homologyIsoOfBijective (piBaseChangeHom _
    (relaxedConds hS W j α c R).U) (piBaseChangeHom_bijective _ _) n).toLinearEquiv.symm

/-- **The per-place identity of the relaxed conditions** (tex 4544–4573): with `uⁿ`, `lⁿ` the
residual ranks of the condition and of the local complex at `v`, `χ(U_v) − χ(K_v) = d_v`, and
`u⁻¹ = 0`. At a relaxed place (not above `2`) both sides vanish. Kind: PROVED. -/
theorem condRkR_place (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S₀)
    (Kum : Set (HeightOneSpectrum (𝓞 K)))
    (hKum2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ Kum)
    (hfull : ∀ v hv, v.1 ∉ Kum → (c v hv).U = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
    (hkt : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, n < 0 ∨ 1 < n → Subsingleton ((c v hv).U.X n))
    (hkc : ∀ v hv, v.1 ∈ Kum → KummerResidualCount (c v hv).U (twoDeg v.1))
    (hR : ∀ v ∈ R, v ∉ S₀) (v : Places K S) :
    (((condRkR hS W j α c R v 0 : ℤ) - condRkR hS W j α c R v 1 + condRkR hS W j α c R v 2 -
        condRkR hS W j α c R v 3) - ((locRk hS W v 0 : ℤ) - locRk hS W v 1 + locRk hS W v 2)) =
        twoDeg v.1 ∧
      condRkR hS W j α c R v (-1) = 0 := by
  by_cases hv : v.1 ∈ R
  · obtain ⟨-, -, -, l3, lm⟩ := locAtTriv_dims hS h28 h23 hlcd hWc hE2 v
    change locRk hS W v 3 = 0 at l3
    change locRk hS W v (-1) = 0 at lm
    have e : ∀ n, condRkR hS W j α c R v n = locRk hS W v n :=
      condRkR_of_mem hS W j α c R hT hM hE2 v hv
    have hd : twoDeg v.1 = 0 := twoDeg_of_not_mem fun h => hR v.1 hv (h2 v.1 h)
    rw [e 0, e 1, e 2, e 3, e (-1), hd, l3, lm]
    exact ⟨by push_cast; ring, rfl⟩
  · have place := condRk_place hS W j α c hT hM hE2 hWc h28 h23 hlcd h2 Kum hKum2 hfull hkt hkc v
    simp only [condRkR_of_not_mem hS W j α c R v hv]
    exact ⟨place.1, place.2.2⟩

/-- The residual cohomology of the relaxed Selmer complex is that of the base-changed relaxed
data. Kind: PROVED. -/
theorem relaxedSel_finrank (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1)))
        (residualCohomologyAt (selCx (galoisSelData K S (Acoef (j + 1)) (MinS hS W (j + 1) α)
          (relaxedConds hS W j α c R))) n) =
      Module.finrank (ResidueField (Acoef (j + 1)))
        ((selCx (resDataR hS W j α c R)).toCC.homology n) :=
  (residualSelEquiv _ n).finrank_eq

theorem resDataR_G (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) ((resDataR hS W j α c R).G.toCC.homology n) =
      globRk S n := by
  rw [resDataR_G_eq]
  exact resData_G hS W j α c hT hM hE2 hWc n

theorem resDataR_G_finite (hT : FullTorsion K S₀ W (2 ^ (j + 1)))
    (hM : FullTorsion K S₀ W (2 ^ j)) (hE2 : FullTorsion K S₀ W 2)
    (hglob : MilneGlobalFiniteness) (hSfin : S.Finite)
    (h2S : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) ((resDataR hS W j α c R).G.toCC.homology n) := by
  rw [resDataR_G_eq]
  exact resData_G_finite hS W j α c hT hM hE2 hglob hSfin h2S n

theorem resDataR_L [Fintype (Places K S)] (hT : FullTorsion K S₀ W (2 ^ (j + 1)))
    (hM : FullTorsion K S₀ W (2 ^ j)) (hE2 : FullTorsion K S₀ W 2)
    (hloc : MilneLocalFiniteness) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) ((resDataR hS W j α c R).L.toCC.homology n) =
      ∑ v : Places K S, locRk hS W v n := by
  rw [resDataR_L_eq]
  exact resData_L hS W j α c hT hM hE2 hloc n

theorem resDataR_L_finite (hT : FullTorsion K S₀ W (2 ^ (j + 1)))
    (hM : FullTorsion K S₀ W (2 ^ j)) (hE2 : FullTorsion K S₀ W 2)
    (hloc : MilneLocalFiniteness) (hSfin : S.Finite) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) ((resDataR hS W j α c R).L.toCC.homology n) := by
  rw [resDataR_L_eq]
  exact resData_L_finite hS W j α c hT hM hE2 hloc hSfin n

/-- **The hypotheses of the counts for the relaxed data**: finite cohomology, and vanishing in
the degrees `-1` (all parts) and `3` (the local part). Kind: PROVED. -/
theorem resDataR_hyp [Fintype (Places K S)]
    (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃)
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hK2 : Module.finrank ℚ K = 2) (hTC : IsTotallyComplex K) (hSfin : S.Finite)
    (h2S : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hfin : ∀ v n, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        ((relaxedConds hS W j α c R).U v)).toCC.homology n))
    (hU1 : ∀ v, condRkR hS W j α c R v (-1) = 0) :
    SelCountHyp (resDataR hS W j α c R) := by
  have hzero : ∀ {X : Type} [AddCommGroup X] [Module (ResidueField (Acoef (j + 1))) X]
      [Module.Finite (ResidueField (Acoef (j + 1))) X],
      Module.finrank (ResidueField (Acoef (j + 1))) X = 0 → Subsingleton X :=
    fun h => Module.finrank_zero_iff.mp h
  obtain ⟨-, -, -, gm, -⟩ := globRk_facts h410 h51 hK2 hTC hSfin h2S
  refine ⟨resDataR_G_finite hS W j α c R hT hM hE2 hglob hSfin h2S,
    resDataR_U_finite hS W j α c R hfin, resDataR_L_finite hS W j α c R hT hM hE2 hloc hSfin,
    ?_, ?_, ?_, ?_⟩
  · have := resDataR_G_finite hS W j α c R hT hM hE2 hglob hSfin h2S (-1)
    exact hzero ((resDataR_G hS W j α c R hT hM hE2 hWc (-1)).trans gm)
  · have := resDataR_U_finite hS W j α c R hfin (-1)
    exact hzero ((resDataR_U hS W j α c R hfin (-1)).trans
      (Finset.sum_eq_zero fun v _ => hU1 v))
  · have := resDataR_L_finite hS W j α c R hT hM hE2 hloc hSfin (-1)
    exact hzero ((resDataR_L hS W j α c R hT hM hE2 hloc (-1)).trans (Finset.sum_eq_zero
      fun v _ => (locAtTriv_dims hS h28 h23 hlcd hWc hE2 v).2.2.2.2))
  · have := resDataR_L_finite hS W j α c R hT hM hE2 hloc hSfin 3
    exact hzero ((resDataR_L hS W j α c R hT hM hE2 hloc 3).trans (Finset.sum_eq_zero
      fun v _ => (locAtTriv_dims hS h28 h23 hlcd hWc hE2 v).2.2.2.1))

/-- The sum of the first per-place identities (arithmetic). Kind: PROVED. -/
theorem sum_first_identity {ι : Type} [Fintype ι] (u l : ℤ → ι → ℕ) (d : ι → ℕ)
    (hp : ∀ v, (((u 0 v : ℤ) - u 1 v + u 2 v - u 3 v) - ((l 0 v : ℤ) - l 1 v + l 2 v)) = d v)
    (hd : ∑ v, d v = 2) :
    (((∑ v, u 0 v : ℕ) : ℤ) - (∑ v, u 1 v : ℕ) + (∑ v, u 2 v : ℕ) - (∑ v, u 3 v : ℕ)) -
        (((∑ v, l 0 v : ℕ) : ℤ) - (∑ v, l 1 v : ℕ) + (∑ v, l 2 v : ℕ)) = 2 := by
  have e1 : ∑ v, ((((u 0 v : ℤ) - u 1 v + u 2 v - u 3 v) - ((l 0 v : ℤ) - l 1 v + l 2 v))) =
      ∑ v, (d v : ℤ) := Finset.sum_congr rfl fun v _ => hp v
  have hd' : ∑ v, (d v : ℤ) = 2 := by exact_mod_cast hd
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at e1
  push_cast
  linarith

/-- The final arithmetic of the Euler count. Kind: PROVED. -/
theorem euler_arith (s0 s1 s2 s3 g0 g1 g2 g3 U0 U1 U2 U3 L0 L1 L2 : ℤ)
    (hE : s0 - s1 + s2 - s3 = (g0 - g1 + g2 - g3) + (U0 - U1 + U2 - U3) - (L0 - L1 + L2))
    (hg : g0 - g1 + g2 = -2) (hg3 : g3 = 0)
    (sE : (U0 - U1 + U2 - U3) - (L0 - L1 + L2) = 2) : s0 + s2 = s1 + s3 := by
  linarith

/-- **The Euler count of the base-changed relaxed data** (tex 4519–4575): `h⁰ + h² = h¹ + h³`
for the cohomology of `selCx (resDataR …)`, when no place of `R` lies in `S₀`. Kind: PROVED from
the named prints and the hypotheses at the Kummer places. -/
theorem resDataR_euler
    (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃)
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hK2 : Module.finrank ℚ K = 2) (hTC : IsTotallyComplex K) (hSfin : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S₀)
    (Kum : Set (HeightOneSpectrum (𝓞 K)))
    (hKum2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ Kum)
    (hfull : ∀ v hv, v.1 ∉ Kum → (c v hv).U = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
    (hkt : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, n < 0 ∨ 1 < n → Subsingleton ((c v hv).U.X n))
    (hkf : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1))) (c v hv).U).toCC.homology n))
    (hkc : ∀ v hv, v.1 ∈ Kum → KummerResidualCount (c v hv).U (twoDeg v.1))
    (hR : ∀ v ∈ R, v ∉ S₀) :
    (Module.finrank (ResidueField (Acoef (j + 1)))
        ((selCx (resDataR hS W j α c R)).toCC.homology 0) : ℤ) +
      Module.finrank (ResidueField (Acoef (j + 1)))
        ((selCx (resDataR hS W j α c R)).toCC.homology 2) =
    Module.finrank (ResidueField (Acoef (j + 1)))
        ((selCx (resDataR hS W j α c R)).toCC.homology 1) +
      Module.finrank (ResidueField (Acoef (j + 1)))
        ((selCx (resDataR hS W j α c R)).toCC.homology 3) := by
  classical
  let _ : Fintype (Places K S) := hSfin.fintype
  have h2S : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S := fun v hv =>
    hS (h2 v hv)
  have hfinA : ∀ v n, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        ((actualConditions hS W (j + 1) α c).U v)).toCC.homology n) := by
    intro v n
    by_cases hv : v.1 ∈ S₀
    · by_cases hK : v.1 ∈ Kum
      · rw [actualConditions_U_old hS W j α c v hv]; exact hkf v hv hK n
      · exact condRk_full_finite hS W j α c hT hM hE2 hloc v hv (hfull v hv hK) n
    · exact condRk_new_finite hS W j α c v hv n
  have hfin := relaxedConds_finite hS W j α c R hT hM hE2 hloc hfinA
  have place := condRkR_place hS W j α c R hT hM hE2 hWc h28 h23 hlcd h2 Kum hKum2 hfull hkt
    hkc hR
  obtain ⟨-, ge, g3, -, -⟩ := globRk_facts h410 h51 hK2 hTC hSfin h2S
  have hyp := resDataR_hyp hS W j α c R hT hM hE2 hWc h410 h51 h28 h23 hlcd hloc hglob hK2 hTC
    hSfin h2S hfin (fun v => (place v).2)
  have hE := selCx_euler hyp
  simp only [resDataR_G hS W j α c R hT hM hE2 hWc, resDataR_U hS W j α c R hfin,
    resDataR_L hS W j α c R hT hM hE2 hloc] at hE
  have sE := sum_first_identity (fun n v => condRkR hS W j α c R v n)
    (fun n v => locRk hS W v n) (fun v => twoDeg v.1) (fun v => (place v).1) (sum_twoDeg hK2 h2S)
  beta_reduce at sE
  exact euler_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hE ge (by exact_mod_cast g3) sE

/-- **The residual Euler count of the Selmer complex with the places of `R` relaxed**
(tex 4519–4575): with `hⁿ` the residual ranks of the Selmer complex of the conditions
`conds = relaxedConds …`, `h⁰ + h² = h¹ + h³`, when no place of `R` lies in `S₀`. Kind: PROVED
from the named prints and the hypotheses at the Kummer places. -/
theorem relaxedSel_euler
    (conds : GaloisLocalConditions K S (Acoef (j + 1)) (MinS hS W (j + 1) α))
    (hconds : conds = relaxedConds hS W j α c R)
    (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃)
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hK2 : Module.finrank ℚ K = 2) (hTC : IsTotallyComplex K) (hSfin : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S₀)
    (Kum : Set (HeightOneSpectrum (𝓞 K)))
    (hKum2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ Kum)
    (hfull : ∀ v hv, v.1 ∉ Kum → (c v hv).U = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
    (hkt : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, n < 0 ∨ 1 < n → Subsingleton ((c v hv).U.X n))
    (hkf : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1))) (c v hv).U).toCC.homology n))
    (hkc : ∀ v hv, v.1 ∈ Kum → KummerResidualCount (c v hv).U (twoDeg v.1))
    (hR : ∀ v ∈ R, v ∉ S₀) :
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData K S (Acoef (j + 1)) (MinS hS W (j + 1) α) conds)) 0) +
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData K S (Acoef (j + 1)) (MinS hS W (j + 1) α) conds)) 2) =
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData K S (Acoef (j + 1)) (MinS hS W (j + 1) α) conds)) 1) +
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData K S (Acoef (j + 1)) (MinS hS W (j + 1) α) conds)) 3) := by
  subst hconds
  have h := resDataR_euler hS W j α c R hT hM hE2 hWc h410 h51 h28 h23 hlcd hloc hglob hK2 hTC
    hSfin h2 Kum hKum2 hfull hkt hkf hkc hR
  have h' : Module.finrank (ResidueField (Acoef (j + 1)))
        ((selCx (resDataR hS W j α c R)).toCC.homology 0) +
      Module.finrank (ResidueField (Acoef (j + 1)))
        ((selCx (resDataR hS W j α c R)).toCC.homology 2) =
      Module.finrank (ResidueField (Acoef (j + 1)))
        ((selCx (resDataR hS W j α c R)).toCC.homology 1) +
      Module.finrank (ResidueField (Acoef (j + 1)))
        ((selCx (resDataR hS W j α c R)).toCC.homology 3) := by
    exact_mod_cast h
  exact (congrArg₂ (· + ·) (relaxedSel_finrank hS W j α c R 0)
    (relaxedSel_finrank hS W j α c R 2)).trans (h'.trans (congrArg₂ (· + ·)
      (relaxedSel_finrank hS W j α c R 1) (relaxedSel_finrank hS W j α c R 3)).symm)

end General

/-! ### The staged reference complexes -/

section Staged

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

open scoped Classical in
/-- The reference conditions of `stagedCx P (j + 1) T` are the relaxed conditions at the places
of the chain relaxed in `T`, over the old conditions of the reference complex at `T = ∅`.
Kind: PROVED (`rfl`). -/
theorem stagedRefCondsT_eq_relaxedConds (j : ℕ) (T : Finset P.ι) :
    stagedRefCondsT P (j + 1) j T = relaxedConds (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) j
      (P.alphaF (j + 1) (j + 1)) (stagedOld P j) (relaxedPlaces P T) :=
  rfl

open scoped Classical in
/-- **The count of the reference complex of `stagedCx P (j + 1) T`** (tex 4519–4575):
`h⁰ + h² = h¹ + h³`. Kind: PROVED from the prints and `StagedKummerResidualCount P`. -/
theorem stagedRefT_euler (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) (hK : StagedKummerResidualCount P) (j : ℕ)
    (hSfin : (P.S (j + 1)).Finite) (T : Finset P.ι) :
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
      (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
        (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1)))
        (stagedRefCondsT P (j + 1) j T))) 0) +
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
          (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1)))
          (stagedRefCondsT P (j + 1) j T))) 2) =
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
      (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
        (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1)))
        (stagedRefCondsT P (j + 1) j T))) 1) +
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
          (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1)))
          (stagedRefCondsT P (j + 1) j T))) 3) :=
  relaxedSel_euler (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) j (P.alphaF (j + 1) (j + 1))
    (stagedOld P j) (relaxedPlaces P T) (stagedRefCondsT P (j + 1) j T)
    (stagedRefCondsT_eq_relaxedConds P j T) ((P.full (j + 1)).full (j + 1))
    ((P.full (j + 1)).full j) (staged_fullTorsion_two P (j + 1)) stW_eq_cubic h410 h51 h28 h23
    hlcd hloc hglob (staged_finrank_eq_two P hk0)
    (ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt P.hr hk0) hSfin
    (staged_two_mem_S₀ P j) P.Pk (staged_two_mem_Pk P) (stagedOld_full P j)
    (stagedOld_term P j) (fun v hv _ n => stagedOld_finite P hloc hlcd j v hv n)
    (fun v hv hP => hK j v hv hP) (fun _ hv h0 => not_relaxed_of_mem_S₀ P (j + 1) T h0 hv)

/-- **Euler characteristic zero for `stagedCx P s T` at every stage** (tex 4519–4575, 4385–4414):
the reference count through the relaxed comparison (`stagedRelaxedComparison_of_injective`).
Kind: PROVED from the prints and `StagedKummerResidualCount P`. -/
theorem stagedT_heul (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (hK : StagedKummerResidualCount P) (T : Finset P.ι) (s : ℕ) :
    resRk (fun s => stagedCx P s T) s 0 + resRk (fun s => stagedCx P s T) s 2 =
      resRk (fun s => stagedCx P s T) s 1 + resRk (fun s => stagedCx P s T) s 3 := by
  cases s with
  | zero => simp only [resRk, ↓reduceDIte]
  | succ j =>
    have hSfin := (ncard_S_le_of_pinned P (staged_finrank_eq_two P hk0) hpin (j + 1)).2
    have hc := stagedRelaxedComparison_of_injective P hpl T
    exact (congrArg₂ (· + ·) (hc j 0) (hc j 2)).trans
      ((stagedRefT_euler P h410 h51 h28 h23 hlcd hloc hglob hk0 hK j hSfin T).trans
        (congrArg₂ (· + ·) (hc j 1) (hc j 3)).symm)

end Staged

end ZInQ.Contrib.OneProof.Ms7Mx.MQ

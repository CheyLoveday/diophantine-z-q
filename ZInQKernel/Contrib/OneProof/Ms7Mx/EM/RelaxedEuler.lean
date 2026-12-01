import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StartShapeStaged

/-!
# The residual Euler characteristic of a Selmer complex with relaxed places

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-residual-bound` (tex 4519–4575, the cone (4.3)
and its counts) and the relaxed supports of the chain (tex 4142–4146, 4185–4193).

The tree's `StartShape.residualSel_counts` gives `h⁰ + h² = h¹ + h³` for the residual cohomology
of the actual Selmer complex whose conditions are given on `S₀` (full, or Kummer at a set `Kum`)
and unramified on `S ∖ S₀`. This file gives the same Euler characteristic for the conditions
`relaxedOutside hS R c`: full at the places of a set `R` disjoint from `S₀`, `c` on `S₀`,
unramified elsewhere. These are the reference conditions `stagedRefCondsT` of the complexes of the
chain. At a relaxed place the condition is the whole local complex, which has no cohomology in
degree three, and the place is prime to `2`, so its contribution to the Euler characteristic is
zero, as at an unramified place.

* `relConds`, `resDataC`, `resDataR`, `condRkR` (definitions): the relaxed conditions, the
  residue-field base change of the Selmer data of any conditions and of the relaxed ones, and the
  residual ranks of the condition at a place;
* `resDataC_G_eq`, `resDataC_L_eq`, `resData_eq_resDataC`, `resDataR_G`, `resDataR_G_finite`,
  `resDataR_L`, `resDataR_L_finite` (PROVED): the global and local parts do not depend on the
  conditions, so the tree's counts for them apply;
* `relConds_U_of_not_mem`, `relConds_U_of_mem`, `condRkR_eq_condRk`, `condRkR_eq_locRk`,
  `relConds_finite`, `resDataR_U`, `resDataR_U_finite` (PROVED);
* `condRkR_place`, `condRkR_sum` (PROVED): `χ(U_v) − χ(K_v) = d_v` at every place, and its sum;
* `euler_arith` (PROVED): the arithmetic of the count;
* **`residualSelR_euler`** (PROVED from the named prints and the Kummer count at `Kum`):
  `h⁰ + h² = h¹ + h³` for the residual cohomology of the relaxed Selmer complex.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.EM

open CategoryTheory IsLocalRing NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx selCx SelData)
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  gcxBaseChange)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (selDataBaseChange piBaseChangeHom
  piBaseChangeHom_bijective homologyIsoOfBijective)
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.GenuineInst
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (relaxedOutside)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape

attribute [local instance] acoefTop acoefTop_discrete

/-- The arithmetic of the Euler count: `χ(G) = −2`, `χ(U) − χ(L) = 2`. Kind: PROVED. -/
theorem euler_arith (s0 s1 s2 s3 g0 g1 g2 g3 U0 U1 U2 U3 L0 L1 L2 : ℤ)
    (hE : s0 - s1 + s2 - s3 = (g0 - g1 + g2 - g3) + (U0 - U1 + U2 - U3) - (L0 - L1 + L2))
    (hg : g0 - g1 + g2 = -2) (hg3 : g3 = 0)
    (sE : (U0 - U1 + U2 - U3) - (L0 - L1 + L2) = 2) :
    s0 + s2 = s1 + s3 := by
  linarith

section General

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (W : WeierstrassCurve K) [W.IsElliptic]
  (j : ℕ) (α : GKS K S₀ →* (Acoef (j + 1))ˣ) [IsOpenKer α]
  (c : ∀ v : Places K S, v.1 ∈ S₀ → CondAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
  (R : Set (HeightOneSpectrum (𝓞 K)))

/-- **The relaxed conditions**: full at the places of `R`, `c` on `S₀`, unramified elsewhere.
Kind: definition. -/
abbrev relConds : GaloisLocalConditions K S (Acoef (j + 1)) (MinS hS W (j + 1) α) :=
  ofCondAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α)
    (relaxedOutside hS (Acoef (j + 1)) (Mcoef K S₀ W (j + 1) α) R c)

/-- The residue-field base change of the Selmer data of conditions `cond`. Kind: definition. -/
abbrev resDataC (cond : GaloisLocalConditions K S (Acoef (j + 1)) (MinS hS W (j + 1) α)) :
    SelData (ResidueField (Acoef (j + 1))) :=
  selDataBaseChange (ResidueField (Acoef (j + 1)))
    (galoisSelData K S (Acoef (j + 1)) (MinS hS W (j + 1) α) cond)

/-- The residue-field base change of the relaxed Selmer data. Kind: definition. -/
abbrev resDataR : SelData (ResidueField (Acoef (j + 1))) :=
  resDataC hS W j α (relConds hS W j α c R)

omit [W.IsElliptic] in
/-- The global part does not depend on the conditions. Kind: PROVED. -/
theorem resDataC_G_eq (cond₁ cond₂ : GaloisLocalConditions K S (Acoef (j + 1))
    (MinS hS W (j + 1) α)) : (resDataC hS W j α cond₁).G = (resDataC hS W j α cond₂).G :=
  rfl

omit [W.IsElliptic] in
/-- The local part does not depend on the conditions. Kind: PROVED. -/
theorem resDataC_L_eq (cond₁ cond₂ : GaloisLocalConditions K S (Acoef (j + 1))
    (MinS hS W (j + 1) α)) : (resDataC hS W j α cond₁).L = (resDataC hS W j α cond₂).L :=
  rfl

/-- The tree's residual data are those of the actual conditions. Kind: PROVED. -/
theorem resData_eq_resDataC :
    resData hS W j α c = resDataC hS W j α (actualConditions hS W (j + 1) α c) :=
  rfl

/-- The global part of the relaxed data (the tree's `resData_G`). Kind: PROVED. -/
theorem resDataR_G (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) ((resDataR hS W j α c R).G.toCC.homology n) =
      globRk S n := by
  have h := resData_G hS W j α c hT hM hE2 hWc n
  rw [resData_eq_resDataC hS W j α c, resDataC_G_eq hS W j α
    (actualConditions hS W (j + 1) α c) (relConds hS W j α c R)] at h
  exact h

theorem resDataR_G_finite (hT : FullTorsion K S₀ W (2 ^ (j + 1)))
    (hM : FullTorsion K S₀ W (2 ^ j)) (hE2 : FullTorsion K S₀ W 2)
    (hglob : MilneGlobalFiniteness) (hSfin : S.Finite)
    (h2S : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) ((resDataR hS W j α c R).G.toCC.homology n) := by
  have h := resData_G_finite hS W j α c hT hM hE2 hglob hSfin h2S n
  rw [resData_eq_resDataC hS W j α c, resDataC_G_eq hS W j α
    (actualConditions hS W (j + 1) α c) (relConds hS W j α c R)] at h
  exact h

/-- The local part of the relaxed data (the tree's `resData_L`). Kind: PROVED. -/
theorem resDataR_L [Fintype (Places K S)] (hT : FullTorsion K S₀ W (2 ^ (j + 1)))
    (hM : FullTorsion K S₀ W (2 ^ j)) (hE2 : FullTorsion K S₀ W 2)
    (hloc : MilneLocalFiniteness) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) ((resDataR hS W j α c R).L.toCC.homology n) =
      ∑ v : Places K S, locRk hS W v n := by
  have h := resData_L hS W j α c hT hM hE2 hloc n
  rw [resData_eq_resDataC hS W j α c, resDataC_L_eq hS W j α
    (actualConditions hS W (j + 1) α c) (relConds hS W j α c R)] at h
  exact h

theorem resDataR_L_finite (hT : FullTorsion K S₀ W (2 ^ (j + 1)))
    (hM : FullTorsion K S₀ W (2 ^ j)) (hE2 : FullTorsion K S₀ W 2)
    (hloc : MilneLocalFiniteness) (hSfin : S.Finite) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) ((resDataR hS W j α c R).L.toCC.homology n) := by
  have h := resData_L_finite hS W j α c hT hM hE2 hloc hSfin n
  rw [resData_eq_resDataC hS W j α c, resDataC_L_eq hS W j α
    (actualConditions hS W (j + 1) α c) (relConds hS W j α c R)] at h
  exact h

/-- The residual cohomology rank of the relaxed condition at a place. Kind: definition. -/
def condRkR (v : Places K S) (n : ℤ) : ℕ :=
  resRank ((relConds hS W j α c R).U v) n

/-- Off `R` the relaxed condition is the actual one. Kind: PROVED. -/
theorem relConds_U_of_not_mem (v : Places K S) (hR : v.1 ∉ R) :
    (relConds hS W j α c R).U v = (actualConditions hS W (j + 1) α c).U v := by
  change (relaxedOutside hS (Acoef (j + 1)) (Mcoef K S₀ W (j + 1) α) R c v).U =
    (urOutside hS (Acoef (j + 1)) (Mcoef K S₀ W (j + 1) α) c v).U
  unfold relaxedOutside
  rw [ite_eq_right_of_eq_false _ _ (eq_false hR)]

/-- On `R` the relaxed condition is the whole local complex. Kind: PROVED. -/
theorem relConds_U_of_mem (v : Places K S) (hR : v.1 ∈ R) :
    (relConds hS W j α c R).U v = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v := by
  change (relaxedOutside hS (Acoef (j + 1)) (Mcoef K S₀ W (j + 1) α) R c v).U = _
  unfold relaxedOutside
  rw [ite_eq_left_of_eq_true _ _ (eq_true hR)]
  rfl

theorem condRkR_eq_condRk (v : Places K S) (hR : v.1 ∉ R) (n : ℤ) :
    condRkR hS W j α c R v n = condRk hS W j α c v n := by
  unfold condRkR condRk
  rw [relConds_U_of_not_mem hS W j α c R v hR]

theorem condRkR_eq_locRk (hT : FullTorsion K S₀ W (2 ^ (j + 1)))
    (hM : FullTorsion K S₀ W (2 ^ j)) (hE2 : FullTorsion K S₀ W 2) (v : Places K S)
    (hR : v.1 ∈ R) (n : ℤ) :
    condRkR hS W j α c R v n = locRk hS W v n := by
  unfold condRkR
  rw [relConds_U_of_mem hS W j α c R v hR]
  exact (inflatedLocalResidualEquiv hS W j α hT hM hE2 v).finrank_homology n

/-- The residual cohomology of every relaxed condition is finite. Kind: PROVED. -/
theorem relConds_finite (hT : FullTorsion K S₀ W (2 ^ (j + 1)))
    (hM : FullTorsion K S₀ W (2 ^ j)) (hE2 : FullTorsion K S₀ W 2) (hloc : MilneLocalFiniteness)
    (Kum : Set (HeightOneSpectrum (𝓞 K)))
    (hfull : ∀ v hv, v.1 ∉ Kum → (c v hv).U = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
    (hkf : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1))) (c v hv).U).toCC.homology n))
    (v : Places K S) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) ((gcxBaseChange (ResidueField (Acoef (j + 1)))
      ((relConds hS W j α c R).U v)).toCC.homology n) := by
  by_cases hR : v.1 ∈ R
  · rw [relConds_U_of_mem hS W j α c R v hR]
    have := locAt_finite hS W hloc v n
    have : Finite ((locAt K S (ZMod 2) (inflatedResidualModule hS W) v).toCC.homology n) :=
      Module.finite_of_finite (ZMod 2)
    have : Finite ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        (locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)).toCC.homology n) :=
      Finite.of_injective _
        ((inflatedLocalResidualEquiv hS W j α hT hM hE2 v).homology n).injective
    exact Module.Finite.of_finite
  · rw [relConds_U_of_not_mem hS W j α c R v hR]
    by_cases hv : v.1 ∈ S₀
    · by_cases hK : v.1 ∈ Kum
      · rw [actualConditions_U_old hS W j α c v hv]
        exact hkf v hv hK n
      · exact condRk_full_finite hS W j α c hT hM hE2 hloc v hv (hfull v hv hK) n
    · exact condRk_new_finite hS W j α c v hv n

/-- The condition part of the relaxed data. Kind: PROVED. -/
theorem resDataR_U [Fintype (Places K S)]
    (hfin : ∀ v n, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        ((relConds hS W j α c R).U v)).toCC.homology n))
    (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) ((resDataR hS W j α c R).U.toCC.homology n) =
      ∑ v : Places K S, condRkR hS W j α c R v n := by
  classical
  refine ((homologyIsoOfBijective (piBaseChangeHom _ (relConds hS W j α c R).U)
    (piBaseChangeHom_bijective _ _) n).toLinearEquiv.finrank_eq).trans ?_
  exact finrank_piCx_homology _ n (fun v => hfin v n)

theorem resDataR_U_finite [Fintype (Places K S)]
    (hfin : ∀ v n, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        ((relConds hS W j α c R).U v)).toCC.homology n))
    (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) ((resDataR hS W j α c R).U.toCC.homology n) := by
  classical
  change Module.Finite (ResidueField (Acoef (j + 1))) ((gcxBaseChange _
    (piCx (relConds hS W j α c R).U)).toCC.homology n)
  have := piCx_homology_finite (fun v => gcxBaseChange (ResidueField (Acoef (j + 1)))
    ((relConds hS W j α c R).U v)) n (fun v => hfin v n)
  exact Module.Finite.equiv (homologyIsoOfBijective (piBaseChangeHom _
    (relConds hS W j α c R).U) (piBaseChangeHom_bijective _ _) n).toLinearEquiv.symm

/-- **The per-place identity** (tex 4544–4573): `χ(U_v) − χ(K_v) = d_v`, and no cohomology of the
condition in degree `−1`. At a relaxed place both sides vanish. Kind: PROVED. -/
theorem condRkR_place (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S₀)
    (Kum : Set (HeightOneSpectrum (𝓞 K)))
    (hKum2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ Kum)
    (hfull : ∀ v hv, v.1 ∉ Kum → (c v hv).U = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
    (hkt : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, n < 0 ∨ 1 < n → Subsingleton ((c v hv).U.X n))
    (hkc : ∀ v hv, v.1 ∈ Kum → KummerResidualCount (c v hv).U (twoDeg v.1))
    (hRS : ∀ v ∈ R, v ∉ S₀) (v : Places K S) :
    (((condRkR hS W j α c R v 0 : ℤ) - condRkR hS W j α c R v 1 + condRkR hS W j α c R v 2 -
        condRkR hS W j α c R v 3) - ((locRk hS W v 0 : ℤ) - locRk hS W v 1 + locRk hS W v 2)) =
        twoDeg v.1 ∧
      condRkR hS W j α c R v (-1) = 0 := by
  by_cases hR : v.1 ∈ R
  · have e : ∀ n, condRkR hS W j α c R v n = locRk hS W v n :=
      condRkR_eq_locRk hS W j α c R hT hM hE2 v hR
    obtain ⟨-, -, -, l3, lm⟩ := locAtTriv_dims hS h28 h23 hlcd hWc hE2 v
    change locRk hS W v 3 = 0 at l3
    change locRk hS W v (-1) = 0 at lm
    have hd : twoDeg v.1 = 0 := twoDeg_of_not_mem fun h => hRS v.1 hR (h2 v.1 h)
    refine ⟨?_, (e (-1)).trans lm⟩
    rw [e 0, e 1, e 2, e 3, hd]
    omega
  · have p := condRk_place hS W j α c hT hM hE2 hWc h28 h23 hlcd h2 Kum hKum2 hfull hkt hkc v
    rw [condRkR_eq_condRk hS W j α c R v hR 0, condRkR_eq_condRk hS W j α c R v hR 1,
      condRkR_eq_condRk hS W j α c R v hR 2, condRkR_eq_condRk hS W j α c R v hR 3,
      condRkR_eq_condRk hS W j α c R v hR (-1)]
    exact ⟨p.1, p.2.2⟩

/-- **The sum of the per-place identities** over the places of `S`: `2`, the sum of the local
degrees above `2` over a quadratic field. Kind: PROVED. -/
theorem condRkR_sum [Fintype (Places K S)]
    (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hK2 : Module.finrank ℚ K = 2)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S₀)
    (Kum : Set (HeightOneSpectrum (𝓞 K)))
    (hKum2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ Kum)
    (hfull : ∀ v hv, v.1 ∉ Kum → (c v hv).U = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
    (hkt : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, n < 0 ∨ 1 < n → Subsingleton ((c v hv).U.X n))
    (hkc : ∀ v hv, v.1 ∈ Kum → KummerResidualCount (c v hv).U (twoDeg v.1))
    (hRS : ∀ v ∈ R, v ∉ S₀) :
    (((∑ v, condRkR hS W j α c R v 0 : ℕ) : ℤ) - (∑ v, condRkR hS W j α c R v 1 : ℕ) +
        (∑ v, condRkR hS W j α c R v 2 : ℕ) - (∑ v, condRkR hS W j α c R v 3 : ℕ)) -
        (((∑ v, locRk hS W v 0 : ℕ) : ℤ) - (∑ v, locRk hS W v 1 : ℕ) +
          (∑ v, locRk hS W v 2 : ℕ)) = 2 := by
  have h2S : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S := fun v hv =>
    hS (h2 v hv)
  have place := condRkR_place hS W j α c R hT hM hE2 hWc h28 h23 hlcd h2 Kum hKum2 hfull hkt
    hkc hRS
  have e1 : ∑ v : Places K S, ((((condRkR hS W j α c R v 0 : ℤ) - condRkR hS W j α c R v 1 +
      condRkR hS W j α c R v 2 - condRkR hS W j α c R v 3) -
      ((locRk hS W v 0 : ℤ) - locRk hS W v 1 + locRk hS W v 2))) =
      ∑ v : Places K S, (twoDeg v.1 : ℤ) :=
    Finset.sum_congr rfl fun v _ => (place v).1
  have hd : ∑ v : Places K S, (twoDeg v.1 : ℤ) = 2 := by exact_mod_cast sum_twoDeg hK2 h2S
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at e1
  push_cast
  linarith

/-- **The residual Euler characteristic of the relaxed Selmer complex vanishes** (tex 4519–4575):
with `hⁿ` its residual ranks, `h⁰ + h² = h¹ + h³`. Kind: PROVED from the named prints and the
hypotheses at the Kummer places. -/
theorem residualSelR_euler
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
    (hRS : ∀ v ∈ R, v ∉ S₀) :
    let r := fun n : ℤ => Module.finrank (ResidueField (Acoef (j + 1)))
      (residualCohomologyAt (selCx (galoisSelData K S (Acoef (j + 1)) (MinS hS W (j + 1) α)
        (relConds hS W j α c R))) n)
    r 0 + r 2 = r 1 + r 3 := by
  classical
  intro r
  let _ : Fintype (Places K S) := hSfin.fintype
  have h2S : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S := fun v hv =>
    hS (h2 v hv)
  have hfin := relConds_finite hS W j α c R hT hM hE2 hloc Kum hfull hkf
  have place := condRkR_place hS W j α c R hT hM hE2 hWc h28 h23 hlcd h2 Kum hKum2 hfull hkt
    hkc hRS
  have hzero : ∀ {X : Type} [AddCommGroup X] [Module (ResidueField (Acoef (j + 1))) X]
      [Module.Finite (ResidueField (Acoef (j + 1))) X],
      Module.finrank (ResidueField (Acoef (j + 1))) X = 0 → Subsingleton X :=
    fun h => Module.finrank_zero_iff.mp h
  obtain ⟨-, ge, g3, gm, -⟩ := globRk_facts h410 h51 hK2 hTC hSfin h2S
  have hG := resDataR_G hS W j α c R hT hM hE2 hWc
  have hGf := resDataR_G_finite hS W j α c R hT hM hE2 hglob hSfin h2S
  have hL := resDataR_L hS W j α c R hT hM hE2 hloc
  have hLf := resDataR_L_finite hS W j α c R hT hM hE2 hloc hSfin
  have hyp : SelCountHyp (resDataR hS W j α c R) := by
    refine ⟨hGf, resDataR_U_finite hS W j α c R hfin, hLf, ?_, ?_, ?_, ?_⟩
    · have := hGf (-1)
      exact hzero ((hG (-1)).trans gm)
    · have := resDataR_U_finite hS W j α c R hfin (-1)
      exact hzero ((resDataR_U hS W j α c R hfin (-1)).trans
        (Finset.sum_eq_zero fun v _ => (place v).2))
    · have := hLf (-1)
      exact hzero ((hL (-1)).trans (Finset.sum_eq_zero
        fun v _ => (locAtTriv_dims hS h28 h23 hlcd hWc hE2 v).2.2.2.2))
    · have := hLf 3
      exact hzero ((hL 3).trans (Finset.sum_eq_zero
        fun v _ => (locAtTriv_dims hS h28 h23 hlcd hWc hE2 v).2.2.2.1))
  have hE := selCx_euler hyp
  simp only [hG, resDataR_U hS W j α c R hfin, hL] at hE
  have sE := condRkR_sum hS W j α c R hT hM hE2 hWc h28 h23 hlcd hK2 h2 Kum hKum2 hfull hkt hkc
    hRS
  have key := euler_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hE ge (by exact_mod_cast g3) sE
  have e : ∀ n, r n = Module.finrank (ResidueField (Acoef (j + 1)))
      ((selCx (resDataR hS W j α c R)).toCC.homology n) :=
    fun n => (residualSelEquiv _ n).finrank_eq
  rw [e 0, e 1, e 2, e 3]
  exact_mod_cast key

end General

end ZInQ.Contrib.OneProof.Ms7Mx.EM

import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.RankBound
import ZInQKernel.Contrib.CloudB3E1Torsion.StagedResidual
import ZInQKernel.Contrib.CloudB3E2Norm.StagedBounds

/-!
# The pinned residual bound for the staged support complexes `C_∅`

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-residual-bound` (tex 4453–4648; PDF p. 61,
l. 33–37: "The estimate applies before inverting `t` to the smaller-support model, uniformly in
the moving prime and in the order of its finite character"), with the local table (tex 4561–4573)
and the support of tex 4470–4472 (`S₀` the places above `2N`, the moving prime and the derivative
primes); Lemma `ex:limits-inner-limit` (tex 4391–4406).

The producer bound `oldSelmerRankBound` charges every place of the support with the Kummer term
`dim 𝔽₂ ⊗ E^{(h)}(K_v)`, also at the places with the full condition. The text charges it only at
the old Kummer places (the table: "unramified, `w ∤ 2`: `12`", "full, `w ∤ 2`: `16`"). This file:

* `actualSelmer_finrank_le_of_places` (PROVED): the residual Selmer bound of the actual old-support
  complexes with an arbitrary per-place bound for the old conditions and `dim 𝔽₂²` at the
  unramified places (the proof of the contributor's `actualStandardOldSelmer_hB`, with the
  per-place bounds as inputs);
* `fullAt_residual_bound` (PROVED): the full condition costs only the local maximum;
* `stagedRef_finrank_le` (PROVED): for the staged presentation at the stage `s`, the reference
  complex (Kummer at `Pk`, full on the rest of `S₀ s`, unramified at the places of the chain) has
  residual ranks at most `2(|S s| + r) + 8|S s| + 10|S s| + c_{Pk}` (`c_{Pk}` the Kummer terms of
  the fixed places above `2N`);
* `resRk_staged_empty_eq` (PROVED): the residual ranks of `stagedCx P s ∅` are those of the
  reference complex (lane E1's `genCxResidualIso_staged_of_standardOld`);
* `ncard_S_le_of_pinned` (PROVED): with the support pinned, `|S s| ≤ |S₁| + 2 + |ι × Bool|`;
* **`stagedResidualBound_empty_of_pinned`** (PROVED from the named prints): with the support
  pinned, finitely many chain indices and distinct chain places,
  `StagedResidualBound P ∅ G` for every `G`.

Kinds: PROVED (from the named prints Milne ADT I.2.1, I.2.3, I.2.8, I.4.10, I.4.15, I.5.1 and the
local cohomological dimension).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx selCx)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  gcxBaseChange ResidualCohomologyFinite)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex IsQuadraticRadicand ramifiedPrimes)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open scoped TensorProduct PowerSeries.WithPiTopology

/-! ### The residual Selmer bound with per-place bounds -/

section Places

open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra
open ZInQ.Contrib.RC53Assist.InnerLimitArith ZInQ.Contrib.RC53Assist.ResidualFiniteness
open ZInQ.Contrib.CloudB3RC53.SelmerDuality

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (W : WeierstrassCurve K) [W.IsElliptic]

/-- **The residual Selmer bound of the actual old-support complexes with per-place bounds**
(tex 4593–4597): the proof of `actualStandardOldSelmer_hB`, with a bound `b v` for each old
condition and for the unramified condition. Kind: PROVED. -/
theorem actualSelmer_finrank_le_of_places (j : ℕ) (α : GKS K S₀ →* (Acoef (j + 1))ˣ)
    [IsOpenKer α]
    (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) (h410 : MilneADT_I_4_10_totallyComplex)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hK : IsTotallyComplex K) (hSfin : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (c : ∀ v : Places K S, v.1 ∈ S₀ → CondAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
    (b : Places K S → ℕ) (n : ℤ)
    (hc : ∀ v (hv : v.1 ∈ S₀),
      Module.Finite (ResidueField (Acoef (j + 1)))
        ((gcxBaseChange (ResidueField (Acoef (j + 1))) (c v hv).U).toCC.homology n) ∧
      Module.finrank (ResidueField (Acoef (j + 1)))
        ((gcxBaseChange (ResidueField (Acoef (j + 1))) (c v hv).U).toCC.homology n) ≤ b v)
    (hb : ∀ v : Places K S, v.1 ∉ S₀ →
      Module.finrank (ZMod 2) (inflatedResidualModule hS W) ≤ b v) :
    letI : Fintype (Places K S) := hSfin.fintype
    Module.finrank (ResidueField (Acoef (j + 1)))
        (residualCohomologyAt (selCx (actualSelData hS W (j + 1) α c)) n) ≤
      fixedGlobalRankBound K S (inflatedResidualModule hS W) +
        fixedLocalRankBound K S (inflatedResidualModule hS W) + ∑ v : Places K S, b v := by
  classical
  let : Fintype (Places K S) := hSfin.fintype
  let A := Acoef (j + 1)
  let _ : TopologicalSpace A := acoefTop (j + 1)
  have : DiscreteTopology A := acoefTop_discrete (j + 1)
  let k := ResidueField A
  let M₀ := Mcoef K S₀ W (j + 1) α
  let Mj := MinS hS W (j + 1) α
  let Mb := inflatedResidualModule hS W
  let Δ := actualConditions hS W (j + 1) α c
  let D := galoisSelData K S A Mj Δ
  let EG := inflatedGlobalResidualEquiv hS W j α hT hM hE2
  let EL := inflatedLocalSumResidualEquiv hS W j α hT hM hE2
  have : Finite k := ZInQ.Contrib.RC53Assist.ResidualFiniteness.finite_residueField
  have : Finite Mj := inferInstanceAs (Finite M₀)
  have : Finite Mb := inferInstanceAs (Finite (TwoTorsionResidual K S₀ W))
  have hGF := fixedGlobalCohomology_finite K S Mb hglob hSfin h2 n
  have hLF : ∀ a, Finite ((fixedLocalSumCx K S Mb).toCC.homology a) :=
    fixedLocalCohomology_finite K S Mb hloc hSfin
  have hDG : Module.Finite k ((gcxBaseChange k D.G).toCC.homology n) := by
    have : Finite ((gcxBaseChange k D.G).toCC.homology n) :=
      Finite.of_injective _ (EG.homology n).injective
    exact Module.Finite.of_finite
  have hDL : Module.Finite k ((gcxBaseChange k D.L).toCC.homology (n - 1)) := by
    have := hLF (n - 1)
    have : Finite ((gcxBaseChange k D.L).toCC.homology (n - 1)) :=
      Finite.of_injective _ (EL.homology (n - 1)).injective
    exact Module.Finite.of_finite
  have hV : ∀ v, Module.Finite k ((gcxBaseChange k (Δ.U v)).toCC.homology n) ∧
      Module.finrank k ((gcxBaseChange k (Δ.U v)).toCC.homology n) ≤ b v := by
    intro v
    let P : GCx A → Prop := fun C =>
      Module.Finite k ((gcxBaseChange k C).toCC.homology n) ∧
      Module.finrank k ((gcxBaseChange k C).toCC.homology n) ≤ b v
    change P (urOutside hS A M₀ c v).U
    by_cases hv : v.1 ∈ S₀
    · have heq : (urOutside hS A M₀ c v).U = (c v hv).U := by
        simp only [urOutside, dite_eq_left hv]
      exact (congrArg P heq).mpr (hc v hv)
    · have heq : (urOutside hS A M₀ c v).U = (urAt hS A M₀ v hv).U := by
        simp only [urOutside, dite_eq_right hv]
      have hF := ZInQ.Contrib.RC53Assist.ResidualFiniteness.urAt_residualCohomologyFinite
        (k := A) hS M₀ v hv n
      have hr := urAt_residual_rank hS (j + 1) M₀ v hv n
      have he : Module.finrank k (ZInQ.Contrib.RC53Assist.ResidualFiniteness.BCoef
          (Acoef (j + 1)) k M₀) = Module.finrank (ZMod 2) Mb :=
        scalar_finrank_eq (stageResidueFieldEquiv (j + 1))
          (stageCoefResidualEquiv j α hT hM hE2)
      have hp : P (urAt hS A M₀ v hv).U := ⟨hF, (hr.trans_eq he).trans (hb v hv)⟩
      exact (congrArg P heq).mpr hp
  let eU := ZInQ.Contrib.RC53Assist.ResidualFiniteness.homologyIsoOfBijective
    (ZInQ.Contrib.RC53Assist.ResidualFiniteness.piBaseChangeHom k Δ.U)
    (ZInQ.Contrib.RC53Assist.ResidualFiniteness.piBaseChangeHom_bijective k Δ.U) n
  have hUtarget : Finite ((piCx fun v => gcxBaseChange k (Δ.U v)).toCC.homology n) :=
    finite_homology_piCx _ n
      (fun v => by have := (hV v).1; exact Module.finite_of_finite k)
  have hDU : Module.Finite k ((gcxBaseChange k D.U).toCC.homology n) := by
    have : Finite ((gcxBaseChange k D.U).toCC.homology n) :=
      Finite.of_injective _ eU.toLinearEquiv.injective
    exact Module.Finite.of_finite
  have hUb : Module.finrank k ((gcxBaseChange k D.U).toCC.homology n) ≤ ∑ v : Places K S, b v := by
    change Module.finrank k ((gcxBaseChange k (piCx Δ.U)).toCC.homology n) ≤ _
    rw [eU.toLinearEquiv.finrank_eq]
    exact (piCx_finrank_homology_le _ n (fun v => (hV v).1)).trans
      (Finset.sum_le_sum fun v _ => (hV v).2)
  have hGb : Module.finrank k ((gcxBaseChange k D.G).toCC.homology n) ≤
      fixedGlobalRankBound K S Mb := by
    change Module.finrank (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        (globalCx (Acoef (j + 1)) (GKS K S) (MinS hS W (j + 1) α))).toCC.homology n) ≤ _
    rw [EG.finrank_homology n]
    exact finrank_le_finiteRangeRankBound _ 0 2
      (globalBinary_homology_range K S Mb h410 hK hSfin h2) n
  have hLb : Module.finrank k ((gcxBaseChange k D.L).toCC.homology (n - 1)) ≤
      fixedLocalRankBound K S Mb := by
    change Module.finrank (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        (localSumCx (Acoef (j + 1)) (GKS K S) (fun v : Places K S => Gloc K v.1)
          (fun v => locMap K S v.1) (MinS hS W (j + 1) α))).toCC.homology (n - 1)) ≤ _
    rw [EL.finrank_homology (n - 1)]
    exact finrank_le_finiteRangeRankBound _ 0 2 (fixedLocalCohomology_range K S Mb hlcd) (n - 1)
  have hs := residualSelmer_finrank_le D n
  change Module.finrank k (residualCohomologyAt (selCx D) n) ≤
    fixedGlobalRankBound K S Mb + fixedLocalRankBound K S Mb + ∑ v : Places K S, b v
  exact (hs.trans (Nat.add_le_add (Nat.add_le_add hGb hUb) hLb)).trans_eq (by omega)

/-- **The residual Selmer bound for arbitrary Galois local conditions with per-place bounds**
(tex 4593–4597): the same proof for any conditions `Δ` on the inflated module. Kind: PROVED. -/
theorem galoisSelmer_finrank_le_of_places (j : ℕ) (α : GKS K S₀ →* (Acoef (j + 1))ˣ)
    [IsOpenKer α]
    (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) (h410 : MilneADT_I_4_10_totallyComplex)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hK : IsTotallyComplex K) (hSfin : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    [TopologicalSpace (Acoef (j + 1))] [DiscreteTopology (Acoef (j + 1))]
    (Δ : GaloisLocalConditions K S (Acoef (j + 1)) (MinS hS W (j + 1) α))
    (b : Places K S → ℕ) (n : ℤ)
    (hΔ : ∀ v, Module.Finite (ResidueField (Acoef (j + 1)))
        ((gcxBaseChange (ResidueField (Acoef (j + 1))) (Δ.U v)).toCC.homology n) ∧
      Module.finrank (ResidueField (Acoef (j + 1)))
        ((gcxBaseChange (ResidueField (Acoef (j + 1))) (Δ.U v)).toCC.homology n) ≤ b v) :
    letI : Fintype (Places K S) := hSfin.fintype
    Module.finrank (ResidueField (Acoef (j + 1)))
        (residualCohomologyAt (selCx (galoisSelData K S (Acoef (j + 1)) (MinS hS W (j + 1) α) Δ))
          n) ≤
      fixedGlobalRankBound K S (inflatedResidualModule hS W) +
        fixedLocalRankBound K S (inflatedResidualModule hS W) + ∑ v : Places K S, b v := by
  classical
  let : Fintype (Places K S) := hSfin.fintype
  let A := Acoef (j + 1)
  let k := ResidueField A
  let M₀ := Mcoef K S₀ W (j + 1) α
  let Mj := MinS hS W (j + 1) α
  let Mb := inflatedResidualModule hS W
  let D := galoisSelData K S A Mj Δ
  let EG := inflatedGlobalResidualEquiv hS W j α hT hM hE2
  let EL := inflatedLocalSumResidualEquiv hS W j α hT hM hE2
  have : Finite k := ZInQ.Contrib.RC53Assist.ResidualFiniteness.finite_residueField
  have : Finite Mj := inferInstanceAs (Finite M₀)
  have : Finite Mb := inferInstanceAs (Finite (TwoTorsionResidual K S₀ W))
  have hLF : ∀ a, Finite ((fixedLocalSumCx K S Mb).toCC.homology a) :=
    fixedLocalCohomology_finite K S Mb hloc hSfin
  have hGF := fixedGlobalCohomology_finite K S Mb hglob hSfin h2 n
  have hDG : Module.Finite k ((gcxBaseChange k D.G).toCC.homology n) := by
    have : Finite ((gcxBaseChange k D.G).toCC.homology n) :=
      Finite.of_injective _ (EG.homology n).injective
    exact Module.Finite.of_finite
  have hDL : Module.Finite k ((gcxBaseChange k D.L).toCC.homology (n - 1)) := by
    have := hLF (n - 1)
    have : Finite ((gcxBaseChange k D.L).toCC.homology (n - 1)) :=
      Finite.of_injective _ (EL.homology (n - 1)).injective
    exact Module.Finite.of_finite
  let eU := ZInQ.Contrib.RC53Assist.ResidualFiniteness.homologyIsoOfBijective
    (ZInQ.Contrib.RC53Assist.ResidualFiniteness.piBaseChangeHom k Δ.U)
    (ZInQ.Contrib.RC53Assist.ResidualFiniteness.piBaseChangeHom_bijective k Δ.U) n
  have hUtarget : Finite ((piCx fun v => gcxBaseChange k (Δ.U v)).toCC.homology n) :=
    finite_homology_piCx _ n
      (fun v => by have := (hΔ v).1; exact Module.finite_of_finite k)
  have hDU : Module.Finite k ((gcxBaseChange k D.U).toCC.homology n) := by
    have : Finite ((gcxBaseChange k D.U).toCC.homology n) :=
      Finite.of_injective _ eU.toLinearEquiv.injective
    exact Module.Finite.of_finite
  have hUb : Module.finrank k ((gcxBaseChange k D.U).toCC.homology n) ≤ ∑ v : Places K S, b v := by
    change Module.finrank k ((gcxBaseChange k (piCx Δ.U)).toCC.homology n) ≤ _
    rw [eU.toLinearEquiv.finrank_eq]
    exact (piCx_finrank_homology_le _ n (fun v => (hΔ v).1)).trans
      (Finset.sum_le_sum fun v _ => (hΔ v).2)
  have hGb : Module.finrank k ((gcxBaseChange k D.G).toCC.homology n) ≤
      fixedGlobalRankBound K S Mb := by
    change Module.finrank (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        (globalCx (Acoef (j + 1)) (GKS K S) (MinS hS W (j + 1) α))).toCC.homology n) ≤ _
    rw [EG.finrank_homology n]
    exact finrank_le_finiteRangeRankBound _ 0 2
      (globalBinary_homology_range K S Mb h410 hK hSfin h2) n
  have hLb : Module.finrank k ((gcxBaseChange k D.L).toCC.homology (n - 1)) ≤
      fixedLocalRankBound K S Mb := by
    change Module.finrank (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        (localSumCx (Acoef (j + 1)) (GKS K S) (fun v : Places K S => Gloc K v.1)
          (fun v => locMap K S v.1) (MinS hS W (j + 1) α))).toCC.homology (n - 1)) ≤ _
    rw [EL.finrank_homology (n - 1)]
    exact finrank_le_finiteRangeRankBound _ 0 2 (fixedLocalCohomology_range K S Mb hlcd) (n - 1)
  have hs := residualSelmer_finrank_le D n
  change Module.finrank k (residualCohomologyAt (selCx D) n) ≤
    fixedGlobalRankBound K S Mb + fixedLocalRankBound K S Mb + ∑ v : Places K S, b v
  exact (hs.trans (Nat.add_le_add (Nat.add_le_add hGb hUb) hLb)).trans_eq (by omega)

/-- **The full condition costs only the local maximum** (tex 4561–4573, row "full"): the residual
cohomology of the full condition is finite and bounded by `oldLocalRankMaximum`. Kind: PROVED
(the full case of the contributor's `standardOldAt_residual_bound`). -/
theorem fullAt_residual_bound (j : ℕ) (α : GKS K S₀ →* (Acoef (j + 1))ˣ) [IsOpenKer α]
    (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) (v : Places K S)
    (hloc : MilneLocalFiniteness) (hlcd : MilneLocalDimensionTwo) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1)))
        ((gcxBaseChange (ResidueField (Acoef (j + 1)))
          (fullAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v).U).toCC.homology n) ∧
    Module.finrank (ResidueField (Acoef (j + 1)))
        ((gcxBaseChange (ResidueField (Acoef (j + 1)))
          (fullAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v).U).toCC.homology n) ≤
      oldLocalRankMaximum hS W v := by
  let k := ResidueField (Acoef (j + 1))
  let Mj := MinS hS W (j + 1) α
  let Mb := inflatedResidualModule hS W
  have : Finite Mb := inferInstanceAs (Finite (TwoTorsionResidual K S₀ W))
  have : Finite (ZInQ.Manuscript.RC.SelmerComplex.ResMod (locMap K S v.1) Mb) :=
    inferInstanceAs (Finite Mb)
  change Module.Finite k ((gcxBaseChange k (locAt K S (Acoef (j + 1)) Mj v)).toCC.homology n) ∧
    Module.finrank k ((gcxBaseChange k (locAt K S (Acoef (j + 1)) Mj v)).toCC.homology n) ≤ _
  let e := inflatedLocalResidualEquiv hS W j α hT hM hE2 v
  have hF := hloc K v.1 (ZMod 2) (ZInQ.Manuscript.RC.SelmerComplex.ResMod (locMap K S v.1) Mb)
    inferInstance n
  have hSrc : Finite ((gcxBaseChange k (locAt K S (Acoef (j + 1)) Mj v)).toCC.homology n) :=
    Finite.of_injective _ (e.homology n).injective
  have hRange : ∀ a : ℤ, a < 0 ∨ 2 < a →
      Subsingleton ((locAt K S (ZMod 2) Mb v).toCC.homology a) := by
    intro a ha
    rcases ha with ha | ha
    · exact natCx_homology_subsingleton_neg _ a ha
    · exact hlcd K v.1 (ZMod 2) (ZInQ.Manuscript.RC.SelmerComplex.ResMod (locMap K S v.1) Mb)
        inferInstance a ha
  have hr := finrank_le_finiteRangeRankBound (locAt K S (ZMod 2) Mb v) 0 2 hRange n
  have he := e.finrank_homology n
  exact ⟨Module.Finite.of_finite, he.trans_le hr⟩

end Places

/-! ### The staged presentation -/

section Staged

open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Contrib.CloudB3E1Torsion (stW stH stagedLabel stagedIota stagedIota_smul
  genCxResidualIso_staged_of_standardOld)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)

attribute [local instance] acoefTop acoefTop_discrete

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The curve `E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` over `K` in root form** (tex 1765–1767): its two-torsion
is rational. Kind: PROVED. -/
theorem stW_eq_cubic :
    (stW (ℓ := ℓ) (C := C)) = cubicCurve (0 : C.K) (ℓ : C.K) (-3 * (ℓ : C.K)) := by
  ext <;> simp [stW, WeierstrassCurve.baseChange, WeierstrassCurve.map, ZInQ.Manuscript.curve,
    cubicCurve] <;> ring

open scoped Classical in
/-- **The Kummer term of a fixed place** (tex 4552–4555): `dim 𝔽₂ ⊗ E^{(h)}(K_w)` for the local
twist at `w`. It depends on the place only, not on the stage. Kind: definition. -/
def pkTerm (w : HeightOneSpectrum (𝓞 C.K)) : ℕ :=
  Module.finrank (ZMod 2) (ZMod 2 ⊗[ℤ] (localTwist (stW (ℓ := ℓ) (C := C))
    (stH (Fam := Fam) (x := x) (C := C)) w).toAffine.Point)

omit [(Ecurve ℓ).IsElliptic] in
/-- `E[2]` is defined over `K_{S₀ s}` (the presentation's `full`). Kind: PROVED. -/
theorem staged_fullTorsion_two (s : ℕ) : FullTorsion C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) 2 := by
  simpa using (P.full s).full 1

open scoped Classical in
/-- **The reference complex of the stage `s` at the precision `j + 1` has residual ranks bounded
in terms of `|S s|` only** (tex 4478–4582): Kummer at the fixed places `Pk`, full on the rest of
`S₀ s`, unramified at the places of the chain. Kind: PROVED from the prints. -/
theorem stagedRef_finrank_le (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) (α : 𝓞 C.K) (hα : IsQuadraticRadicand C.K D.kfin α)
    (hPk : P.Pk.Finite) (s j : ℕ) (hSfin : (P.S s).Finite) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))
          (fun v _ => standardOldAt C.K (P.S s) (Acoef (j + 1))
            (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) v
            (stagedLabel P s v) (localTwist (stW (ℓ := ℓ) (C := C))
              (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P s j v)
            (stagedIota_smul P s j v)))) n) ≤
      2 * ((P.S s).ncard + (ramifiedPrimes C.K D.kfin).card) + 8 * (P.S s).ncard +
        10 * (P.S s).ncard + ∑ w ∈ hPk.toFinset, pkTerm (Fam := Fam) (x := x) (C := C) w := by
  have hW : (stW (ℓ := ℓ) (C := C)) = cubicCurve (0 : C.K) (ℓ : C.K) (-3 * (ℓ : C.K)) := stW_eq_cubic
  have hT : FullTorsion C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ (j + 1)) := (P.full s).full (j + 1)
  have hM : FullTorsion C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ j) := (P.full s).full j
  have hE2 : FullTorsion C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) 2 := staged_fullTorsion_two P s
  have hTC : IsTotallyComplex C.K := ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt P.hr hk0
  have h2 : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S s := fun v hv =>
    P.hS s (ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof (stW (ℓ := ℓ) (C := C)) v hv)
  have hK2 : Module.finrank ℚ C.K = 2 := hα.1
  have hMb : Module.finrank (ZMod 2) (inflatedResidualModule (P.hS s) (stW (ℓ := ℓ) (C := C))) = 2 :=
    (torsTwoLinear (P.hS s) (stW (ℓ := ℓ) (C := C)) hE2).finrank_eq.trans
      ZInQ.Contrib.CloudB3RC53.RankCounts.finrank_zmod2_sq
  let b : Places C.K (P.S s) → ℕ := fun v =>
    oldLocalRankMaximum (P.hS s) (stW (ℓ := ℓ) (C := C)) v + Module.finrank (ZMod 2) (inflatedResidualModule (P.hS s) (stW (ℓ := ℓ) (C := C))) +
      (if v.1 ∈ P.Pk then pkTerm (Fam := Fam) (x := x) (C := C) v.1 else 0)
  have hmain := actualSelmer_finrank_le_of_places (P.hS s) (stW (ℓ := ℓ) (C := C)) j (P.alphaF s (j + 1)) hT hM hE2
    h410 hlcd hloc hglob hTC hSfin h2 _ b n
    (fun v hv => by
      by_cases hP : v.1 ∈ P.Pk
      · have hr := standardOldAt_residual_bound (P.hS s) (stW (ℓ := ℓ) (C := C)) j (P.alphaF s (j + 1)) hT hM hE2 v
          (stagedLabel P s v) (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1))
          (stagedIota P s j v) (stagedIota_smul P s j v) hloc hlcd n
        refine ⟨hr.1, hr.2.trans (le_of_eq ?_)⟩
        simp only [b, hP, ↓reduceIte]
        rfl
      · have e2 : standardOldAt C.K (P.S s) (Acoef (j + 1))
            (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) v
            (stagedLabel P s v) (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := Fam) (x := x) (C := C)) v.1)
            (2 ^ (j + 1)) (stagedIota P s j v) (stagedIota_smul P s j v) =
            fullAt C.K (P.S s) (Acoef (j + 1)) (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) v := by
          unfold standardOldAt stagedLabel
          simp only [hP, ↓reduceIte]
          rfl
        rw [e2]
        have hr := fullAt_residual_bound (P.hS s) (stW (ℓ := ℓ) (C := C)) j (P.alphaF s (j + 1)) hT hM hE2 v hloc hlcd n
        exact ⟨hr.1, hr.2.trans (by simp only [b]; omega)⟩)
    (fun v _ => by simp only [b]; omega)
  let _ : Fintype (Places C.K (P.S s)) := hSfin.fintype
  have hG := fixedGlobalRankBound_le (P.hS s) h410 h51 hW hE2 D.kfin α hα hTC hSfin h2
  have hL := fixedLocalRankBound_le (P.hS s) h28 h23 hlcd hloc hK2 hW hE2 hSfin
  have hcard : Fintype.card (Places C.K (P.S s)) = (P.S s).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsplit : ∑ v : Places C.K (P.S s), b v ≤
      ∑ _v : Places C.K (P.S s), 10 +
        ∑ v : Places C.K (P.S s), (if v.1 ∈ P.Pk then pkTerm (Fam := Fam) (x := x) (C := C) v.1
          else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := oldLocalRankMaximum_le (P.hS s) h28 h23 hlcd hK2 hW hE2 v
    simp only [b]
    omega
  have hPkSum : ∑ v : Places C.K (P.S s), (if v.1 ∈ P.Pk then pkTerm (Fam := Fam) (x := x)
      (C := C) v.1 else 0) ≤ ∑ w ∈ hPk.toFinset, pkTerm (Fam := Fam) (x := x) (C := C) w := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_image (f := fun w => pkTerm (Fam := Fam) (x := x) (C := C) w)
      (fun a _ b _ h => Subtype.ext h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact hPk.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
  have h10 : ∑ _v : Places C.K (P.S s), (10 : ℕ) = 10 * (P.S s).ncard := by
    rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_comm]
  omega

open scoped Classical in
/-- **The reference complexes have finite residual cohomology** (Milne ADT I.2.1 and I.4.15).
Kind: PROVED from the prints. -/
theorem stagedRef_finite (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (s : ℕ) (hSfin : (P.S s).Finite) (j : ℕ) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))
          (fun v _ => standardOldAt C.K (P.S s) (Acoef (j + 1))
            (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) v
            (stagedLabel P s v) (localTwist (stW (ℓ := ℓ) (C := C))
              (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P s j v)
            (stagedIota_smul P s j v)))) n) := by
  have hT : FullTorsion C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ (j + 1)) := (P.full s).full (j + 1)
  have hM : FullTorsion C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ j) := (P.full s).full j
  have hE2 := staged_fullTorsion_two P s
  have h2 : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S s := fun v hv =>
    P.hS s (ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
      (stW (ℓ := ℓ) (C := C)) v hv)
  let A := Acoef (j + 1)
  let M₀ := Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))
  let c := fun (v : Places C.K (P.S s)) (_ : v.1 ∈ P.S₀ s) =>
    standardOldAt C.K (P.S s) (Acoef (j + 1))
      (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) v
      (stagedLabel P s v) (localTwist (stW (ℓ := ℓ) (C := C))
        (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P s j v)
      (stagedIota_smul P s j v)
  have : Finite A := inferInstanceAs (Finite (Acoef (j + 1)))
  have : Finite M₀ := inferInstanceAs (Finite M₀)
  have hfinRes : ResidualCohomologyFinite (selCx (galoisSelData C.K (P.S s) A
      (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1)))
      (actualConditions (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1)) c))) := by
    refine ZInQ.Contrib.RC53Assist.ResidualFiniteness.galoisSelmer_residualCohomologyFinite C.K
      (P.S s) (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) hloc hglob
      hSfin ?_ _ ?_
    · obtain ⟨e, he⟩ := ZInQ.Contrib.RC53Assist.InnerLimitArith.card_mcoef_eq_two_pow (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))
      intro v hv
      have he' : Nat.card (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) =
          2 ^ e := he
      rw [he', Nat.cast_pow, Nat.cast_ofNat] at hv
      exact h2 v (v.isPrime.mem_of_pow_mem e hv)
    · intro v
      change ResidualCohomologyFinite (urOutside (P.hS s) A M₀ c v).U
      by_cases hv : v.1 ∈ P.S₀ s
      · have heq : (urOutside (P.hS s) A M₀ c v).U = (c v hv).U := by
          simp only [urOutside, dite_eq_left hv]
        rw [heq]
        exact fun m => (standardOldAt_residual_bound (P.hS s) (stW (ℓ := ℓ) (C := C)) j
          (P.alphaF s (j + 1)) hT hM hE2 v (stagedLabel P s v)
          (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := Fam) (x := x) (C := C)) v.1)
          (2 ^ (j + 1)) (stagedIota P s j v) (stagedIota_smul P s j v) hloc hlcd m).1
      · have heq : (urOutside (P.hS s) A M₀ c v).U = (urAt (P.hS s) A M₀ v hv).U := by
          simp only [urOutside, dite_eq_right hv]
        rw [heq]
        exact ZInQ.Contrib.RC53Assist.ResidualFiniteness.urAt_residualCohomologyFinite
          (k := A) (P.hS s) M₀ v hv
  exact (Module.Finite.equiv_iff (residualHomologyEquiv _ n)).mp (hfinRes n)

open scoped Classical in
/-- **The residual ranks of the staged `C_∅` are those of the reference complex** (tex 4385–4414):
at the stage `s = j + 1`, `dim_k Hⁿ(k ⊗ stagedCx P s ∅)` is the residual rank of the reference
complex at the precision `s`. Kind: PROVED (lane E1's `genCxResidualIso_staged_of_standardOld`,
with finiteness from `stagedRef_finite`). -/
theorem resRk_staged_empty_eq (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (hpl : Function.Injective P.pl) (j : ℕ)
    (hSfin : (P.S (j + 1)).Finite) (n : ℤ) :
    resRk (fun s => stagedCx P s ∅) (j + 1) n =
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (P.alphaF (j + 1) (j + 1))
          (fun v _ => standardOldAt C.K (P.S (j + 1)) (Acoef (j + 1))
            (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1))) v
            (stagedLabel P (j + 1) v) (localTwist (stW (ℓ := ℓ) (C := C))
              (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P (j + 1) j v)
            (stagedIota_smul P (j + 1) j v)))) n) := by
  have hI := genCxResidualIso_staged_of_standardOld P (j + 1) hpl
    (Rk := fun s' n => Module.finrank (ResidueField (Acoef (s' - 1 + 1))) (residualCohomologyAt
        (selCx (actualSelData (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (s' - 1 + 1)
          (P.alphaF (j + 1) (s' - 1 + 1))
          (fun v _ => standardOldAt C.K (P.S (j + 1)) (Acoef (s' - 1 + 1))
            (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (s' - 1 + 1)
              (P.alphaF (j + 1) (s' - 1 + 1))) v
            (stagedLabel P (j + 1) v) (localTwist (stW (ℓ := ℓ) (C := C))
              (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (s' - 1 + 1))
            (stagedIota P (j + 1) (s' - 1) v) (stagedIota_smul P (j + 1) (s' - 1) v)))) n))
    (fun j' n => stagedRef_finite P hloc hglob hlcd (j + 1) hSfin j' n)
    (fun j' n => rfl)
  refine (resRk_eq (fun s => stagedCx P s ∅) (j + 1) n).trans ?_
  exact hI.rank_eq (j + 1) n

/-! ### Pinned supports -/

omit [(Ecurve ℓ).IsElliptic] in
/-- The places above `2N` are finite (`2N ≠ 0`, since the moving prime does not divide it).
Kind: PROVED. -/
theorem staged_pk_finite : P.Pk.Finite := by
  rw [P.hPk]
  have hN : 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) ≠ 0 := fun h =>
    Ψ.r_not_twoN 0 (by rw [h]; exact dvd_zero _)
  exact ZInQ.Contrib.CloudB3E1RingClass.finite_setOf_natCast_mem hN

omit [(Ecurve ℓ).IsElliptic] in
include P in
/-- **`K = ℚ(√k)` is quadratic** (tex 2720): `√k ∈ K`, `K = ℚ(√k)` and `k < 0`. Kind: PROVED. -/
theorem staged_finrank_eq_two (hk0 : D.kfin < 0) : Module.finrank ℚ C.K = 2 := by
  have hk : ((D.kfin : ℤ) : C.K) = algebraMap ℚ C.K ((D.kfin : ℤ) : ℚ) := (map_intCast _ _).symm
  have hint : IsIntegral ℚ P.r := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    rw [P.hr, hk]
    exact isIntegral_algebraMap
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C ((D.kfin : ℤ) : ℚ)) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
    have h0 : (0 : ℚ) ≤ b ^ 2 := sq_nonneg b
    have h1 : ((D.kfin : ℤ) : ℚ) < 0 := by exact_mod_cast hk0
    linarith
  have haev : Polynomial.aeval P.r (Polynomial.X ^ 2 - Polynomial.C ((D.kfin : ℤ) : ℚ)) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, P.hr, hk, sub_self]
  have hmin : minpoly ℚ P.r = Polynomial.X ^ 2 - Polynomial.C ((D.kfin : ℤ) : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr haev
      (Polynomial.monic_X_pow_sub_C _ two_ne_zero)).symm
  have htop : IntermediateField.adjoin ℚ {P.r} = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic).mpr P.hgen
  have hfr := IntermediateField.adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top', hmin, Polynomial.natDegree_X_pow_sub_C] at hfr
  exact hfr

omit [(Ecurve ℓ).IsElliptic] in
include P in
/-- **The square root of `k` as an integral radicand** (tex 2720). Kind: PROVED. -/
theorem staged_radicand (hk0 : D.kfin < 0) :
    ∃ α : 𝓞 C.K, IsQuadraticRadicand C.K D.kfin α := by
  have hint : IsIntegral ℤ P.r := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    rw [P.hr, ← eq_intCast (algebraMap ℤ C.K)]
    exact isIntegral_algebraMap
  refine ⟨⟨P.r, hint⟩, staged_finrank_eq_two P hk0, ?_, P.hgen⟩
  apply RingOfIntegers.ext
  change P.r ^ 2 = algebraMap (𝓞 C.K) C.K (D.kfin : 𝓞 C.K)
  rw [P.hr, map_intCast]

omit [(Ecurve ℓ).IsElliptic] in
/-- **With the support pinned, the Selmer support of every stage is finite of bounded size**
(tex 4470–4472, 4516–4517): `|S s| ≤ |S₁| + 2 + |ι × Bool|`, at most two places above the moving
prime of the quadratic field. Kind: PROVED. -/
theorem ncard_S_le_of_pinned [Finite P.ι] (hK2 : Module.finrank ℚ C.K = 2)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁) (s : ℕ) :
    (P.S s).ncard ≤ S₁.ncard + 2 + Nat.card (P.ι × Bool) ∧ (P.S s).Finite := by
  have hr := Ψ.r_prime s
  have hpf : (placesOf C.K ((Ψ.r s : ℕ) : ℤ)).Finite := by
    have := ZInQ.Contrib.CloudB3E1RingClass.finite_setOf_natCast_mem (K := C.K) hr.ne_zero
    simpa [placesOf] using this
  have hpc : (placesOf C.K ((Ψ.r s : ℕ) : ℤ)).ncard ≤ 2 := by
    have e : placesOf C.K ((Ψ.r s : ℕ) : ℤ) =
        {v : HeightOneSpectrum (𝓞 C.K) | ((((Ψ.r s : ℕ) : ℤ)) : 𝓞 C.K) ∈ v.asIdeal} := rfl
    rw [e, ZInQ.Contrib.CloudB3RC53.RankCounts.ncard_primesAbove_heightOne C.K hr]
    exact ZInQ.Contrib.CloudB3RC53.RankCounts.nPlaces_le_two_of_finrank hK2 _
  have hrf : (Set.range P.pl).Finite := Set.finite_range _
  have hrc : (Set.range P.pl).ncard ≤ Nat.card (P.ι × Bool) := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by rw [Set.ncard_univ])
  have hsub : P.S s ⊆ (S₁ ∪ placesOf C.K ((Ψ.r s : ℕ) : ℤ)) ∪ Set.range P.pl :=
    Set.union_subset_union_left _ (hpin.2 s)
  have hfin : ((S₁ ∪ placesOf C.K ((Ψ.r s : ℕ) : ℤ)) ∪ Set.range P.pl).Finite :=
    (hpin.1.union hpf).union hrf
  refine ⟨(Set.ncard_le_ncard hsub hfin).trans ?_, hfin.subset hsub⟩
  have h1 := Set.ncard_union_le (S₁ ∪ placesOf C.K ((Ψ.r s : ℕ) : ℤ)) (Set.range P.pl)
  have h2 := Set.ncard_union_le S₁ (placesOf C.K ((Ψ.r s : ℕ) : ℤ))
  omega

/-- **Target: the pinned residual bound for `C_∅`** (tex 4453–4648; PDF p. 61, l. 33–37). If the
support is pinned (`StagedSupportPinned P S₁`), the chain has finitely many indices and distinct
places, and `k < 0`, then one `B` bounds every residual rank `dim_k Hⁿ(k ⊗ stagedCx P s ∅)`, for
every stage `s` and degree `n`: `StagedResidualBound P ∅ G` for every `G`. The bound is
`2(N + r) + 18 N + c_{Pk}` with `N = |S₁| + 2 + |ι × Bool|`, `r` the number of ramified rational
primes of `K` and `c_{Pk}` the Kummer terms of the fixed places above `2N`.
Kind: PROVED from the named prints (Milne ADT I.2.1, I.2.3, I.2.8, I.4.10, I.4.15, I.5.1, the
local cohomological dimension). -/
theorem stagedResidualBound_empty_of_pinned (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁) (G : Set ℕ) :
    StagedResidualBound P ∅ G := by
  obtain ⟨α, hα⟩ := staged_radicand P hk0
  have hK2 : Module.finrank ℚ C.K = 2 := hα.1
  have hPk := staged_pk_finite P
  let N := S₁.ncard + 2 + Nat.card (P.ι × Bool)
  refine ⟨2 * (N + (ramifiedPrimes C.K D.kfin).card) + 8 * N + 10 * N +
    ∑ w ∈ hPk.toFinset, pkTerm (Fam := Fam) (x := x) (C := C) w, fun s _ n => ?_⟩
  cases s with
  | zero =>
    simp only [resRk, ↓reduceDIte]
    exact Nat.zero_le _
  | succ j =>
    obtain ⟨hcard, hSfin⟩ := ncard_S_le_of_pinned P hK2 hpin (j + 1)
    rw [resRk_staged_empty_eq P hloc hglob hlcd hpl j hSfin n]
    have hb := stagedRef_finrank_le P h410 h51 h28 h23 hlcd hloc hglob hk0 α hα hPk (j + 1) j
      hSfin n
    have : (P.S (j + 1)).ncard ≤ N := hcard
    omega

end Staged

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf

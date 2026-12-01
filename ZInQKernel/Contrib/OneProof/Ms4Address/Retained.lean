import ZInQKernel.Contrib.OneProof.Ms4Address.Chains

/-!
# Minimal retained models of the staged full support, and the retained stage structure

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4385–4451: a complex of flat
modules with finite bounded residual cohomology has a bounded finite free model of rank
`dim_k Hⁿ(k ⊗ C)`; bounded ranks are fixed along one nonprincipal ultrafilter), Lemma
`ex:limits-residual-bound` (tex 4453–4648) and Definition `ex:arith-coordinate` (tex 3877–3892).

* **`exists_minimal_models_staged`** (PROVED from the named prints): for a staged presentation
  with finitely many indices, distinct chain places and a pinned support, on a `U`-large subset
  `G'` of any `U`-large set of positive stages there are retained models of the full-support
  complex `stagedCx P s (chainT P.pidx |U_x|)` of one rank tuple `r`, and `r` is the residual rank
  tuple at every stage of `G'`. This is `exists_minimal_retainedModels_of_bound` with the flatness,
  finiteness, vanishing in degrees `−1`, `4` and the rank bound of the tree (the route of
  `retainedModelsExist_staged_of_pinned`, keeping the ranks);
* `hmin_of_resRk` (PROVED): the rank equalities in the form of the field `hmin`;
* `goodAt_of_admissible` (PROVED): the graph primes are good (`q ∤ 6ℓ`);
* `CoordinateDatum` (data): the orientation `σB` of the retained bases and the three coordinate
  pins `hprim`, `hret`, `hnil` of `GenuineStageSTURS` (tex 3877–3892, 4147–4153). These pin the
  free fields `uPrim`, `uTilde` of the base data to the limit coordinates; the text defines
  `u_{prim,x}`, `ũ_x` as these coordinates;
* **`genuineStageSTURSOf`** (definition): `GenuineStageSTURS` from the stage chains, the models
  and the coordinate datum, with `hgood` and `hmin` PROVED.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Address

open NumberField IsDedekindDomain IsLocalRing
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion MilneADT_I_2_8 MilneADT_I_2_3_trivial
  residualCohomologyAt)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}

/-- **Minimal retained models of the staged full support along `U`** (tex 4385–4451,
4453–4648). PROVED from the named prints. -/
theorem exists_minimal_models_staged (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (P : StagedPresentation C D Fam x Ψ) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (G : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) :
    ∃ (r : Fin 4 → ℕ) (G' : Set ℕ), G' ⊆ G ∧ (∀ᶠ s in (U : Filter ℕ), s ∈ G') ∧
      (∀ s ∈ G', ∀ j : Fin 4,
        resRk (fun s => stagedCx P s (chainT P.pidx P.ps.length)) s ((j : ℕ) : ℤ) = r j) ∧
      Nonempty (∀ s (_ : s ∈ G'), RetainedModel (stagedCx P s (chainT P.pidx P.ps.length))
        (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))) := by
  obtain ⟨α, hα⟩ := staged_radicand P hk0
  have hK2 : Module.finrank ℚ C.K = 2 := hα.1
  have hcmp := stagedRelaxedComparison_of_injective P hpl (chainT P.pidx P.ps.length)
  obtain ⟨B, hB⟩ := stagedResidualBound_of_pinned P h410 h51 h28 h23 hlcd hloc hglob hk0 hpin _
    hcmp G
  have hvan : ∀ s ∈ G,
      resRk (fun s => stagedCx P s (chainT P.pidx P.ps.length)) s (-1) = 0 ∧
      resRk (fun s => stagedCx P s (chainT P.pidx P.ps.length)) s 4 = 0 := by
    intro s hs
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (hpos s hs)
    have hSfin := (ncard_S_le_of_pinned P hK2 hpin (0 + j + 1)).2
    rw [Nat.zero_add] at hSfin ⊢
    refine ⟨?_, ?_⟩
    · rw [hcmp j (-1)]
      exact stagedRefT_range P h410 hlcd hk0 (j + 1) j _ hSfin (-1) (Or.inl (by norm_num))
    · rw [hcmp j 4]
      exact stagedRefT_range P h410 hlcd hk0 (j + 1) j _ hSfin 4 (Or.inr (by norm_num))
  obtain ⟨r, G', hG'G, hG', hr, hRM⟩ := exists_minimal_retainedModels_of_bound
    (fun s => stagedCx P s (chainT P.pidx P.ps.length)) G U hpos hG
    (fun s _ _ m => KummerFree.stagedCx_flat_of_pinned P hpin s _ m)
    (fun s _ _ m => stagedCx_finite_of_pinned P hloc hglob hlcd hpl hk0 hpin s _ m) hvan hB
  exact ⟨r, G', hG'G, hG', hr, hRM⟩

/-- **The rank equalities as residual ranks** (tex 4391–4399). PROVED. -/
theorem hmin_of_resRk (Y : ∀ s, GCx (StageRing s)) {s : ℕ} (hs : 0 < s) (r : Fin 4 → ℕ)
    (hr : ∀ j : Fin 4, resRk Y s ((j : ℕ) : ℤ) = r j) (i : Fin 4) :
    haveI : NeZero s := ⟨hs.ne'⟩
    r i = Module.finrank (ResidueField (StageRing s)) (residualCohomologyAt (Y s) (i : ℤ)) := by
  rw [← hr i]
  unfold resRk
  simp only [hs.ne', ↓reduceDIte]

omit [(Ecurve ℓ).IsElliptic] in
/-- **The graph primes are good** (tex 4143): `q ∉ D.S`, and the primes of `6ℓ` lie in `D.S`
when the primes of `3ℓ` divide `2N`. PROVED. -/
theorem goodAt_of_admissible {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    {q : ℕ} (hq : q ∈ F.Q) : ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) q := by
  obtain ⟨hqp, hq2, hqS, -⟩ := hF q hq
  refine goodAt_Ecurve hqp ?_
  intro hd
  have hd' : q ∣ 6 * ℓ := by exact_mod_cast hd
  have h6 : 6 * ℓ = 2 * (3 * ℓ) := by ring
  rw [h6] at hd'
  rcases (Nat.Prime.dvd_mul hqp).mp hd' with h2 | h3
  · exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h2)
  · exact hqS (hS2N q hqp (hN q hqp h3))

variable (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The coordinate datum at an address** (tex 3877–3892, 4147–4153): the orientation of the
retained bases and the pins of `D.uPrim`, `D.uTilde` to the coordinates of the limit chain.
Definition (data). -/
structure CoordinateDatum {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {hInj : GenuineCochainsInjective} {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s} (pre : StageChainsS P h28 hI hInj G HC)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) (r : Fin 4 → ℕ)
    (RM : ∀ s (_ : s ∈ G), RetainedModel (stagedCx P s (chainT P.pidx P.ps.length))
      (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))) : Type where
  /-- the orientation of the retained bases (tex 3877–3892) -/
  σB : (Fin (r 0) ⊕ Unit) ⊕ Fin (r 2) ≃ Fin (r 1) ⊕ (Fin (r 3) ⊕ Unit)
  /-- `u_{prim,x}` is the `t`-expansion of the primitive coordinate of the limit (tex 4153) -/
  hprim : IsTExpansion (pre.limV U hU hG 0) (D.uPrim Fam x)
  /-- `ũ_x = η_x u_rel` with `u_rel` in the retained basis (tex 4147, 4187–4194) -/
  hret : P.ps ≠ [] → IsTExpansion (etaF ℓ Fam x *
    retainedEndCoord (Cx := stagedCx P) (Ex := stagedSw P) G
      (fun s h => (pre.gs s h).toChainM h28 hI hInj) RM pre.bw pre.μ hU hG
      (leafFrobΛ C Fam x P.ps) (pre.mats_hs U hG) σB) (D.uTilde Fam x)
  /-- the case `U_x = ∅` (tex 4150) -/
  hnil : P.ps = [] → IsTExpansion (etaF ℓ Fam x * pre.limV U hU hG P.ps.length)
    (D.uTilde Fam x)

variable {P}

/-- **The retained stage structure** (tex 3877–3892, 4142–4194, 4391–4451): the stage chains, the
minimal models with their residual ranks, and the coordinate datum; `hgood` and `hmin` PROVED.
Definition. -/
def genuineStageSTURSOf {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {hInj : GenuineCochainsInjective} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
    {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}
    (hgood : ∀ q ∈ Fam.Q, ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) q)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) (pre : StageChainsS P h28 hI hInj G HC)
    (r : Fin 4 → ℕ)
    (hr : ∀ s ∈ G, ∀ j : Fin 4,
      resRk (fun s => stagedCx P s (chainT P.pidx P.ps.length)) s ((j : ℕ) : ℤ) = r j)
    (RM : ∀ s (_ : s ∈ G), RetainedModel (stagedCx P s (chainT P.pidx P.ps.length))
      (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3)))
    (cd : CoordinateDatum P hU pre hG r RM) :
    GenuineStageSTURS P h28 hI hInj U hU G HC where
  hgood := hgood
  hG := hG
  pre := pre
  hprim := cd.hprim
  r := r
  RM := RM
  hmin := fun s h i => hmin_of_resRk _ (pre.hpos s h) r (hr s h) i
  σB := cd.σB
  hret := cd.hret
  hnil := cd.hnil

end ZInQ.Contrib.OneProof.Ms4Address

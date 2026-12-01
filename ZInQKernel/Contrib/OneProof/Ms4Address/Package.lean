import ZInQKernel.Contrib.OneProof.Ms4Address.Companion
import ZInQKernel.Contrib.OneProof.Ms4Address.Retained
import ZInQKernel.Contrib.OneProof.Ms4Address.Obstruction

/-!
# The address package at every address with an unused prime

Manuscript `diophantine_zq.tex`, Definition `ex:arith-coordinate` (tex 3877–3892), Lemma
`ex:arith-common-coordinate` (tex 4142–4194), Lemma `ex:limits-inner-limit` (tex 4385–4451) and
tex 4470–4472 (one finite support for all stages besides the moving support).

Over the staged presentation `stagedPresentationOf I` of `Ms4Address.Presentation`:

* `fixedSupport` (definition), `fixedSupport_finite`, `pinned_sub` (PROVED): `S₁ = {v | 2N} ∪
  {v | h_x}` is finite and `S₀(s) ⊆ S₁ ∪ Sr(s)`, so the support is pinned
  (`StagedSupportPinned`, via `stagedSupportPinned_of_genuine_exactSr`);
* `ModelData`, `modelData` (definition): the retained stages `Gs` (a `U`-large set of positive
  stages), one rank tuple and minimal retained models of the full support at `Gs`
  (`exists_minimal_models_staged`);
* `addrE2` (definition): lane E2's chain inputs at the retained stages, from the Cai–Chen–Liu
  print and the side conditions, all PROVED here: `r_{t+1} ∤ k` (the moving primes avoid the
  excluded set, which contains the primes of `k`), the places above the primes with
  `λ_q(x) = 1` lie in `S₀` (they divide `h_x`), no unused prime is `3` (`3 | 2N`), and good
  reduction outside `S₀`;
* **`addressPackageOf`** (definition): the `AddressPackage`, from the step data
  (`StageChainInputs`) and the coordinate datum (`CoordinateDatum`) at the constructed
  presentation, retained stages and provider. The pins `S₁, hS₁, hsub`, `hpidx` (the indices
  `Fin |U_x|` are finite), `hpl` and
  `hlam0` (`startLamPinned_of_ne_nil`, since `U_x ≠ ∅`) are PROVED.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Address

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators genuineCochainsInjective_proved)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Manuscript.RC.PrintsArith (Qbar CCLThm2_15AppliedWithUnits)
open ZInQ.Contrib.CloudB3E2.NormCochain (CSTParam FullAnchor)

attribute [local instance] Classical.propDecidable

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-! ### The fixed support -/

/-- **The fixed finite support** `{v | 2N} ∪ {v | h_x}` (tex 4470–4472). Definition. -/
def fixedSupport (ℓ : ℕ) (C : TateCoef (Ecurve ℓ)) (h : ℤ) : Set (HeightOneSpectrum (𝓞 C.K)) :=
  placesTwoN C.K ℓ ∪ placesOf C.K h

omit [(Ecurve ℓ).IsElliptic] in
/-- The places above a nonzero integer are finite. PROVED. -/
theorem placesOf_finite {K : Type} [Field K] [NumberField K] {h : ℤ} (h0 : h ≠ 0) :
    (placesOf K h).Finite := by
  have hset : placesOf K h = {v : HeightOneSpectrum (𝓞 K) | ((h.natAbs : ℕ) : 𝓞 K) ∈ v.asIdeal} := by
    ext v
    change ((h : ℤ) : 𝓞 K) ∈ v.asIdeal ↔ _
    rcases Int.natAbs_eq h with e | e
    · conv_lhs => rw [e]
      rw [Int.cast_natCast]
      rfl
    · conv_lhs => rw [e]
      rw [Int.cast_neg, Int.cast_natCast, Ideal.neg_mem_iff]
      rfl
  rw [hset]
  exact ZInQ.Contrib.CloudB3E1RingClass.finite_setOf_natCast_mem (Int.natAbs_ne_zero.mpr h0)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The fixed support is finite** (tex 4470–4472). PROVED. -/
theorem fixedSupport_finite (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {h : ℤ} (h0 : h ≠ 0) : (fixedSupport ℓ C h).Finite :=
  (ZInQ.Contrib.CloudB3E1RingClass.finite_setOf_natCast_mem
    (ZInQ.Contrib.CloudB3E1RingClass.twoN_ne_zero hS2N)).union (placesOf_finite h0)

variable (I : PresentationInputs (D := D) (x := x) G)

/-- The presentation has finitely many indices. Definition (instance). -/
instance finite_ι_of : Finite (stagedPresentationOf I).ι := inferInstanceAs (Finite (Fin _))

/-- `S₀(s) ⊆ S₁ ∪ Sr(s)` (tex 2729–2731, 4470–4472). PROVED. -/
theorem pinned_sub (s : ℕ) :
    (stagedPresentationOf I).S₀ s ⊆ fixedSupport ℓ C (F.h x) ∪ G.toFamily.Sr s :=
  fun _ hv => hv

/-- **The support is pinned** (`StagedSupportPinned`; tex 4470–4472). PROVED. -/
theorem pinned_of : StagedSupportPinned (stagedPresentationOf I) (fixedSupport ℓ C (F.h x)) :=
  stagedSupportPinned_of_genuine_exactSr G I.hex (stagedPresentationOf I)
    (fixedSupport_finite I.hS2N (Family.h_ne_zero I.hF x)) (pinned_sub I)

/-! ### The retained stages and the models -/

/-- **The retained stages, one rank tuple and minimal retained models** (tex 4391–4451).
Definition (data). -/
structure ModelData (U : Ultrafilter ℕ) where
  /-- the retained stages -/
  Gs : Set ℕ
  /-- they are positive -/
  hpos : ∀ s ∈ Gs, 0 < s
  /-- they are `U`-many -/
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ Gs
  /-- the rank tuple -/
  r : Fin 4 → ℕ
  /-- it is the residual rank tuple -/
  hr : ∀ s ∈ Gs, ∀ j : Fin 4,
    resRk (fun s => stagedCx (stagedPresentationOf I) s
      (chainT (stagedPresentationOf I).pidx (stagedPresentationOf I).ps.length)) s ((j : ℕ) : ℤ) =
      r j
  /-- the models -/
  RM : ∀ s (_ : s ∈ Gs), RetainedModel (stagedCx (stagedPresentationOf I) s
      (chainT (stagedPresentationOf I).pidx (stagedPresentationOf I).ps.length))
    (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))

/-- **Model data exist along a nonprincipal ultrafilter** (from the named prints). PROVED. -/
theorem nonempty_modelData (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) :
    Nonempty (ModelData I U) := by
  have hG0 : ∀ᶠ s in (U : Filter ℕ), s ∈ {s : ℕ | 0 < s} :=
    hU ((Filter.eventually_cofinite_ne 0).mono fun s hs => Nat.pos_of_ne_zero hs)
  obtain ⟨r, G', hG'G, hG', hr, hRM⟩ := exists_minimal_models_staged h410 h51 h28 h23 hlcd hloc
    hglob (stagedPresentationOf I) (stagedPresentationOf_hpl I) hk0 (pinned_of I) {s | 0 < s} U
    (fun _ hs => hs) hG0
  exact ⟨⟨G', fun s hs => hG'G hs, hG', r, hr, Classical.choice hRM⟩⟩

/-! ### Lane E2's chain inputs -/

omit [(Ecurve ℓ).IsElliptic] in
/-- A graph prime with `λ_q(x) = 1` divides `h_x` (tex 3.9). PROVED. -/
theorem dvd_h_of_used {q : ℕ} (hq : q ∈ F.Q) (h1 : F.lam q x = 1) : (q : ℤ) ∣ F.h x := by
  unfold Family.h
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hq)
  rw [h1, ZMod.val_one, pow_one]
  unfold qstar
  exact dvd_mul_left _ _

/-- **The places above a prime with `λ_q(x) = 1` lie in every `S₀(s)`** (tex 2847–2855,
3455–3463). PROVED. -/
theorem active_mem (s : ℕ) {q : ℕ} (hq : q ∈ F.Q) (h1 : F.lam q x = 1)
    (v : HeightOneSpectrum (𝓞 C.K)) (hv : ((q : ℕ) : 𝓞 C.K) ∈ v.asIdeal) :
    v ∈ (stagedPresentationOf I).S₀ s := by
  obtain ⟨m, hm⟩ := dvd_h_of_used hq h1
  refine Or.inl (Or.inr ?_)
  change ((F.h x : ℤ) : 𝓞 C.K) ∈ v.asIdeal
  rw [hm, Int.cast_mul, Int.cast_natCast]
  exact v.asIdeal.mul_mem_right _ hv

omit [(Ecurve ℓ).IsElliptic] in
include I in
/-- **No unused prime is `3`** (`3 | 2N`, so `3 ∈ D.S`). PROVED. -/
theorem unused_ne_three : ∀ q ∈ unusedAt F x, q ≠ 3 := by
  intro q hq h3
  have hqQ := (mem_unusedAt.mp hq).1
  have h3N : 3 ∣ 2 * newformLevel (Ecurve ℓ) := I.hN 3 Nat.prime_three (dvd_mul_right 3 ℓ)
  exact (I.hF q hqQ).2.2.1 (h3 ▸ I.hS2N 3 Nat.prime_three h3N)

/-- **Lane E2's chain inputs at a retained stage** (tex 2914–2936), from the Cai–Chen–Liu print
(UNREAD/READ status as recorded in the tree) and the side conditions PROVED here. The moving prime
`r_{t+1}` does not divide `k` is an input `hrk`, discharged for `w6hFamΨ` in `w6h_hrk`.
Definition. -/
def addrE2 (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcf : CompanionFact D) (hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin) (t : ℕ) :
    E2ChainInputsS (stagedPresentationOf I) t :=
  e2ChainInputsS_of_actualC (stagedPresentationOf I) t cp emb κ print hcf I.hF I.hS2N (hrk t)
    (fun _ hq h1 v hv => active_mem I (t + 1) hq h1 v hv) (stagedPresentationOf_hpidx I)
    (unused_ne_three I) (fun v hv => goodReduction_off_pinned I.hℓ I.hN v hv)

/-! ### The package -/

/-- **The address package at an address with an unused prime** (tex 3877–3892, 4142–4194,
4385–4451, 4470–4472): over the constructed presentation, retained stages and lane E2's provider,
from the step data and the coordinate datum. Definition. -/
def addressPackageOf {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} (M : ModelData I U)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcf : CompanionFact D) (hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin)
    (Qc : StageChainInputs (stagedPresentationOf I) h28 hI genuineCochainsInjective_proved M.Gs
      (e2ProviderOnS (stagedPresentationOf I) (fun t _ => addrE2 I cp emb κ print hcf hrk t)))
    (cd : CoordinateDatum (stagedPresentationOf I) hU Qc.toChains M.hG M.r M.RM) :
    AddressPackage C D F x G U hU h28 hI where
  P := stagedPresentationOf I
  Gs := M.Gs
  I := fun t _ => addrE2 I cp emb κ print hcf hrk t
  Q := genuineStageSTURSOf (fun q hq => goodAt_of_admissible I.hF I.hS2N I.hN hq) M.hG
    Qc.toChains M.r M.hr M.RM cd
  S₁ := fixedSupport ℓ C (F.h x)
  hS₁ := fixedSupport_finite I.hS2N (Family.h_ne_zero I.hF x)
  hsub := pinned_sub I
  hpidx := finite_ι_of I
  hpl := stagedPresentationOf_hpl I
  hlam0 := startLamPinned_of_ne_nil _ (by
    change (unusedAt F x).toList ≠ []
    intro h
    exact (Finset.nonempty_iff_ne_empty.mp I.hU) (Finset.toList_eq_nil.mp h))

/-! ### The isolated inputs at the constructed objects -/

/-- **The chosen model data** along a nonprincipal ultrafilter. Definition. -/
def modelDataOf (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) : ModelData I U :=
  Classical.choice (nonempty_modelData I h410 h51 h28 h23 hlcd hloc hglob hk0 hU)

/-- **The step data at the constructed presentation, retained stages and provider** (the isolated
statement of tex 4153, 4157–4172). Definition. -/
abbrev ChainGap (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators) {U : Ultrafilter ℕ}
    (M : ModelData I U)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcf : CompanionFact D) (hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin) : Type 1 :=
  StageChainInputs (stagedPresentationOf I) h28 hI genuineCochainsInjective_proved M.Gs
    (e2ProviderOnS (stagedPresentationOf I) (fun t _ => addrE2 I cp emb κ print hcf hrk t))

/-- **The coordinate datum at the resulting chains** (the isolated statement of tex 3877–3892,
4147–4153). Definition. -/
abbrev CoordGap {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) {M : ModelData I U}
    {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
    {print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ)}
    {hcf : CompanionFact D} {hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin}
    (Qc : ChainGap I h28 hI M cp emb κ print hcf hrk) : Type :=
  CoordinateDatum (stagedPresentationOf I) hU Qc.toChains M.hG M.r M.RM

end ZInQ.Contrib.OneProof.Ms4Address

import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.PinnedFinite
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.CompanionExactSr

/-!
# Retained models of the staged support complexes for the genuine moving character

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4406), Lemma
`ex:limits-residual-bound` (tex 4453–4648), the support of tex 4470–4472 and the chain data of
tex 4142–4146.

`retainedModelsExist_staged_of_pinned_all` (`PinnedCompare.lean`) gives retained models of
`stagedCx P s (chainT P.pidx n)` under the pinned support, from flatness, finite residual
cohomology and the side conditions. This file assembles it for the genuine moving character with
exact moving supports:

* `finite_ι_of_pidx` (PROVED): the chain indices are finite when every index is relaxed at some
  step (`hpidx`, an input of lane E2's chain constructors);
* `pl_injective_of_sep` (PROVED): the chain places are distinct when the step primes separate
  the places of the other indices (`hsep`, a field of lane E2's chain inputs) and the two places
  of each index differ;
* `pl_pair_ne_of_not_dvd_discr` (PROVED): the two places of a step differ when the step prime
  does not divide the discriminant (`hq`, a field of lane E2's chain inputs; Dedekind's
  criterion, Mathlib's `not_dvd_discr_iff_forall_mem`);
* **`retainedModelsExist_staged_genuine`** (PROVED from the prints): for a staged presentation
  over a genuine moving character with exact moving supports, with `S₀ s ⊆ S₁ ∪ Sr s`, `S₁`
  finite, the companion fact (which gives `k < 0`), `hpidx` and distinct chain places, retained
  models of the full support exist on a `U`-large set, from flat terms only (finiteness of the
  residual cohomology is PROVED, `stagedCx_finite_of_pinned`).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}

/-- **Finitely many chain indices** (tex 4142–4146): if every index is relaxed at some step of
the chain, the indices are the image of the finitely many steps. Kind: PROVED. -/
theorem finite_ι_of_pidx (P : StagedPresentation C D Fam x Ψ)
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) : Finite P.ι := by
  refine Finite.of_surjective (fun j : Fin P.ps.length => P.pidx j) fun p => ?_
  obtain ⟨j, hj, rfl⟩ := hpidx p
  exact ⟨⟨j, hj⟩, rfl⟩

/-- A place of a step contains its step prime (`card (𝓞/v) = q`). Kind: PROVED. -/
theorem natCast_mem_of_card {K : Type} [Field K] [NumberField K] {q : ℕ}
    {v : HeightOneSpectrum (𝓞 K)} (h : Nat.card (𝓞 K ⧸ v.asIdeal) = q) :
    ((q : ℕ) : 𝓞 K) ∈ v.asIdeal := by
  by_cases hfin : Finite (𝓞 K ⧸ v.asIdeal)
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← h]
    have : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_card_eq_zero (𝓞 K ⧸ v.asIdeal)
  · rw [not_finite_iff_infinite] at hfin
    rw [← h, Nat.card_eq_zero_of_infinite, Nat.cast_zero]
    exact v.asIdeal.zero_mem

/-- **The two places of a step differ** (tex 2720–2722, 4142–4146): for a step prime `q` not
dividing the discriminant of the quadratic field `K`, the two places of a split pair are distinct
(Dedekind's criterion, Mathlib's `not_dvd_discr_iff_forall_mem`: if they were equal, `(q)` would
be the square of that place, by the norm count `N(q) = q²`, `N(v) = q`). Kind: PROVED. -/
theorem splitPair_ne {K : Type} [Field K] [NumberField K] (hK2 : Module.finrank ℚ K = 2)
    {κ : K ≃+* K} {q : ℕ} (hq : q.Prime) (hd : ¬ (q : ℤ) ∣ discr K)
    {v v' : HeightOneSpectrum (𝓞 K)} (h : SplitPair κ q v v') : v ≠ v' := by
  intro heq
  subst heq
  set I : Ideal (𝓞 K) := Ideal.span {((q : ℕ) : 𝓞 K)} with hI
  have hq0 : ((q : ℕ) : 𝓞 K) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hI0 : I ≠ ⊥ := by rwa [hI, ne_eq, Ideal.span_singleton_eq_bot]
  have hmem := natCast_mem_of_card h.card
  have hfac : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, P = v.asIdeal := by
    intro P hP
    obtain ⟨hPp, hIP⟩ := (Ideal.mem_normalizedFactors_iff hI0).mp hP
    have : ((q : ℕ) : 𝓞 K) ∈ P := hIP (Ideal.mem_span_singleton_self _)
    rcases h.above P hPp (by exact_mod_cast this) with h1 | h1 <;> exact h1
  obtain ⟨k, hk⟩ : ∃ k, UniqueFactorizationMonoid.normalizedFactors I =
      Multiset.replicate k v.asIdeal := ⟨_, Multiset.eq_replicate.mpr ⟨rfl, hfac⟩⟩
  have hIk : I = v.asIdeal ^ k := by
    rw [← Ideal.prod_normalizedFactors_eq_self hI0, hk, Multiset.prod_replicate]
  have hnv : Ideal.absNorm v.asIdeal = q := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, h.card]
  have hnI : Ideal.absNorm I = q ^ 2 := by
    rw [hI, Ideal.absNorm_span_singleton]
    have : ((q : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by simp
    rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank, hK2]
    simp
  have hk2 : k = 2 := by
    have := hnI
    rw [hIk, map_pow, hnv] at this
    exact Nat.pow_right_injective hq.two_le this
  subst hk2
  have hpz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hun : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
    (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hpz).mp hd v.asIdeal v.isPrime
      (by exact_mod_cast hmem)
  have he1 : v.asIdeal.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have hlies : v.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    (Ideal.liesOver_span_iff v.isPrime.ne_top hpz).mpr (by exact_mod_cast hmem)
  have hp0 : Ideal.span {(q : ℤ)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact_mod_cast hq.ne_zero
  have he' := Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(q : ℤ)}) v.asIdeal hp0
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(q : ℤ)}) = I := by
    rw [Ideal.map_span, Set.image_singleton, hI]; simp
  have hsa := Ideal.pow_right_strictAnti v.asIdeal v.ne_bot v.isPrime.ne_top
  have he2 : (Ideal.span {(q : ℤ)}).ramificationIdx' v.asIdeal = 2 := by
    refine Ideal.ramificationIdx'_spec ?_ ?_
    · rw [hmap, hIk]
    · rw [hmap, hIk]
      exact not_le_of_gt (hsa (by norm_num : 2 < 3))
  omega

/-- **Distinct chain places** (tex 4142–4146): if the step primes separate the places of the
other indices (`hsep`) and the two places of each index differ, the chain places are distinct.
Kind: PROVED. -/
theorem pl_injective_of_sep (P : StagedPresentation C D Fam x Ψ)
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p)
    (hsep : ∀ i < P.ps.length, ∀ (p : P.ι) (c : Bool), p ≠ P.pidx i →
      ((P.ps.getD i 1 : ℕ) : 𝓞 C.K) ∉ (P.pl (p, c)).asIdeal)
    (hpair : ∀ p : P.ι, P.pl (p, false) ≠ P.pl (p, true)) : Function.Injective P.pl := by
  rintro ⟨p, c⟩ ⟨p', c'⟩ h
  by_cases hp : p = p'
  · subst hp
    cases c <;> cases c'
    · rfl
    · exact absurd h (hpair p)
    · exact absurd h.symm (hpair p)
    · rfl
  · exfalso
    obtain ⟨i, hi, rfl⟩ := hpidx p'
    have hmem : ((P.ps.getD i 1 : ℕ) : 𝓞 C.K) ∈ (P.pl (P.pidx i, c')).asIdeal := by
      cases c'
      · exact natCast_mem_of_card (P.places 0 i hi).card
      · exact natCast_mem_of_card (P.places 0 i hi).card'
    exact hsep i hi p c hp (h ▸ hmem)

/-- **Retained models of the full support for the genuine moving character, from flat terms**
(tex 4391–4406, 4453–4648, 4470–4472): for a staged presentation over a genuine moving character
with exact moving supports, with `S₀ s ⊆ S₁ ∪ Sr s` (`S₁` finite), the companion fact,
finitely many chain indices and distinct chain places, retained models of
`stagedCx P s (chainT P.pidx n)` of one rank tuple exist on a `U`-large subset of `G'`. The
pinned support, `k < 0`, the uniform residual bound, the vanishing outside `[0, 3]` and the
finiteness of the residual cohomology are PROVED; the input is the flatness of the terms.
Kind: PROVED from the prints. -/
theorem retainedModelsExist_staged_genuine_of_flat [(Ecurve ℓ).IsElliptic]
    (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hcomp : CompanionFact D) (G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q)
    (hex : ∀ i, G.C.Sr (G.r i) = placesOf C.K (G.r i : ℤ))
    (P : StagedPresentation C D Fam x G.toFamily) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS₁ : S₁.Finite) (hsub : ∀ s, P.S₀ s ⊆ S₁ ∪ G.toFamily.Sr s)
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) (hpl : Function.Injective P.pl)
    (n : ℕ) (G' : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G', 0 < s)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G')
    (hflat : ∀ s [NeZero s], s ∈ G' → ∀ m,
      Module.Flat (StageRing s) ((stagedCx P s (chainT P.pidx n)).X m)) :
    RetainedModelsExist (stagedCx P) P.pidx n G' U := by
  have : Finite P.ι := finite_ι_of_pidx P hpidx
  have hpin := stagedSupportPinned_of_genuine_exactSr G hex P hS₁ hsub
  exact retainedModelsExist_staged_of_pinned_all P h410 h51 h28 h23 hlcd hloc hglob hpl hcomp.1
    hpin n G' U hpos hG hflat
    (fun s _ _ m => stagedCx_finite_of_pinned P hloc hglob hlcd hpl hcomp.1 hpin s _ m)

/-- **The two places of each index differ** (tex 2720–2722, 4142–4146): when every index is
relaxed at some step and the step primes do not divide the discriminant of `K = ℚ(√k)`, `k < 0`.
Kind: PROVED. -/
theorem pl_pair_ne_of_not_dvd_discr {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
    (P : StagedPresentation C D Fam x G.toFamily) (hk0 : D.kfin < 0)
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p)
    (hqd : ∀ i < P.ps.length, ¬ ((P.ps.getD i 1 : ℕ) : ℤ) ∣ discr C.K) (p : P.ι) :
    P.pl (p, false) ≠ P.pl (p, true) := by
  obtain ⟨i, hi, rfl⟩ := hpidx p
  exact splitPair_ne (staged_finrank_eq_two P hk0) (P.ps_getD_prime hi) (hqd i hi)
    (P.places 0 i hi)

/-- The step primes do not divide the discriminant, from lane E2's admissibility field `hq`
(`q_i ∤ 6 d_i N D_K`; tex 2920–2921). Kind: PROVED. -/
theorem not_dvd_discr_of_e2 [(Ecurve ℓ).IsElliptic] {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
    {P : StagedPresentation C D Fam x G.toFamily} {t : ℕ} (I : E2ChainInputsS P t) :
    ∀ i < P.ps.length, ¬ ((P.ps.getD i 1 : ℕ) : ℤ) ∣ discr C.K := by
  intro i hi h
  refine I.hq i hi ?_
  have h' : P.ps.getD i 1 ∣ (discr C.K).natAbs := Int.natCast_dvd.mp h
  exact h'.trans (dvd_mul_left _ _)

/-- **Distinct chain places from lane E2's chain inputs** (tex 2920–2921, 4142–4146): its
separation field `hsep` and admissibility field `hq`, when every index is relaxed at some step.
Kind: PROVED. -/
theorem pl_injective_of_e2 [(Ecurve ℓ).IsElliptic] {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
    {P : StagedPresentation C D Fam x G.toFamily} {t : ℕ} (I : E2ChainInputsS P t)
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) : Function.Injective P.pl :=
  pl_injective_of_sep P hpidx I.hsep
    (pl_pair_ne_of_not_dvd_discr P I.hk0 hpidx (not_dvd_discr_of_e2 I))

/-- **Retained models of the full support for the genuine moving character, with the side
conditions derived** (tex 4391–4406, 4453–4648, 4470–4472, 4142–4146): as
`retainedModelsExist_staged_genuine_of_flat`, with `k < 0` and distinct chain places taken from
lane E2's chain inputs `I` at any stage `t + 1` and the finiteness of the indices from `hpidx`.
Kind: PROVED from the prints. -/
theorem retainedModelsExist_staged_genuine_of_flat_e2 [(Ecurve ℓ).IsElliptic]
    (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q)
    (hex : ∀ i, G.C.Sr (G.r i) = placesOf C.K (G.r i : ℤ))
    (P : StagedPresentation C D Fam x G.toFamily) {t : ℕ} (I : E2ChainInputsS P t)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS₁ : S₁.Finite) (hsub : ∀ s, P.S₀ s ⊆ S₁ ∪ G.toFamily.Sr s)
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p)
    (n : ℕ) (G' : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G', 0 < s)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G')
    (hflat : ∀ s [NeZero s], s ∈ G' → ∀ m,
      Module.Flat (StageRing s) ((stagedCx P s (chainT P.pidx n)).X m)) :
    RetainedModelsExist (stagedCx P) P.pidx n G' U := by
  have : Finite P.ι := finite_ι_of_pidx P hpidx
  have hpin := stagedSupportPinned_of_genuine_exactSr G hex P hS₁ hsub
  have hpl := pl_injective_of_e2 I hpidx
  exact retainedModelsExist_staged_of_pinned_all P h410 h51 h28 h23 hlcd hloc hglob hpl I.hk0
    hpin n G' U hpos hG hflat
    (fun s _ _ m => stagedCx_finite_of_pinned P hloc hglob hlcd hpl I.hk0 hpin s _ m)

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf

import ZInQKernel.Contrib.CloudB3E1RingClass.SupportReq

/-!
# Lane E2's chain inputs from the companion fact alone

Manuscript `diophantine_zq.tex`, tex 2595–2603 (the final companion `k`), 2678–2680,
2720–2741, 2847–2855, 2914–2936, 3455–3463, 4142–4146.

The constructors `e2ChainInputsS_of_actual`, `e2ChainInputsS_of_actual'` and
`e2ChainInputsS_of_support` take a whole `St : RCSteps D`. That structure contains the field
`RCSteps.common_coordinate`, i.e. (4.7) itself, so feeding these constructors into a discharge of
the common-coordinate leaf would be circular. Their bodies only read `St.companion hodd`. This file
restates the three constructors with the companion fact as the only input taken from the steps:

* `CompanionFact D` (definition): the conclusion of `RCSteps.companion`;
* `companionFact_of_steps` (PROVED): it is `St.companion hodd`;
* **`e2ChainInputsS_of_actualC`**, **`e2ChainInputsS_of_actualC'`**,
  **`e2ChainInputsS_of_supportC`** (definitions): the three constructors with
  `hcomp : CompanionFact D` in place of `St`, `hodd`;
* **`e2ChainInputsS_of_actual_eq`**, **`e2ChainInputsS_of_actual'_eq`**,
  **`e2ChainInputsS_of_support_eq`** (PROVED, by `rfl`): the old constructors are the new ones at
  `St.companion hodd`, so nothing else of `St` enters.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.PrintsArith (Qbar CCLThm2_15AppliedWithUnits)
open ZInQ.Contrib.CloudB3E2.NormCochain (CSTParam FullAnchor stageIsoA)
open ZInQ.Contrib.CloudB3RC53 (Ecurve AnalyticRank)
open ZInQ.Manuscript.RC.CoefModules (acoefTop acoefTop_discrete)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.CloudB3E2.ChainActual
open ZInQ.Contrib.CloudB3E1RingClass (LevelPrimesBad hS2N_of_levelPrimesBad h3ℓ_of_support
  ell_ne_zero e2ChainInputsS_of_support)

/-- **The companion fact** (tex 2595–2603): the conclusion of `RCSteps.companion` in the branch
`¬ D.OddEmptyUnit`. Kind: definition. -/
abbrev CompanionFact {ℓ : ℕ} (D : RCData ℓ) : Prop :=
  D.kfin < 0 ∧ Squarefree D.kfin ∧ D.kfin ≠ -1 ∧
    D.kfin ≠ -3 ∧ (∀ p : ℕ, p.Prime → (p : ℤ) ∣ D.kfin → p ∈ D.S) ∧ D.kfin % 4 = 1 ∧
    (∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → UnitSquareAt p D.kfin) ∧
    IsCoprime D.kfin D.hstar ∧ AnalyticRank (Etw ℓ D.kfin) 0

/-- The companion fact is the companion field of the steps (tex 2595–2603). Kind: PROVED. -/
theorem companionFact_of_steps {ℓ : ℕ} {D : RCData ℓ} (St : RCSteps D)
    (hodd : ¬ D.OddEmptyUnit) : CompanionFact D :=
  St.companion hodd

section Chain

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}

attribute [local instance] acoefTop acoefTop_discrete stageIsoA

/-- **The actual chain inputs from the companion fact** (tex 2595–2603, 2678–2680, 2720–2741,
2847–2855, 2914–2936, 3455–3463, 4142–4146): `e2ChainInputsS_of_actual` with the companion fact
`hcomp` in place of `St`, `hodd`. The body is the same. Kind: definition. -/
def e2ChainInputsS_of_actualC (P : StagedPresentation C D Fam x G.toFamily) (t : ℕ)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcomp : CompanionFact D) (hAdm : Fam.Admissible D.S D.kfin)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    (hrk : ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
    (hQS0 : ∀ q ∈ Fam.Q, Fam.lam q x = 1 → ∀ v : HeightOneSpectrum (𝓞 C.K),
      ((q : ℕ) : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S₀ (t + 1))
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) (hQ3 : ∀ q ∈ unusedAt Fam x, q ≠ 3)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 C.K), v ∉ P.S₀ (t + 1) →
      ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt ((Ecurve ℓ).baseChange C.K) v) :
    E2ChainInputsS P t :=
  have hk0 : D.kfin < 0 := hcomp.1
  have hksq : Squarefree D.kfin := hcomp.2.1
  have hk4 : D.kfin % 4 = 1 := hcomp.2.2.2.2.2.1
  have hdisc : discr C.K = D.kfin := discr_of_sqrt P.hr P.hgen hk0 hksq hk4
  have hr := G.r_prime (t + 1)
  { cp := cp
    emb := emb
    κ := κ
    print := print
    hk0 := hk0
    hksq := hksq
    hk4 := hk4
    hk3 := hcomp.2.2.2.1
    d := thetaCond Fam x (G.r (t + 1))
    hd := Nat.pos_of_ne_zero (thetaCond_ne_zero Fam x hr P.hprime)
    hd2 := by
      rw [hdisc]
      refine Nat.Coprime.mul_left (coprime_two_N_disc hr (G.r_not_twoN (t + 1)) hrk) ?_
      refine Nat.Coprime.prod_left fun q hq => ?_
      have hqQ := Finset.mem_of_mem_filter q hq
      obtain ⟨hqp, -, hqS, -, -⟩ := hAdm q hqQ
      exact coprime_two_N_disc hqp (fun h => hqS (hS2N q hqp h)) (P.split q hqQ).1
    hfd := dvd_refl _
    hdS0 := by
      intro v hv
      have hv' : ((G.r (t + 1) : ℕ) : 𝓞 C.K) *
          ((∏ q ∈ Fam.Q.filter (fun q => Fam.lam q x = 1), q : ℕ) : 𝓞 C.K) ∈ v.asIdeal := by
        simpa [thetaCond, Nat.cast_mul] using hv
      rcases v.isPrime.mem_or_mem hv' with h1 | h1
      · apply P.hSr (t + 1)
        apply G.toFamily.Sr_r (t + 1)
        change (((G.r (t + 1) : ℕ) : ℤ) : 𝓞 C.K) ∈ v.asIdeal
        exact_mod_cast h1
      · rw [Nat.cast_prod] at h1
        obtain ⟨q, hq, hqv⟩ := (Ideal.IsPrime.prod_mem_iff (hp := v.isPrime)).1 h1
        exact hQS0 q (Finset.mem_of_mem_filter q hq) (Finset.mem_filter.1 hq).2 v hqv
    htwo := by
      have := P.full (t + 1)
      exact ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
        ((Ecurve ℓ).baseChange C.K)
    hgood := hgood
    hsep := by
      intro i hi p c hp hmem
      obtain ⟨j, hj, rfl⟩ := hpidx p
      have hij : j ≠ i := fun h => hp (h ▸ rfl)
      have hsp := P.places (t + 1) j hj
      have hjmem : ((P.ps.getD j 1 : ℕ) : 𝓞 C.K) ∈ (P.pl (P.pidx j, c)).asIdeal := by
        cases c
        · exact natCast_mem_of_card hsp.card
        · exact natCast_mem_of_card hsp.card'
      have hne : P.ps.getD i 1 ≠ P.ps.getD j 1 := by
        rw [List.getD_eq_getElem P.ps 1 hi, List.getD_eq_getElem P.ps 1 hj]
        exact fun h => hij ((P.hnd.getElem_inj_iff).1 h).symm
      exact not_two_primes (P.ps_getD_prime hi) (P.ps_getD_prime hj) hne hmem hjmem
    hq := by
      intro i hi h
      have hqp := P.ps_getD_prime hi
      obtain ⟨hqQ, hun⟩ := mem_unusedAt.mp (P.mem_unused hi)
      obtain ⟨-, -, hqS, -, -⟩ := hAdm _ hqQ
      rw [hdisc] at h
      rcases (Nat.Prime.dvd_mul hqp).1 h with h1 | h1
      · rcases (Nat.Prime.dvd_mul hqp).1 h1 with h2 | h2
        · rcases (Nat.Prime.dvd_mul hqp).1 h2 with h3 | h3
          · -- `q ∣ 6`
            have h6 : P.ps.getD i 1 ∣ 2 * 3 := h3
            rcases (Nat.Prime.dvd_mul hqp).1 h6 with h4 | h4
            · exact (P.hprime _ hqQ).2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 h4)
            · exact hQ3 _ (P.mem_unused hi) ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).1 h4)
          · -- `q ∣ d_i`
            rcases prime_dvd_chainCond hqp _ _ i h3 with h4 | ⟨m, hm, h4⟩
            · rcases (Nat.Prime.dvd_mul hqp).1 h4 with h5 | h5
              · have := (Nat.prime_dvd_prime_iff_eq hqp hr).1 h5
                exact G.r_notQ (t + 1) (this ▸ hqQ)
              · obtain ⟨q', hq', h6⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).1 h5
                have hq'p := (P.hprime q' (Finset.mem_of_mem_filter q' hq')).1
                have heq := (Nat.prime_dvd_prime_iff_eq hqp hq'p).1 h6
                have h1' := (Finset.mem_filter.1 hq').2
                rw [← heq, hun] at h1'
                exact zero_ne_one h1'
            · have hmi : m < P.ps.length := lt_trans hm hi
              have hpm := P.ps_getD_prime hmi
              have heq := (Nat.prime_dvd_prime_iff_eq hqp hpm).1 h4
              rw [List.getD_eq_getElem P.ps 1 hi, List.getD_eq_getElem P.ps 1 hmi] at heq
              exact (ne_of_gt hm) ((P.hnd.getElem_inj_iff).1 heq)
        · -- `q ∣ N`
          exact hqS (hS2N _ hqp (h2.trans (dvd_mul_left _ _)))
      · -- `q ∣ D_K = k`
        exact (P.split _ hqQ).1 (Int.natCast_dvd.mpr h1) }

/-- **The old constructor reads only the companion fact** (tex 2595–2603). Kind: PROVED. -/
theorem e2ChainInputsS_of_actual_eq (P : StagedPresentation C D Fam x G.toFamily) (t : ℕ)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (St : RCSteps D) (hodd : ¬ D.OddEmptyUnit) (hAdm : Fam.Admissible D.S D.kfin)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    (hrk : ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
    (hQS0 : ∀ q ∈ Fam.Q, Fam.lam q x = 1 → ∀ v : HeightOneSpectrum (𝓞 C.K),
      ((q : ℕ) : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S₀ (t + 1))
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) (hQ3 : ∀ q ∈ unusedAt Fam x, q ≠ 3)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 C.K), v ∉ P.S₀ (t + 1) →
      ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt ((Ecurve ℓ).baseChange C.K) v) :
    e2ChainInputsS_of_actual P t cp emb κ print St hodd hAdm hS2N hrk hQS0 hpidx hQ3 hgood =
      e2ChainInputsS_of_actualC P t cp emb κ print (companionFact_of_steps St hodd) hAdm hS2N
        hrk hQS0 hpidx hQ3 hgood :=
  rfl

/-- **The actual chain inputs from the companion fact, with `h3ℓ` in place of `hgood`**
(tex 2729–2741): `e2ChainInputsS_of_actual'` with `hcomp` in place of `St`, `hodd`.
Kind: definition. -/
def e2ChainInputsS_of_actualC' (P : StagedPresentation C D Fam x G.toFamily) (t : ℕ)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcomp : CompanionFact D) (hAdm : Fam.Admissible D.S D.kfin)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    (hrk : ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
    (hQS0 : ∀ q ∈ Fam.Q, Fam.lam q x = 1 → ∀ v : HeightOneSpectrum (𝓞 C.K),
      ((q : ℕ) : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S₀ (t + 1))
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) (hQ3 : ∀ q ∈ unusedAt Fam x, q ≠ 3)
    (h3ℓ : ∀ v : HeightOneSpectrum (𝓞 C.K), ((3 * ℓ : ℕ) : 𝓞 C.K) ∈ v.asIdeal →
      v ∈ P.S₀ (t + 1)) :
    E2ChainInputsS P t :=
  e2ChainInputsS_of_actualC P t cp emb κ print hcomp hAdm hS2N hrk hQS0 hpidx hQ3
    (hgood_of_support P t h3ℓ)

/-- The old primed constructor reads only the companion fact. Kind: PROVED. -/
theorem e2ChainInputsS_of_actual'_eq (P : StagedPresentation C D Fam x G.toFamily) (t : ℕ)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (St : RCSteps D) (hodd : ¬ D.OddEmptyUnit) (hAdm : Fam.Admissible D.S D.kfin)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    (hrk : ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
    (hQS0 : ∀ q ∈ Fam.Q, Fam.lam q x = 1 → ∀ v : HeightOneSpectrum (𝓞 C.K),
      ((q : ℕ) : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S₀ (t + 1))
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) (hQ3 : ∀ q ∈ unusedAt Fam x, q ≠ 3)
    (h3ℓ : ∀ v : HeightOneSpectrum (𝓞 C.K), ((3 * ℓ : ℕ) : 𝓞 C.K) ∈ v.asIdeal →
      v ∈ P.S₀ (t + 1)) :
    e2ChainInputsS_of_actual' P t cp emb κ print St hodd hAdm hS2N hrk hQS0 hpidx hQ3 h3ℓ =
      e2ChainInputsS_of_actualC' P t cp emb κ print (companionFact_of_steps St hodd) hAdm hS2N
        hrk hQS0 hpidx hQ3 h3ℓ :=
  rfl

/-- **Lane E2's chain inputs with the support requirements reduced, from the companion fact**
(tex 2678–2680, 2729–2741): `e2ChainInputsS_of_support` with `hcomp` in place of `St`, `hodd`.
Kind: definition. -/
def e2ChainInputsS_of_supportC (P : StagedPresentation C D Fam x G.toFamily) (t : ℕ)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcomp : CompanionFact D) (hAdm : Fam.Admissible D.S D.kfin)
    (hlev : LevelPrimesBad) (hbase : S0 ℓ ⊆ D.S)
    (hS₀D : ∀ p ∈ D.S, ∀ v : HeightOneSpectrum (𝓞 C.K), ((p : ℕ) : 𝓞 C.K) ∈ v.asIdeal →
      v ∈ P.S₀ (t + 1))
    (hrk : ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
    (hQS0 : ∀ q ∈ Fam.Q, Fam.lam q x = 1 → ∀ v : HeightOneSpectrum (𝓞 C.K),
      ((q : ℕ) : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S₀ (t + 1))
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) (hQ3 : ∀ q ∈ unusedAt Fam x, q ≠ 3) :
    E2ChainInputsS P t :=
  e2ChainInputsS_of_actualC' P t cp emb κ print hcomp hAdm (hS2N_of_levelPrimesBad hlev hbase)
    hrk hQS0 hpidx hQ3 (h3ℓ_of_support ell_ne_zero hbase hS₀D)

/-- **The old support constructor reads only the companion fact** (tex 2595–2603). Kind: PROVED. -/
theorem e2ChainInputsS_of_support_eq (P : StagedPresentation C D Fam x G.toFamily) (t : ℕ)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (St : RCSteps D) (hodd : ¬ D.OddEmptyUnit) (hAdm : Fam.Admissible D.S D.kfin)
    (hlev : LevelPrimesBad) (hbase : S0 ℓ ⊆ D.S)
    (hS₀D : ∀ p ∈ D.S, ∀ v : HeightOneSpectrum (𝓞 C.K), ((p : ℕ) : 𝓞 C.K) ∈ v.asIdeal →
      v ∈ P.S₀ (t + 1))
    (hrk : ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
    (hQS0 : ∀ q ∈ Fam.Q, Fam.lam q x = 1 → ∀ v : HeightOneSpectrum (𝓞 C.K),
      ((q : ℕ) : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S₀ (t + 1))
    (hpidx : ∀ p : P.ι, ∃ j < P.ps.length, P.pidx j = p) (hQ3 : ∀ q ∈ unusedAt Fam x, q ≠ 3) :
    e2ChainInputsS_of_support P t cp emb κ print St hodd hAdm hlev hbase hS₀D hrk hQS0 hpidx
        hQ3 =
      e2ChainInputsS_of_supportC P t cp emb κ print (companionFact_of_steps St hodd) hAdm hlev
        hbase hS₀D hrk hQS0 hpidx hQ3 :=
  rfl

end Chain

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf

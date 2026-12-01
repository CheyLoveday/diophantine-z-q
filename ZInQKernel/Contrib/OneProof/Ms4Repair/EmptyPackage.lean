import ZInQKernel.Contrib.OneProof.Ms4Repair.EmptyPresentation
import ZInQKernel.Contrib.OneProof.Ms4Address.Package

/-!
# The address package at an address with no unused prime

Manuscript `diophantine_zq.tex`, Definition `ex:arith-coordinate` (tex 3877–3892), Lemma
`ex:arith-common-coordinate` (tex 4142–4194; tex 4150: when `U_x = ∅` there is no chain and the
coordinate is read at the start), Proposition 8.6 at `T = ∅` (tex 3705–3876) and Lemma
`ex:limits-inner-limit` (tex 4385–4451).

Over the presentation `emptyPresentationOf I` (`ι = PUnit`, `ps = []`):

* `PadPlaces` (data): two distinct places outside the support of every stage, with the moving
  exponent `1` at the arithmetic Frobenius lifts of the first; not in the text, forced by the total
  index map of the presentation;
* `e2ChainInputsS_of_nil` (definition): lane E2's chain inputs at a presentation with no step,
  from the Cai–Chen–Liu print and the side conditions (the conditions on the steps are empty);
* `ModelDataP`, `nonempty_modelDataP`, `modelDataPOf` (definition, PROVED): retained stages, one
  rank tuple and minimal retained models of the full support, for any staged presentation with
  finitely many indices, distinct chain places and a pinned support;
* `EmptyGap` (data): the step data `StageChainInputs` (the model of `C_∅` with its class and
  functional), the coordinate datum, and the start pin `StartLamPinned` (Proposition 8.6 at
  `T = ∅`: the starting functional is a paired functional);
* **`addressPackageEmpty`** (definition): the `AddressPackage`. The pins `S₁, hS₁, hsub`,
  `hpidx` (`Finite PUnit`) and `hpl` are PROVED; `hlam0` is the start pin of `EmptyGap`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Repair

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators genuineCochainsInjective_proved)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Manuscript.RC.PrintsArith (Qbar CCLThm2_15AppliedWithUnits)
open ZInQ.Contrib.CloudB3E2.NormCochain (CSTParam FullAnchor)
open ZInQ.Contrib.CloudB3E2.ChainActual
open ZInQ.Manuscript.RC.CoefModules (acoefTop acoefTop_discrete)
open ZInQ.Contrib.CloudB3E2.NormCochain (stageIsoA)

attribute [local instance] Classical.propDecidable

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b}

/-! ### The two places of the one index -/

/-- **Two places for the one index at an address with no unused prime**: distinct, outside the
support of every stage, with the moving exponent of every stage `1` at the arithmetic Frobenius
lifts of the first. Not in the text (tex 4150 has no chain); forced by the total index map
`pidx : ℕ → ι` of the presentation. Definition (data). -/
structure PadPlaces {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {F : Family}
    (G : GenuineFamilyMovingCharacter C.K ℓ F.Q) (x : Addr F.b) where
  /-- the two places -/
  pad : Bool → HeightOneSpectrum (𝓞 C.K)
  /-- they are distinct -/
  pad_ne : pad false ≠ pad true
  /-- they lie outside the support of every stage -/
  pad_out : ∀ s b, pad b ∉ PresentationInputs.S₀ G x s
  /-- the moving exponent of every stage is `1` at the arithmetic Frobenius lifts of the first -/
  pad_one : ∀ s (φ : Gloc C.K (pad false)),
    TauCeti.IsArithFrobeniusLift ((pad false).adicCompletion C.K) φ →
      G.toFamily.ψ s (locMap C.K (G.toFamily.Sr s) (pad false) φ) = Multiplicative.ofAdd 1

/-! ### Lane E2's chain inputs with no step -/

section E2

attribute [local instance] acoefTop acoefTop_discrete stageIsoA

variable {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **Lane E2's chain inputs at a presentation with no step** (tex 2595–2603, 2847–2855,
2914–2936, 3455–3463): the construction of `e2ChainInputsS_of_actualC` (the base conductor is the
conductor of the character, `r_{t+1}` times the primes with `λ_q(x) = 1`); its two conditions on
the steps are empty. Definition. -/
def e2ChainInputsS_of_nil (P : StagedPresentation C D F x G.toFamily) (hnil : P.ps = [])
    (t : ℕ) (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ)
    (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcomp : CompanionFact D) (hAdm : F.Admissible D.S D.kfin)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    (hrk : ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
    (hQS0 : ∀ q ∈ F.Q, F.lam q x = 1 → ∀ v : HeightOneSpectrum (𝓞 C.K),
      ((q : ℕ) : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S₀ (t + 1))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 C.K), v ∉ P.S₀ (t + 1) →
      ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt ((Ecurve ℓ).baseChange C.K) v) :
    E2ChainInputsS P t :=
  have hk0 : D.kfin < 0 := hcomp.1
  have hksq : Squarefree D.kfin := hcomp.2.1
  have hk4 : D.kfin % 4 = 1 := hcomp.2.2.2.2.2.1
  have hdisc : discr C.K = D.kfin := discr_of_sqrt P.hr P.hgen hk0 hksq hk4
  have hr := G.r_prime (t + 1)
  have hlen : P.ps.length = 0 := by rw [hnil, List.length_nil]
  { cp := cp
    emb := emb
    κ := κ
    print := print
    hk0 := hk0
    hksq := hksq
    hk4 := hk4
    hk3 := hcomp.2.2.2.1
    d := thetaCond F x (G.r (t + 1))
    hd := Nat.pos_of_ne_zero (thetaCond_ne_zero F x hr P.hprime)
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
          ((∏ q ∈ F.Q.filter (fun q => F.lam q x = 1), q : ℕ) : 𝓞 C.K) ∈ v.asIdeal := by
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
    hsep := fun i hi => absurd hi (by rw [hlen]; exact Nat.not_lt_zero i)
    hq := fun i hi => absurd hi (by rw [hlen]; exact Nat.not_lt_zero i) }

end E2

/-! ### Model data for any presentation -/

section Models

variable {Ψ : FamilyMovingCharacter C.K ℓ F.Q}

/-- **The retained stages, one rank tuple and minimal retained models** of a staged
presentation (tex 4391–4451). Definition (data). -/
structure ModelDataP (P : StagedPresentation C D F x Ψ) (U : Ultrafilter ℕ) where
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
    resRk (fun s => stagedCx P s (chainT P.pidx P.ps.length)) s ((j : ℕ) : ℤ) = r j
  /-- the models -/
  RM : ∀ s (_ : s ∈ Gs), RetainedModel (stagedCx P s (chainT P.pidx P.ps.length))
    (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))

/-- **Model data exist along a nonprincipal ultrafilter** (from the named prints), for a
presentation with finitely many indices, distinct chain places and a pinned support. PROVED. -/
theorem nonempty_modelDataP (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (P : StagedPresentation C D F x Ψ) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) : Nonempty (ModelDataP P U) := by
  have hG0 : ∀ᶠ s in (U : Filter ℕ), s ∈ {s : ℕ | 0 < s} :=
    hU ((Filter.eventually_cofinite_ne 0).mono fun s hs => Nat.pos_of_ne_zero hs)
  obtain ⟨r, G', hG'G, hG', hr, hRM⟩ := exists_minimal_models_staged h410 h51 h28 h23 hlcd hloc
    hglob P hpl hk0 hpin {s | 0 < s} U (fun _ hs => hs) hG0
  exact ⟨⟨G', fun s hs => hG'G hs, hG', r, hr, Classical.choice hRM⟩⟩

end Models

/-! ### The address package -/

section Package

variable {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} (I : EmptyInputs (D := D) (x := x) G)

/-- A graph prime with `λ_q(x) = 1` has its places in every `S₀(s)` (tex 2847–2855, 3455–3463).
PROVED. -/
theorem active_mem_empty (s : ℕ) {q : ℕ} (hq : q ∈ F.Q) (h1 : F.lam q x = 1)
    (v : HeightOneSpectrum (𝓞 C.K)) (hv : ((q : ℕ) : 𝓞 C.K) ∈ v.asIdeal) :
    v ∈ (emptyPresentationOf I).S₀ s := by
  obtain ⟨m, hm⟩ := dvd_h_of_used hq h1
  refine Or.inl (Or.inr ?_)
  change ((F.h x : ℤ) : 𝓞 C.K) ∈ v.asIdeal
  rw [hm, Int.cast_mul, Int.cast_natCast]
  exact v.asIdeal.mul_mem_right _ hv

/-- The support of the empty presentation is pinned (tex 4470–4472). PROVED. -/
theorem pinned_empty :
    StagedSupportPinned (emptyPresentationOf I) (fixedSupport ℓ C (F.h x)) :=
  stagedSupportPinned_of_genuine_exactSr G I.hex (emptyPresentationOf I)
    (fixedSupport_finite I.hS2N (Family.h_ne_zero I.hF x)) (fun _ _ hv => hv)

/-- **The chosen model data** of the empty presentation. Definition. -/
def modelDataEmptyOf (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) :
    ModelDataP (emptyPresentationOf I) U :=
  Classical.choice (nonempty_modelDataP h410 h51 h28 h23 hlcd hloc hglob (emptyPresentationOf I)
    (emptyPresentationOf_hpl I) hk0 (pinned_empty I) hU)

/-- **Lane E2's chain inputs at the empty presentation** (tex 2914–2936), from the Cai–Chen–Liu
print and the side conditions PROVED here. Definition. -/
def e2Empty (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ)
    (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcf : CompanionFact D) (hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin) (t : ℕ) :
    E2ChainInputsS (emptyPresentationOf I) t :=
  e2ChainInputsS_of_nil (emptyPresentationOf I) rfl t cp emb κ print hcf I.hF I.hS2N (hrk t)
    (fun _ hq h1 v hv => active_mem_empty I (t + 1) hq h1 v hv)
    (fun v hv => goodReduction_off_pinned I.hℓ I.hN v hv)

/-- **The data of the text at an address with no unused prime** (tex 3705–3876, 3877–3892, 4150,
4153, 4391–4406): the step data (here only the model of `C_∅` with its class and functional, and
the relaxed data at the one index), the coordinate datum, and the start pin (Proposition 8.6 at
`T = ∅`). Definition (data). -/
structure EmptyGap (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (M : ModelDataP (emptyPresentationOf I) U)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcf : CompanionFact D) (hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin) : Type 1 where
  /-- the step data at the retained stages (tex 4153, 4391–4406) -/
  chains : StageChainInputs (emptyPresentationOf I) h28 hI genuineCochainsInjective_proved M.Gs
    (e2ProviderOnS (emptyPresentationOf I) (fun t _ => e2Empty I cp emb κ print hcf hrk t))
  /-- the coordinate datum (tex 3877–3892, 4150) -/
  coord : CoordinateDatum (emptyPresentationOf I) hU chains.toChains M.hG M.r M.RM
  /-- the start pin: the starting functional is a paired functional (tex 3705–3876, 4150) -/
  start : StartLamPinned chains.toChains

/-- **The address package at an address with no unused prime** (tex 3877–3892, 4142–4194,
4385–4451, 4470–4472). Definition. -/
def addressPackageEmpty {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} (M : ModelDataP (emptyPresentationOf I) U)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcf : CompanionFact D) (hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin)
    (E : EmptyGap I h28 hI hU M cp emb κ print hcf hrk) :
    AddressPackage C D F x G U hU h28 hI where
  P := emptyPresentationOf I
  Gs := M.Gs
  I := fun t _ => e2Empty I cp emb κ print hcf hrk t
  Q := genuineStageSTURSOf (fun _ hq => goodAt_of_admissible I.hF I.hS2N I.hN hq) M.hG
    E.chains.toChains M.r M.hr M.RM E.coord
  S₁ := fixedSupport ℓ C (F.h x)
  hS₁ := fixedSupport_finite I.hS2N (Family.h_ne_zero I.hF x)
  hsub := fun _ _ hv => hv
  hpidx := finite_ι_empty I
  hpl := emptyPresentationOf_hpl I
  hlam0 := E.start

/-- Its presentation has no step. PROVED (`rfl`). -/
theorem addressPackageEmpty_ps {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} (M : ModelDataP (emptyPresentationOf I) U)
    (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ) (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcf : CompanionFact D) (hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin)
    (E : EmptyGap I h28 hI hU M cp emb κ print hcf hrk) :
    (addressPackageEmpty I M cp emb κ print hcf hrk E).P.ps = [] :=
  rfl

end Package

end ZInQ.Contrib.OneProof.Ms4Repair

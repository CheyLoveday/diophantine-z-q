import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Pres

/-!
# The actual class of the no-chain complex `C_∅`: lane E2's Heegner class over the text's support

Manuscript `diophantine_zq.tex`: the actual anchored Heegner points and their norm relations
(tex 2914–2936), the finite character of `Δ_f` (tex 2847–2855), the Kummer classes as classes of
the presentation (tex 3080–3084, 3203–3215, 3471–3487) and the actual class `z` of the
class-functional coordinate (tex 3877–3892, 4153), at a positive stage `t + 1` of the no-chain
presentation (no chain, no pad; tex 4150).

The tree's class provider (`E2ChainInputsS`, `e2ProviderS`) is stated on a staged presentation,
whose support contains the pad places. Its construction is lane E2's generic `heegnerActual`,
`gx`, `exists_ux`, which take any support and any family of chain places. Here it is applied to
the text's support `S₀(t + 1)` with the empty family of chain places (`placeE`) and the empty
relaxed set: the conductor `d` of the stage's Heegner point and its class `g` in the global
complex of `M_{t+1}` over `G_{K,S₀(t+1)}`, with a local lift in the old conditions.

* `piU`, `piU_ker_open`, `psiTrivialU` and the open-kernel instances (PROVED);
* **`thetaOfDelta_piU0`** (PROVED): the character condition for `f` divisible by
  `thetaCond F x r_s` with its primes in `S₀(s)` (same proof as the staged edition);
* **`NoChainE2Inputs N t`** (data): the inputs of the stage's Heegner point that do not follow
  from `N` (the fields of `E2ChainInputsS` other than those of the chain steps);
* `hθ`, `hα`, `anchor`, `hcop` (PROVED), `datum`, `actualPt`, **`g`** (definitions),
  **`hloc`** (PROVED): the actual Heegner point of conductor `d`, its class and its local lift;
* `NoChainE2Inputs.u` (definition) and **`NoChainE2Inputs.zAct`** (definition): the actual class
  `z = [g]` of the stage complex `cx0 N (t + 1)` (`presClass` at the empty relaxed set).

Kinds: definitions, data and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E9

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion)
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.PrintsArith (Qbar HeegnerPointData CCLThm2_15AppliedWithUnits
  cclUnitFactor cclUnitFactor_eq_one_of_discr_lt)
open ZInQ.Contrib.CloudB3E2.NormCochain (CSTParam FullAnchor ThetaOfDelta heegnerActual gx
  gx_step_heegner_at exists_ux stageIsoA eK alphaStage alphaShap hα_of_theta groupRingTop
  PsiTrivialAt2N univChar thetaOfDelta_of quadOfDelta_family piOfDelta_of_moving inflMap_trans)
open ZInQ.Contrib.CloudB3E2.NormCochain (fixH heegnerL alphaInfl)
open ZInQ.Contrib.CloudB3E1RingClass (ringClassRes_eq_one_of_fix)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass groupRingTop

/-! ### The moving character as a map to `A_s^×` -/

section Reparam

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

namespace NoChainPres

/-- **The moving character `Ψ_s = (1 + t)^{ξ_s}` with values in `A_s^×`** (tex 2781–2783), as in
the staged edition. Kind: definition. -/
abbrev piU (s : ℕ) : GKS C.K (N.S₀ s) →* (Acoef s)ˣ := (N.ψf s s).comp (N.ξ s)

omit [(Ecurve ℓ).IsElliptic] in
/-- Its kernel is open (PROVED). -/
theorem piU_ker_open (s : ℕ) : IsOpen ((N.piU s).ker : Set (GKS C.K (N.S₀ s))) :=
  Subgroup.isOpen_mono (fun g hg => by
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.comp_apply, hg, map_one]) (N.hπ s)

instance alphaShapU_isOpenKer (s : ℕ) :
    IsOpenKer (alphaShap (Δ := (Acoef s)ˣ) (N.sh s) (N.hs s) (N.hs0 s) (N.piU s)) :=
  @isOpenKer_charMul _ _ _ _ _ _ _ _
    (isOpenKer_map (quadChar (N.sh s) (N.hs s) (N.hs0 s)) (intUnitsTo _))
    (isOpenKer_comp_of_isOpen (N.piU s) (N.piU_ker_open s) (univChar (Acoef s)ˣ))

instance alphaStageU_isOpenKer (s : ℕ) :
    IsOpenKer (alphaStage (Δ := (Acoef s)ˣ) s (N.sh s) (N.hs s) (N.hs0 s) (N.piU s)
      (MonoidHom.id _)) :=
  N.alphaF_isOpenKer s s

omit [(Ecurve ℓ).IsElliptic] in
/-- `id ∘ Ψ_s` is trivial above `2N` (PROVED). -/
theorem psiTrivialU (s : ℕ) :
    PsiTrivialAt2N (Δ := (Acoef s)ˣ) s (N.piU s) (MonoidHom.id _) (placesTwoN C.K ℓ) :=
  N.hΨ s s

end NoChainPres

/-- `id` is injective (PROVED). -/
theorem id_units_injective0 (s : ℕ) : Function.Injective (MonoidHom.id (Acoef s)ˣ) :=
  fun _ _ h => h

end Reparam

/-! ### The character condition -/

section Theta

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}

/-- **`ThetaOfDelta f` for `π' = Ψ_s` on the no-chain presentation** (PROVED; tex 2683–2684,
2847–2855, 3500–3506): the proof of the staged edition, over the support `S₀(s)` itself. -/
theorem thetaOfDelta_piU0 {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    (N : NoChainPres C D F x G.toFamily) (hprime : ∀ q ∈ F.Q, Nat.Prime q ∧ q ≠ 2) (s : ℕ)
    (hk0 : D.kfin < 0) (f : ℕ) [NeZero f] (hf : thetaCond F x (G.r s) ∣ f)
    (hSf : ∀ v : HeightOneSpectrum (𝓞 C.K), (f : 𝓞 C.K) ∈ v.asIdeal → v ∈ N.S₀ s) :
    ThetaOfDelta (Δ := (Acoef s)ˣ) (Set.Subset.refl (N.S₀ s)) (Set.Subset.refl (N.S₀ s))
      (N.sh s) (N.hs s) (N.hs0 s) (N.piU s) f := by
  have : NeZero (G.r s) := ⟨(G.r_prime s).ne_zero⟩
  have hrf : G.r s ∣ f := (dvd_thetaCond_r F x (G.r s)).trans hf
  have hq := quadOfDelta_family (Set.Subset.refl (N.S₀ s)) (Set.Subset.refl (N.S₀ s)) (N.sh s)
    (N.hs s) (N.hs0 s) (finrank_of_sqrt N.hr N.hgen hk0) (isTotallyComplex_of_sqrt N.hr hk0) F x
    hprime rfl f (fun _ hq hl => (dvd_thetaCond_q F x (G.r s) hq hl).trans hf) hSf
  have hr1 : ∀ v : HeightOneSpectrum (𝓞 C.K), ((G.r s : ℕ) : 𝓞 C.K) ∈ v.asIdeal → v ∈ N.S₀ s :=
    fun v hv => hSf v (by
      obtain ⟨c, hc⟩ := hrf
      rw [hc, Nat.cast_mul]
      exact v.asIdeal.mul_mem_right _ hv)
  have hp := piOfDelta_of_moving (Δ := (Acoef s)ˣ) (Set.Subset.refl (N.S₀ s))
    (Set.Subset.refl (N.S₀ s)) (N.piU s)
    hrf hr1 (fun {_} {S'} {S₁'} hS' h1' hr1' g hg => by
      change N.ψf s s (genuinePsi G.C (G.r s) (2 * s) (G.ξ₀ s)
        (inflMap C.K (N.hSr s) (inflMap C.K hS' g))) = 1
      rw [← inflMap_trans (N.hSr s) hS' g]
      have key := ringClassRes_eq_one_of_fix (hS := G.C.hSr (G.r s)) (G.r_prime s)
        ((N.hSr s).trans hS') h1' hr1' g hg
      have h0 : genuinePsi G.C (G.r s) (2 * s) (G.ξ₀ s)
          (inflMap C.K ((N.hSr s).trans hS') g) = 1 :=
        (congrArg (fun y => AddMonoidHom.toMultiplicative (G.ξ₀ s)
          (Multiplicative.ofAdd (Additive.ofMul y))) key).trans (map_one _)
      rw [h0, map_one])
  have h := thetaOfDelta_of (Δ := (Acoef s)ˣ) (Set.Subset.refl (N.S₀ s))
    (Set.Subset.refl (N.S₀ s)) (N.sh s) (N.hs s) (N.hs0 s) (N.piU s) f hq hp
  exact h

end Theta

/-! ### The inputs of the stage's Heegner point -/

section Inputs

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

attribute [local instance] acoefTop acoefTop_discrete stageIsoA

/-- **The inputs of lane E2's construction of the class at the stage `t + 1` of the no-chain
presentation** (tex 2595–2603, 2847–2855, 2914–2936, 3471–3487): the fields of the tree's
`E2ChainInputsS` other than those of the chain steps (`hsep`, `hq`, which concern the steps and
are vacuous at `U_x = ∅`), and the oddness of the graph primes (a field of the staged
presentation there). Kind: definition (data). -/
structure NoChainE2Inputs (N : NoChainPres C D F x G.toFamily) (t : ℕ) where
  /-- the modular parametrization data (tex 2914–2917) -/
  cp : CSTParam (Ecurve ℓ)
  /-- the complex embedding of `ℚ̄` (tex 2914–2917) -/
  emb : Qbar →ₐ[ℚ] ℂ
  /-- the identification `ℚ̄ ≃ K̄` (tex 2914–2936) -/
  κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K
  /-- the weighted application of Cai–Chen–Liu, Theorem 2.15 (tex 2914–2936) -/
  print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ)
  /-- `k < 0` (the final companion, tex 2595–2603) -/
  hk0 : D.kfin < 0
  /-- `k` is squarefree -/
  hksq : Squarefree D.kfin
  /-- `k ≡ 1 (mod 4)` -/
  hk4 : D.kfin % 4 = 1
  /-- the companion exclusion (tex 2595–2603, 2839–2840) -/
  hk3 : D.kfin ≠ -3
  /-- the graph primes are odd primes (tex 2678–2680) -/
  hprime : ∀ q ∈ F.Q, Nat.Prime q ∧ q ≠ 2
  /-- the base conductor at the stage (tex 2914–2921, 2847–2855) -/
  d : ℕ
  /-- it is positive -/
  hd : 0 < d
  /-- it is prime to `2 N D_K` (admissibility, tex 2920–2921) -/
  hd2 : Nat.Coprime d (2 * CST.newformLevel (Ecurve ℓ) * (discr C.K).natAbs)
  /-- it is divisible by `r_{t+1}` and the primes `q` with `λ_q(x) = 1` (tex 2847–2855) -/
  hfd : thetaCond F x (G.r (t + 1)) ∣ d
  /-- its primes lie in the support of the stage (tex 3455–3463) -/
  hdS0 : ∀ v : HeightOneSpectrum (𝓞 C.K), (d : 𝓞 C.K) ∈ v.asIdeal → v ∈ N.S₀ (t + 1)
  /-- `E` has good reduction outside the support of the stage (tex 2729–2741) -/
  hgood : ∀ v : HeightOneSpectrum (𝓞 C.K), v ∉ N.S₀ (t + 1) →
    ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt ((Ecurve ℓ).baseChange C.K) v

namespace NoChainE2Inputs

variable {N : NoChainPres C D F x G.toFamily} {t : ℕ} (I : NoChainE2Inputs N t)

/-- The base conductor is nonzero (PROVED). -/
instance neZero_d : NeZero I.d := ⟨I.hd.ne'⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- **The primes above `2` lie in the support** (PROVED: `S₀(s)` contains the places above
`2N`). -/
theorem htwo : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ N.S₀ (t + 1) := by
  intro v hv
  rw [N.hS₀ (t + 1)]
  refine Or.inl (Or.inl ?_)
  show (((2 * CST.newformLevel (Ecurve ℓ) : ℕ)) : 𝓞 C.K) ∈ v.asIdeal
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact v.asIdeal.mul_mem_right _ hv

omit [(Ecurve ℓ).IsElliptic] in
/-- The primes of `d` lie in the support (PROVED). -/
theorem hSd : ∀ v : HeightOneSpectrum (𝓞 C.K), (I.d : 𝓞 C.K) ∈ v.asIdeal → v ∈ N.S₀ (t + 1) :=
  I.hdS0

omit [(Ecurve ℓ).IsElliptic] in
/-- The primes of `2^{t+1}` lie in the support (PROVED). -/
theorem hm : ∀ v : HeightOneSpectrum (𝓞 C.K),
    ((2 ^ (t + 1) : ℕ) : 𝓞 C.K) ∈ v.asIdeal → v ∈ N.S₀ (t + 1) := by
  intro v hv
  rw [Nat.cast_pow, Nat.cast_ofNat] at hv
  exact htwo (N := N) v (v.isPrime.mem_of_pow_mem _ hv)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The character condition at the base conductor** (PROVED from `thetaOfDelta_piU0`;
tex 2847–2855). -/
theorem hθ : ThetaOfDelta (Δ := (Acoef (t + 1))ˣ) (Set.Subset.refl (N.S₀ (t + 1)))
    (Set.Subset.refl (N.S₀ (t + 1))) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))
    (N.piU (t + 1)) I.d :=
  thetaOfDelta_piU0 N I.hprime (t + 1) I.hk0 I.d I.hfd I.hdS0

omit [(Ecurve ℓ).IsElliptic] in
include I in
/-- The index of integral units is one (tex 2920–2922; PROVED as in the staged edition). -/
theorem unitFactor_eq_one : cclUnitFactor C.K 1 = 1 := by
  apply cclUnitFactor_eq_one_of_discr_lt (finrank_of_sqrt N.hr N.hgen I.hk0)
  rw [discr_of_sqrt N.hr N.hgen I.hk0 I.hksq I.hk4]
  have h0 := I.hk0
  have h3 := I.hk3
  have h4 := I.hk4
  omega

omit [(Ecurve ℓ).IsElliptic] in
/-- Equation (4.1) on the anchored datum (PROVED). -/
theorem normRelations :
    ∃ H : HeegnerPointData (Ecurve ℓ), H.NormRelations ∧
      FullAnchor (Ecurve ℓ) C.K I.cp I.emb I.κ H :=
  I.print.exists_normRelations I.unitFactor_eq_one

/-- **The anchored datum of the stage** (tex 2914–2936). Kind: definition. -/
def datum : HeegnerPointData (Ecurve ℓ) :=
  letI := Classical.decEq (Places C.K (N.S₀ (t + 1)))
  Classical.choose (gx_step_heegner_at (Δ := (Acoef (t + 1))ˣ) (Ecurve ℓ)
    (Set.Subset.refl (N.S₀ (t + 1))) (Set.Subset.refl (N.S₀ (t + 1)))
    (Set.Subset.refl (N.S₀ (t + 1))) (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))
    (HasFullTwoTorsion.full (t + 1)) (N.piU (t + 1)) (MonoidHom.id _) (placesTwoN C.K ℓ)
    (id_units_injective0 (t + 1)) (N.psiTrivialU (t + 1)) (StageRing (t + 1)) (placeE N (t + 1))
    I.normRelations)

/-- The full anchor of the datum (PROVED). -/
theorem anchor : FullAnchor (Ecurve ℓ) C.K I.cp I.emb I.κ I.datum := by
  let _ := Classical.decEq (Places C.K (N.S₀ (t + 1)))
  have h := (Classical.choose_spec (gx_step_heegner_at (Δ := (Acoef (t + 1))ˣ) (Ecurve ℓ)
    (Set.Subset.refl (N.S₀ (t + 1))) (Set.Subset.refl (N.S₀ (t + 1)))
    (Set.Subset.refl (N.S₀ (t + 1))) (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))
    (HasFullTwoTorsion.full (t + 1)) (N.piU (t + 1)) (MonoidHom.id _) (placesTwoN C.K ℓ)
    (id_units_injective0 (t + 1)) (N.psiTrivialU (t + 1)) (StageRing (t + 1)) (placeE N (t + 1))
    I.normRelations)).fst
  exact h

/-- The conductor is prime to `N D_K` for the datum (PROVED). -/
theorem hcop : Nat.Coprime I.d (I.datum.N * I.datum.DK.natAbs) := by
  rw [I.anchor.anchor.1, I.anchor.anchor.2.1]
  exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left 2 (by ring)) I.hd2

omit [(Ecurve ℓ).IsElliptic] in
/-- **The character is trivial on `G_{H_d}`** (PROVED from `hθ`, lane E2's `hα_of_theta`;
tex 2847–2855). -/
theorem hα :
    fixH ((Set.Subset.refl (N.S₀ (t + 1))).trans (Set.Subset.refl (N.S₀ (t + 1))))
        (heegnerL I.d I.hSd) ≤
      (alphaInfl (Δ := (Acoef (t + 1))ˣ) (Set.Subset.refl (N.S₀ (t + 1))) (N.sh (t + 1))
        (N.hs (t + 1)) (N.hs0 (t + 1)) (N.piU (t + 1))).ker := by
  have h := hα_of_theta (Δ := (Acoef (t + 1))ˣ) (Set.Subset.refl (N.S₀ (t + 1)))
    (Set.Subset.refl (N.S₀ (t + 1))) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))
    (N.piU (t + 1)) (Set.Subset.refl (N.S₀ (t + 1))) I.d
  exact h I.hθ (dvd_refl I.d) I.hSd

/-- **The actual Heegner point of conductor `d` at the stage** (tex 3080–3084, 3203–3215):
lane E2's `heegnerActual` over `S₀(t + 1)`, with no chain place. Kind: definition. -/
def actualPt :=
  heegnerActual (Δ := (Acoef (t + 1))ˣ) (Ecurve ℓ) (Set.Subset.refl (N.S₀ (t + 1)))
    (Set.Subset.refl (N.S₀ (t + 1))) (Set.Subset.refl (N.S₀ (t + 1))) (t + 1) (N.sh (t + 1))
    (N.hs (t + 1)) (N.hs0 (t + 1)) (HasFullTwoTorsion.full (t + 1)) (N.piU (t + 1))
    (MonoidHom.id _) (placesTwoN C.K ℓ) (id_units_injective0 (t + 1)) (N.psiTrivialU (t + 1))
    (placeE N (t + 1)) (Tp := ∅) I.anchor (Set.Subset.refl (N.S₀ (t + 1))) I.d I.hcop I.hSd (hm (N := N) (t := t))
    I.hgood I.hα (fun j => j.1.elim)

/-- Lane E2's class of the actual point, with its own type (definition). -/
def gE2 :=
  letI := Classical.decEq (Places C.K (N.S₀ (t + 1)))
  let push := gx (Δ := (Acoef (t + 1))ˣ) (Set.Subset.refl (N.S₀ (t + 1)))
    (Set.Subset.refl (N.S₀ (t + 1))) (Set.Subset.refl (N.S₀ (t + 1)))
    ((Ecurve ℓ).baseChange C.K) (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))
    (HasFullTwoTorsion.full (t + 1)) (N.piU (t + 1)) (MonoidHom.id _) (placesTwoN C.K ℓ)
    (StageRing (t + 1)) (placeE N (t + 1))
  push I.actualPt

/-- **The class of the actual Heegner point** in the global complex of `M_{t+1}` over
`G_{K,S₀(t+1)}` (tex 3080–3084, 4153): `gE2` in the global complex of the stage's coefficient
module (the same type, the character being the presentation's by definition). Kind:
definition. -/
def g : (globalCx (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1))) (famM0 N (t + 1) (t + 1))).X 1 :=
  I.gE2

section UrInst

attribute [local instance] ZInQ.Contrib.CloudB3E2.NormCochain.mcoefModuleK

/-- The unramified representations of lane E2's construction are discrete modules (PROVED, as in
the staged edition; the index is empty). -/
theorem urContU (jj : Empty × Bool) : ContinuousSMul (GUr C.K (placeE N (t + 1) jj).1)
    (urRep (StageRing (t + 1)) (Mcoef C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) (t + 1)
      (alphaStage (Δ := (Acoef (t + 1))ˣ) (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))
        (N.piU (t + 1)) (MonoidHom.id _)))
      (newPlace (placeE N (t + 1) jj) (hwE N (t + 1) jj))).V :=
  urRep_continuousSMul (StageRing (t + 1)) _ (newPlace (placeE N (t + 1) jj) (hwE N (t + 1) jj))

end UrInst

/-- **The local lift of the class in the old conditions** (PROVED: lane E2's `exists_ux`, as in
the staged edition; tex 3471–3487, 4169–4171). -/
theorem hloc :
    ∃ u : (piCx (presCondS C.K (N.S₀ (t + 1)) (N.S₀ (t + 1)) (StageRing (t + 1))
        (famM0 N (t + 1) (t + 1)) (famConds0 N (t + 1) (t + 1)) (placeE N (t + 1))
        (famXE N (t + 1) (t + 1)) (famEUE N (t + 1) (t + 1)) ∅).U).X 1,
      (piMap (presCondS C.K (N.S₀ (t + 1)) (N.S₀ (t + 1)) (StageRing (t + 1))
        (famM0 N (t + 1) (t + 1)) (famConds0 N (t + 1) (t + 1)) (placeE N (t + 1))
        (famXE N (t + 1) (t + 1)) (famEUE N (t + 1) (t + 1)) ∅).i).f 1 1 rfl u =
      (resS (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1)))
        (presGv C.K (N.S₀ (t + 1)) (N.S₀ (t + 1)) (placeE N (t + 1)))
        (presLoc C.K (N.S₀ (t + 1)) (N.S₀ (t + 1)) (placeE N (t + 1)))
        (famM0 N (t + 1) (t + 1))).f 1 1 rfl I.g := by
  let _ := Classical.decEq (Places C.K (N.S₀ (t + 1)))
  have : ∀ jj : Empty × Bool, ContinuousSMul (GUr C.K (placeE N (t + 1) jj).1)
      (urRep (MonoidAlgebra ℤ (Acoef (t + 1))ˣ)
        (ZInQ.Contrib.CloudB3E2.NormCochain.shapMod₀ (Δ := (Acoef (t + 1))ˣ)
          ((Ecurve ℓ).baseChange C.K) (t + 1)
          (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) (N.piU (t + 1)))
        (newPlace (placeE N (t + 1) jj) (hwE N (t + 1) jj))).V := fun jj =>
    urRep_continuousSMul (MonoidAlgebra ℤ (Acoef (t + 1))ˣ)
      (ZInQ.Contrib.CloudB3E2.NormCochain.shapMod₀ (Δ := (Acoef (t + 1))ˣ)
          ((Ecurve ℓ).baseChange C.K) (t + 1)
        (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) (N.piU (t + 1)))
      (newPlace (placeE N (t + 1) jj) (hwE N (t + 1) jj))
  have := fun jj => urContU (N := N) (t := t) jj
  have h0 := exists_ux (Δ := (Acoef (t + 1))ˣ) (Set.Subset.refl (N.S₀ (t + 1)))
    (Set.Subset.refl (N.S₀ (t + 1))) (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K)
    (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) (HasFullTwoTorsion.full (t + 1))
    (N.piU (t + 1)) (MonoidHom.id _) (placesTwoN C.K ℓ) (id_units_injective0 (t + 1))
    (N.psiTrivialU (t + 1)) (StageRing (t + 1)) (placeE N (t + 1)) (hwE N (t + 1))
  have h := h0 (famEUE N (t + 1) (t + 1)) (famEUE_i N (t + 1) (t + 1)) I.actualPt
  exact h

/-- The chosen local lift (definition: a choice among the lifts of `hloc`; the class `[g]` does
not depend on it). -/
def u := Classical.choose I.hloc

variable [∀ s, DecidableEq (Places C.K (N.S₀ s))]

/-- **The actual class `z` of the complex `C_∅` at the stage `t + 1`** (tex 3877–3892, 4153):
the class of the actual Heegner point and its local lift in the stage complex `cx0 N (t + 1)`
(`presClass` at the empty relaxed set). Kind: definition. -/
def zAct : (cx0 N (t + 1)).X 1 :=
  presClass C.K (N.S₀ (t + 1)) (N.S₀ (t + 1)) (famM0 N (t + 1)) (famConds0 N (t + 1))
    (placeE N (t + 1)) (famXE N (t + 1)) (famEUE N (t + 1)) (t + 1) ∅ I.g I.u

end NoChainE2Inputs

end Inputs

end ZInQ.Contrib.OneProof.Ms7E9

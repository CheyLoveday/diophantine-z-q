import ZInQKernel.Contrib.OneProof.MsFamilySelmer.FamilyStageChar
import ZInQKernel.Contrib.OneProof.Ms7E3.Source

/-!
# The universal relaxed family at the base `h₀ = 1`

Manuscript `diophantine_zq.tex`, tex 3433–3436, 3770, 4401: the universal relaxed family keeps
every place above every graph prime in the old support with the full (relaxed) local condition,
the Kummer condition at the places above `2N`, and no chain.

* `RelaxedUnivPres C D F Ψ`: the old-support part of a staged presentation, with no address and
  no chain-step data; the graph places are indexed by `pl : ι × Bool → places` with range the
  places above the graph primes and lie in every support (`hplS`; hence `hgraph`);
* `RelaxedUnivPres.ξ`, `alphaR`: the moving exponent and the address-free scalar character
  `alphaStage s' 1 ξ ψ` (the base `h₀ = 1`);
* `famCharR`: the universal family character `ε · (1 + t)^{ξ_s}` over `A_s[G]`;
  `isOpenKer_famCharR` (PROVED);
* `Loc2NHypR`: on the decomposition groups above `2N` the family character is the scalar `h₀ = 1`
  character; `SquaresFixedAbove2NR` and `loc2NHyp_famCharR` (PROVED);
* `condsR`: the scalar old conditions (`stageCondsK` with the square root `1`, relaxed at the zero
  stage); `condAtR`: the family old condition (scalar extension at the Kummer places, `fullAt`
  elsewhere); `condGraphR`: the condition at a graph place, `fullAt`
  (`condGraphR_eq_fullAt`, PROVED);
* `famCxR`: the support complex `suppCxS` over `A_s[G]`-coefficients with support `S₀ s` in both
  slots, the family conditions, and an empty chain index;
* `E3Gap_relaxedUnivSource`: the relaxed universal disjunct for a homotopy family source.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv

open NumberField IsDedekindDomain TensorProduct CategoryTheory
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3RC53.Duality (baseChangeAct)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.Limits (SplitInclusion)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage alphaShap stageCondsK stageIsoA
  PsiTrivialAt2N univChar)
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing FamRingA FamMinS iotaT iotaT_smul
  iotaT_baseChange famRingEquiv famRingEquiv_algebraMap ghomComp bcCx bcHom kappaHom)
open ZInQ.Contrib.OneProof.MsFamilySelmer (famChar famChar_eq_scalar isOpen_ker_univQuad
  quadChar_apply quadSign_one)

open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ}

/-- **The universal relaxed presentation** (tex 3433–3436, 3770, 4401): the old-support part of a
staged presentation (no address, no chain steps); the places above the graph primes are indexed
by `pl` and lie in the support at every stage. Kind: definition (data). -/
structure RelaxedUnivPres (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family)
    (Ψ : FamilyMovingCharacter C.K ℓ F.Q) : Type 1 where
  /-- `√k ∈ K` (tex 2720) -/
  r : C.K
  /-- `r² = k` (tex 2720) -/
  hr : r ^ 2 = ((D.kfin : ℤ) : C.K)
  /-- `K = ℚ(r)` (tex 2720) -/
  hgen : Algebra.adjoin ℚ {r} = ⊤
  /-- the graph primes are odd primes (tex 2678–2680) -/
  hprime : ∀ q ∈ F.Q, q.Prime ∧ q ≠ 2
  /-- the graph primes are prime to `k` and split in `K` (tex 2720–2722) -/
  split : ∀ q ∈ F.Q, ¬ (q : ℤ) ∣ D.kfin ∧ IsSquare ((D.kfin : ℤ) : ZMod q)
  /-- the support of the coefficients at each stage (tex 2729–2741) -/
  S₀ : ℕ → Set (HeightOneSpectrum (𝓞 C.K))
  /-- it is the pinned support with every graph place: the places above `2N`, the places above
  every graph prime, and the family's moving support (tex 2729–2741, 3433–3436, 4489–4490) -/
  hS₀ : ∀ s, S₀ s = placesTwoN C.K ℓ ∪ (⋃ q ∈ F.Q, placesOf C.K (q : ℤ)) ∪ Ψ.Sr s
  /-- `E[2^∞]` is rational over `K_{S₀ s}` (tex 2836–2838) -/
  full : ∀ s, HasFullTwoTorsion C.K (S₀ s) ((Ecurve ℓ).baseChange C.K)
  /-- an actual complex conjugation at each stage (tex 2778) -/
  Cc : ∀ s, ActualConj C.K (S₀ s)
  /-- the moving part at the precision `s'` (tex 2781–2783) -/
  ψf : ∀ s s', Multiplicative (ZMod (2 ^ (2 * s))) →* (Acoef s')ˣ
  /-- at the precision of the stage it is `(1 + t)^{(·)}` -/
  hψf : ∀ s, ψf s s = expU s
  /-- at the other precisions it is trivial -/
  hψoff : ∀ s s', s' ≠ s → ψf s s' = 1
  /-- the places of the old Kummer conditions (tex 2743–2760) -/
  Pk : Set (HeightOneSpectrum (𝓞 C.K))
  /-- they are the places above `2N` -/
  hPk : Pk = placesTwoN C.K ℓ
  /-- the index of the graph places -/
  ι : Type
  /-- it is finite -/
  [instFintype : Fintype ι]
  /-- it has decidable equality -/
  [instDecEq : DecidableEq ι]
  /-- the graph places -/
  pl : ι × Bool → HeightOneSpectrum (𝓞 C.K)
  /-- they are distinct -/
  hpl : Function.Injective pl
  /-- they are exactly the places above the graph primes -/
  hrange : Set.range pl = ⋃ q ∈ F.Q, placesOf C.K (q : ℤ)
  /-- they are not Kummer places (the graph primes are prime to `2N`) -/
  hplPk : ∀ j, pl j ∉ Pk

attribute [local instance] RelaxedUnivPres.instFintype RelaxedUnivPres.instDecEq

/-- `1² = 1` in `K_S`. Kind: PROVED. -/
theorem one_sq_KS {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) :
    (1 : KS K S) ^ 2 = algebraMap K (KS K S) 1 := by
  rw [one_pow, map_one]

/-- The quadratic character of the square root `1` is trivial. Kind: PROVED. -/
theorem quadChar_one_KS {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    (σ : GKS K S) : quadChar (1 : KS K S) (one_sq_KS S) one_ne_zero σ = 1 := by
  rw [quadChar_apply, quadSign_one]

namespace RelaxedUnivPres

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (U : RelaxedUnivPres C D F Ψ)

/-- **The family's moving support is in the support** (tex 2729–2731). Kind: PROVED. -/
theorem hSr (s : ℕ) : Ψ.Sr s ⊆ U.S₀ s := by
  rw [U.hS₀ s]
  exact Set.subset_union_right

/-- **Every place above every graph prime is in the support** (tex 3433–3436). Kind: PROVED. -/
theorem hgraph (s : ℕ) : (⋃ q ∈ F.Q, placesOf C.K (q : ℤ)) ⊆ U.S₀ s := by
  intro v hv
  rw [U.hS₀ s]
  exact Set.mem_union_left _ (Set.mem_union_right _ hv)

/-- **The graph places lie in the support at every stage** (tex 3433–3436). Kind: PROVED. -/
theorem hplS (s : ℕ) (j : U.ι × Bool) : U.pl j ∈ U.S₀ s := by
  have h : U.pl j ∈ Set.range U.pl := Set.mem_range_self j
  rw [U.hrange] at h
  exact U.hgraph s h

/-- The support inclusion of both slots of the complex (the support itself). Kind: PROVED. -/
theorem hS (s : ℕ) : U.S₀ s ⊆ U.S₀ s := Set.Subset.rfl

/-- `E[2^∞] ⊆ E(K_{S₀ s})`. Kind: PROVED. -/
theorem fullInst (s : ℕ) : HasFullTwoTorsion C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) :=
  U.full s

attribute [local instance] fullInst

/-- **The family's moving exponent at the stage `s`** over `G_{K,S₀ s}` (tex 2729–2737).
Kind: definition. -/
abbrev ξ (s : ℕ) : GKS C.K (U.S₀ s) →* Multiplicative (ZMod (2 ^ (2 * s))) :=
  (Ψ.ψ s).comp (inflMap C.K (U.hSr s)).toMonoidHom

/-- **The address-free scalar character at the base `h₀ = 1`**: `alphaStage s' 1 ξ_s ψ`
(tex 2768–2772, 3433–3436). Kind: definition. -/
abbrev alphaR (s s' : ℕ) : GKS C.K (U.S₀ s) →* (Acoef s')ˣ :=
  alphaStage s' (1 : KS C.K (U.S₀ s)) (one_sq_KS (U.S₀ s)) one_ne_zero (U.ξ s) (U.ψf s s')

/-- The moving exponent has open kernel. Kind: PROVED. -/
theorem hπ (s : ℕ) : IsOpen ((U.ξ s).ker : Set (GKS C.K (U.S₀ s))) :=
  (Ψ.ψ_open s).preimage (inflMap C.K (U.hSr s)).continuous

/-- The moving part is trivial above `2N` at every precision (tex 3430–3432). Kind: PROVED. -/
theorem hΨ (s s' : ℕ) : PsiTrivialAt2N s' (U.ξ s) (U.ψf s s') U.Pk := by
  intro v hv σ
  by_cases h : s' = s
  · subst h
    rw [U.hψf s']
    have hv' : v ∈ placesTwoN C.K ℓ := U.hPk ▸ hv
    change expU s' ((Ψ.ψ s') (inflMap C.K (U.hSr s') (locMap C.K (U.S₀ s') v σ))) = 1
    rw [locMap_compat, Ψ.twoN s' v hv' σ, map_one]
  · rw [U.hψoff s s' h, MonoidHom.one_apply]

/-- The scalar character has open kernel at every precision. Kind: PROVED. -/
theorem isOpenKer_alphaR (s s' : ℕ) : IsOpenKer (U.alphaR s s') :=
  @isOpenKer_charMul _ _ _ _ _ _ _ _
    (isOpenKer_map (quadChar (1 : KS C.K (U.S₀ s)) (one_sq_KS _) one_ne_zero) (intUnitsTo _))
    (isOpenKer_comp_of_isOpen (U.ξ s) (U.hπ s) (U.ψf s s'))

/-- The Shapiro-level scalar character has open kernel. Kind: PROVED. -/
theorem isOpenKer_alphaShapR (s : ℕ) :
    IsOpenKer (alphaShap (1 : KS C.K (U.S₀ s)) (one_sq_KS _) one_ne_zero (U.ξ s)) :=
  @isOpenKer_charMul _ _ _ _ _ _ _ _
    (isOpenKer_map (quadChar (1 : KS C.K (U.S₀ s)) (one_sq_KS _) one_ne_zero) (intUnitsTo _))
    (isOpenKer_comp_of_isOpen (U.ξ s) (U.hπ s) (univChar _))

attribute [local instance] isOpenKer_alphaR isOpenKer_alphaShapR

/-- The scalar module over the stage ring through `stageEquiv s'`. Kind: definition. -/
@[instance_reducible] def mcoefModuleR (s s' : ℕ) :
    Module (StageRing s') (Mcoef C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (U.alphaR s s')) :=
  stageCompModule s' (U.alphaR s s') _

attribute [local instance] mcoefModuleR

/-- The Galois action commutes with the stage ring. Kind: PROVED. -/
theorem mcoefSMulCommR (s s' : ℕ) : SMulCommClass (GKS C.K (U.S₀ s)) (StageRing s')
    (Mcoef C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (U.alphaR s s')) :=
  stageComp_smulCommClass s' (U.alphaR s s') _

/-- The scalar module is discrete for the stage ring. Kind: PROVED. -/
theorem mcoefContinuousConstSMulR (s s' : ℕ) : ContinuousConstSMul (StageRing s')
    (Mcoef C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (U.alphaR s s')) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

attribute [local instance] mcoefSMulCommR mcoefContinuousConstSMulR

/-- **The scalar coefficient modules** of the stage `s` at the precisions `s'`. Kind: definition. -/
abbrev famMR (s : ℕ) : ℕ → Type := fun s' =>
  MinS (U.hS s) ((Ecurve ℓ).baseChange C.K) s' (U.alphaR s s')

/-- **The scalar old conditions at the base `h₀ = 1`** (tex 2743–2760, 3433–3436): `stageCondsK`
with the square root `1` (Kummer at `Pk`, full elsewhere) at a positive precision, the relaxed
conditions at the zero precision. Kind: definition. -/
def condsR [(Ecurve ℓ).IsElliptic] (s : ℕ) : (s' : ℕ) → LocalConditions (StageRing s')
    (GKS C.K (U.S₀ s)) (fun v : Places C.K (U.S₀ s) => Gloc C.K v.1)
    (fun v => locMap C.K (U.S₀ s) v.1) (U.famMR s s')
  | 0 => relaxedConditions (StageRing 0) (GKS C.K (U.S₀ s))
      (fun v : Places C.K (U.S₀ s) => Gloc C.K v.1) (fun v => locMap C.K (U.S₀ s) v.1)
      (U.famMR s 0)
  | s' + 1 =>
    letI := acoefTop (s' + 1)
    haveI := acoefTop_discrete (s' + 1)
    letI := stageIsoA (s' + 1)
    stageCondsK (U.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1) (1 : KS C.K (U.S₀ s))
      (one_sq_KS _) one_ne_zero (HasFullTwoTorsion.full (s' + 1)) (U.ξ s) (U.ψf s (s' + 1)) U.Pk
      (U.hΨ s (s' + 1)) (StageRing (s' + 1))

/-! ### The universal family character -/

/-- **The universal family character at the stage `s`**: `ε · (1 + t)^{ξ_s}` over `A_s[G]`
(tex 2768–2772). Kind: definition. -/
def famCharR (s : ℕ) (sq : F.Q → KS C.K (U.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (U.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ :=
  famChar F sq hsq hsq0 (Acoef s) ((U.ψf s s).comp (U.ξ s))

/-- **The universal family character has open kernel** (PROVED). -/
theorem isOpenKer_famCharR (s : ℕ) (sq : F.Q → KS C.K (U.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (U.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) : IsOpenKer (U.famCharR s sq hsq hsq0) := by
  have h1 : IsOpenKer ((MonoidAlgebra.of (Acoef s) (Determinant.SignGroup F.b)).toHomUnits.comp
      (ZInQ.Contrib.OneProof.MsFamilySelmer.univQuad F sq hsq hsq0)) := by
    refine ⟨Subgroup.isOpen_mono (fun σ hσ => ?_) (isOpen_ker_univQuad sq hsq hsq0)⟩
    rw [MonoidHom.mem_ker] at hσ ⊢
    rw [MonoidHom.comp_apply, hσ, map_one]
  have h2 : IsOpenKer ((Units.map (algebraMap (Acoef s)
      (MonoidAlgebra (Acoef s) (Determinant.SignGroup F.b))).toMonoidHom).comp
        ((U.ψf s s).comp (U.ξ s))) := by
    have := isOpenKer_comp_of_isOpen (U.ξ s) (U.hπ s) (U.ψf s s)
    exact isOpenKer_map _ _
  unfold famCharR famChar
  exact @isOpenKer_charMul _ _ _ _ _ _ _ _ h1 h2

attribute [local instance] isOpenKer_famCharR

/-- **The triviality of the universal character above `2N`** (tex 3433–3436): on the
decomposition groups at the Kummer places the family character is the scalar `h₀ = 1` character
pushed into `A_s[G]` (main's `Loc2NHyp` shape). Kind: definition (Prop). -/
def Loc2NHypR (s : ℕ) (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ) : Prop :=
  ∀ v : Places C.K (U.S₀ s), v.1 ∈ U.Pk → ∀ g : Gloc C.K v.1,
    αG (locMap C.K (U.S₀ s) v.1 g) =
      Units.map (algebraMap (Acoef s) (FamRingA s F.b)).toMonoidHom
        (U.alphaR s s (locMap C.K (U.S₀ s) v.1 g))

/-- **The common local squareclasses at `2N`** (tex 2753–2755, 3433–3437): the decomposition
groups at the Kummer places fix every `√q*`. Kind: definition (Prop). -/
def SquaresFixedAbove2NR (s : ℕ) (sq : F.Q → KS C.K (U.S₀ s)) : Prop :=
  ∀ v : Places C.K (U.S₀ s), v.1 ∈ U.Pk → ∀ g : Gloc C.K v.1, ∀ q : F.Q,
    galS C.K (U.S₀ s) (locMap C.K (U.S₀ s) v.1 g) (sq q) = sq q

/-- **`Loc2NHypR` for the universal family character** from the common local squareclasses at
`2N` (tex 3433–3440). Kind: PROVED. -/
theorem loc2NHyp_famCharR (s : ℕ) (sq : F.Q → KS C.K (U.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (U.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (hfix : U.SquaresFixedAbove2NR s sq) :
    U.Loc2NHypR s (U.famCharR s sq hsq hsq0) := by
  intro v hv g
  have hf := fun q => hfix v hv g q
  rw [famCharR, famChar_eq_scalar F sq hsq hsq0 _ _ hf]
  congr 1
  change ((U.ψf s s).comp (U.ξ s)) _ =
    charMul ((intUnitsTo _).comp (quadChar (1 : KS C.K (U.S₀ s)) (one_sq_KS _) one_ne_zero))
      ((U.ψf s s).comp (U.ξ s)) _
  simp only [charMul, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.coe_comp, Function.comp_apply,
    quadChar_one_KS, map_one, one_mul]

/-! ### The family old conditions -/

/-- **The family module of the stage `s`** for a family character `αG`. Kind: definition. -/
abbrev famMGR (s : ℕ) (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ) : Type :=
  FamMinS C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) s F.b αG (U.hS s)

/-- **The scalar inclusion `famMR s s → famMGR s αG`** (`A_s ⊂ A_s[G]`), semilinear along
`R → R[G]`. Kind: definition. -/
def kumIotaR (s : ℕ) (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ) {H : Type} [Group H]
    [TopologicalSpace H] (ψ : H →ₜ* GKS C.K (U.S₀ s)) :
    ResMod ψ (U.famMR s s) →ₛₗ[algebraMap (StageRing s) (FamRing s F.b)]
      ResMod ψ (U.famMGR s αG) where
  toFun m := iotaT (b := F.b) _ m
  map_add' m m' := map_add _ m m'
  map_smul' r m := by
    change iotaT (b := F.b) _ (Limits.stageEquiv s r •
        (show Acoef s ⊗[ℤ] TorsS C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)
          from m)) =
      famRingEquiv s F.b (algebraMap (StageRing s) (FamRing s F.b) r) • iotaT (b := F.b) _ m
    rw [iotaT_smul, famRingEquiv_algebraMap]

/-- The scalar inclusion is equivariant for a decomposition group above `2N` (`Loc2NHypR`).
Kind: PROVED. -/
theorem kumIotaR_smul (s : ℕ) (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ)
    (hloc : U.Loc2NHypR s αG) (v : Places C.K (U.S₀ s)) (hv : v.1 ∈ U.Pk) (g : Gloc C.K v.1)
    (m : ResMod (locMap C.K (U.S₀ s) v.1) (U.famMR s s)) :
    U.kumIotaR s αG (locMap C.K (U.S₀ s) v.1) (g • m) =
      g • U.kumIotaR s αG (locMap C.K (U.S₀ s) v.1) m := by
  set τ := inflMap C.K (U.hS s) (locMap C.K (U.S₀ s) v.1 g)
  have hτ' : τ = locMap C.K (U.S₀ s) v.1 g := locMap_compat C.K (U.hS s) v.1 g
  have hτ : ((αG τ : (FamRingA s F.b)ˣ) : FamRingA s F.b) =
      algebraMap (Acoef s) (FamRingA s F.b) ((U.alphaR s s τ : (Acoef s)ˣ) : Acoef s) := by
    rw [hτ', hloc v hv g]; rfl
  change iotaT (b := F.b) _ (((U.alphaR s s τ : (Acoef s)ˣ) : Acoef s) •
      baseChangeAct (Acoef s) _ τ (show Acoef s ⊗[ℤ] TorsS C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K)
        ((2 ^ s : ℕ) : ℤ) from m)) =
    ((αG τ : (FamRingA s F.b)ˣ) : FamRingA s F.b) • baseChangeAct (FamRingA s F.b) _ τ
      (iotaT (b := F.b) _ m)
  rw [iotaT_smul, iotaT_baseChange, hτ]

/-- **The family Kummer condition at a place above `2N`** (tex 3430–3440): the scalar extension of
the scalar condition `condsR s s` at `v`, mapped by `kappaHom`. Kind: definition. -/
abbrev bcCondR [(Ecurve ℓ).IsElliptic] (s : ℕ) (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ)
    [IsOpenKer αG] (hloc : U.Loc2NHypR s αG) (v : Places C.K (U.S₀ s)) (hv : v.1 ∈ U.Pk) :
    CondAt C.K (U.S₀ s) (FamRing s F.b) (U.famMGR s αG) v :=
  ⟨bcCx (B := FamRing s F.b) ((U.condsR s s).U v),
    ghomComp (kappaHom (U.kumIotaR s αG (locMap C.K (U.S₀ s) v.1)) (U.kumIotaR_smul s αG hloc v hv))
      (bcHom ((U.condsR s s).i v))⟩

/-- **The family old condition at `v ∈ S₀ s`** (tex 2743–2760, 3430–3440): the scalar extension
of the scalar condition at the Kummer places, the full condition `fullAt` elsewhere.
Kind: definition. -/
def condAtR [(Ecurve ℓ).IsElliptic] (s : ℕ) (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ)
    [IsOpenKer αG] (hloc : U.Loc2NHypR s αG) (v : Places C.K (U.S₀ s)) :
    CondAt C.K (U.S₀ s) (FamRing s F.b) (U.famMGR s αG) v :=
  @dite _ (v.1 ∈ U.Pk) (Classical.propDecidable _) (fun hv => U.bcCondR s αG hloc v hv)
    (fun _ => fullAt C.K (U.S₀ s) (FamRing s F.b) (U.famMGR s αG) v)

/-- **Off the Kummer places the family old condition is `fullAt`.** Kind: PROVED. -/
theorem condAtR_eq_fullAt [(Ecurve ℓ).IsElliptic] (s : ℕ)
    (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ) [IsOpenKer αG] (hloc : U.Loc2NHypR s αG)
    (v : Places C.K (U.S₀ s)) (hv : v.1 ∉ U.Pk) :
    U.condAtR s αG hloc v = fullAt C.K (U.S₀ s) (FamRing s F.b) (U.famMGR s αG) v := by
  simp only [condAtR, hv, dite_false]

/-- **The family old condition at the graph place `pl j`** (tex 3433–3436). Kind: definition. -/
abbrev condGraphR [(Ecurve ℓ).IsElliptic] (s : ℕ) (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ)
    [IsOpenKer αG] (hloc : U.Loc2NHypR s αG) (j : U.ι × Bool) :
    CondAt C.K (U.S₀ s) (FamRing s F.b) (U.famMGR s αG) ⟨U.pl j, U.hplS s j⟩ :=
  U.condAtR s αG hloc ⟨U.pl j, U.hplS s j⟩

/-- **At a graph place the condition is the full condition `fullAt`** (tex 3433–3436).
Kind: PROVED. -/
theorem condGraphR_eq_fullAt [(Ecurve ℓ).IsElliptic] (s : ℕ)
    (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ) [IsOpenKer αG] (hloc : U.Loc2NHypR s αG)
    (j : U.ι × Bool) :
    U.condGraphR s αG hloc j =
      fullAt C.K (U.S₀ s) (FamRing s F.b) (U.famMGR s αG) ⟨U.pl j, U.hplS s j⟩ :=
  U.condAtR_eq_fullAt s αG hloc _ (U.hplPk j)

/-- **The family old local conditions** over `R[G]` (tex 2743–2760, 3430–3440).
Kind: definition. -/
def condsGR [(Ecurve ℓ).IsElliptic] (s : ℕ) (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ)
    [IsOpenKer αG] (hloc : U.Loc2NHypR s αG) :
    LocalConditions (FamRing s F.b) (GKS C.K (U.S₀ s))
      (fun v : Places C.K (U.S₀ s) => Gloc C.K v.1) (fun v => locMap C.K (U.S₀ s) v.1)
      (U.famMGR s αG) where
  U v := (U.condAtR s αG hloc v).U
  i v := (U.condAtR s αG hloc v).i

/-! ### The relaxed universal complex -/

/-- **The relaxed universal family complex of the stage `s`** (tex 3433–3436, 3770, 4401):
`suppCxS` with support `S₀ s` in both slots, the universal family module, the family old
conditions (Kummer at `Pk`, full at every other place, the graph places included), and an empty
chain index. Kind: definition. -/
abbrev famCxR [(Ecurve ℓ).IsElliptic] (s : ℕ) (sq : F.Q → KS C.K (U.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (U.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (hloc : U.Loc2NHypR s (U.famCharR s sq hsq hsq0)) :
    GCx (FamRing s F.b) :=
  suppCxS C.K (U.S₀ s) (U.S₀ s) (FamRing s F.b) (U.famMGR s (U.famCharR s sq hsq hsq0))
    (U.condsGR s (U.famCharR s sq hsq hsq0) hloc) (ι := Empty) (fun j => j.1.elim)
    (fun j => j.1.elim) (fun j => j.1.elim) ∅

end RelaxedUnivPres

/-- **The relaxed universal disjunct** (tex 3433–3436, 3770, 4401): the source's complexes are the
relaxed universal family complexes of a relaxed presentation for the character `Ψ`.
Kind: definition (Prop). -/
def E3Gap_relaxedUnivSource [(Ecurve ℓ).IsElliptic] {N : Type} [Fintype N] [DecidableEq N]
    (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (Ψ : FamilyMovingCharacter C.K ℓ F.Q)
    (src : ZInQ.Contrib.OneProof.Ms7E3.HomotopyFamilySource F.b N) : Prop :=
  ∃ (U : RelaxedUnivPres C D F Ψ) (sq : ∀ i, F.Q → KS C.K (U.S₀ i))
    (hsq : ∀ i (q : F.Q), sq i q ^ 2 =
      algebraMap C.K (KS C.K (U.S₀ i)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ i (q : F.Q), sq i q ≠ 0)
    (hloc : ∀ i, U.Loc2NHypR i (U.famCharR i (sq i) (hsq i) (hsq0 i))),
    ∀ i, src.X i = U.famCxR i (sq i) (hsq i) (hsq0 i) (hloc i)

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv

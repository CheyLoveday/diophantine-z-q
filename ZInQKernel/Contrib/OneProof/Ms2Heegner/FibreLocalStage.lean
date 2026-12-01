import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreLocalKummer
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.FibreStage

/-!
# The two local facts on the fibre `t = 0` of the package's stage complex

Manuscript `diophantine_zq.tex`, tex 3912–3918: in the fibre `t = 0` of the stage complex `C_∅`
"the equality in global cohomology lifts to the Selmer cone because the local degree-zero maps are
onto and the degree-one maps inject". The local conditions of `C_∅` (tex 2743–2760, 3470–3498,
4142–4146) are: the Kummer condition at the places above `2N`, the full condition at the other old
places, and the unramified condition at all places of the chain (the support is empty).

* `tauS s = t` in `A_s`, the generator of the kernel of `fib0 s` (`ker_fib0`); `secC s`, `πS s`
  (definitions): the constants `ℤ/2^s → A_s` and the constant-coefficient projection
  `A_s → A_s`, with `a ≡ πS a` modulo `t` and `πS (t b) = 0` (PROVED).
* `coefProj` (definition): `πA ⊗ id` on `A ⊗_ℤ T`; it commutes with `α(g)(id ⊗ g)` whenever
  `α(g) = ±1` (PROVED), i.e. on the decomposition groups at the places above `2N`, where the
  moving character is trivial (tex 2729, 3430–3432).
* **`fibreLocal_stageCondsK`** (PROVED): the local facts modulo `τ` at every old place.
* **`fibreLocal_genuineιq`, `fibreLocal_famEU`** (PROVED): the local facts modulo `τ` at the places
  of the chain (the unramified condition is a split inclusion, onto in degree zero).
* **`fibreLocal_stageSelData`** (PROVED): the local facts modulo `t` for the Selmer data of `C_∅`.
* **`stageFibre_honto`, `stageFibre_hinj`** (PROVED): the two fields `honto`, `hinj` of
  `FibreStageInputs`, for every staged presentation and every stage `s`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)

/-! ### The constant-coefficient projection of the stage ring -/

section Ring

/-- **The variable `t` of the stage ring** `A_s`, the generator of the kernel of `fib0 s`
(tex 3912–3916). Kind: definition. -/
abbrev tauS (s : ℕ) : StageRing s := stageMk s PowerSeries.X

/-- **The constants `ℤ₂ / 2^s → A_s`**. Kind: definition. -/
def secC (s : ℕ) : Rz s →+* StageRing s :=
  Ideal.Quotient.lift (twoAdicStage s) ((stageMk s).comp PowerSeries.C) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [RingHom.comp_apply, map_mul, map_mul, map_pow, map_ofNat, map_pow]
    refine mul_eq_zero_of_right _ ?_
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span (Set.mem_insert _ _))

theorem fib0_secC (s : ℕ) (c : Rz s) : fib0 s (secC s c) = c := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  change fib0 s (stageMk s (PowerSeries.C a)) = _
  rw [fib0_stageMk, PowerSeries.constantCoeff_C]

/-- **The constant-coefficient projection `A_s → A_s`**, `a ↦ a(0)`. Kind: definition. -/
def πS (s : ℕ) : StageRing s →+ StageRing s :=
  (secC s).toAddMonoidHom.comp (fib0 s).toAddMonoidHom

theorem fib0_tauS (s : ℕ) : fib0 s (tauS s) = 0 := by
  rw [← RingHom.mem_ker, ker_fib0]
  exact Ideal.subset_span rfl

/-- `πS (t b) = 0`. PROVED. -/
theorem πS_tau_mul (s : ℕ) (b : StageRing s) : πS s (tauS s * b) = 0 := by
  change secC s (fib0 s (tauS s * b)) = 0
  rw [map_mul, fib0_tauS, zero_mul, map_zero]

/-- `a ≡ πS a` modulo `t`. PROVED. -/
theorem πS_sub (s : ℕ) (a : StageRing s) : ∃ q : StageRing s, a - πS s a = tauS s * q := by
  have h : a - πS s a ∈ RingHom.ker (fib0 s) := by
    rw [RingHom.mem_ker, map_sub]
    change fib0 s a - fib0 s (secC s (fib0 s a)) = 0
    rw [fib0_secC, sub_self]
  rw [ker_fib0] at h
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 h
  exact ⟨q, by rw [← hq, mul_comm]⟩

end Ring

/-! ### `πA ⊗ id` on a coefficient module -/

section Coef

variable {G : Type} [Group G] (A : Type) [CommRing A] (α : G →* Aˣ) (T : Type) [AddCommGroup T]
  [DistribMulAction G T]

/-- **`πA ⊗ id` on `A ⊗_ℤ T`**, the underlying group of `(A ⊗_ℤ T)(α)`. Kind: definition. -/
def coefProj (πA : A →+ A) : A ⊗[ℤ] T →+ A ⊗[ℤ] T :=
  (LinearMap.rTensor T πA.toIntLinearMap).toAddMonoidHom

omit [DistribMulAction G T] in
theorem coefProj_tmul (πA : A →+ A) (a : A) (t : T) :
    coefProj A T πA (a ⊗ₜ[ℤ] t) = πA a ⊗ₜ[ℤ] t :=
  rfl

/-- `πA ⊗ id` on the coefficient module `(A ⊗_ℤ T)(α)`. Kind: definition. -/
def coefProjC (πA : A →+ A) : CoefMod A α T →+ CoefMod A α T := coefProj A T πA

/-- **`πA ⊗ id` commutes with `α(g) (id ⊗ g)` when `α(g) = ±1`**. PROVED. -/
theorem coefProj_smul (πA : A →+ A) (g : G) (u : ℤˣ) (hα : α g = intUnitsTo A u)
    (x : CoefMod A α T) : coefProjC A α T πA (g • x) = g • coefProjC A α T πA x := by
  have hbc : ∀ y : A ⊗[ℤ] T, coefProj A T πA (ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct
      A T g y) = ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct A T g (coefProj A T πA y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a t =>
      rw [ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct_tmul, coefProj_tmul, coefProj_tmul,
        ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct_tmul]
    | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]
  have key : ∀ y : A ⊗[ℤ] T, coefProj A T πA (((u : ℤ) : A) •
      ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct A T g y) = ((u : ℤ) : A) •
      ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct A T g (coefProj A T πA y) := by
    intro y
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul, hbc]
  have hu : ((α g : Aˣ) : A) = ((u : ℤ) : A) := by rw [hα]; rfl
  change coefProj A T πA (((α g : Aˣ) : A) •
      ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct A T g (x : A ⊗[ℤ] T)) =
    ((α g : Aˣ) : A) • ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct A T g
      (coefProj A T πA (x : A ⊗[ℤ] T))
  rw [hu]
  exact key x

omit [DistribMulAction G T] in
/-- `πA ⊗ id` on `c • (a ⊗ t)`. PROVED. -/
theorem coefProj_smul_tmul (πA : A →+ A) (c a : A) (t : T) :
    coefProj A T πA (c • (a ⊗ₜ[ℤ] t)) = πA (c * a) ⊗ₜ[ℤ] t := by
  rw [TensorProduct.smul_tmul', smul_eq_mul]
  rfl

end Coef

/-! ### The old places -/

section Old

open ZInQ.Contrib.CloudB3RC53.HeegnerCohomology.TwistedTransfer
open ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.Limits
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3E2.NormCochain
open NumberField IsDedekindDomain

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass groupRingTop

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (W : WeierstrassCurve K) [W.IsElliptic] (i : ℕ) [NeZero i] (s : KS K S₀) {h : K}
  (hs : s ^ 2 = algebraMap K (KS K S₀) h) (hs0 : s ≠ 0) (hFull : FullTorsion K S₀ W (2 ^ i))
  [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)]
  {Δ : Type} [CommGroup Δ] [Finite Δ] (π : GKS K S₀ →* Δ) (ψ : Δ →* (Acoef i)ˣ)
  [IsOpenKer (alphaShap s hs hs0 π)] [IsOpenKer (alphaStage i s hs hs0 π ψ)]
  (P : Set (HeightOneSpectrum (𝓞 K))) (hΨ : PsiTrivialAt2N i π ψ P)
  (k : Type) [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [StageIsoA k i]

attribute [local instance] mcoefModuleK

/-- **The local facts modulo `τ` at every old place** (tex 2743–2760, 3413–3438, 3917–3918): at
`v ∈ P` (the places above `2N`) the Kummer condition, by `FibreLocal.kummerConditionIn` with
`π₀ = πA ⊗ id` (`πA` the coefficient projection `πk` read in `A_i`), which commutes with the
decomposition group since the character is `±1` there (`isLocallyQuadAt_stage`); at the other
old places the full condition. The hypotheses on `πk` are those of the constant-coefficient
projection modulo `τ`. PROVED. -/
theorem fibreLocal_stageCondsK (τ : k) (πk : k →+ k) (hπτ : ∀ b, πk (τ * b) = 0)
    (hk : ∀ a, ∃ q, a - πk a = τ * q) (v : Places K S₀) :
    FibreLocal τ ((stageCondsK hS W i s hs hs0 hFull π ψ P hΨ k).i v) := by
  classical
  change FibreLocal τ (condK hS W i s hs hs0 hFull π ψ P hΨ k v).i
  unfold condK
  refine condAt_dite _ _ (fun c => FibreLocal τ c.i) (fun hP => ?_) (fun _ => FibreLocal.id τ _)
  have hα := isLocallyQuadAt_stage i s hs hs0 π ψ hΨ v.1 hP
  have := isElliptic_localTwist W (ne_zero_of_sqrt s hs hs0) v.1
  let e := eK k i
  let πA : Acoef i →+ Acoef i := e.toAddMonoidHom.comp (πk.comp e.symm.toAddMonoidHom)
  have hπA : ∀ a : k, πA (e a) = e (πk a) := fun a => by
    change e (πk (e.symm (e a))) = _
    rw [RingEquiv.symm_apply_apply]
  let T := TorsS K S₀ W ((2 ^ i : ℕ) : ℤ)
  let α := alphaStage i s hs hs0 π ψ
  have hτ' : ∀ y : Acoef i ⊗[ℤ] T, coefProj (Acoef i) T πA (e τ • y) = 0 := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a t =>
      rw [coefProj_smul_tmul]
      have : πA (e τ * a) = 0 := by
        rw [show e τ * a = e (τ * e.symm a) by rw [map_mul, RingEquiv.apply_symm_apply], hπA,
          hπτ, map_zero]
      rw [this, zero_tmul]
    | add y y' hy hy' => rw [smul_add, map_add, hy, hy', add_zero]
  have hm' : ∀ y : Acoef i ⊗[ℤ] T, ∃ y' : Acoef i ⊗[ℤ] T,
      y - coefProj (Acoef i) T πA y = e τ • y' := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a t =>
      obtain ⟨q, hq⟩ := hk (e.symm a)
      refine ⟨e q ⊗ₜ[ℤ] t, ?_⟩
      rw [coefProj_tmul, ← sub_tmul, TensorProduct.smul_tmul', smul_eq_mul]
      congr 1
      have h1 := congrArg e hq
      rw [map_sub, RingEquiv.apply_symm_apply, ← hπA, RingEquiv.apply_symm_apply, map_mul] at h1
      exact h1
    | add y y' hy hy' =>
      obtain ⟨z, hz⟩ := hy
      obtain ⟨z', hz'⟩ := hy'
      refine ⟨z + z', ?_⟩
      rw [map_add, smul_add, ← hz, ← hz']
      abel
  refine FibreLocal.kummerConditionIn (kummerIotaS hS W i s hs hs0 α hFull ⟨v.1, hS v.2⟩)
    (kummerIotaS_smul hS W i s hs hs0 α hFull ⟨v.1, hS v.2⟩ hα) τ (coefProjC (Acoef i) α T πA) (fun g x => ?_)
    (fun x => hτ' x) (fun x => hm' x) πk (fun a x => ?_) hk
  · have hg := hα g
    rw [← locMap_compat K hS v.1 g] at hg
    exact coefProj_smul (Acoef i) α T πA _ _ hg x
  · suffices hsuff : ∀ t' : T, coefProj (Acoef i) T πA (e a • ((1 : Acoef i) ⊗ₜ[ℤ] t')) =
        e (πk a) • ((1 : Acoef i) ⊗ₜ[ℤ] t') from hsuff _
    intro t'
    rw [coefProj_smul_tmul, mul_one, hπA, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Old

/-! ### The places of the chain -/

section Chain

open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open NumberField IsDedekindDomain

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
  (k : Type) [CommRing k] [TopologicalSpace k]
  (M : Type) [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (GKS K S) M]

/-- **The unramified condition is onto in degree zero** (tex 3470–3487: `H⁰` of the unramified
condition is `H⁰` of the full local complex): the inflation `W → C⁰_cont(G_{K_w}, M)`,
`x ↦ f x`, is onto for `f` onto. PROVED. -/
theorem genuineιq_f0_surjective (w : Places K S) (X : TopRep.{0} k (GUr K w.1))
    [ContinuousSMul (GUr K w.1) X.V] [DiscreteTopology X.V] [Finite X.V] (f : X.V →ₗ[k] M)
    (hf : ∀ (g : Gloc K w.1) (x : X.V), f (resUr K w.1 g • x) = locMap K S w.1 g • f x)
    (hfs : Function.Surjective f) :
    Function.Surjective ((genuineιq K S k M w X f hf).f 0 0 rfl) := by
  intro c
  obtain ⟨x, hx⟩ := hfs (cfun (k := k) (G := Gloc K w.1) (M := ResMod (locMap K S w.1) M)
    (c : contCochain k (Gloc K w.1) (ResMod (locMap K S w.1) M) 0) default)
  refine ⟨(HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob (eUr K w.1) X - 1)) rel01).inv.hom x, ?_⟩
  change ((urToLocal_galois K S w X f hf).f 0).hom _ = c
  unfold urToLocal_galois
  erw [urToLocal_f₀]
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, CategoryTheory.Iso.inv_hom_id_apply]
  apply Subtype.ext
  funext z
  change f x = _
  rw [hx]
  exact congrArg _ (Subsingleton.elim _ _)

end Chain

/-! ### The Selmer data of `C_∅` and its fibre `t = 0` -/

section Package

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.Limits (SplitInclusion)

open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (Places C.K (P.S₀ s))]

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **The local facts modulo `τ` at the places of the chain** (tex 3470–3487): the chosen
condition `famEU` is a split inclusion of the genuine inflation along `urId` (`famEU_i`), onto in
degree zero. PROVED. -/
theorem fibreLocal_famEU (s s' : ℕ) (τ : StageRing s') (j : P.ι × Bool) :
    FibreLocal τ (famEU P s s' j).i := by
  refine FibreLocal.of_splitInclusion _ ?_
  rw [famEU_i]
  exact genuineιq_f0_surjective C.K (P.S s) (StageRing s') (famM P s s') (P.place s j)
    (famX P s s' j) _ _ (urId_bijective (StageRing s') _ (P.hS s)
      (newPlace (P.place s j) (P.hwp s j))).2

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **The local facts modulo `t` at the old places of a positive stage** (tex 2743–2760,
3413–3438): `fibreLocal_stageCondsK` with the constant-coefficient projection `πS`. PROVED. -/
theorem fibreLocal_famConds (t : ℕ) (v₀ : Places C.K (P.S₀ (t + 1))) :
    FibreLocal (tauS (t + 1)) ((famConds P (t + 1) (t + 1)).i v₀) := by
  let _ := acoefTop (t + 1)
  have := acoefTop_discrete (t + 1)
  let _ := ZInQ.Contrib.CloudB3E2.NormCochain.stageIsoA (t + 1)
  exact fibreLocal_stageCondsK (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) (t + 1) (P.sh (t + 1))
    (P.hs (t + 1)) (P.hs0 (t + 1)) _ (P.ξ (t + 1)) (P.ψf (t + 1) (t + 1)) P.Pk
    (P.hΨ (t + 1) (t + 1)) (StageRing (t + 1)) (tauS (t + 1)) (πS (t + 1)) (πS_tau_mul _)
    (πS_sub _) v₀

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **The local facts modulo `t` for the Selmer data of `C_∅` at a positive stage**: at the old
places by `fibreLocal_famConds`, at the places of the chain (all unramified, the support being
empty; any condition `b` is covered) by `fibreLocal_famEU` and `FibreLocal.id`, and for the
product by `FibreLocal.pi`. PROVED. -/
theorem fibreLocal_stageSelData (t : ℕ) :
    FibreLocal (tauS (t + 1)) (stageSelData P (t + 1)).ι := by
  have hch : ∀ (j : P.ι × Bool) (b : Bool), FibreLocal (tauS (t + 1))
      (condιS C.K (P.S (t + 1)) (StageRing (t + 1)) (famM P (t + 1) (t + 1)) (P.place (t + 1))
        (famX P (t + 1) (t + 1)) (famEU P (t + 1) (t + 1)) j b) := by
    intro j b
    cases b
    · exact fibreLocal_famEU P (t + 1) (t + 1) _ j
    · exact FibreLocal.id _ _
  refine FibreLocal.pi fun v => ?_
  rcases v with v₀ | j
  · exact fibreLocal_famConds P t v₀
  · exact hch j (decide (j.1 ∈ (∅ : Finset P.ι)))

/-- Over the zero ring `ℤ₂ / 2⁰` every element of a base change is zero. PROVED. -/
theorem bc_zero_eq_zero {A : Type} [CommRing A] (f : A →+* Rz 0) {M : Type} [AddCommGroup M]
    [Module A M] :
    letI := f.toAlgebra
    ∀ y : Rz 0 ⊗[A] M, y = 0 := by
  let _ := f.toAlgebra
  intro y
  have hsub : Subsingleton (Rz 0) := by
    rw [Ideal.Quotient.subsingleton_iff]
    change Ideal.span {(2 : ℤ_[2]) ^ 0} = ⊤
    rw [pow_zero, Ideal.span_singleton_one]
  rw [← one_smul (Rz 0) y, Subsingleton.elim (1 : Rz 0) 0, zero_smul]

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **The local degree-zero maps of the fibre `t = 0` of `C_∅` are onto** (tex 3917–3918): exactly
the field `honto` of `FibreStageInputs`, at every stage `s`. PROVED. -/
theorem stageFibre_honto (s : ℕ) :
    ∀ c : (stageFibreData P s).L.X 0, (stageFibreData P s).L.d 0 1 rfl c = 0 →
      ∃ w : (stageFibreData P s).U.X 0, (stageFibreData P s).U.d 0 1 rfl w = 0 ∧
        (stageFibreData P s).ι.f 0 0 rfl w = c := by
  cases s with
  | zero =>
    let _ := (fib0 0).toAlgebra
    intro c _
    exact ⟨0, map_zero _, (map_zero _).trans (bc_zero_eq_zero (fib0 0) c).symm⟩
  | succ t =>
    let _ := (fib0 (t + 1)).toAlgebra
    exact FibreLocal.bc_honto (fib0 (t + 1)) (fib0_surjective _) (tauS (t + 1)) (ker_fib0 _)
      (fibreLocal_stageSelData P t)

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **The local degree-one maps of the fibre `t = 0` of `C_∅` inject** (tex 3917–3918): exactly
the field `hinj` of `FibreStageInputs`, at every stage `s`. PROVED. -/
theorem stageFibre_hinj (s : ℕ) :
    ∀ u : (stageFibreData P s).U.X 1, (stageFibreData P s).U.d 1 2 rfl u = 0 →
      (∃ c : (stageFibreData P s).L.X 0,
        (stageFibreData P s).ι.f 1 1 rfl u = (stageFibreData P s).L.d 0 1 rfl c) →
      ∃ w : (stageFibreData P s).U.X 0, (stageFibreData P s).U.d 0 1 rfl w = u := by
  cases s with
  | zero =>
    let _ := (fib0 0).toAlgebra
    intro u _ _
    exact ⟨0, (map_zero _).trans (bc_zero_eq_zero (fib0 0) u).symm⟩
  | succ t =>
    let _ := (fib0 (t + 1)).toAlgebra
    exact FibreLocal.bc_hinj (fib0 (t + 1)) (fib0_surjective _) (tauS (t + 1)) (ker_fib0 _)
      (fibreLocal_stageSelData P t)

end Package

end ZInQ.Contrib.OneProof.Ms2Heegner

import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.MovingRows
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.ThetaSel

/-!
# Q2′, part 25: the stage comparison `ι′ₛ` and its bound (piece CP4b2)

Lemma 8.8 (M: tex 3470–3530, 5315–5353). The stage comparison of the no-chain slots is the
composite
`ι′ₛ = (residual base change)⁻¹ ∘ T_θ ∘ condMap ∘ supportMap(R-sup) ∘ bcIso`:
base change of `C_K` to `E^{(h)}(K_S)[2^s]` (`bcIso`), the genuine support change `S ⊆ S₀`
(row R-sup), the condition maps place by place (`fCond`: rows R-K, R-h, R-mov), the twist
dictionary and the place reindexing (`thetaSel`), and the residual base change of the stage
complex. Every factor but `condMap` is a cohomology isomorphism.

* `lamOld_factor` (PROVED): the local component of CP4a's stage map is `θ̄ ∘ (identification) ∘
  red_v`.
* `fCond_compat` (PROVED): the condition maps are compatible with the condition maps of the
  Selmer data (`ι_src ∘ fCond = ι` of the support change).
* `iotaPrime` (definition), **`iotaPrime_bound`** (PROVED): `ι′ₛ` is bounded on cohomology by any
  common bound `μ` of the condition cones.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom SelData selCx)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (ghomComp supportMap)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (gcxBaseChange)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (BCoef residualConditions residualSelmerHom
  residualSelmerHom_bijective ghomBaseChange)
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap inflMap locMap_compat Places NewPlaces
  ResMod natCx contCochains natHom oldPairMap selData galoisSupportDataUr urFactor
  NekovarProp788ii)
open ZInQ.Manuscript.RC.CoefModules (KS FullTorsion MinS IsOpenKer quadChar)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC.LambdaCoef (Lev TateS levTop continuousSMul_lev)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Wiring (StageRing presGv presLoc stageCompModule)
open ZInQ.Manuscript.RC.KummerMaps (acoefConst isElliptic_localTwist ne_zero_of_sqrt)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData tateKummerConditionι)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage alphaShap PsiTrivialAt2N
  isLocallyQuadAt_stage)

section Iota

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S ⊆ S₀) (E : WeierstrassCurve K) [E.IsElliptic] (s : ℕ) [NeZero s] (sh : KS K S₀)
  {h : K} (hsh : sh ^ 2 = algebraMap K (KS K S₀) h) (hsh0 : sh ≠ 0)
  (hFullE : FullTorsion K S₀ E (2 ^ s)) [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)]
  {Δ : Type} [CommGroup Δ] [Finite Δ] (π : GKS K S₀ →* Δ) (ψ : Δ →* (Acoef s)ˣ)
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [IsOpenKer (alphaStage s sh hsh hsh0 π ψ)]
  (P : Set (HeightOneSpectrum (𝓞 K))) (hΨ : PsiTrivialAt2N s π ψ P)
  [(twistK E h).IsElliptic] (hFullW : ∀ n : ℕ, FullTorsion K S (twistK E h) (2 ^ n))
  (v₀ : HeightOneSpectrum (𝓞 K)) [TopologicalSpace (StageRing s)] [DiscreteTopology (StageRing s)]
  (hα : ∀ g, acoefConst s (NeZero.ne s) (alphaStage s sh hsh hsh0 π ψ g) =
    ((quadChar sh hsh hsh0 g : ℤˣ) : ℤ))

attribute [local instance] fibAlgebra stageCompModule
  ZInQ.Manuscript.RC.Wiring.stageComp_smulCommClass ZInQ.Contrib.CloudB3E2.NormCochain.stageIsoA
attribute [local instance] levTop continuousSMul_lev levRz levRz_smulCommClass
  tateS_continuousConstSMul resMod_tateS_continuousAdd

variable (place : Empty × Bool → Places K S₀)
  (X : (j : Empty × Bool) → TopRep.{0} (StageRing s)
    (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K (place j).1))
  (EU : ∀ j, ZInQ.Manuscript.RC.Limits.SplitInclusion
    (ZInQ.Manuscript.RC.Wiring.genuineUq K S₀ (StageRing s) (place j) (X j))
    (ZInQ.Manuscript.RC.Wiring.genuineLq K S₀ (StageRing s)
      (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ)) (place j)))

omit [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)] [Finite Δ]
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [TopologicalSpace (StageRing s)]
  [DiscreteTopology (StageRing s)] in
include hα in
/-- **CP4a's local component at an old place factors** as `θ̄ ∘ (identification over `G_{K,S₀}`)
∘ red_v` (on pure tensors: `b • θ ∘ f = θ̄ ∘ (b • pr_s ∘ f)`, `θ = θ̄ ∘ pr_s`). PROVED. -/
theorem lamOld_factor (w : Places K S₀) (hw : w.1 ∈ S) (n : ℕ)
    (y : (gcxBaseChange (Rz s) (natCx (contCochains ℤ_[2] (Gloc K w.1)
      (ResMod (locMap K S w.1) (TateS K S (twistK E h)))))).X n) :
    (lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀ (NeZero.ne s) hα
        w.1).f n n rfl y =
      (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα w).f n n rfl
        ((natHom (oldPairMap (k := Rz s) (infl := inflMap K hS)
          (Gv := fun v : Places K S => Gloc K v.1) (loc := fun v => locMap K S v.1)
          (loc' := fun v => locMap K S₀ v.1) (M := Lev K S (twistK E h) s)
          (fun v g => locMap_compat K hS v.1 g) ⟨w.1, hw⟩)).f n n rfl
          ((lRed (S := S) (twistK E h) s w.1).f n n rfl y)) := by
  let F₁ := (lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
    (NeZero.ne s) hα w.1).f n n rfl
  let F₂ := ((thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα w).f n n rfl).comp
    (((natHom (oldPairMap (k := Rz s) (infl := inflMap K hS)
      (Gv := fun v : Places K S => Gloc K v.1) (loc := fun v => locMap K S v.1)
      (loc' := fun v => locMap K S₀ v.1) (M := Lev K S (twistK E h) s)
      (fun v g => locMap_compat K hS v.1 g) ⟨w.1, hw⟩)).f n n rfl).comp
        ((lRed (S := S) (twistK E h) s w.1).f n n rfl))
  have key : ∀ z, F₁ z = F₂ z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact (F₁.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (F₂.map_add x y).symm)
    | tmul b f =>
      have e1 : (lRed (S := S) (twistK E h) s w.1).f n n rfl (b ⊗ₜ[ℤ_[2]] f) =
          b • inflAdd (ContinuousMonoidHom.id (Gloc K w.1))
            (projLevLoc (K := K) (S := S) (W := twistK E h) s w.1) (continuous_projLevLoc s w.1)
            n f :=
        inflLiftHom_tmul (ContinuousMonoidHom.id (Gloc K w.1))
          (projLevLoc (K := K) (S := S) (W := twistK E h) s w.1) (continuous_projLevLoc s w.1)
          (projLevLoc_smulA s w.1)
          (fun g x => ZInQ.Manuscript.RC.LambdaCoef.projLev_smul s (locMap K S w.1 g) x) n b f
      have e2 : F₂ (b ⊗ₜ[ℤ_[2]] f) = b • (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα
          w).f n n rfl ((natHom (oldPairMap (k := Rz s) (infl := inflMap K hS)
            (Gv := fun v : Places K S => Gloc K v.1) (loc := fun v => locMap K S v.1)
            (loc' := fun v => locMap K S₀ v.1) (M := Lev K S (twistK E h) s)
            (fun v g => locMap_compat K hS v.1 g) ⟨w.1, hw⟩)).f n n rfl
              (inflAdd (ContinuousMonoidHom.id (Gloc K w.1))
                (projLevLoc (K := K) (S := S) (W := twistK E h) s w.1)
                (continuous_projLevLoc s w.1) n f)) := by
        show (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα w).f n n rfl
          ((natHom (oldPairMap (k := Rz s) (infl := inflMap K hS)
            (Gv := fun v : Places K S => Gloc K v.1) (loc := fun v => locMap K S v.1)
            (loc' := fun v => locMap K S₀ v.1) (M := Lev K S (twistK E h) s)
            (fun v g => locMap_compat K hS v.1 g) ⟨w.1, hw⟩)).f n n rfl
              ((lRed (S := S) (twistK E h) s w.1).f n n rfl (b ⊗ₜ[ℤ_[2]] f))) = _
        rw [e1]
        exact (congrArg _ (LinearMap.map_smul _ b _)).trans (LinearMap.map_smul _ b _)
      rw [e2]
      exact (inflLiftHom_tmul _ _ _ _ _ n b f).trans (congrArg (b • ·) (Subtype.ext (funext
        fun x => rfl)))
  exact key y

open scoped Classical in
include hα in
/-- **Compatibility at an old place above `P`** (row R-K's map; the Kummer square). PROVED. -/
theorem fOld_compat_kum (v : Places K S) (hP : v.1 ∈ P) (n : ℕ)
    (y : ((kumBC (twistK E h) hFullW s).U v).X n) :
    ((residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
      (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).i
        (.inl ⟨v.1, hS v.2⟩)).f n n rfl
      ((fOld hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW place X EU
        (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα) v).f n n rfl y) =
    (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα ⟨v.1, hS v.2⟩).f n n rfl
      ((kumOld hS E s hFullW v).f n n rfl y) := by
  have e : fOld hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW place X EU
      (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα) v =
      (haveI := isElliptic_localTwist E (ne_zero_of_sqrt sh hsh hsh0) v.1
      gcxTr (condK_eq_kum_U E s sh hsh hsh0 hFullE π ψ P hΨ ⟨v.1, hS v.2⟩ hP)
        (muV E s sh hsh hsh0 hFullE π ψ hFullW ⟨v.1, hS v.2⟩
          (isLocallyQuadAt_stage s sh hsh hsh0 π ψ hΨ v.1 hP))) :=
    dite_eq_left hP
  have := isElliptic_localTwist E (ne_zero_of_sqrt sh hsh hsh0) v.1
  rw [e]
  refine Eq.trans (ghomComp_apply' _ _ _ _) ?_
  refine (congrArg _ (gcxTr_f _ _ _
    (condK_eq_kum_i E s sh hsh hsh0 hFullE π ψ P hΨ ⟨v.1, hS v.2⟩ hP) _ n _)).trans ?_
  refine (kummer_square hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα ⟨v.1, hS v.2⟩ hP n
    _).trans ?_
  exact lamOld_factor hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα ⟨v.1, hS v.2⟩ v.2 n _

open scoped Classical in
/-- **Compatibility at an old place outside `P`** (the full condition). PROVED. -/
theorem fOld_compat_full (v : Places K S) (hP : v.1 ∉ P) (n : ℤ)
    (y : ((kumBC (twistK E h) hFullW s).U v).X n) :
    ((residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
      (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).i
        (.inl ⟨v.1, hS v.2⟩)).f n n rfl
      ((fOld hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW place X EU
        (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα) v).f n n rfl y) =
    (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα ⟨v.1, hS v.2⟩).f n n rfl
      ((kumOld hS E s hFullW v).f n n rfl y) := by
  have e : fOld hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW place X EU
      (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα) v =
      ghomComp (kumOld hS E s hFullW v) (isoFull hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU
        (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα) ⟨v.1, hS v.2⟩ hP) :=
    dite_eq_right hP
  rw [e]
  exact (ghomComp_apply' _ _ _ _).trans (gcxTr_full1 _ _
    (condK_eq_full_i E s sh hsh hsh0 hFullE π ψ P hΨ ⟨v.1, hS v.2⟩ hP) _ _ _ n _)

open scoped Classical in
/-- **Compatibility at a new place** (the unramified condition into the full one). PROVED. -/
theorem fNew_compat (hPS : P ⊆ S) (q : NewPlaces K S S₀) (n : ℤ)
    (y : (natCx (contCochains (Rz s) (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q.1)
      (ResMod (urFactor K q) (Lev K S (twistK E h) s)))).X n) :
    ((residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
      (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).i
        (.inl ⟨q.1, q.2.1⟩)).f n n rfl
      ((fNew hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU
        (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα) hPS q).f n n rfl y) =
    (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα ⟨q.1, q.2.1⟩).f n n rfl
      ((urInfl hS E s q).f n n rfl y) :=
  (ghomComp_apply' _ _ _ _).trans (gcxTr_full1 _ _
    (condK_eq_full_i E s sh hsh hsh0 hFullE π ψ P hΨ ⟨q.1, q.2.1⟩
      (fun hP => q.2.2 (hPS hP))) _ _ _ n _)

open scoped Classical in
/-- **The condition maps are compatible with the Selmer data**: `ι_src ∘ fCond = ι` of the
support change (place by place, through the local transport). PROVED. -/
theorem fCond_compat (hPS : P ⊆ S) (i j : ℤ) (hij : i = j)
    (u : (thetaDp hS E s (kumBC (twistK E h) hFullW s)).U.X i) :
    (thetaSrc hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU
        (kumBC (twistK E h) hFullW s)).ι.f i j hij
      ((fCond hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW place X EU
        (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα) hPS).f i i rfl u) =
    (thetaDp hS E s (kumBC (twistK E h) hFullW s)).ι.f i j hij u := by
  subst hij
  apply (thetaSelL_bijective hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU
    (kumBC (twistK E h) hFullW s) i).1
  refine (ghomInv_apply _ (thetaSelL_bijective hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα
    place X EU (kumBC (twistK E h) hFullW s)) i _).trans ?_
  funext w
  rcases w with w₀ | j
  · by_cases hw : w₀.1 ∈ S
    · refine Eq.trans ?_ (thetaSelL_old hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X
        EU (kumBC (twistK E h) hFullW s) w₀ hw i _).symm
      change ((residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
        (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).i
          (.inl w₀)).f i i rfl (((reU hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).f i i rfl
            ((fCond hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW place X EU
              (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα) hPS).f i i rfl u))
                (.inl w₀)) = _
      refine (congrArg _ (reU_old hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU i _ w₀ hw)).trans
        ?_
      by_cases hP : w₀.1 ∈ P
      · rcases i with n | m
        · exact fOld_compat_kum hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU
            ⟨w₀.1, hw⟩ hP n _
        · exact Subsingleton.elim (α := PUnit) _ _
      · exact fOld_compat_full hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU
          ⟨w₀.1, hw⟩ hP i _
    · refine Eq.trans ?_ (thetaSelL_new hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X
        EU (kumBC (twistK E h) hFullW s) w₀ hw i _).symm
      change ((residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
        (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).i
          (.inl w₀)).f i i rfl (((reU hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU).f i i rfl
            ((fCond hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW place X EU
              (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα) hPS).f i i rfl u))
                (.inl w₀)) = _
      refine (congrArg _ (reU_new hS E s sh hsh hsh0 hFullE π ψ P hΨ place X EU i _ w₀ hw)).trans
        ?_
      exact fNew_compat hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS
        ⟨w₀.1, w₀.2, hw⟩ i _
  · exact j.1.elim

open scoped Classical in
/-- **The stage comparison** `ι′ₛ`: base change to `E^{(h)}(K_S)[2^s]`, the support change
`S ⊆ S₀` (row R-sup), the condition maps, the twist dictionary with the place reindexing, and the
inverse of the residual base change of the stage complex. Definition. -/
def iotaPrime [Fintype (Places K S₀)] (hPS : P ⊆ S) :
    GHom (gcxBaseChange (Rz s) (selCx (tateKummerSelData S (twistK E h) hFullW)))
      (gcxBaseChange (Rz s) (selCx (selData (StageRing s) (GKS K S₀) (presGv K S₀ S₀ place)
        (presLoc K S₀ S₀ place) (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ))
        (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)))) :=
  ghomComp (ghomComp (ghomComp (ghomComp (bcIso (twistK E h) hFullW s)
        (supportMap (galoisSupportDataUr K hS (Rz s) (Lev K S (twistK E h) s)
          (kumBC (twistK E h) hFullW s))))
      (condMap (thetaSrc hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU
          (kumBC (twistK E h) hFullW s))
        (thetaDp hS E s (kumBC (twistK E h) hFullW s)).ι
        (fCond hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW place X EU
          (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα) hPS)
        (fCond_compat hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS)))
      (thetaSel hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU
        (kumBC (twistK E h) hFullW s)))
    (ghomInv (residualSelmerHom (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
        (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU))
      (residualSelmerHom_bijective (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
        (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)))

open scoped Classical in
/-- **`ι′ₛ` is bounded on cohomology by any common bound `μ` of the condition cones**: every
other factor is a cohomology isomorphism (`bcIso_bound`, `levSupport_bound` from the PRINT
`NekovarProp788ii`, `thetaSel_bound`, the residual base change). PROVED. -/
theorem iotaPrime_bound [IsTotallyComplex K] [Fintype (Places K S)] [Fintype (Places K S₀)]
    (hR : NekovarProp788ii K) (hfin : S.Finite) (hS₀ : S₀.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (hPS : P ⊆ S)
    (μ : Rz s) (hC : ConeBound (fCond hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW place X EU
      (thetaLoc hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα) hPS) μ) :
    GHomBound (iotaPrime hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS) μ := by
  have b1 := bcIso_bound (twistK E h) hFullW s
  have b2 := levSupport_bound hR hS hfin hS₀ h2 (twistK E h) hFullW s
    (kumBC (twistK E h) hFullW s)
  have b3 := condMap_bound _ _ _
    (fCond_compat hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS) hC
  have b4 := thetaSel_bound hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU
    (kumBC (twistK E h) hFullW s)
  have b5 := ghomBound_of_bijective _ (ghomInv_bijective
    (residualSelmerHom (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
      (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU))
    (residualSelmerHom_bijective (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
      (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)))
  have key := (((b1.comp b2).comp b3).comp b4).comp b5
  rw [one_mul, one_mul, mul_one, mul_one] at key
  exact key

end Iota

end ZInQ.Contrib.OneProof.Ms7Mx.Q2

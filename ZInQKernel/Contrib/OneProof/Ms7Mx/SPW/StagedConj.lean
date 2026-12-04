import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ConjTransport
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ConjKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ConjUr

/-!
# S2 chain τ, part 1: the conjugation over the staged support, and the transport of `InflMod hS`

Manuscript `diophantine_zq.tex`: the conjugate datum at a chain address, over the staged support
`S = S₀ ∪ {w_q, w̄_q}` (tex 2794–2813, 3808–3810).

* `liftConj` (definition): an actual complex conjugation over `S₀`, read over a `κ`-stable `S ⊇ S₀`
  (same `ι, τ, κ`); `stagedS_stable` (PROVED): at a staged presentation without pads the staged
  support `P.S s = P.S₀ s ∪ range P.pl` is `κ`-stable (`conjPlace_mem_S₀`, `conjPlace_pl`);
* `conjCoefS` (definition), `conjCoefS_smul` (PROVED): the coefficient map on the inflated modules
  `MinS hS = InflMod hS M(α)`, compatible with the conjugation over `S` (main's `inflMap_conjGKS`);
* `conjGlobS`, `conjLocCoefS`, `conjLocS` (definitions), `conjLocCoefS_smul`, `conjResSquareS`
  (PROVED): the global and local cochain transports and the restriction squares over `S`, as
  CP-A3's `conjGlob` / `conjLoc` / `conjResSquare` with main's `Q2` transports at the lifted
  conjugation.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

namespace ChainTau

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
  ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Limits (stageEquiv)
open ZInQ.Contrib.OneProof.Ms7Mx.Q2

section Lift

variable {K : Type} [Field K] [NumberField K] {S₀ S : Set (HeightOneSpectrum (𝓞 K))}

/-- **An actual complex conjugation over `S₀`, read over a `κ`-stable `S`**. Kind: definition. -/
def liftConj (C₀ : ActualConj K S₀)
    (hSt : ∀ v w : HeightOneSpectrum (𝓞 K),
      w.asIdeal = Ideal.map (NumberField.RingOfIntegers.mapRingEquiv C₀.κ : 𝓞 K →+* 𝓞 K)
        v.asIdeal → (v ∈ S ↔ w ∈ S)) : ActualConj K S :=
  ⟨C₀.ι, C₀.τ, C₀.κ, C₀.hτ, C₀.hι, C₀.hinv, hSt⟩

end Lift

section Staged

open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : ZInQ.Manuscript.RC.RCData ℓ}
  {F : ZInQ.Manuscript.RC.Family} {x : ZInQ.Manuscript.RC.Addr F.b}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F x Ψ)
  (hnp : ∀ p, ∃ i < P.ps.length, P.pidx i = p)

include hnp in
/-- The relaxed pairs are swapped for every chain index (no pads). PROVED. -/
theorem conjPlace_pl_all (s : ℕ) (j : P.ι × Bool) :
    conjPlace (P.Cc s).κ (P.pl j) = P.pl (j.1, !j.2) := by
  obtain ⟨p, b⟩ := j
  obtain ⟨i, hi, rfl⟩ := hnp p
  exact conjPlace_pl P s i hi b

include hnp in
/-- **The staged support is `κ`-stable** (no pads). PROVED. -/
theorem stagedS_stable (s : ℕ) (v w : HeightOneSpectrum (𝓞 C.K))
    (h : w.asIdeal = Ideal.map (NumberField.RingOfIntegers.mapRingEquiv (P.Cc s).κ :
      𝓞 C.K →+* 𝓞 C.K) v.asIdeal) : v ∈ P.S s ↔ w ∈ P.S s := by
  have hw : w = conjPlace (P.Cc s).κ v := HeightOneSpectrum.ext h
  have hv : v = conjPlace (P.Cc s).κ w := by
    rw [hw, conjPlace_conjPlace _ (actualConj_kappa_kappa (P.Cc s))]
  constructor
  · rintro (h0 | ⟨j, rfl⟩)
    · exact Or.inl (((P.Cc s).hS v w h).1 h0)
    · exact Or.inr ⟨(j.1, !j.2), by rw [hw, conjPlace_pl_all P hnp s j]⟩
  · rintro (h0 | ⟨j, rfl⟩)
    · exact Or.inl (((P.Cc s).hS v w h).2 h0)
    · exact Or.inr ⟨(j.1, !j.2), by rw [hv, conjPlace_pl_all P hnp s j]⟩

/-- **The conjugation over the staged support** `P.S s`. Kind: definition. -/
def stagedConj (s : ℕ) : ActualConj C.K (P.S s) :=
  liftConj (P.Cc s) (stagedS_stable P hnp s)

end Staged

section Coef

variable {K : Type} [Field K] [NumberField K] {S₀ S : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (C₀ : ActualConj K S₀)
  (hSt : ∀ v w : HeightOneSpectrum (𝓞 K),
      w.asIdeal = Ideal.map (NumberField.RingOfIntegers.mapRingEquiv C₀.κ : 𝓞 K →+* 𝓞 K)
        v.asIdeal → (v ∈ S ↔ w ∈ S))
  (W : WeierstrassCurve K) (hW : W.map (C₀.κ : K →+* K) = W) (i : ℕ)
  (α : GKS K S₀ →* (Acoef i)ˣ) [IsOpenKer α] (hα : ∀ σ, α (C₀.conj σ) = (α σ)⁻¹)

attribute [local instance] acoefTop acoefTop_discrete

local instance charInvOpenS : IsOpenKer (charInv α) := isOpenKer_charInv _

local instance mcoefStageS₀ (α : GKS K S₀ →* (Acoef i)ˣ) :
    Module (StageRing i) (Mcoef K S₀ W i α) :=
  stageCompModule i α _

local instance mcoefStageCommS₀ (α : GKS K S₀ →* (Acoef i)ˣ) :
    SMulCommClass (GKS K S₀) (StageRing i) (Mcoef K S₀ W i α) :=
  stageComp_smulCommClass i α _

local instance mcoefStageContS₀ (α : GKS K S₀ →* (Acoef i)ˣ) :
    ContinuousConstSMul (StageRing i) (MinS hS W i α) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

/-- **The coefficient map `τ^*M(α) → M(α⁻¹)` on `InflMod hS`**: CP-A3's `conjToInv` over `S₀`.
Kind: definition. -/
def conjCoefS : MinS hS W i α →ₗ[StageRing i] MinS hS W i (charInv α) where
  toFun m := conjToInv C₀ W hW (Acoef i) α m
  map_add' a b := map_add (conjToInv C₀ W hW (Acoef i) α) a b
  map_smul' c m := map_smul (conjToInv C₀ W hW (Acoef i) α) (stageEquiv i c) m

omit [IsOpenKer α] in
theorem conjCoefS_continuous : Continuous (conjCoefS hS C₀ W hW i α) :=
  continuous_of_discreteTopology

variable [W.IsElliptic]

omit [IsOpenKer α] in
include hα in
/-- **`f(c(σ) m) = σ f(m)` over `S`** on the inflated modules (`inflMap_conjGKS`). PROVED. -/
theorem conjCoefS_smul (σ : GKS K S) (m : MinS hS W i α) :
    conjCoefS hS C₀ W hW i α ((liftConj C₀ hSt).conj σ • m) = σ • conjCoefS hS C₀ W hW i α m := by
  change conjToInv C₀ W hW (Acoef i) α (show Mcoef K S₀ W i α from
      inflMap K hS ((liftConj C₀ hSt).conj σ) • (show Mcoef K S₀ W i α from m)) =
    (show Mcoef K S₀ W i (charInv α) from
      inflMap K hS σ • conjToInv C₀ W hW (Acoef i) α m)
  rw [show inflMap K hS ((liftConj C₀ hSt).conj σ) = C₀.conj (inflMap K hS σ) from
    inflMap_conjGKS K C₀.κ C₀.τ C₀.hτ hS C₀.hS hSt σ]
  exact conjToInv_smul C₀ W hW (Acoef i) α hα (inflMap K hS σ) m

omit [IsOpenKer α] in
include hα in
/-- The compatible pair `(trGKS⁻¹, f)` over `S`. PROVED. -/
theorem conjCoefS_smul' (σ : GKS K S) (m : MinS hS W i α) :
    conjCoefS hS C₀ W hW i α
        ((trGKS C₀.κ C₀.τ C₀.hτ (conjRel (liftConj C₀ hSt) : TrPlacesRel C₀.κ S S)).symm σ • m) =
      σ • conjCoefS hS C₀ W hW i α m := by
  rw [show (trGKS C₀.κ C₀.τ C₀.hτ (conjRel (liftConj C₀ hSt) : TrPlacesRel C₀.κ S S)).symm σ =
      (liftConj C₀ hSt).conj σ from conjGKS_symm_eq (liftConj C₀ hSt) σ]
  exact conjCoefS_smul hS C₀ hSt W hW i α hα σ m

/-- **The global cochain map `c^* f` over `S`.** Kind: definition. -/
def conjGlobS :
    contCochains (StageRing i) (GKS K S) (MinS hS W i α) ⟶
      contCochains (StageRing i) (GKS K S) (MinS hS W i (charInv α)) :=
  contCochainsMap ((trGKS C₀.κ C₀.τ C₀.hτ
      (conjRel (liftConj C₀ hSt) : TrPlacesRel C₀.κ S S)).symm : GKS K S →ₜ* GKS K S)
    (conjCoefS hS C₀ W hW i α) (conjCoefS_continuous hS C₀ W hW i α)
    (fun σ m => conjCoefS_smul' hS C₀ hSt W hW i α hα σ m)

variable {v w : HeightOneSpectrum (𝓞 K)} (hw : trPlace C₀.κ v = w)

/-- **The twisted local coefficient map** `f_w = s_w • f` over `S` at `w = κ(v)`.
Kind: definition. -/
def conjLocCoefS : ResMod (locMap K S v) (MinS hS W i α) →ₗ[StageRing i]
    ResMod (locMap K S w) (MinS hS W i (charInv α)) where
  toFun m := (trLocS C₀.κ hw C₀.τ C₀.hτ S • conjCoefS hS C₀ W hW i α m : MinS hS W i (charInv α))
  map_add' a b := (congrArg (trLocS C₀.κ hw C₀.τ C₀.hτ S • ·)
      (map_add (conjCoefS hS C₀ W hW i α) a b)).trans
    (smul_add (trLocS C₀.κ hw C₀.τ C₀.hτ S) (conjCoefS hS C₀ W hW i α a)
      (conjCoefS hS C₀ W hW i α b))
  map_smul' c m := (congrArg (trLocS C₀.κ hw C₀.τ C₀.hτ S • ·)
      (map_smul (conjCoefS hS C₀ W hW i α) c m)).trans
    (smul_comm (trLocS C₀.κ hw C₀.τ C₀.hτ S) c (conjCoefS hS C₀ W hW i α m))

omit [IsOpenKer α] [W.IsElliptic] in
theorem conjLocCoefS_continuous : Continuous (conjLocCoefS hS C₀ W hW i α hw) :=
  continuous_of_discreteTopology

omit [IsOpenKer α] in
include hα hSt in
/-- **`f_w` is compatible with `G_{K_w} ≃ G_{K_v}` on the nose** over `S`. PROVED. -/
theorem conjLocCoefS_smul (y : Gloc K w) (m : ResMod (locMap K S v) (MinS hS W i α)) :
    conjLocCoefS hS C₀ W hW i α hw ((trGloc C₀.κ hw).symm y • m) =
      y • conjLocCoefS hS C₀ W hW i α hw m := by
  have key : ∀ m' : MinS hS W i α,
      trLocS C₀.κ hw C₀.τ C₀.hτ S • conjCoefS hS C₀ W hW i α
          (locMap K S v ((trGloc C₀.κ hw).symm y) • m') =
        locMap K S w y • (trLocS C₀.κ hw C₀.τ C₀.hτ S • conjCoefS hS C₀ W hW i α m') := fun m' => by
    rw [trLocMap C₀.κ hw C₀.τ C₀.hτ (conjRel (liftConj C₀ hSt)) y,
      conjCoefS_smul' hS C₀ hSt W hW i α hα, smul_smul, smul_smul]
    congr 1
    group
  exact key m

/-- **The local cochain map over `S`.** Kind: definition. -/
def conjLocS :
    contCochains (StageRing i) (Gloc K v) (ResMod (locMap K S v) (MinS hS W i α)) ⟶
      contCochains (StageRing i) (Gloc K w) (ResMod (locMap K S w) (MinS hS W i (charInv α))) :=
  contCochainsMap ((trGloc C₀.κ hw).symm : Gloc K w →ₜ* Gloc K v) (conjLocCoefS hS C₀ W hW i α hw)
    (conjLocCoefS_continuous hS C₀ W hW i α hw) (conjLocCoefS_smul hS C₀ hSt W hW i α hα hw)

/-- **The restriction square at `w` over `S`**, on the nose after the inner defect. PROVED. -/
theorem conjResSquareS :
    resCochains (k := StageRing i) (M := MinS hS W i α) (locMap K S v) ≫
        conjLocS hS C₀ hSt W hW i α hα hw =
      conjGlobS hS C₀ hSt W hW i α hα ≫ (trConjMap (StageRing i) (MinS hS W i (charInv α))
        (trLocS C₀.κ hw C₀.τ C₀.hτ S) ≫ resCochains (k := StageRing i) (locMap K S w)) := by
  ext n c
  apply Subtype.ext
  funext y
  exact congrArg (fun z => trLocS C₀.κ hw C₀.τ C₀.hτ S • conjCoefS hS C₀ W hW i α
    (asFun (StageRing i) (GKS K S) (MinS hS W i α)
      ((contSubCx (StageRing i) (GKS K S) (MinS hS W i α)).el c :
        contCochain (StageRing i) (GKS K S) (MinS hS W i α) n) z))
    (funext fun l => trLocMap C₀.κ hw C₀.τ C₀.hτ (conjRel (liftConj C₀ hSt)) (y l))

/-- The inner defect over `S` inflates to the inner defect over `S₀` (`resUnr_comp`). PROVED. -/
theorem inflMap_trLocS : inflMap K hS (trLocS C₀.κ hw C₀.τ C₀.hτ S) = trLocS C₀.κ hw C₀.τ C₀.hτ S₀ :=
  ZInQ.Contrib.CloudB3RC53.RankCounts.resUnr_comp K hS _

end Coef

/-! ### The Kummer conditions over `S` (CP-A3's `KummerCond`/`KummerCond2` with `MinS hS`) -/

section KummerS

open scoped Classical
open ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GHom)

variable {K : Type} [Field K] [NumberField K] {S₀ S : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (C₀ : ActualConj K S₀)
  (hSt : ∀ v w : HeightOneSpectrum (𝓞 K),
      w.asIdeal = Ideal.map (NumberField.RingOfIntegers.mapRingEquiv C₀.κ : 𝓞 K →+* 𝓞 K)
        v.asIdeal → (v ∈ S ↔ w ∈ S))
  (W : WeierstrassCurve K) [W.IsElliptic] (hW : W.map (C₀.κ : K →+* K) = W) {h : K}
  (hκh : C₀.κ h = h) (sh : KS K S₀) (hs : sh ^ 2 = algebraMap K (KS K S₀) h) (hs0 : sh ≠ 0)
  (i : ℕ) [NeZero i] (α : GKS K S₀ →* (Acoef i)ˣ) [IsOpenKer α] (hα : ∀ σ, α (C₀.conj σ) = (α σ)⁻¹)
  (hFull : FullTorsion K S₀ W (2 ^ i)) {vP wP : Places K S} (hw : trPlace C₀.κ vP.1 = wP.1)

attribute [local instance] acoefTop acoefTop_discrete mcoefStageS₀ mcoefStageCommS₀
  mcoefStageContS₀ charInvOpenS

omit [NeZero i] [IsOpenKer α] in
include hκh in
/-- **The Kummer coefficient maps along the conjugation over `S`**: `f_w ∘ ι_v = c · ι_w ∘ ρ̄`.
PROVED. -/
theorem iotaS_conjS : ∃ c : StageRing i,
    ∀ t : TorsAlg (vP.1.adicCompletion K) (localTwist W h vP.1) (2 ^ i),
    conjLocCoefS hS C₀ W hW i α hw (kummerIotaS hS W i sh hs hs0 α hFull vP t) =
      c • kummerIotaS hS W i sh hs hs0 (charInv α) hFull wP
        (locTors C₀ hw _ _ (curveTw C₀ W hW hκh hw) (2 ^ i) t) := by
  obtain ⟨ε, hε⟩ := exists_sign_sqrt C₀ hκh sh hs hw
  set c0 : Acoef i := (((charInv α) (trLocS C₀.κ hw C₀.τ C₀.hτ S₀) : (Acoef i)ˣ) : Acoef i) *
    ((ε : ℤ) : Acoef i)
  refine ⟨(stageEquiv i).symm c0, fun t => ?_⟩
  change _ = (stageEquiv i ((stageEquiv i).symm c0) •
    (kummerIotaS hS W i sh hs hs0 (charInv α) hFull wP
      (locTors C₀ hw _ _ (curveTw C₀ W hW hκh hw) (2 ^ i) t) : Mcoef K S₀ W i (charInv α)) :
    Mcoef K S₀ W i (charInv α))
  rw [RingEquiv.apply_symm_apply]
  change (inflMap K hS (trLocS C₀.κ hw C₀.τ C₀.hτ S) •
      conjToInv C₀ W hW (Acoef i) α (kummerIotaBase W i sh hs hs0 α hFull vP.1 t) :
      Mcoef K S₀ W i (charInv α)) = c0 • kummerIotaBase W i sh hs hs0 (charInv α) hFull wP.1
        (locTors C₀ hw _ _ (curveTw C₀ W hW hκh hw) (2 ^ i) t)
  rw [inflMap_trLocS hS C₀]
  exact iotaBase_conj C₀ W hW hκh sh hs hs0 hw i α hFull ε hε t

variable [(localTwist W h vP.1).IsElliptic] [(localTwist W h wP.1).IsElliptic]
  (hlw : IsLocallyQuadAt (S := S₀) i (charInv α) (quadChar sh hs hs0) wP.1)

omit [NeZero i] in
include hκh hlw in
/-- **The transported Kummer cocycle over `S`** is `c` times the Kummer cocycle of `ρ(P)`, up to a
coboundary. PROVED. -/
theorem conjLoc_kummer_subS (c : StageRing i)
    (hc : ∀ t : TorsAlg (vP.1.adicCompletion K) (localTwist W h vP.1) (2 ^ i),
      conjLocCoefS hS C₀ W hW i α hw (kummerIotaS hS W i sh hs hs0 α hFull vP t) =
        c • kummerIotaS hS W i sh hs hs0 (charInv α) hFull wP
          (locTors C₀ hw _ _ (curveTw C₀ W hW hκh hw) (2 ^ i) t))
    (a : StageRing i) (P : (localTwist W h vP.1).toAffine.Point) :
    (show contCochain (StageRing i) (Gloc K wP.1)
          (ResMod (locMap K S wP.1) (MinS hS W i (charInv α))) 1 from
      ((conjLocS hS C₀ hSt W hW i α hα hw).f 1).hom
        (kummerCocycleIn (kummerIotaS hS W i sh hs hs0 α hFull vP) a P)) -
      kummerCocycleIn (kummerIotaS hS W i sh hs hs0 (charInv α) hFull wP) (a * c)
        (locBase C₀ hw _ _ (curveTw C₀ W hW hκh hw) P) ∈
      contB1 (StageRing i) (Gloc K wP.1) (ResMod (locMap K S wP.1) (MinS hS W i (charInv α))) :=
  kummerCocycleIn_transport
    (kummerIotaS hS W i sh hs hs0 α hFull vP)
    (kummerIotaS hS W i sh hs hs0 (charInv α) hFull wP)
    (kummerIotaS_smul hS W i sh hs hs0 (charInv α) hFull wP hlw)
    ((trGloc C₀.κ hw).symm : Gloc K wP.1 →ₜ* Gloc K vP.1) (conjLocCoefS hS C₀ W hW i α hw)
    (conjLocCoefS_continuous hS C₀ W hW i α hw) (conjLocCoefS_smul hS C₀ hSt W hW i α hα hw)
    (locPt C₀ hw _ _ (curveTw C₀ W hW hκh hw))
    (fun g X => (locPt_smul C₀ hw _ _ _ _ X).trans
      (congrArg (· • locPt C₀ hw _ _ (curveTw C₀ W hW hκh hw) X)
        (ContinuousMulEquiv.apply_symm_apply (trGloc C₀.κ hw) g)))
    (locBase C₀ hw _ _ (curveTw C₀ W hW hκh hw)) (locPt_basePt C₀ hw _ _ _)
    (locTors C₀ hw _ _ (curveTw C₀ W hW hκh hw) (2 ^ i)) (coe_locTors C₀ hw _ _ _ (2 ^ i)) c hc a P

omit [NeZero i] in
include hκh hlw in
/-- **The transport maps the Kummer condition at `v` into the one at `w = κ(v)` over `S`**, in
degree one. PROVED. -/
theorem conj_kummer_memS :
    kummerZ' (StageRing i) (kummerIotaS hS W i sh hs hs0 α hFull vP) ⊔
        contB1 (StageRing i) (Gloc K vP.1) (ResMod (locMap K S vP.1) (MinS hS W i α)) ≤
      (kummerZ' (StageRing i) (kummerIotaS hS W i sh hs hs0 (charInv α) hFull wP) ⊔
        contB1 (StageRing i) (Gloc K wP.1)
          (ResMod (locMap K S wP.1) (MinS hS W i (charInv α)))).comap
        ((conjLocS hS C₀ hSt W hW i α hα hw).f 1).hom := by
  obtain ⟨c, hc⟩ := iotaS_conjS hS C₀ W hW hκh sh hs hs0 i α hFull hw
  refine sup_le ?_ ?_
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, P⟩, rfl⟩
    have h1 := conjLoc_kummer_subS hS C₀ hSt W hW hκh sh hs hs0 i α hα hFull hw hlw c hc a P
    have h2 := kummerCocycleIn_mem (kummerIotaS hS W i sh hs hs0 (charInv α) hFull wP)
      (a * c) (locBase C₀ hw _ _ (curveTw C₀ W hW hκh hw) P)
    have h4 : (show contCochain (StageRing i) (Gloc K wP.1)
          (ResMod (locMap K S wP.1) (MinS hS W i (charInv α))) 1 from
        ((conjLocS hS C₀ hSt W hW i α hα hw).f 1).hom
          (kummerCocycleIn (kummerIotaS hS W i sh hs hs0 α hFull vP) a P)) ∈
        kummerZ' (StageRing i) (kummerIotaS hS W i sh hs hs0 (charInv α) hFull wP) ⊔
          contB1 (StageRing i) (Gloc K wP.1)
            (ResMod (locMap K S wP.1) (MinS hS W i (charInv α))) :=
      (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left h2)).1 (Submodule.mem_sup_right h1)
    exact h4
  · rintro _ ⟨c0, rfl⟩
    have hc0 := congrArg (fun f => ModuleCat.Hom.hom f c0)
      ((conjLocS hS C₀ hSt W hW i α hα hw).comm 0 1)
    simp only [ModuleCat.hom_comp] at hc0
    have h5 : (show contCochain (StageRing i) (Gloc K wP.1)
          (ResMod (locMap K S wP.1) (MinS hS W i (charInv α))) 1 from
        ((conjLocS hS C₀ hSt W hW i α hα hw).f 1).hom
          (contD (StageRing i) (Gloc K vP.1) (ResMod (locMap K S vP.1) (MinS hS W i α)) 0 c0)) ∈
        contB1 (StageRing i) (Gloc K wP.1) (ResMod (locMap K S wP.1) (MinS hS W i (charInv α))) :=
      ⟨((conjLocS hS C₀ hSt W hW i α hα hw).f 0).hom c0, hc0⟩
    exact Submodule.mem_sup_right h5

variable (hlv : IsLocallyQuadAt (S := S₀) i α (quadChar sh hs hs0) vP.1)

omit [NeZero i] in
include hκh hlw in
/-- `f_w` preserves the terms of the Kummer conditions over `S`. PROVED. -/
theorem conjCondP_memS : ∀ (n : ℕ)
    (x : contCochain (StageRing i) (Gloc K vP.1) (ResMod (locMap K S vP.1) (MinS hS W i α)) n),
    x ∈ condP (kummerZ' (StageRing i) (kummerIotaS hS W i sh hs hs0 α hFull vP)) n →
      ((conjLocS hS C₀ hSt W hW i α hα hw).f n).hom x ∈
        condP (kummerZ' (StageRing i) (kummerIotaS hS W i sh hs hs0 (charInv α) hFull wP)) n
  | 0, _, _ => Submodule.mem_top (R := StageRing i)
      (M := contCochain (StageRing i) (Gloc K wP.1)
        (ResMod (locMap K S wP.1) (MinS hS W i (charInv α))) 0)
  | 1, _, hx => conj_kummer_memS hS C₀ hSt W hW hκh sh hs hs0 i α hα hFull hw hlw hx
  | n + 2, x, hx => by
      have hx0 : x = 0 := (Submodule.mem_bot _).1 hx
      subst hx0
      exact (Submodule.mem_bot (StageRing i) (M := contCochain (StageRing i) (Gloc K wP.1)
        (ResMod (locMap K S wP.1) (MinS hS W i (charInv α))) (n + 2))).2 (map_zero _)

omit [NeZero i] in
include hκh hlw in
/-- **The map of Kummer conditions over `S`** above `2N`. Kind: definition. -/
def conjCondMapS :
    GHom (kummerConditionIn (StageRing i) (kummerIotaS hS W i sh hs hs0 α hFull vP)
        (kummerIotaS_smul hS W i sh hs hs0 α hFull vP hlv))
      (kummerConditionIn (StageRing i) (kummerIotaS hS W i sh hs hs0 (charInv α) hFull wP)
        (kummerIotaS_smul hS W i sh hs hs0 (charInv α) hFull wP hlw)) :=
  natHom ((condSubCx _ (kummerZ'_cocycle _ _ (kummerIotaS_smul hS W i sh hs hs0 α hFull vP hlv))).map
    (condSubCx _ (kummerZ'_cocycle _ _ (kummerIotaS_smul hS W i sh hs hs0 (charInv α) hFull wP hlw)))
    (conjLocS hS C₀ hSt W hW i α hα hw) (conjCondP_memS hS C₀ hSt W hW hκh sh hs hs0 i α hα hFull hw hlw))

omit [NeZero i] in
/-- **The inclusions of the Kummer conditions commute with the transport on the nose** over `S`.
PROVED. -/
theorem conjCondMapS_ι (n : ℤ) (x : (kummerConditionIn (StageRing i)
        (kummerIotaS hS W i sh hs hs0 α hFull vP)
        (kummerIotaS_smul hS W i sh hs hs0 α hFull vP hlv)).X n) :
    (kummerConditionInι (StageRing i) (kummerIotaS hS W i sh hs hs0 (charInv α) hFull wP)
        (kummerIotaS_smul hS W i sh hs hs0 (charInv α) hFull wP hlw)).f n n rfl
        ((conjCondMapS hS C₀ hSt W hW hκh sh hs hs0 i α hα hFull hw hlw hlv).f n n rfl x) =
      (natHom (conjLocS hS C₀ hSt W hW i α hα hw)).f n n rfl
        ((kummerConditionInι (StageRing i) (kummerIotaS hS W i sh hs hs0 α hFull vP)
          (kummerIotaS_smul hS W i sh hs hs0 α hFull vP hlv)).f n n rfl x) := by
  have h1 := natHom_comp_apply ((condSubCx _ (kummerZ'_cocycle _ _
      (kummerIotaS_smul hS W i sh hs hs0 α hFull vP hlv))).map
    (condSubCx _ (kummerZ'_cocycle _ _ (kummerIotaS_smul hS W i sh hs hs0 (charInv α) hFull wP hlw)))
    (conjLocS hS C₀ hSt W hW i α hα hw)
    (conjCondP_memS hS C₀ hSt W hW hκh sh hs hs0 i α hα hFull hw hlw))
    (condSubCx _ (kummerZ'_cocycle _ _
      (kummerIotaS_smul hS W i sh hs hs0 (charInv α) hFull wP hlw))).ι n x
  have h2 := natHom_comp_apply (condSubCx _ (kummerZ'_cocycle _ _
      (kummerIotaS_smul hS W i sh hs hs0 α hFull vP hlv))).ι
    (conjLocS hS C₀ hSt W hW i α hα hw) n x
  exact h1.symm.trans ((congrArg (fun ψ => (natHom ψ).f n n rfl x)
    (SubCx.map_ι (condSubCx _ (kummerZ'_cocycle _ _
        (kummerIotaS_smul hS W i sh hs hs0 α hFull vP hlv)))
      (condSubCx _ (kummerZ'_cocycle _ _
        (kummerIotaS_smul hS W i sh hs hs0 (charInv α) hFull wP hlw)))
      (conjLocS hS C₀ hSt W hW i α hα hw)
      (conjCondP_memS hS C₀ hSt W hW hκh sh hs hs0 i α hα hFull hw hlw))).trans h2)

end KummerS

end ChainTau

end ZInQ.Contrib.OneProof.Ms7Mx.SPW

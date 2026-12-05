import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.TransportSel
import ZInQKernel.Contrib.OneProof.RC.CoefModules.Conjugate
import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Pres

/-!
# A3, part 1: the conjugation transport of continuous cochains `M(α) → M(α⁻¹)`

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-conjugate-duality` (tex 2761–2808: `τ^*M ≃ M(α⁻¹)`
for `α ∘ c = α⁻¹`), and the conjugate datum `τ^*C_U = C_{τU}(M(α^τ))` (tex 2794–2813,
3808–3810).

For an actual complex conjugation `C : ActualConj K S` (restricting to `κ` on `K`), a curve `W`
over the fixed field of `κ`, and a character `α` with `α ∘ c = α⁻¹`:

* `conjRel C` (PROVED): `S` is `κ`-stable in the sense of the transport files (`TrPlacesRel`);
* `conjGKS_symm_eq` (PROVED): the transport's `trGKS⁻¹` is the conjugation `c = C.conj`;
* `conjCoef` (definition): the coefficient map `τ^*M(α) → M(α⁻¹)`, `conjToInv`, on the inflated
  modules `MinS` over the stage ring; `conjCoef_smul` (PROVED): `f(c(σ) m) = σ f(m)`;
* `conjGlob` (definition): the global cochain map `c^* f` (a compatible pair);
* `conjLocCoef` (definition): the local coefficient map `s_w • f` at `w = κ(v)`, with `s_w` the
  inner defect of the localization maps (`Q2.trLocS`); `conjLocCoef_smul` (PROVED): compatible
  with `G_{K_w} ≃ G_{K_v}` on the nose;
* `conjLoc` (definition): the local cochain map;
* `conjResSquare` (PROVED): `res_v ≫ f_w = c^* f ≫ c_{s_w} ≫ res_w` on cochains.

The construction follows main's `Ms7Mx.Q2` transport (`trLocCoef`, `trLocCochains`, `trResSquare`)
at `σ = κ`, `τ = C.τ`, with the coefficient modules `M(α) → M(α⁻¹)` in place of Tate modules.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
  ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.RankCounts (unramifiedOutside)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Limits (stageEquiv)
open ZInQ.Contrib.OneProof.Ms7Mx.Q2

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (C : ActualConj K S)

/-- `S` is stable under `κ` in the transport files' form. PROVED. -/
theorem conjRel : TrPlacesRel C.κ S S := fun v w h => C.hS v w h

/-- `τ⁻¹ = τ`. PROVED. -/
theorem tau_symm_eq (z : AlgebraicClosure K) : C.τ.symm z = C.τ z :=
  C.τ.injective (by rw [RingEquiv.apply_symm_apply, C.hinv])

/-- **The transport's inverse conjugation is `c = C.conj`** (`τ` is an involution). PROVED. -/
theorem conjGKS_symm_eq (g : GKS K S) :
    ((trGKS C.κ C.τ C.hτ (conjRel C)).symm : GKS K S →ₜ* GKS K S) g = C.conj g := by
  have e1 : ∀ x : unramifiedOutside K S, trTauS C.κ C.τ C.hτ (conjRel C) x =
      (tauS K C.κ C.τ C.hτ S C.hS).symm x := fun x => by
    apply Subtype.ext
    rw [trTauS_apply]
    apply C.τ.injective
    rw [C.hinv, ← tauS_apply K C.κ C.τ C.hτ S C.hS, RingEquiv.apply_symm_apply]
  apply AlgEquiv.ext
  intro x
  change (trTauS C.κ C.τ C.hτ (conjRel C)).symm
      ((@id (Gal(unramifiedOutside K S/K)) g) (trTauS C.κ C.τ C.hτ (conjRel C) x)) =
    tauS K C.κ C.τ C.hτ S C.hS
      ((@id (Gal(unramifiedOutside K S/K)) g) ((tauS K C.κ C.τ C.hτ S C.hS).symm x))
  rw [e1]
  apply Subtype.ext
  rw [tauS_apply]
  change C.τ.symm _ = _
  rw [tau_symm_eq]

section Coef

variable (W : WeierstrassCurve K) (hW : W.map (C.κ : K →+* K) = W) (i : ℕ)
  (α : GKS K S →* (Acoef i)ˣ) [IsOpenKer α] (hα : ∀ σ, α (C.conj σ) = (α σ)⁻¹)

attribute [local instance] acoefTop acoefTop_discrete

/-- The dual character has open kernel (as SPF's `alphaD_isOpenKer`). Kind: local instance. -/
local instance charInvOpen : IsOpenKer (charInv α) := isOpenKer_charInv _

/-- `M(α)` over the stage ring (as the tree's `famM0`). Kind: definition (local instance). -/
local instance mcoefStage (α : GKS K S →* (Acoef i)ˣ) :
    Module (StageRing i) (Mcoef K S W i α) :=
  stageCompModule i α _

local instance mcoefStageComm (α : GKS K S →* (Acoef i)ˣ) :
    SMulCommClass (GKS K S) (StageRing i) (Mcoef K S W i α) :=
  stageComp_smulCommClass i α _

local instance mcoefStageCont (α : GKS K S →* (Acoef i)ˣ) :
    ContinuousConstSMul (StageRing i) (MinS (Set.Subset.refl S) W i α) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

/-- **The coefficient map `τ^*M(α) → M(α⁻¹)`** on the inflated modules, over the stage ring:
`conjToInv` (`w ↦ (id ⊗ ρ_T(τ)) w`, tex 2765–2767). Kind: definition. -/
def conjCoef :
    MinS (Set.Subset.refl S) W i α →ₗ[StageRing i] MinS (Set.Subset.refl S) W i (charInv α) where
  toFun m := conjToInv C W hW (Acoef i) α m
  map_add' a b := map_add (conjToInv C W hW (Acoef i) α) a b
  map_smul' c m := map_smul (conjToInv C W hW (Acoef i) α) (stageEquiv i c) m

omit [IsOpenKer α] in
theorem conjCoef_apply (m : MinS (Set.Subset.refl S) W i α) :
    conjCoef C W hW i α m = conjToInv C W hW (Acoef i) α m := rfl

omit [IsOpenKer α] in
theorem conjCoef_continuous : Continuous (conjCoef C W hW i α) :=
  continuous_of_discreteTopology

variable [W.IsElliptic]

omit [IsOpenKer α] in
include hα in
/-- **`f(c(σ) m) = σ f(m)`** on the inflated modules. PROVED (`conjToInv_smul`). -/
theorem conjCoef_smul (σ : GKS K S) (m : MinS (Set.Subset.refl S) W i α) :
    conjCoef C W hW i α (C.conj σ • m) = σ • conjCoef C W hW i α m := by
  have e : ∀ g : GKS K S, inflMap K (Set.Subset.refl S) g = g :=
    ZInQ.Manuscript.RC.Wiring.StageSupport.inflMap_refl_apply S
  change conjToInv C W hW (Acoef i) α (show Mcoef K S W i α from
      inflMap K (Set.Subset.refl S) (C.conj σ) • (show Mcoef K S W i α from m)) =
    (show Mcoef K S W i (charInv α) from
      inflMap K (Set.Subset.refl S) σ • conjToInv C W hW (Acoef i) α m)
  rw [e, e]
  exact conjToInv_smul C W hW (Acoef i) α hα σ m

omit [IsOpenKer α] in
include hα in
/-- The compatible pair `(c, f)` with `c = trGKS⁻¹`. PROVED. -/
theorem conjCoef_smul' (σ : GKS K S) (m : MinS (Set.Subset.refl S) W i α) :
    conjCoef C W hW i α ((trGKS C.κ C.τ C.hτ (conjRel C)).symm σ • m) =
      σ • conjCoef C W hW i α m := by
  rw [show (trGKS C.κ C.τ C.hτ (conjRel C)).symm σ = C.conj σ from conjGKS_symm_eq C σ]
  exact conjCoef_smul C W hW i α hα σ m

/-- **The global cochain map `c^* f`** of the compatible pair. Kind: definition. -/
def conjGlob :
    contCochains (StageRing i) (GKS K S) (MinS (Set.Subset.refl S) W i α) ⟶
      contCochains (StageRing i) (GKS K S) (MinS (Set.Subset.refl S) W i (charInv α)) :=
  contCochainsMap ((trGKS C.κ C.τ C.hτ (conjRel C)).symm : GKS K S →ₜ* GKS K S)
    (conjCoef C W hW i α) (conjCoef_continuous C W hW i α)
    (fun σ m => conjCoef_smul' C W hW i α hα σ m)

variable {v w : HeightOneSpectrum (𝓞 K)} (hw : trPlace C.κ v = w)

/-- **The twisted local coefficient map** `f_w = s_w • f` at `w = κ(v)`. Kind: definition. -/
def conjLocCoef : ResMod (locMap K S v) (MinS (Set.Subset.refl S) W i α) →ₗ[StageRing i]
    ResMod (locMap K S w) (MinS (Set.Subset.refl S) W i (charInv α)) where
  toFun m := (trLocS C.κ hw C.τ C.hτ S • conjCoef C W hW i α m :
    MinS (Set.Subset.refl S) W i (charInv α))
  map_add' a b := (congrArg (trLocS C.κ hw C.τ C.hτ S • ·) (map_add (conjCoef C W hW i α) a b)).trans
    (smul_add (trLocS C.κ hw C.τ C.hτ S) (conjCoef C W hW i α a) (conjCoef C W hW i α b))
  map_smul' c m := (congrArg (trLocS C.κ hw C.τ C.hτ S • ·) (map_smul (conjCoef C W hW i α) c m)).trans
    (smul_comm (trLocS C.κ hw C.τ C.hτ S) c (conjCoef C W hW i α m))

omit [IsOpenKer α] [W.IsElliptic] in
theorem conjLocCoef_apply (m : ResMod (locMap K S v) (MinS (Set.Subset.refl S) W i α)) :
    conjLocCoef C W hW i α hw m =
      (trLocS C.κ hw C.τ C.hτ S • conjCoef C W hW i α m : MinS (Set.Subset.refl S) W i (charInv α)) :=
  rfl

omit [IsOpenKer α] [W.IsElliptic] in
theorem conjLocCoef_continuous : Continuous (conjLocCoef C W hW i α hw) :=
  continuous_of_discreteTopology

omit [IsOpenKer α] in
include hα in
/-- **`f_w` is compatible with `G_{K_w} ≃ G_{K_v}` on the nose**: the inner defect is absorbed
by the twist (as `Q2.trLocCoef_smul`). PROVED. -/
theorem conjLocCoef_smul (y : Gloc K w)
    (m : ResMod (locMap K S v) (MinS (Set.Subset.refl S) W i α)) :
    conjLocCoef C W hW i α hw ((trGloc C.κ hw).symm y • m) = y • conjLocCoef C W hW i α hw m := by
  have key : ∀ m' : MinS (Set.Subset.refl S) W i α,
      trLocS C.κ hw C.τ C.hτ S • conjCoef C W hW i α (locMap K S v ((trGloc C.κ hw).symm y) • m') =
        locMap K S w y • (trLocS C.κ hw C.τ C.hτ S • conjCoef C W hW i α m') := fun m' => by
    rw [trLocMap C.κ hw C.τ C.hτ (conjRel C) y, conjCoef_smul' C W hW i α hα, smul_smul, smul_smul]
    congr 1
    group
  exact key m

/-- **The local cochain map** of the compatible pair `(ρ̄⁻¹ (·) ρ̄, f_w)`. Kind: definition. -/
def conjLoc :
    contCochains (StageRing i) (Gloc K v) (ResMod (locMap K S v) (MinS (Set.Subset.refl S) W i α)) ⟶
      contCochains (StageRing i) (Gloc K w)
        (ResMod (locMap K S w) (MinS (Set.Subset.refl S) W i (charInv α))) :=
  contCochainsMap ((trGloc C.κ hw).symm : Gloc K w →ₜ* Gloc K v) (conjLocCoef C W hW i α hw)
    (conjLocCoef_continuous C W hW i α hw) (conjLocCoef_smul C W hW i α hα hw)

/-- **The restriction square at `w`**, on the nose after conjugating by the inner defect
(as `Q2.trResSquare`). PROVED. -/
theorem conjResSquare :
    resCochains (k := StageRing i) (M := MinS (Set.Subset.refl S) W i α) (locMap K S v) ≫
        conjLoc C W hW i α hα hw =
      conjGlob C W hW i α hα ≫ (trConjMap (StageRing i) (MinS (Set.Subset.refl S) W i (charInv α))
        (trLocS C.κ hw C.τ C.hτ S) ≫ resCochains (k := StageRing i) (locMap K S w)) := by
  ext n c
  apply Subtype.ext
  funext y
  exact congrArg (fun z => trLocS C.κ hw C.τ C.hτ S • conjCoef C W hW i α
    (asFun (StageRing i) (GKS K S) (MinS (Set.Subset.refl S) W i α)
      ((contSubCx (StageRing i) (GKS K S) (MinS (Set.Subset.refl S) W i α)).el c :
        contCochain (StageRing i) (GKS K S) (MinS (Set.Subset.refl S) W i α) n) z))
    (funext fun l => trLocMap C.κ hw C.τ C.hτ (conjRel C) (y l))

end Coef

end ZInQ.Contrib.OneProof.Ms7Mx.SPW

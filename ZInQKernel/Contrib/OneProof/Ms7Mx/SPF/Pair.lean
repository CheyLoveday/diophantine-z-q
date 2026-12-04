import ZInQKernel.Contrib.OneProof.Ms7Mx.SPF.Dual
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.TruncIsotropyGenuine

/-!
# The Weil cup-product pairing of the orthogonal datum with `C_∅`

Manuscript `diophantine_zq.tex`: the coefficient pairing `M(α^{-1}) × M(α) → A(1)` from the Weil
pairing `e₂` (tex 2768–2772, 2794–2805); the retained duality, with the local cup products made
isotropic on the local conditions by Nekovář's homotopies (tex 3705–3711, 3821–3833).

* `hmu N s s'` (PROVED): `μ_{2^{s'}} ⊆ K_{S₀(s)}`, from the full two-power torsion;
* `tateD N s s'` (definition): the coefficient `A_{s'}(1)` over `G_{K,S₀(s)}`, a module over the
  stage ring through `A_{s'} ≃ Λ ⧸ stageIdeal s'` (scoped instances);
* **`betaD N s s'`** (definition): the coefficient pairing `M(α^{-1}) × M(α) → A_{s'}(1)`, the
  inflated Weil pairing (`orthInflPair` of `weilPairingM`), over the stage ring; `betaD_apply`
  (PROVED, `rfl`), `betaD_smul` (PROVED: Galois equivariance), `betaD_continuous` (PROVED);
* `condsE N s` (definition): `C_∅`'s presentation conditions (as in `cx0`);
* **`pairD N s I`** (definition): the Weil cup-product pair data of the orthogonal datum
  `selD N s` with `C_∅`'s datum, for Nekovář's isotropy homotopies `I` into the truncation `τ≥2`
  of the local complexes (Nekovář 6.2.1.3, 6.3.1): the tree's genuine pair data over `τ≥2`,
  `genuinePairDataT` of `betaD`. Its type is the start pairing's `Q` type with `DPp := selD N s`.
  (Isotropy into the full local complex is empty for the Kummer conditions above `2N`, whose
  degree-`0` term is all of `C⁰`; the truncated form is the text's.)

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPF

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion stageEquiv)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.OneProof.Ms7E9
open scoped PowerSeries.WithPiTopology Classical

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

/-- `μ_{2^{s'}} ⊆ K_{S₀(s)}`, from the full two-power torsion (PROVED). -/
theorem hmu (s s' : ℕ) : HasRootsOfUnity C.K (N.S₀ s) (2 ^ s') :=
  hasRootsOfUnity_of_fullTorsion C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) (2 ^ s')
    (HasFullTwoTorsion.full s')

/-- **The coefficient `A_{s'}(1)`** over `G_{K,S₀(s)}` (the inflation along `S₀(s) ⊆ S₀(s)`).
Kind: definition. -/
abbrev tateD (s s' : ℕ) : Type :=
  InflMod (Set.Subset.refl (N.S₀ s)) (Tate1 (S := N.S₀ s) (Acoef s') (hmu N s s'))

/-- `A_{s'}(1)` over the stage ring, through `stageEquiv`. Kind: definition. -/
scoped instance tateDModule (s s' : ℕ) : Module (StageRing s') (tateD N s s') :=
  Module.compHom _ (stageEquiv s').toRingHom

/-- The Galois action on `A_{s'}(1)` commutes with the stage ring. PROVED. -/
scoped instance tateDSMulComm (s s' : ℕ) :
    SMulCommClass (GKS C.K (N.S₀ s)) (StageRing s') (tateD N s s') :=
  ⟨fun g c m => smul_comm g (stageEquiv s' c) m⟩

/-- The stage ring acts continuously on `A_{s'}(1)` (discrete module). PROVED. -/
scoped instance tateDContinuousConstSMul (s s' : ℕ) :
    ContinuousConstSMul (StageRing s') (tateD N s s') :=
  ⟨fun _ => continuous_of_discreteTopology⟩

/-- **The coefficient pairing** `M(α^{-1}) × M(α) → A_{s'}(1)` over the stage ring (tex 2768–2772,
2794–2805): the inflated Weil pairing, with the dual module first. Kind: definition. -/
def betaD (s s' : ℕ) : famMD N s s' →ₗ[StageRing s'] famM0 N s s' →ₗ[StageRing s'] tateD N s s' :=
  LinearMap.mk₂ (StageRing s')
    (fun a b => orthInflPair (Set.Subset.refl (N.S₀ s)) (Acoef s')
      (weilPairingM ((Ecurve ℓ).baseChange C.K) (hmu N s s') (Acoef s') (N.alphaF s s')) b a)
    (fun a a' b => by simp only [map_add])
    (fun c a b => LinearMap.map_smul (orthInflPair (Set.Subset.refl (N.S₀ s)) (Acoef s')
      (weilPairingM ((Ecurve ℓ).baseChange C.K) (hmu N s s') (Acoef s') (N.alphaF s s')) b)
      (stageEquiv s' c) a)
    (fun a b b' => by simp only [map_add, LinearMap.add_apply])
    (fun c a b => (congrArg (fun f => f a) (LinearMap.map_smul (orthInflPair
      (Set.Subset.refl (N.S₀ s)) (Acoef s')
      (weilPairingM ((Ecurve ℓ).baseChange C.K) (hmu N s s') (Acoef s') (N.alphaF s s')))
      (stageEquiv s' c) b)).trans (LinearMap.smul_apply _ _ _))

/-- The coefficient pairing is the inflated Weil pairing. PROVED (`rfl`). -/
theorem betaD_apply (s s' : ℕ) (a : famMD N s s') (b : famM0 N s s') :
    betaD N s s' a b = orthInflPair (Set.Subset.refl (N.S₀ s)) (Acoef s')
      (weilPairingM ((Ecurve ℓ).baseChange C.K) (hmu N s s') (Acoef s') (N.alphaF s s')) b a :=
  rfl

/-- **The coefficient pairing is Galois equivariant** (PROVED: the Weil pairing is). -/
theorem betaD_smul (s s' : ℕ) (g : GKS C.K (N.S₀ s)) (a : famMD N s s') (b : famM0 N s s') :
    betaD N s s' (g • a) (g • b) = g • betaD N s s' a b := by
  let _ := acoefTop s'
  have _ := acoefTop_discrete s'
  rw [betaD_apply, betaD_apply]
  exact orthInflPair_smul (Set.Subset.refl (N.S₀ s)) (Acoef s') _
    (weilPairingM_smul ((Ecurve ℓ).baseChange C.K) (hmu N s s') (Acoef s') (N.alphaF s s')) g b a

/-- The coefficient pairing is continuous (discrete modules). PROVED. -/
theorem betaD_continuous (s s' : ℕ) :
    Continuous fun p : famMD N s s' × famM0 N s s' => betaD N s s' p.1 p.2 :=
  continuous_of_discreteTopology

/-- **`C_∅`'s presentation conditions** of the stage `s` (those of `cx0 N s`). Kind:
definition. -/
abbrev condsE (s : ℕ) :=
  presCondS C.K (N.S₀ s) (N.S₀ s) (StageRing s) (famM0 N s s) (famConds0 N s s) (placeE N s)
    (famXE N s s) (famEUE N s s) ∅

/-- **The Weil cup-product pair data** of the orthogonal datum with `C_∅`'s datum at the stage
`s` (tex 3705–3711, 3821–3833), for isotropy homotopies `I` on the local conditions: the tree's
genuine pair data of `betaD` over `τ≥2` (Nekovář's convention). Kind: definition. -/
def pairD (s : ℕ)
    (I : TruncIsotropyData (StageRing s) (GKS C.K (N.S₀ s)) (presGv C.K (N.S₀ s) (N.S₀ s) (placeE N s))
      (presLoc C.K (N.S₀ s) (N.S₀ s) (placeE N s)) (betaD N s s) (betaD_smul N s s)
      (betaD_continuous N s s) (presCondD N s) (condsE N s)) :
    SelPairData (selD N s)
      (suppDataS C.K (N.S₀ s) (N.S₀ s) (StageRing s) (famM0 N s s) (famConds0 N s s)
        (placeE N s) (famXE N s s) (famEUE N s s) ∅) :=
  genuinePairDataT (StageRing s) (GKS C.K (N.S₀ s)) (presGv C.K (N.S₀ s) (N.S₀ s) (placeE N s))
    (presLoc C.K (N.S₀ s) (N.S₀ s) (placeE N s)) (betaD N s s) (betaD_smul N s s)
    (betaD_continuous N s s) (presCondD N s) (condsE N s) I

end ZInQ.Contrib.OneProof.Ms7Mx.SPF

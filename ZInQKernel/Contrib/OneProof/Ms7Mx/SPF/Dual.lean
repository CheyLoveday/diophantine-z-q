import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Model

/-!
# The orthogonal Selmer datum of `C_∅` on the dual coefficient module

Manuscript `diophantine_zq.tex`: the dual twist `τ^*M ≃ M^*(1)`, `α^τ = α^{-1}`
(tex 2794–2805); the orthogonal local conditions, transported from the conjugate places
(tex 2810–2813, 3808–3810); the start pin's orthogonal complex `C_{U^⊥}` (tex 3705–3711,
3837–3848). At an address with no unused prime the complex is `C_∅` with the old local
conditions: Kummer at the places above `2N`, full at the other places of `S₀(s)`. Their
orthogonal complements under the Weil and local Tate pairings are Kummer for the dual twist at
the places above `2N` and zero at the others. These types are invariant under the conjugation
(it fixes the places above `2N` as a set), so the conditions at the conjugate places are
specified directly.

* `alphaD N s s'` (definition): the dual character `α^{-1}` of `χ_{h_x}(1 + t)^{ξ_s}`;
* `famMD N s s'` (definition): the dual coefficient module `M(α^{-1})`;
* `condKD N s s' v hP` (definition): the Kummer condition of the dual twist above `2N` (the
  same local twist `E^{h_x}`, PROVED equivariant from the local quadraticity of `α^{-1}`);
* `CondPair`, `condPair N s s' v` (data, definition): at a place, the orthogonal condition, the
  transported condition of `τ^*C_∅` and the inclusion of the first in the second (the identity
  above `2N`; zero in full elsewhere), compatible with the local cochains;
* `condD N s s' v` (definition): the orthogonal condition, Kummer for the dual twist above `2N`
  and zero elsewhere;
* `famCondsD N s s'` (definition): the orthogonal local conditions (strict at the zero ring);
* **`selD N s`** (definition): the orthogonal Selmer datum of the stage `s`, the genuine support
  datum over `S₀(s)` with no chain index, in the presentation form of `C_∅`'s datum.

Instances for the dual module are `scoped` (namespace `Ms7Mx.SPF`). Kinds: definitions and
PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPF

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom zeroGHom)
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage isLocallyQuadAt_stage)
open ZInQ.Contrib.OneProof.Ms7E9
open scoped PowerSeries.WithPiTopology Classical

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

/-- **The dual character** `α^{-1}` of `α = χ_{h_x}(1 + t)^{ξ_s}` at the precision `s'`
(tex 2794–2805). Kind: definition. -/
abbrev alphaD (s s' : ℕ) : GKS C.K (N.S₀ s) →* (Acoef s')ˣ :=
  charInv (N.alphaF s s')

/-- The dual character has open kernel (PROVED). -/
scoped instance alphaD_isOpenKer (s s' : ℕ) : IsOpenKer (alphaD N s s') :=
  isOpenKer_charInv _

/-- The dual coefficient module is a module over the stage ring. Kind: definition. -/
scoped instance mcoefDModule (s s' : ℕ) :
    Module (StageRing s') (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s'
      (alphaD N s s')) :=
  stageCompModule s' (alphaD N s s') _

/-- The Galois action commutes with the stage ring. PROVED. -/
scoped instance mcoefDSMulComm (s s' : ℕ) : SMulCommClass (GKS C.K (N.S₀ s)) (StageRing s')
    (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (alphaD N s s')) :=
  stageComp_smulCommClass s' (alphaD N s s') _

/-- The stage ring acts continuously (discrete module). PROVED. -/
scoped instance mcoefDContinuousConstSMul (s s' : ℕ) : ContinuousConstSMul (StageRing s')
    (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (alphaD N s s')) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

/-- **The dual coefficient modules** `M(α^{-1})` of the stage `s` at the precisions `s'`, over
`G_{K,S₀(s)}` (tex 2794–2805). Kind: definition. -/
abbrev famMD (s : ℕ) : ℕ → Type := fun s' =>
  MinS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) s' (alphaD N s s')

/-- **The Kummer condition of the dual twist** at a place above `2N`, at the precision `s' + 1`
(tex 2810–2813, 3808–3810): the Kummer condition of the local twist `E^{h_x}` in the dual module
(the Kummer embedding is equivariant because `α^{-1}` is locally the quadratic character there).
Kind: definition. -/
def condKD (s s' : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ) :
    CondAt C.K (N.S₀ s) (StageRing (s' + 1)) (famMD N s (s' + 1)) v :=
  letI := acoefTop (s' + 1)
  haveI := acoefTop_discrete (s' + 1)
  haveI := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ne_zero_of_sqrt (N.sh s) (N.hs s) (N.hs0 s)) v.1
  kummerAt v _ (2 ^ (s' + 1))
    (kummerIotaS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh s)
      (N.hs s) (N.hs0 s) (alphaD N s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v)
    (kummerIotaS_smul (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1)
      (N.sh s) (N.hs s) (N.hs0 s) (alphaD N s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v
      (isLocallyQuadAt_charInv (isLocallyQuadAt_stage (s' + 1) (N.sh s) (N.hs s) (N.hs0 s)
        (N.ξ s) (N.ψf s (s' + 1)) (N.hΨ s (s' + 1)) v.1 hP)))

/-- **The orthogonal and the transported condition at a place, with the inclusion** (data): the
orthogonal condition `cD` (tex 2810–2813), the transported condition `cT` of `τ^*C_∅`
(tex 3808–3810), and the inclusion `f : cD → cT` over the local cochains (tex 3837–3848). Kind:
definition (data). -/
structure CondPair (s s' : ℕ) (v : Places C.K (N.S₀ s)) : Type 1 where
  /-- the orthogonal condition -/
  cD : CondAt C.K (N.S₀ s) (StageRing (s' + 1)) (famMD N s (s' + 1)) v
  /-- the transported condition -/
  cT : CondAt C.K (N.S₀ s) (StageRing (s' + 1)) (famMD N s (s' + 1)) v
  /-- the inclusion of the orthogonal condition in the transported one -/
  f : GHom cD.U cT.U
  /-- it commutes with the maps to the local cochains -/
  hf : ∀ (i : ℤ) (u : ↑(cD.U.X i)), (cT.i.f i i rfl) ((f.f i i rfl) u) = (cD.i.f i i rfl) u

/-- **The conditions at a place**: above `2N` the Kummer condition of the dual twist on both
sides, with the identity; elsewhere zero (orthogonal) in full (transported). Kind:
definition. -/
def condPair (s s' : ℕ) (v : Places C.K (N.S₀ s)) : CondPair N s s' v :=
  if hP : v.1 ∈ placesTwoN C.K ℓ then
    ⟨condKD N s s' v hP, condKD N s s' v hP, idGHom _, fun _ _ => rfl⟩
  else
    ⟨zeroAt C.K (N.S₀ s) (StageRing (s' + 1)) (famMD N s (s' + 1)) v,
      fullAt C.K (N.S₀ s) (StageRing (s' + 1)) (famMD N s (s' + 1)) v, zeroGHom _ _,
      fun _ _ => rfl⟩

/-- **The orthogonal condition at a place** of `S₀(s)` at the precision `s' + 1` (tex 2810–2813,
3808–3810): above `2N` the Kummer condition of the dual twist, zero at the other places (the
orthogonal complement of the full condition). Kind: definition. -/
abbrev condD (s s' : ℕ) (v : Places C.K (N.S₀ s)) :
    CondAt C.K (N.S₀ s) (StageRing (s' + 1)) (famMD N s (s' + 1)) v :=
  (condPair N s s' v).cD

/-- **The orthogonal local conditions** of the stage `s` at the precisions `s'`: the conditions
`condD` at the positive precisions, strict at the zero ring. Kind: definition. -/
def famCondsD (s : ℕ) : (s' : ℕ) → LocalConditions (StageRing s') (GKS C.K (N.S₀ s))
    (fun v : Places C.K (N.S₀ s) => Gloc C.K v.1)
    (fun v => locMap C.K (N.S₀ s) v.1) (famMD N s s')
  | 0 => strictConditions (StageRing 0) (GKS C.K (N.S₀ s))
      (fun v : Places C.K (N.S₀ s) => Gloc C.K v.1)
      (fun v => locMap C.K (N.S₀ s) v.1) (famMD N s 0)
  | s' + 1 => ofCondAt C.K (N.S₀ s) (StageRing (s' + 1)) (famMD N s (s' + 1)) (condD N s s')

/-- The (absent) chain representations of the dual datum. Kind: definition. -/
def famXD (s s' : ℕ) : (j : Empty × Bool) →
    TopRep.{0} (StageRing s') (GUr C.K (placeE N s j).1) := fun j => j.1.elim

/-- The (absent) chain splits of the dual datum. Kind: definition. -/
def famEUD (s s' : ℕ) (j : Empty × Bool) :
    SplitInclusion (genuineUq C.K (N.S₀ s) (StageRing s') (placeE N s j) (famXD N s s' j))
      (genuineLq C.K (N.S₀ s) (StageRing s') (famMD N s s') (placeE N s j)) :=
  j.1.elim

/-- **The orthogonal presentation conditions** of the stage `s`: the orthogonal conditions in the
presentation form of `C_∅`'s datum (no chain index). Kind: definition. -/
abbrev presCondD (s : ℕ) :=
  presCondS C.K (N.S₀ s) (N.S₀ s) (StageRing s) (famMD N s s) (famCondsD N s s) (placeE N s)
    (famXD N s s) (famEUD N s s) ∅

/-- **The orthogonal Selmer datum** `C_{∅^⊥}(M(α^{-1}))` of the stage `s` (tex 3705–3711,
3837–3848): the genuine support datum over `S₀(s)` of the dual module with the orthogonal local
conditions, in the presentation form of `C_∅`'s datum. Kind: definition. -/
abbrev selD (s : ℕ) : SelData (StageRing s) :=
  suppDataS C.K (N.S₀ s) (N.S₀ s) (StageRing s) (famMD N s s) (famCondsD N s s) (placeE N s)
    (famXD N s s) (famEUD N s s) ∅

end ZInQ.Contrib.OneProof.Ms7Mx.SPF

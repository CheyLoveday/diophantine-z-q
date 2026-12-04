import ZInQKernel.Contrib.OneProof.Ms7Mx.SPF.Pair

/-!
# The conjugate datum `τ^*C_∅`, the comparison `j`, and the stage pin

Manuscript `diophantine_zq.tex`: `τ^*C_U(M) = C_{τU}(M(α^τ))` with the conditions transported
from the conjugate places (tex 2794–2813, 3808–3810); at an address with no unused prime this is
`C_∅` on the dual module `M(α^{-1})` (Kummer for the dual twist above `2N`, full at the other
places: the condition types are invariant under the conjugation). The comparison
`j : C_{U^⊥} → τ^*C_U` (tex 3837–3848) is induced by the inclusions of the orthogonal conditions in
the transported ones (equal above `2N`, zero in full elsewhere); that it is an integral homotopy
equivalence over `S` is a property of the retained limit (tex 3757–3762), not of a finite stage.
The global trace (tex 3820–3831, 3980–3981) is integral and induces an isomorphism on `H³`.

* `condT`, `famCondsT`, `presCondT` (definitions): the transported conditions on `M(α^{-1})`;
* **`selT N s`** (definition): the conjugate datum `τ^*C_∅` of the stage `s`;
* `presHomDT N s` (definition) with `presHomDT_compat` (PROVED): the inclusions of the
  orthogonal presentation conditions in the transported ones;
* **`jD N s`** (definition): the comparison `C_{∅^⊥} → τ^*C_∅` at the stage `s`, the tree's
  `condMap` of these inclusions;
* **`StagePin N s`** (data): the stage objects of the start pin: Nekovář's isotropy homotopies
  `I` (fixing the Weil cup-product pair data `pairD N s I`) and a global trace `tr` on the cone,
  closed and inducing an isomorphism on `H³` (`InducesIsoH3`).

Kinds: definitions, data and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPF

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion stageEquiv)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom zeroGHom)
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.OneProof.Ms7E9
open scoped PowerSeries.WithPiTopology Classical

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

/-- **The transported condition at a place** of `S₀(s)` at the precision `s' + 1`
(tex 2810–2813, 3808–3810): above `2N` the Kummer condition of the dual twist (as `condD`), full
at the other places. Kind: definition. -/
abbrev condT (s s' : ℕ) (v : Places C.K (N.S₀ s)) :
    CondAt C.K (N.S₀ s) (StageRing (s' + 1)) (famMD N s (s' + 1)) v :=
  (condPair N s s' v).cT

/-- **The transported local conditions** of the stage `s` at the precisions `s'` (full at the
zero ring, as `famConds0`). Kind: definition. -/
def famCondsT (s : ℕ) : (s' : ℕ) → LocalConditions (StageRing s') (GKS C.K (N.S₀ s))
    (fun v : Places C.K (N.S₀ s) => Gloc C.K v.1)
    (fun v => locMap C.K (N.S₀ s) v.1) (famMD N s s')
  | 0 => relaxedConditions (StageRing 0) (GKS C.K (N.S₀ s))
      (fun v : Places C.K (N.S₀ s) => Gloc C.K v.1)
      (fun v => locMap C.K (N.S₀ s) v.1) (famMD N s 0)
  | s' + 1 => ofCondAt C.K (N.S₀ s) (StageRing (s' + 1)) (famMD N s (s' + 1)) (condT N s s')

/-- **The transported presentation conditions** of the stage `s` (no chain index). Kind:
definition. -/
abbrev presCondT (s : ℕ) :=
  presCondS C.K (N.S₀ s) (N.S₀ s) (StageRing s) (famMD N s s) (famCondsT N s s) (placeE N s)
    (famXD N s s) (famEUD N s s) ∅

/-- **The conjugate datum** `τ^*C_∅ = C_∅(M(α^{-1}))` of the stage `s` (tex 2794–2813,
3837–3848). Kind: definition. -/
abbrev selT (s : ℕ) : SelData (StageRing s) :=
  suppDataS C.K (N.S₀ s) (N.S₀ s) (StageRing s) (famMD N s s) (famCondsT N s s) (placeE N s)
    (famXD N s s) (famEUD N s s) ∅

/-- **The inclusions of the orthogonal presentation conditions in the transported ones** at every
stage (zero into full at the zero ring; the chain index is empty). Kind: definition. -/
def presHomDT : (s : ℕ) → ∀ v, GHom ((presCondD N s).U v) ((presCondT N s).U v)
  | 0, Sum.inl _ => zeroGHom _ _
  | s' + 1, Sum.inl v => (condPair N (s' + 1) s' v).f
  | _, Sum.inr j => j.1.elim

/-- The inclusions commute with the maps to the local cochains (PROVED). -/
theorem presHomDT_compat : (s : ℕ) →
    ∀ (v) (i : ℤ) (u : ↑(((presCondD N s).U v).X i)),
      (((presCondT N s).i v).f i i rfl) (((presHomDT N s v).f i i rfl) u) =
        (((presCondD N s).i v).f i i rfl) u
  | 0, Sum.inl _ => fun _ _ => rfl
  | s' + 1, Sum.inl v => (condPair N (s' + 1) s' v).hf
  | _, Sum.inr j => j.1.elim

/-- **The comparison** `j : C_{∅^⊥} → τ^*C_∅` at the stage `s` (tex 3837–3848): the map of
Selmer complexes induced by the inclusions of the local conditions (the identity on the global and
the local cochains). Kind: definition. -/
def jD (s : ℕ) : GHom (selCx (selD N s)) (selCx (selT N s)) :=
  condMap (presCondD N s) (presCondT N s) (presHomDT N s) (presHomDT_compat N s)

end ZInQ.Contrib.OneProof.Ms7Mx.SPF

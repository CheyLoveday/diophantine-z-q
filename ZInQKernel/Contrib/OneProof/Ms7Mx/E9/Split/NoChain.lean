import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Split.TameSplit
import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Tie
import ZInQKernel.Contrib.OneProof.Ms2Retained.FamLocal

/-!
# The split local model at the new place of a no-chain stage

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-derivative-switch` (tex 4834–4933): at the new
place `v` of the stage `s` (above an inert prime outside `S₀(s)` and the earlier derivative
places, tex 4888, 5108–5109), the comparison `L_v → C^•_cont(G_{K_v}, M_s)` of the split local
model with the actual local cochains, inducing isomorphisms on cohomology (tex 4857–4863), for the
padless derivative Selmer complexes of the no-chain presentation (`Ms7E9.splitAt0`,
`Ms7E9.SplitLocalModelAt0`).

The local hypotheses at the new place are named in `SplitPlaceInputs`: `v ∤ 2`, the local Galois
group `G_{K_v}` acts trivially on the stage module `M_s`, and the residue cardinality `q_v` acts
on `M_s` as `1`. They are the text's conditions on the chosen derivative prime `ℓ` (inert in `K`,
`v` the place above it, `q_v = ℓ²`): derivative primes are good inert primes outside all current
supports (tex 2722); the coefficient module is unramified at a new good inert derivative prime
(tex 3490–3495); every new derivative prime has `ρ_T(Fr_ℓ) ≡ ρ_T(τ) (mod 2^{a+1})` (tex 2868–2870),
so `Fr_v = Fr_ℓ²` acts on `T` as `τ² = 1` at the retained precision, while the characters of
`Gal(H_f/K)` are trivial on `G_{K_v}` (the Artin symbol of the rational ideal `(ℓ)`); the
retained congruences give `ℓ = −1`, so `q_v = ℓ² = 1` (tex 5028–5031); the split local model has
zero differential at the retained precision (tex 4856–4862); finite Chebotarev realizes the
choice by a new inert prime (tex 5108–5110). These fields are discharged where `v` is chosen.

* `SplitPlaceInputs N s V v` (definition): those hypotheses;
* **`exists_splitLocalModelAt0`** (PROVED from `LocalCohomTrivialQ1`):
  a comparison `iL` with `SplitLocalModelAt0 N s V v iL`;
* `splitIL`, `splitIL_spec` (definition, PROVED): the chosen comparison and its property;
* `splitPlaceInputs_zero`, `splitPlaceInputs_eleven` (PROVED): at the precision `0` the
  hypotheses reduce to `v ∤ 2`, in particular at `ℓ = 11`;
* **`StageDataAt0.ofSplit`**, **`StageDataAt0.ofSplitEmpty`** (definitions): the stage data of
  a no-chain switch with the chosen comparisons in the fields `iL` and `hloc`, from the remaining
  fields (`hv`, `hinert`, `iLV` and the tie, stated for the chosen comparisons).

Kinds: definitions and PROVED (from `LocalCohomTrivialQ1`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open NumberField IsDedekindDomain TauCeti ValuativeRel
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Local
open ZInQ.Contrib.OneProof.Ms2Switches (IsInertPlace SwData)
open ZInQ.Contrib.OneProof.Ms7E9
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ)

section Local

variable (s : ℕ) (V : Finset (HeightOneSpectrum (𝓞 C.K))) (v : HeightOneSpectrum (𝓞 C.K))

/-- **The local hypotheses at the new place** (tex 2722, 2868–2870, 3490–3495, 4856–4862,
5028–5031, 5108–5110): `v ∤ 2`, the local Galois group at `v` acts trivially on the stage module
`M_s` (`ρ_T(Fr_ℓ) ≡ ρ_T(τ)` and `v` unramified in `M_s`), and the residue cardinality of `K_v`
acts on `M_s` as `1` (`ℓ = −1` at the retained precision). Kind: definition (the text's
conditions on the chosen derivative prime, discharged where it is chosen). -/
structure SplitPlaceInputs : Prop where
  /-- `v` does not lie above `2`. -/
  two_not_mem : (2 : 𝓞 C.K) ∉ v.asIdeal
  /-- The local Galois group at `v` acts trivially on `M_s`. -/
  triv : ∀ (g : Gv0' N s V v none) (m : famM0' N s V v s), loc0' N s V v none g • m = m
  /-- The residue cardinality of `K_v` acts on `M_s` as `1`. -/
  card : ∀ m : famM0' N s V v s, (Nat.card 𝓀[v.adicCompletion C.K] : StageRing s) • m = m

/-- **The split local model at the new place** (tex 4857–4863): under the local hypotheses,
there is a comparison `iL : L_v → C^•_cont(G_{K_v}, M_s)` inducing isomorphisms on cohomology.
Kind: PROVED (from `LocalCohomTrivialQ1`). -/
theorem exists_splitLocalModelAt0 (hL : LocalCohomTrivialQ1)
    (hin : SplitPlaceInputs N s V v) :
    ∃ iL : GHom (splitAt0 N s V v)
      (localCx (StageRing s) (GKS C.K (supp0' N s V v)) (Gv0' N s V v) (loc0' N s V v)
        (famM0' N s V v s) none), SplitLocalModelAt0 N s V v iL :=
  exists_splitTame (w := primeOpt0 N s V v none) (loc0' N s V v none) (famM0' N s V v s) hL
    hin.two_not_mem hin.triv hin.card s (ZInQ.Contrib.OneProof.Ms2Retained.stageRing_two_pow s)

/-- **The chosen comparison at the new place.** Kind: definition. -/
def splitIL (hL : LocalCohomTrivialQ1) (hin : SplitPlaceInputs N s V v) :
    GHom (splitAt0 N s V v)
      (localCx (StageRing s) (GKS C.K (supp0' N s V v)) (Gv0' N s V v) (loc0' N s V v)
        (famM0' N s V v s) none) :=
  Classical.choose (exists_splitLocalModelAt0 N s V v hL hin)

/-- The chosen comparison is a split local model. Kind: PROVED. -/
theorem splitIL_spec (hL : LocalCohomTrivialQ1)
    (hin : SplitPlaceInputs N s V v) : SplitLocalModelAt0 N s V v (splitIL N s V v hL hin) :=
  Classical.choose_spec (exists_splitLocalModelAt0 N s V v hL hin)

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
/-- **Satisfiability at the precision `0`**: at `s = 0` the stage ring is zero, so the stage
module is trivial and the local hypotheses reduce to `v ∤ 2`. Kind: PROVED. -/
theorem splitPlaceInputs_zero (V : Finset (HeightOneSpectrum (𝓞 C.K)))
    (v : HeightOneSpectrum (𝓞 C.K)) (h2 : (2 : 𝓞 C.K) ∉ v.asIdeal) :
    SplitPlaceInputs N 0 V v := by
  have : Subsingleton (StageRing 0) := subsingleton_of_zero_eq_one
    ((pow_zero (2 : StageRing 0)).symm.trans
      (ZInQ.Contrib.OneProof.Ms2Retained.stageRing_two_pow 0)).symm
  have : Subsingleton (famM0' N 0 V v 0) := Module.subsingleton (StageRing 0) _
  exact ⟨h2, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

/-- **The local hypotheses are satisfiable at `ℓ = 11`** (at the precision `0`, at any place not
above `2`). Kind: PROVED. -/
theorem splitPlaceInputs_eleven [(ZInQ.Contrib.CloudB3RC53.Ecurve 11).IsElliptic]
    {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve 11)} {D : RCData 11} {F : Family}
    {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K 11 F.Q} (N : NoChainPres C D F x Ψ)
    (V : Finset (HeightOneSpectrum (𝓞 C.K))) (v : HeightOneSpectrum (𝓞 C.K))
    (h2 : (2 : 𝓞 C.K) ∉ v.asIdeal) : SplitPlaceInputs N 0 V v :=
  splitPlaceInputs_zero N V v h2

end Local

section Stage

variable [∀ s, DecidableEq (Places C.K (N.S₀ s))]

/-- **The stage data of a no-chain switch with the chosen split-model comparisons**
(tex 4391–4399, 4808–4830, 5108–5112): the fields `iL` and `hloc` are the chosen comparisons and
their property (at every stage), from the local hypotheses at the new places; the tie is stated
for those comparisons. Kind: definition. -/
def StageDataAt0.ofSplit (hL : LocalCohomTrivialQ1)
    (U : Ultrafilter ℕ) {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3) (V : ℕ → Finset (HeightOneSpectrum (𝓞 C.K)))
    (v : ℕ → HeightOneSpectrum (𝓞 C.K))
    (hv : ∀ s, v s ∉ N.S₀ s ∪ (V s : Set (HeightOneSpectrum (𝓞 C.K))))
    (hinert : ∀ s, IsInertPlace (v s)) (iLV : ∀ s, EarlierComparisons0 N s (V s) (v s))
    (hin : ∀ s, SplitPlaceInputs N s (V s) (v s))
    (tie : ∀ᶠ s in (U : Filter ℕ),
      StageTie0 N s (V s) (v s) (iLV s) (splitIL N s (V s) (v s) hL (hin s)) (Dst s)) :
    StageDataAt0 N U U Dst where
  hUeq := rfl
  V := V
  v := v
  hv := hv
  hinert := hinert
  iLV := iLV
  iL := fun s => splitIL N s (V s) (v s) hL (hin s)
  hloc := Filter.Eventually.of_forall fun s => splitIL_spec N s (V s) (v s) hL (hin s)
  tie := tie

/-- **The stage data with no earlier derivative places and the chosen comparisons**
(tex 4391–4399, 5108–5112): `StageDataAt0.ofEmpty` with the fields `iL`, `hloc` filled by the
chosen split-model comparisons. Kind: definition. -/
def StageDataAt0.ofSplitEmpty (hL : LocalCohomTrivialQ1)
    (U : Ultrafilter ℕ) {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3) (v : ℕ → HeightOneSpectrum (𝓞 C.K))
    (hv : ∀ s, v s ∉ N.S₀ s) (hinert : ∀ s, IsInertPlace (v s))
    (hin : ∀ s, SplitPlaceInputs N s ∅ (v s))
    (tie : ∀ᶠ s in (U : Filter ℕ),
      StageTie0 N s ∅ (v s) (fun w => absurd w.2 (Finset.notMem_empty _))
        (splitIL N s ∅ (v s) hL (hin s)) (Dst s)) :
    StageDataAt0 N U U Dst :=
  StageDataAt0.ofEmpty N U Dst v hv hinert (fun s => splitIL N s ∅ (v s) hL (hin s))
    (Filter.Eventually.of_forall fun s => splitIL_spec N s ∅ (v s) hL (hin s)) tie

end Stage

end ZInQ.Contrib.OneProof.Ms7Mx.E9

import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Pres

/-!
# The padless derivative Selmer complexes of a no-chain stage

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-derivative-switch` (tex 4834–4933), on the stage
complexes of Section `sec:arithmetic` (tex 2720–2760) and Lemma `ex:arith-common-coordinate`
(tex 4142–4194; tex 4150: when `U_x = ∅` there is no chain), at a finite coefficient stage `A_s`
(tex 4385–4451).

The staged derivative Selmer complexes of the tree are typed over a staged presentation, whose
support `S s = S₀ s ∪ range pl` carries two pad places even when `U_x = ∅`. Here the same
constructions are made over the no-chain presentation `N : NoChainPres C D F x Ψ`, whose support at
the stage `s` is the text's `S₀(s)` itself, with the empty index `Empty` of chain places
(`placeE N s`). For a place `v` of `K` outside `S₀(s)` (the place above the new inert prime of the
stage) and the finite set `V` of places of the earlier derivative primes, the enlarged support is
`S' = S₀(s) ∪ V ∪ {v}` (tex 4469, 4810–4816, 5141–5143):

* `supp0' N s V v`, `newPl0`, `place0'`, `famM0'`, `famConds0'`, `famX0'`, `famEU0'`: the support,
  the new place, the (empty family of) chain places, the coefficient modules `M_s` inflated from
  `G_{K,S₀(s)}` to `G_{K,S'}`, the old conditions, the unramified representations and their genuine
  splits over `S'`;
* `presCond0' N s V v T`: the local conditions of the chain support `T` (only `T = ∅`) over `S'`;
* `Idx0`, `primeOpt0`, `Gv0'`, `loc0'`: the places `Option ((Places K S₀ ⊕ (Empty × Bool)) ⊕ V)`,
  the new place at `none`;
* `splitAt0`, `SplitLocalModelAt0`, `EarlierComparisons0`: the split local model at the new place,
  its comparison with the actual local cochains, and those of the earlier derivative places;
* `baseU0`, `baseI0`, `baseCond0`: the conditions before the new place;
* **`derivSelStr0`**, **`derivSelF0`**, **`derivSelS0`**, **`derivSelRel0`**: the Selmer data
  with the derivative condition `U_X` at `v`;
* **`derivSel0_strF_shortExact`**, **`derivSel0_strS_shortExact`** (PROVED): the cone triangles
  `C_str → C_F → F[-1]`, `C_str → C_S → S[-1]` (tex 4877–4882).

Every definition has the body of its chain-case counterpart, with the support `S₀(s)` in place of
the staged support and the empty chain index.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E9

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (SplitInclusion)
open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage stageCondsK stageIsoA)
open ZInQ.Contrib.OneProof.Ms2Switches
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ) (s : ℕ) (V : Finset (HeightOneSpectrum (𝓞 C.K)))
  (v : HeightOneSpectrum (𝓞 C.K))

/-- **The support enlarged by the derivative places** `S' = S₀(s) ∪ V ∪ {v}` (tex 4469,
4810–4816), no pad. Kind: definition. -/
abbrev supp0' : Set (HeightOneSpectrum (𝓞 C.K)) := N.S₀ s ∪ ((V : Set _) ∪ {v})

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
theorem hS₀0' : N.S₀ s ⊆ supp0' N s V v := fun _ h => Or.inl h

/-- The new place as a place of `S'`. Kind: definition. -/
abbrev newPl0 : Places C.K (supp0' N s V v) := ⟨v, Or.inr (Or.inr rfl)⟩

/-- The chain places as places of `S'` (empty index). Kind: definition. -/
abbrev place0' (j : Empty × Bool) : Places C.K (supp0' N s V v) :=
  ⟨(placeE N s j).1, Or.inl (placeE N s j).2⟩

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
theorem hwp0' (j : Empty × Bool) : (place0' N s V v j).1 ∉ N.S₀ s := hwE N s j

/-- **The coefficient modules over `S'`**: `M_s` inflated from `G_{K, S₀(s)}` to `G_{K, S'}`
(tex 2724–2727). Kind: definition. -/
abbrev famM0' : ℕ → Type := fun s' =>
  MinS (hS₀0' N s V v) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s' (N.alphaF s s')

instance famM0'_free (s' : ℕ) : Module.Free (StageRing s') (famM0' N s V v s') :=
  inferInstanceAs (Module.Free (StageRing s')
    (Mcoef C.K (N.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s' (N.alphaF s s')))

instance famM0'_finite (s' : ℕ) : Finite (famM0' N s V v s') :=
  inferInstanceAs (Finite
    (Mcoef C.K (N.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s' (N.alphaF s s')))

/-- **The old local conditions over `S'`** (tex 2743–2760): as `famConds0`, with `S'`.
Kind: definition. -/
def famConds0' : (s' : ℕ) → LocalConditions (StageRing s') (GKS C.K (supp0' N s V v))
    (fun w : Places C.K (N.S₀ s) => Gloc C.K w.1) (fun w => locMap C.K (supp0' N s V v) w.1)
    (famM0' N s V v s')
  | 0 => relaxedConditions (StageRing 0) (GKS C.K (supp0' N s V v))
      (fun w : Places C.K (N.S₀ s) => Gloc C.K w.1) (fun w => locMap C.K (supp0' N s V v) w.1)
      (famM0' N s V v 0)
  | s' + 1 =>
    letI := acoefTop (s' + 1)
    haveI := acoefTop_discrete (s' + 1)
    letI := stageIsoA (s' + 1)
    stageCondsK (hS₀0' N s V v) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) (s' + 1)
      (N.sh s) (N.hs s) (N.hs0 s) (HasFullTwoTorsion.full (s' + 1)) (N.ξ s) (N.ψf s (s' + 1))
      (placesTwoN C.K ℓ) (N.hΨ s (s' + 1)) (StageRing (s' + 1))

/-- **The unramified representations at the chain places over `S'`** (tex 3470–3498; empty
index). Kind: definition. -/
abbrev famX0' (s' : ℕ) :
    (j : Empty × Bool) → TopRep.{0} (StageRing s') (GUr C.K (place0' N s V v j).1) :=
  urChainRep (place0' N s V v) (hwp0' N s V v)
    (Mcoef C.K (N.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s' (N.alphaF s s'))

instance famX0'_continuousSMul (s' : ℕ) (j : Empty × Bool) :
    ContinuousSMul (GUr C.K (place0' N s V v j).1) (famX0' N s V v s' j).V :=
  urRep_continuousSMul (StageRing s')
    (Mcoef C.K (N.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s' (N.alphaF s s'))
    (newPlace (place0' N s V v j) (hwp0' N s V v j))

instance famX0'_free (s' : ℕ) (j : Empty × Bool) :
    Module.Free (StageRing s') (famX0' N s V v s' j).V :=
  inferInstanceAs (Module.Free (StageRing s')
    (Mcoef C.K (N.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s' (N.alphaF s s')))

/-- The genuine splits over `S'` exist (tex 3470–3487; `exists_genuineSplitsS`). Kind: PROVED. -/
theorem famEU0'_exists (s' : ℕ) :
    ∃ EU : ∀ j, SplitInclusion
        (genuineUq C.K (supp0' N s V v) (StageRing s') (place0' N s V v j) (famX0' N s V v s' j))
        (genuineLq C.K (supp0' N s V v) (StageRing s') (famM0' N s V v s') (place0' N s V v j)),
      ∀ j, (EU j).i = genuineιq C.K (supp0' N s V v) (StageRing s') (famM0' N s V v s')
        (place0' N s V v j) (famX0' N s V v s' j)
        (urId (hS₀0' N s V v) (StageRing s')
          (Mcoef C.K (N.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s'
            (N.alphaF s s'))
          (newPlace (place0' N s V v j) (hwp0' N s V v j)))
        (urId_compat (hS₀0' N s V v) (StageRing s')
          (Mcoef C.K (N.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s'
            (N.alphaF s s'))
          (place0' N s V v j) (hwp0' N s V v j)) :=
  exists_genuineSplitsS C.K (supp0' N s V v) (StageRing s') (famM0' N s V v s') (place0' N s V v)
    (famX0' N s V v s') _ _
    (fun j => (urId_bijective (StageRing s') _ (hS₀0' N s V v)
      (newPlace (place0' N s V v j) (hwp0' N s V v j))).1)

/-- **The genuine splits over `S'`.** Kind: definition. -/
def famEU0' (s' : ℕ) (j : Empty × Bool) :
    SplitInclusion
      (genuineUq C.K (supp0' N s V v) (StageRing s') (place0' N s V v j) (famX0' N s V v s' j))
      (genuineLq C.K (supp0' N s V v) (StageRing s') (famM0' N s V v s') (place0' N s V v j)) :=
  Classical.choose (famEU0'_exists N s V v s') j

/-- The genuine splits over `S'` have the genuine inclusions. Kind: PROVED. -/
theorem famEU0'_i (s' : ℕ) (j : Empty × Bool) :
    (famEU0' N s V v s' j).i = genuineιq C.K (supp0' N s V v) (StageRing s') (famM0' N s V v s')
        (place0' N s V v j) (famX0' N s V v s' j)
        (urId (hS₀0' N s V v) (StageRing s')
          (Mcoef C.K (N.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s'
            (N.alphaF s s'))
          (newPlace (place0' N s V v j) (hwp0' N s V v j)))
        (urId_compat (hS₀0' N s V v) (StageRing s')
          (Mcoef C.K (N.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s'
            (N.alphaF s s'))
          (place0' N s V v j) (hwp0' N s V v j)) :=
  Classical.choose_spec (famEU0'_exists N s V v s') j

variable [DecidableEq (Places C.K (N.S₀ s))]

/-- **The local conditions of the chain support `T` over `S'`** at the precision `s` (the
tree's `presCondS`; only `T = ∅`). Kind: definition. -/
abbrev presCond0' (T : Finset Empty) :
    LocalConditions (StageRing s) (GKS C.K (supp0' N s V v))
      (presGv C.K (N.S₀ s) (supp0' N s V v) (place0' N s V v))
      (presLoc C.K (N.S₀ s) (supp0' N s V v) (place0' N s V v)) (famM0' N s V v s) :=
  presCondS C.K (N.S₀ s) (supp0' N s V v) (StageRing s) (famM0' N s V v s) (famConds0' N s V v s)
    (place0' N s V v) (famX0' N s V v s) (famEU0' N s V v s) T

/-- The places of the derivative configuration: old places (and the empty family of chain places),
earlier derivative places, and the new place at `none`. Kind: definition. -/
abbrev Idx0 : Type := Option ((Places C.K (N.S₀ s) ⊕ (Empty × Bool)) ⊕ ↥V)

/-- The primes of the places. Kind: definition. -/
def primeOpt0 : Idx0 N s V → HeightOneSpectrum (𝓞 C.K)
  | none => v
  | some (.inl w) => presPrime C.K (N.S₀ s) (supp0' N s V v) (place0' N s V v) w
  | some (.inr w) => w.1

/-- The local Galois groups. Kind: definition. -/
abbrev Gv0' (o : Idx0 N s V) : Type := Gloc C.K (primeOpt0 N s V v o)

/-- The localization maps. Kind: definition. -/
abbrev loc0' (o : Idx0 N s V) : Gv0' N s V v o →ₜ* GKS C.K (supp0' N s V v) :=
  locMap C.K (supp0' N s V v) (primeOpt0 N s V v o)

/-- **The split local model at the new place** `L_v = D⁰ ⊕ (F ⊕ S)[-1] ⊕ D²[-2]` with
`D⁰ = F = S = D² = M_s` (tex 4858–4863). Kind: definition. -/
abbrev splitAt0 : GCx (StageRing s) :=
  splitL (StageRing s) (famM0' N s V v s) (famM0' N s V v s) (famM0' N s V v s)
    (famM0' N s V v s)

/-- **The comparison of the split local model with the actual local cochains at the new place**
(tex 4857–4862): a chain map `L_v → C^•_cont(G_{K_v}, M_s)` inducing isomorphisms on cohomology.
Kind: definition (statement; the local input at a new inert prime). -/
def SplitLocalModelAt0 (iL : GHom (splitAt0 N s V v)
    (localCx (StageRing s) (GKS C.K (supp0' N s V v)) (Gv0' N s V v) (loc0' N s V v)
      (famM0' N s V v s) none)) : Prop :=
  QuasiIso (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC iL)

/-- The earlier derivative places' split-model comparisons (each to its own local cochains).
Kind: definition (type). -/
abbrev EarlierComparisons0 : Type :=
  ∀ w : ↥V, GHom (splitAt0 N s V v)
    (localCx (StageRing s) (GKS C.K (supp0' N s V v)) (fun o => Gv0' N s V v (some o))
      (fun o => loc0' N s V v (some o)) (famM0' N s V v s) (.inr w))

/-- The local condition complexes of `baseCond0`. Kind: definition. -/
def baseU0 (T : Finset Empty) : (Places C.K (N.S₀ s) ⊕ (Empty × Bool)) ⊕ ↥V → GCx (StageRing s)
  | .inl w => (presCond0' N s V v T).U w
  | .inr _ => condS (StageRing s) (famM0' N s V v s) (famM0' N s V v s)

/-- The local condition maps of `baseCond0`. Kind: definition. -/
def baseI0 (T : Finset Empty) (iLV : EarlierComparisons0 N s V v) :
    ∀ o, GHom (baseU0 N s V v T o)
      (localCx (StageRing s) (GKS C.K (supp0' N s V v)) (fun o => Gv0' N s V v (some o))
        (fun o => loc0' N s V v (some o)) (famM0' N s V v s) o)
  | .inl w => (presCond0' N s V v T).i w
  | .inr w => ghomComp inclS (iLV w)

/-- **The conditions of the configuration before the new place**: the old conditions at `S₀(s)`,
the singular derivative condition at each earlier derivative place. Kind: definition. -/
def baseCond0 (T : Finset Empty) (iLV : EarlierComparisons0 N s V v) :
    LocalConditions (StageRing s) (GKS C.K (supp0' N s V v)) (fun o => Gv0' N s V v (some o))
      (fun o => loc0' N s V v (some o)) (famM0' N s V v s) :=
  ⟨baseU0 N s V v T, baseI0 N s V v T iLV⟩

variable (iLV : EarlierComparisons0 N s V v)

variable (iL : GHom (splitAt0 N s V v)
  (localCx (StageRing s) (GKS C.K (supp0' N s V v)) (Gv0' N s V v) (loc0' N s V v)
    (famM0' N s V v s) none))

/-- **The strict derivative Selmer data** `C_str` of the stage: the condition `U_str = D⁰` at the
new place. Kind: definition. -/
abbrev derivSelStr0 (T : Finset Empty) : SelData (StageRing s) :=
  selStr (baseCond0 N s V v T iLV) iL

/-- **The finite-plane derivative Selmer data** `C_F` (the old configuration, with the unramified
condition at the new prime). Kind: definition. -/
abbrev derivSelF0 (T : Finset Empty) : SelData (StageRing s) :=
  selF (baseCond0 N s V v T iLV) iL

/-- **The singular-plane derivative Selmer data** `C_S` (the switched configuration).
Kind: definition. -/
abbrev derivSelS0 (T : Finset Empty) : SelData (StageRing s) :=
  selS (baseCond0 N s V v T iLV) iL

/-- **The relaxed derivative Selmer data** `C_rel` (omitting `D²[-2]`). Kind: definition. -/
abbrev derivSelRel0 (T : Finset Empty) : SelData (StageRing s) :=
  selRel (baseCond0 N s V v T iLV) iL

omit [DecidableEq (Places C.K (N.S₀ s))] in
/-- **The cone triangle `C_str → C_F → F[-1]` of the stage complexes** (tex 4877–4882).
Kind: PROVED. -/
theorem derivSel0_strF_shortExact (T : Finset Empty) :
    (selStrFSES (baseCond0 N s V v T iLV) iL).ShortExact :=
  selStrFSES_shortExact _ _

omit [DecidableEq (Places C.K (N.S₀ s))] in
/-- **The cone triangle `C_str → C_S → S[-1]` of the stage complexes** (tex 4877–4882).
Kind: PROVED. -/
theorem derivSel0_strS_shortExact (T : Finset Empty) :
    (selStrSSES (baseCond0 N s V v T iLV) iL).ShortExact :=
  selStrSSES_shortExact _ _

end ZInQ.Contrib.OneProof.Ms7E9

import ZInQKernel.Contrib.OneProof.Ms2Switches.DerivativeLocal
import ZInQKernel.Contrib.OneProof.GenuineSelmer.Package

/-!
# The staged Selmer complexes with derivative conditions at a new inert prime

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-derivative-switch` (tex 4834–4882), on the stage
complexes of Section `sec:arithmetic` (tex 2720–2760) and Lemma `ex:arith-common-coordinate`
(tex 4142–4194), at a finite coefficient stage `A_s` (tex 4385–4451).

The package's staged complexes `stagedCx P s T` (lane RC32's `genCx`) are Selmer complexes over
`G_{K, S s}` with `S s = S₀ s ∪ {places of the chain}`: the old conditions at `S₀ s` and, at the two
places above each unused split prime, the unramified (`p ∉ T`) or full (`p ∈ T`) condition. They
have no place for a new inert prime. Here, for a place `v` of `K` outside `S s` (the place above
the new inert prime of the stage, chosen by the Chebotarev step `exists_inert_prime_mul`), the
same construction is made over the enlarged support `S' = S s ∪ V ∪ {v}`, where `V` is the finite
set of places of the previously chosen derivative primes, which keep their singular condition
(tex 5141–5143: "The construction retains the old Kummer conditions and all earlier singular
conditions"):

* `supp' P s V v`, `place' P s V v`, `famM' P s V v`, `famConds' P s V v`, `famX' P s V v`,
  `famEU' P s V v`:
  the support, the chain places, the coefficient modules `M_s` inflated to `G_{K, S'}`, the old
  conditions, the unramified representations and their genuine splits over `S'` (the same
  definitions as `famM`, `famConds`, `famX`, `famEU`, with `S'` in place of `S s`);
* `presCond' P s V v T`: the local conditions of the chain support `T` over `S'` (lane RC32's
  `presCondS`);
* `primeOpt`, `Gv'`, `loc'`: the places `Option ((Places K S₀ ⊕ (ι × Bool)) ⊕ V)`, with the new
  place `v` at `none` and the earlier derivative places at `some (inr w)`;
* `baseCond P s V v T iLV`: the conditions of the chain support `T` at the old and chain places
  and the singular derivative condition `U_S = D⁰ ⊕ S[-1]` at each earlier derivative place
  (through its own split-model comparison `iLV w`);
* **`derivSel P s v T iL X`** for `X ∈ {str, F, S, rel}`: the Selmer data with the derivative
  condition `U_X` at `v` (`DerivativeLocal.selStr/F/S/Rel` of `presCond'`), for a comparison
  `iL : L_v → C^•_cont(G_{K_v}, M_s)` of the split local model `L_v = D⁰ ⊕ (F ⊕ S)[-1] ⊕ D²[-2]`
  with the actual local cochains (`D⁰ = F = S = D² = M_s` at a new inert prime where the Frobenius
  acts trivially at the retained precision);
* **`derivSel_strF_shortExact`**, **`derivSel_strS_shortExact`**: the cone triangles
  `C_str → C_F → F[-1]`, `C_str → C_S → S[-1]` of these actual complexes (tex 4877–4882).

The comparison `iL` is an input: its existence (and its quasi-isomorphism property, which no
statement here uses) is the local computation at a new inert prime (`SplitLocalModelAt`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Switches

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (SplitInclusion)
open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage stageCondsK stageIsoA)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) (s : ℕ) (V : Finset (HeightOneSpectrum (𝓞 C.K)))
  (v : HeightOneSpectrum (𝓞 C.K))

/-- **The support enlarged by the derivative places** `S' = S s ∪ V ∪ {v}` (tex 4469,
4810–4816). Kind: definition. -/
abbrev supp' : Set (HeightOneSpectrum (𝓞 C.K)) := P.S s ∪ ((V : Set _) ∪ {v})

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
theorem hS₀' : P.S₀ s ⊆ supp' P s V v := fun _ h => Or.inl (Or.inl h)

/-- The new place as a place of `S'`. Kind: definition. -/
abbrev newPl : Places C.K (supp' P s V v) := ⟨v, Or.inr (Or.inr rfl)⟩

/-- The chain places as places of `S'`. Kind: definition. -/
abbrev place' (j : P.ι × Bool) : Places C.K (supp' P s V v) :=
  ⟨P.pl j, Or.inl (Or.inr (Set.mem_range_self j))⟩

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
theorem hwp' (j : P.ι × Bool) : (place' P s V v j).1 ∉ P.S₀ s := P.hw s j

/-- **The coefficient modules over `S'`**: `M_s` inflated from `G_{K, S₀ s}` to `G_{K, S'}`
(tex 2724–2727). Kind: definition. -/
abbrev famM' : ℕ → Type := fun s' =>
  MinS (hS₀' P s V v) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s' (P.alphaF s s')

instance famM'_free (s' : ℕ) : Module.Free (StageRing s') (famM' P s V v s') :=
  inferInstanceAs (Module.Free (StageRing s')
    (Mcoef C.K (P.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s' (P.alphaF s s')))

instance famM'_finite (s' : ℕ) : Finite (famM' P s V v s') :=
  inferInstanceAs (Finite
    (Mcoef C.K (P.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s' (P.alphaF s s')))

/-- **The old local conditions over `S'`** (tex 2743–2760): as `famConds`, with `S'`.
Kind: definition. -/
def famConds' : (s' : ℕ) → LocalConditions (StageRing s') (GKS C.K (supp' P s V v))
    (fun w : Places C.K (P.S₀ s) => Gloc C.K w.1) (fun w => locMap C.K (supp' P s V v) w.1)
    (famM' P s V v s')
  | 0 => relaxedConditions (StageRing 0) (GKS C.K (supp' P s V v))
      (fun w : Places C.K (P.S₀ s) => Gloc C.K w.1) (fun w => locMap C.K (supp' P s V v) w.1)
      (famM' P s V v 0)
  | s' + 1 =>
    letI := acoefTop (s' + 1)
    haveI := acoefTop_discrete (s' + 1)
    letI := stageIsoA (s' + 1)
    stageCondsK (hS₀' P s V v) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) (s' + 1)
      (P.sh s) (P.hs s) (P.hs0 s) (HasFullTwoTorsion.full (s' + 1)) (P.ξ s) (P.ψf s (s' + 1)) P.Pk
      (P.hΨ s (s' + 1)) (StageRing (s' + 1))

/-- **The unramified representations at the chain places over `S'`** (tex 3470–3498).
Kind: definition. -/
abbrev famX' (s' : ℕ) :
    (j : P.ι × Bool) → TopRep.{0} (StageRing s') (GUr C.K (place' P s V v j).1) :=
  urChainRep (place' P s V v) (hwp' P s V v)
    (Mcoef C.K (P.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s' (P.alphaF s s'))

instance famX'_continuousSMul (s' : ℕ) (j : P.ι × Bool) :
    ContinuousSMul (GUr C.K (place' P s V v j).1) (famX' P s V v s' j).V :=
  urRep_continuousSMul (StageRing s')
    (Mcoef C.K (P.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s' (P.alphaF s s'))
    (newPlace (place' P s V v j) (hwp' P s V v j))

instance famX'_free (s' : ℕ) (j : P.ι × Bool) :
    Module.Free (StageRing s') (famX' P s V v s' j).V :=
  inferInstanceAs (Module.Free (StageRing s')
    (Mcoef C.K (P.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s' (P.alphaF s s')))

/-- The genuine splits over `S'` exist (tex 3470–3487; `exists_genuineSplitsS`). Kind: PROVED. -/
theorem famEU'_exists (s' : ℕ) :
    ∃ EU : ∀ j, SplitInclusion
        (genuineUq C.K (supp' P s V v) (StageRing s') (place' P s V v j) (famX' P s V v s' j))
        (genuineLq C.K (supp' P s V v) (StageRing s') (famM' P s V v s') (place' P s V v j)),
      ∀ j, (EU j).i = genuineιq C.K (supp' P s V v) (StageRing s') (famM' P s V v s')
        (place' P s V v j) (famX' P s V v s' j)
        (urId (hS₀' P s V v) (StageRing s')
          (Mcoef C.K (P.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s'
            (P.alphaF s s'))
          (newPlace (place' P s V v j) (hwp' P s V v j)))
        (urId_compat (hS₀' P s V v) (StageRing s')
          (Mcoef C.K (P.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s'
            (P.alphaF s s'))
          (place' P s V v j) (hwp' P s V v j)) :=
  exists_genuineSplitsS C.K (supp' P s V v) (StageRing s') (famM' P s V v s') (place' P s V v)
    (famX' P s V v s') _ _
    (fun j => (urId_bijective (StageRing s') _ (hS₀' P s V v)
      (newPlace (place' P s V v j) (hwp' P s V v j))).1)

/-- **The genuine splits over `S'`.** Kind: definition. -/
def famEU' (s' : ℕ) (j : P.ι × Bool) :
    SplitInclusion
      (genuineUq C.K (supp' P s V v) (StageRing s') (place' P s V v j) (famX' P s V v s' j))
      (genuineLq C.K (supp' P s V v) (StageRing s') (famM' P s V v s') (place' P s V v j)) :=
  Classical.choose (famEU'_exists P s V v s') j

variable [DecidableEq (Places C.K (P.S₀ s))]

/-- **The local conditions of the chain support `T` over `S'`** at the precision `s`
(lane RC32's `presCondS`). Kind: definition. -/
abbrev presCond' (T : Finset P.ι) :
    LocalConditions (StageRing s) (GKS C.K (supp' P s V v))
      (presGv C.K (P.S₀ s) (supp' P s V v) (place' P s V v))
      (presLoc C.K (P.S₀ s) (supp' P s V v) (place' P s V v)) (famM' P s V v s) :=
  presCondS C.K (P.S₀ s) (supp' P s V v) (StageRing s) (famM' P s V v s) (famConds' P s V v s)
    (place' P s V v) (famX' P s V v s) (famEU' P s V v s) T

/-- The places of the derivative configuration: old and chain places, earlier derivative places,
and the new place at `none`. Kind: definition. -/
abbrev Idx : Type := Option ((Places C.K (P.S₀ s) ⊕ (P.ι × Bool)) ⊕ ↥V)

/-- The primes of the places. Kind: definition. -/
def primeOpt : Idx P s V → HeightOneSpectrum (𝓞 C.K)
  | none => v
  | some (.inl w) => presPrime C.K (P.S₀ s) (supp' P s V v) (place' P s V v) w
  | some (.inr w) => w.1

/-- The local Galois groups. Kind: definition. -/
abbrev Gv' (o : Idx P s V) : Type := Gloc C.K (primeOpt P s V v o)

/-- The localization maps. Kind: definition. -/
abbrev loc' (o : Idx P s V) : Gv' P s V v o →ₜ* GKS C.K (supp' P s V v) :=
  locMap C.K (supp' P s V v) (primeOpt P s V v o)

/-- **The split local model at the new place** `L_v = D⁰ ⊕ (F ⊕ S)[-1] ⊕ D²[-2]` with
`D⁰ = F = S = D² = M_s` (tex 4858–4863). Kind: definition. -/
abbrev splitAt : GCx (StageRing s) :=
  splitL (StageRing s) (famM' P s V v s) (famM' P s V v s) (famM' P s V v s) (famM' P s V v s)

/-- **The comparison of the split local model with the actual local cochains at the new place**
(tex 4857–4862: "use the actual split local model … with zero differential at the retained
precision"): a chain map `L_v → C^•_cont(G_{K_v}, M_s)` inducing isomorphisms on cohomology.
Kind: definition (statement; the local input at a new inert prime). -/
def SplitLocalModelAt (iL : GHom (splitAt P s V v)
    (localCx (StageRing s) (GKS C.K (supp' P s V v)) (Gv' P s V v) (loc' P s V v) (famM' P s V v s)
      none)) : Prop :=
  QuasiIso (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC iL)

/-- The earlier derivative places' split-model comparisons (each to its own local cochains).
Kind: definition (type). -/
abbrev EarlierComparisons : Type :=
  ∀ w : ↥V, GHom (splitAt P s V v)
    (localCx (StageRing s) (GKS C.K (supp' P s V v)) (fun o => Gv' P s V v (some o))
      (fun o => loc' P s V v (some o)) (famM' P s V v s) (.inr w))

/-- The local condition complexes of `baseCond`. Kind: definition. -/
def baseU (T : Finset P.ι) : (Places C.K (P.S₀ s) ⊕ (P.ι × Bool)) ⊕ ↥V → GCx (StageRing s)
  | .inl w => (presCond' P s V v T).U w
  | .inr _ => condS (StageRing s) (famM' P s V v s) (famM' P s V v s)

/-- The local condition maps of `baseCond`. Kind: definition. -/
def baseI (T : Finset P.ι) (iLV : EarlierComparisons P s V v) :
    ∀ o, GHom (baseU P s V v T o)
      (localCx (StageRing s) (GKS C.K (supp' P s V v)) (fun o => Gv' P s V v (some o))
        (fun o => loc' P s V v (some o)) (famM' P s V v s) o)
  | .inl w => (presCond' P s V v T).i w
  | .inr w => ghomComp inclS (iLV w)

/-- **The conditions of the configuration before the new place**: the chain support `T` at the old
and chain places, the singular derivative condition at each earlier derivative place.
Kind: definition. -/
def baseCond (T : Finset P.ι) (iLV : EarlierComparisons P s V v) :
    LocalConditions (StageRing s) (GKS C.K (supp' P s V v)) (fun o => Gv' P s V v (some o))
      (fun o => loc' P s V v (some o)) (famM' P s V v s) :=
  ⟨baseU P s V v T, baseI P s V v T iLV⟩

variable (iLV : EarlierComparisons P s V v)

variable (iL : GHom (splitAt P s V v)
  (localCx (StageRing s) (GKS C.K (supp' P s V v)) (Gv' P s V v) (loc' P s V v)
    (famM' P s V v s) none))

/-- **The strict derivative Selmer data** `C_str` of the stage: chain support `T`, the condition
`U_str = D⁰` at the new place. Kind: definition. -/
abbrev derivSelStr (T : Finset P.ι) : SelData (StageRing s) :=
  selStr (baseCond P s V v T iLV) iL

/-- **The finite-plane derivative Selmer data** `C_F` (the old configuration, with the unramified
condition at the new prime). Kind: definition. -/
abbrev derivSelF (T : Finset P.ι) : SelData (StageRing s) :=
  selF (baseCond P s V v T iLV) iL

/-- **The singular-plane derivative Selmer data** `C_S` (the switched configuration).
Kind: definition. -/
abbrev derivSelS (T : Finset P.ι) : SelData (StageRing s) :=
  selS (baseCond P s V v T iLV) iL

/-- **The relaxed derivative Selmer data** `C_rel` (omitting `D²[-2]`). Kind: definition. -/
abbrev derivSelRel (T : Finset P.ι) : SelData (StageRing s) :=
  selRel (baseCond P s V v T iLV) iL

omit [DecidableEq (Places C.K (P.S₀ s))] in
/-- **The cone triangle `C_str → C_F → F[-1]` of the stage complexes** (tex 4877–4882).
Kind: PROVED. -/
theorem derivSel_strF_shortExact (T : Finset P.ι) :
    (selStrFSES (baseCond P s V v T iLV) iL).ShortExact :=
  selStrFSES_shortExact _ _

omit [DecidableEq (Places C.K (P.S₀ s))] in
/-- **The cone triangle `C_str → C_S → S[-1]` of the stage complexes** (tex 4877–4882).
Kind: PROVED. -/
theorem derivSel_strS_shortExact (T : Finset P.ι) :
    (selStrSSES (baseCond P s V v T iLV) iL).ShortExact :=
  selStrSSES_shortExact _ _

end ZInQ.Contrib.OneProof.Ms2Switches

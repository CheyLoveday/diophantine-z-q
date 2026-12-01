import ZInQKernel.Contrib.OneProof.Ms6Final.Final

/-!
# The no-chain presentation of an address and its complex `C_∅`, with no pad

Manuscript `diophantine_zq.tex`, Section `sec:arithmetic` (tex 2720–2741: `K = ℚ(√k)`,
`A_i = (ℤ/2^i)[t]/t^i`, `M_i = (T₂E ⊗ A_i)(χ_h Ψ_i)`; tex 2729–2741, 3455–3463: the support
`S₀(s) = {v ∣ 2N} ∪ {v ∣ h_x} ∪ Sr(s)`; tex 2743–2760: the old local conditions), Lemma
`ex:arith-common-coordinate` (tex 4142–4194; tex 4150: when `U_x = ∅` there is no chain) and
Lemma `ex:limits-inner-limit` (tex 4385–4451).

The tree's staged presentation carries chain indices with two places each, and its index map
`pidx : ℕ → ι` forces at least one index even when `U_x = ∅` (two pad places, which then enter the
support `S₀ s ∪ range pl` of every stage complex). At an address with `U_x = ∅` the text has no
chain: the complex is `C_∅` over `S₀(s)` with the old local conditions. Here:

* `NoChainPres C D F x Ψ` (data): the fields of the staged presentation that do not concern the
  chain (`K = ℚ(√k)`, full two-power torsion over `K_{S₀(s)}`, a conjugation, `√h_x`, the moving
  part of the character, the anticyclotomy), over the text's support `supp0` (a definition, not a
  choice);
* `NoChainPres.ξ`, `.alphaF` (definitions): the character `χ_{h_x}(1 + t)^{ξ_s}` over
  `G_{K,S₀(s)}`; `hπ`, `hΨ` (PROVED);
* `famM0`, `famConds0` (definitions): the coefficient modules and the old local conditions of the
  stage `s`, over `G_{K,S₀(s)}` itself (the inclusion `S₀(s) ⊆ S₀(s)`);
* **`cx0 N s`** (definition): the complex `C_∅` of the stage `s`, the tree's genuine support
  complex `genCx` over `S₀(s)` with no chain index (`Empty`) and no relaxed place.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E9

open NumberField IsDedekindDomain TensorProduct
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion MilneADT_I_2_8)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef unitPowHom)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage alphaShap stageCondsK stageIsoA
  PsiTrivialAt2N univChar)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

section Presentation

variable {ℓ : ℕ}

/-- **The text's support at the stage `s`** at the address `x`: `S₀(s) = {v ∣ 2N} ∪ {v ∣ h_x} ∪
Sr(s)` (tex 2729–2741, 3455–3463), with no pad. Kind: definition. -/
abbrev supp0 (C : TateCoef (Ecurve ℓ)) (F : Family) (x : Addr F.b)
    (Ψ : FamilyMovingCharacter C.K ℓ F.Q) (s : ℕ) : Set (HeightOneSpectrum (𝓞 C.K)) :=
  placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ Ψ.Sr s

/-- The family's moving support lies in the text's support (PROVED). -/
theorem sr_subset_supp0 (C : TateCoef (Ecurve ℓ)) (F : Family) (x : Addr F.b)
    (Ψ : FamilyMovingCharacter C.K ℓ F.Q) (s : ℕ) : Ψ.Sr s ⊆ supp0 C F x Ψ s :=
  Set.subset_union_right

/-- **The no-chain presentation of an address** (tex 2720–2741, 2778–2796, 3455–3463, 4150): the
fields of the staged presentation that do not concern the chain, over the text's support
`supp0`. Fields and kinds:

* `r`, `hr`, `hgen` (definition; tex 2720–2722): `K = ℚ(√k)`;
* `full` (GLUE as in the staged presentation: Néron–Ogg–Shafarevich; tex 2836–2838): `E[2^∞]`
  rational over `K_{S₀(s)}`;
* `Cc`, `sh`, `hs`, `hs0` (definition; tex 2726, 2778): a complex conjugation of `K_{S₀(s)}` and
  `√h_x ∈ K_{S₀(s)}` at each stage;
* `ψf`, `hψf`, `hψoff` (definition): the moving part of the character at the precision `s'`,
  `(1 + t)^{(·)}` at `s' = s` and trivial otherwise (determined by `hψf`, `hψoff`);
* `xiConj` (as in the staged presentation; tex 2731–2736, 2781–2788): the family's exponent is
  inverted by the conjugation.

Kind: definition (data). -/
structure NoChainPres (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (x : Addr F.b)
    (Ψ : FamilyMovingCharacter C.K ℓ F.Q) : Type where
  /-- a square root of `k` generating `K` -/
  r : C.K
  /-- `r² = k` -/
  hr : r ^ 2 = (D.kfin : C.K)
  /-- `r` generates `K` -/
  hgen : Algebra.adjoin ℚ {r} = ⊤
  /-- the support at the stage `s` -/
  S₀ : ℕ → Set (HeightOneSpectrum (𝓞 C.K))
  /-- it is the text's support `{v ∣ 2N} ∪ {v ∣ h_x} ∪ Sr(s)` (no pad) -/
  hS₀ : ∀ s, S₀ s = supp0 C F x Ψ s
  /-- `E[2^∞]` is rational over `K_{S₀(s)}` -/
  full : ∀ s, HasFullTwoTorsion C.K (S₀ s) ((Ecurve ℓ).baseChange C.K)
  /-- a complex conjugation of `K_{S₀(s)}` -/
  Cc : ∀ s, ActualConj C.K (S₀ s)
  /-- `√h_x` in `K_{S₀(s)}` -/
  sh : ∀ s, KS C.K (S₀ s)
  /-- its square is `h_x` -/
  hs : ∀ s, sh s ^ 2 = algebraMap C.K (KS C.K (S₀ s)) (F.h x : C.K)
  /-- it is nonzero -/
  hs0 : ∀ s, sh s ≠ 0
  /-- the moving part of the character at the precision `s'` -/
  ψf : ∀ s s' : ℕ, Multiplicative (ZMod (2 ^ (2 * s))) →* (Acoef s')ˣ
  /-- at the precision of the stage it is `(1 + t)^{(·)}` -/
  hψf : ∀ s, ψf s s = expU s
  /-- at the other precisions it is trivial -/
  hψoff : ∀ s s', s' ≠ s → ψf s s' = 1
  /-- the family's exponent is inverted by the conjugation -/
  xiConj : ∀ s σ, (Ψ.ψ s).comp (inflMap C.K (show Ψ.Sr s ⊆ S₀ s from hS₀ s ▸ sr_subset_supp0 C F x Ψ s)).toMonoidHom
      ((Cc s).conj σ) =
    ((Ψ.ψ s).comp (inflMap C.K (show Ψ.Sr s ⊆ S₀ s from hS₀ s ▸ sr_subset_supp0 C F x Ψ s)).toMonoidHom σ)⁻¹

namespace NoChainPres

variable [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

omit [(Ecurve ℓ).IsElliptic] in
/-- The family's moving support lies in the support (PROVED). -/
theorem hSr (s : ℕ) : Ψ.Sr s ⊆ N.S₀ s := N.hS₀ s ▸ sr_subset_supp0 C F x Ψ s

/-- `E[2^∞] ⊆ E(K_{S₀(s)})` as an instance. Kind: definition. -/
instance fullInst (s : ℕ) :
    HasFullTwoTorsion C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) :=
  N.full s

/-- **The family's moving exponent at the stage `s`** over `G_{K,S₀(s)}`: `Ψ.ψ s` inflated along
`Sr s ⊆ S₀(s)` (tex 2729–2737). Kind: definition. -/
abbrev ξ (s : ℕ) : GKS C.K (N.S₀ s) →* Multiplicative (ZMod (2 ^ (2 * s))) :=
  (Ψ.ψ s).comp (inflMap C.K (N.hSr s)).toMonoidHom

/-- **The character `χ_{h_x}(1 + t)^{ξ_s}` at the precision `s'`** over `G_{K,S₀(s)}`
(tex 2726, 2781–2791). Kind: definition. -/
abbrev alphaF (s s' : ℕ) : GKS C.K (N.S₀ s) →* (Acoef s')ˣ :=
  alphaStage s' (N.sh s) (N.hs s) (N.hs0 s) (N.ξ s) (N.ψf s s')

omit [(Ecurve ℓ).IsElliptic] in
/-- The exponent has open kernel (PROVED). -/
theorem hπ (s : ℕ) : IsOpen ((N.ξ s).ker : Set (GKS C.K (N.S₀ s))) :=
  (Ψ.ψ_open s).preimage (inflMap C.K (N.hSr s)).continuous

omit [(Ecurve ℓ).IsElliptic] in
/-- **The moving part is trivial above `2N` at every precision** (tex 2729, 3430–3432; PROVED as
in the staged presentation). -/
theorem hΨ (s s' : ℕ) : PsiTrivialAt2N s' (N.ξ s) (N.ψf s s') (placesTwoN C.K ℓ) := by
  intro v hv σ
  by_cases h : s' = s
  · subst h
    rw [N.hψf s']
    change expU s' ((Ψ.ψ s') (inflMap C.K (N.hSr s')
      (locMap C.K (N.S₀ s') v σ))) = 1
    rw [locMap_compat, Ψ.twoN s' v hv σ, map_one]
  · rw [N.hψoff s s' h, MonoidHom.one_apply]

instance alphaF_isOpenKer (s s' : ℕ) : IsOpenKer (N.alphaF s s') :=
  @isOpenKer_charMul _ _ _ _ _ _ _ _
    (isOpenKer_map (quadChar (N.sh s) (N.hs s) (N.hs0 s)) (intUnitsTo _))
    (isOpenKer_comp_of_isOpen (N.ξ s) (N.hπ s) (N.ψf s s'))

instance alphaShap_isOpenKer (s : ℕ) :
    IsOpenKer (alphaShap (N.sh s) (N.hs s) (N.hs0 s) (N.ξ s)) :=
  @isOpenKer_charMul _ _ _ _ _ _ _ _
    (isOpenKer_map (quadChar (N.sh s) (N.hs s) (N.hs0 s)) (intUnitsTo _))
    (isOpenKer_comp_of_isOpen (N.ξ s) (N.hπ s) (univChar _))

instance mcoefModule (s s' : ℕ) :
    Module (StageRing s') (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s'
      (N.alphaF s s')) :=
  stageCompModule s' (N.alphaF s s') _

instance mcoefSMulComm (s s' : ℕ) : SMulCommClass (GKS C.K (N.S₀ s)) (StageRing s')
    (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (N.alphaF s s')) :=
  stageComp_smulCommClass s' (N.alphaF s s') _

/-- The rank-two stage basis (tex 2724–2727). Kind: definition. -/
def mcoefBasis (s s' : ℕ) : Module.Basis (Fin 2) (StageRing s')
    (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (N.alphaF s s')) :=
  Module.Basis.ofEquivFun ((stageCoefEquiv s' _ (N.alphaF s s')).trans
    (stageBasis (tateBasis (K := C.K) (S := N.S₀ s)
      (W := (Ecurve ℓ).baseChange C.K)) s'))

instance mcoefFree (s s' : ℕ) : Module.Free (StageRing s')
    (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (N.alphaF s s')) :=
  Module.Free.of_basis (N.mcoefBasis s s')

instance mcoefContinuousConstSMul (s s' : ℕ) : ContinuousConstSMul (StageRing s')
    (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (N.alphaF s s')) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

end NoChainPres

end Presentation

section Objects

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ)

/-- **The coefficient modules of the stage `s` at the precisions `s'`** over `G_{K,S₀(s)}`
(tex 2724–2727, 3455–3463): at `s' = s` the actual `M_s = (T₂E ⊗ A_s)(χ_{h_x} Ψ_s)`, with no
inflation to a larger support. Kind: definition. -/
abbrev famM0 (s : ℕ) : ℕ → Type := fun s' =>
  MinS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) s' (N.alphaF s s')

instance famM0_free (s s' : ℕ) : Module.Free (StageRing s') (famM0 N s s') :=
  inferInstanceAs (Module.Free (StageRing s')
    (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (N.alphaF s s')))

instance famM0_finite (s s' : ℕ) : Finite (famM0 N s s') :=
  inferInstanceAs (Finite (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s'
    (N.alphaF s s')))

/-- **The old local conditions of the stage `s` at the precisions `s'`** over `G_{K,S₀(s)}`
(tex 2743–2760): Kummer at the places above `2N`, full at the other places of `S₀(s)`; the full
conditions at the zero ring (as `famConds` of the staged presentation). Kind: definition. -/
def famConds0 (s : ℕ) : (s' : ℕ) → LocalConditions (StageRing s') (GKS C.K (N.S₀ s))
    (fun v : Places C.K (N.S₀ s) => Gloc C.K v.1)
    (fun v => locMap C.K (N.S₀ s) v.1) (famM0 N s s')
  | 0 => relaxedConditions (StageRing 0) (GKS C.K (N.S₀ s))
      (fun v : Places C.K (N.S₀ s) => Gloc C.K v.1)
      (fun v => locMap C.K (N.S₀ s) v.1) (famM0 N s 0)
  | s' + 1 =>
    letI := acoefTop (s' + 1)
    haveI := acoefTop_discrete (s' + 1)
    letI := stageIsoA (s' + 1)
    stageCondsK (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1)
      (N.sh s) (N.hs s) (N.hs0 s) (HasFullTwoTorsion.full (s' + 1)) (N.ξ s) (N.ψf s (s' + 1))
      (placesTwoN C.K ℓ) (N.hΨ s (s' + 1)) (StageRing (s' + 1))

/-- No chain place: the empty index of chain places. Kind: definition. -/
def placeE (s : ℕ) : Empty × Bool → Places C.K (N.S₀ s) := fun j => j.1.elim

omit [(Ecurve ℓ).IsElliptic] in
/-- The (absent) chain places are outside the support (PROVED, vacuously). -/
theorem hwE (s : ℕ) (j : Empty × Bool) : (placeE N s j).1 ∉ N.S₀ s := j.1.elim

/-- **The unramified representations at the chain places** (none: the index is empty), by the
staged edition's construction `urChainRep`. Kind: definition. -/
abbrev famXE (s s' : ℕ) : (j : Empty × Bool) → TopRep.{0} (StageRing s') (GUr C.K (placeE N s j).1) :=
  urChainRep (placeE N s) (hwE N s)
    (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (N.alphaF s s'))

instance famXE_continuousSMul (s s' : ℕ) (j : Empty × Bool) :
    ContinuousSMul (GUr C.K (placeE N s j).1) (famXE N s s' j).V :=
  urRep_continuousSMul (StageRing s')
    (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (N.alphaF s s'))
    (newPlace (placeE N s j) (hwE N s j))

instance famXE_free (s s' : ℕ) (j : Empty × Bool) :
    Module.Free (StageRing s') (famXE N s s' j).V :=
  inferInstanceAs (Module.Free (StageRing s')
    (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (N.alphaF s s')))

/-- The splits of the genuine inflations exist (as in the staged edition). Kind: PROVED. -/
theorem famEUE_exists (s s' : ℕ) :
    ∃ EU : ∀ j, SplitInclusion
        (genuineUq C.K (N.S₀ s) (StageRing s') (placeE N s j) (famXE N s s' j))
        (genuineLq C.K (N.S₀ s) (StageRing s') (famM0 N s s') (placeE N s j)),
      ∀ j, (EU j).i = genuineιq C.K (N.S₀ s) (StageRing s') (famM0 N s s') (placeE N s j)
        (famXE N s s' j)
        (urId (Set.Subset.refl (N.S₀ s)) (StageRing s')
          (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (N.alphaF s s'))
          (newPlace (placeE N s j) (hwE N s j)))
        (urId_compat (Set.Subset.refl (N.S₀ s)) (StageRing s')
          (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (N.alphaF s s')) (placeE N s j)
          (hwE N s j)) :=
  exists_genuineSplitsS C.K (N.S₀ s) (StageRing s') (famM0 N s s') (placeE N s) (famXE N s s') _ _
    (fun j => (urId_bijective (StageRing s') _ (Set.Subset.refl (N.S₀ s))
      (newPlace (placeE N s j) (hwE N s j))).1)

/-- **The splits of the genuine inflations** (none: the index is empty), as in the staged
edition. Kind: definition. -/
def famEUE (s s' : ℕ) (j : Empty × Bool) :
    SplitInclusion (genuineUq C.K (N.S₀ s) (StageRing s') (placeE N s j) (famXE N s s' j))
      (genuineLq C.K (N.S₀ s) (StageRing s') (famM0 N s s') (placeE N s j)) :=
  Classical.choose (famEUE_exists N s s') j

/-- The inclusions of the splits are the genuine inflations (PROVED). -/
theorem famEUE_i (s s' : ℕ) (j : Empty × Bool) :
    (famEUE N s s' j).i = ofCCHom (urToLocal_galois C.K (N.S₀ s) (placeE N s j) (famXE N s s' j)
      (urId (Set.Subset.refl (N.S₀ s)) (StageRing s')
        (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (N.alphaF s s'))
        (newPlace (placeE N s j) (hwE N s j)))
      (urId_compat (Set.Subset.refl (N.S₀ s)) (StageRing s')
        (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (N.alphaF s s')) (placeE N s j)
        (hwE N s j))) :=
  Classical.choose_spec (famEUE_exists N s s') j

variable [∀ s, DecidableEq (Places C.K (N.S₀ s))]

/-- **The complex `C_∅` of the stage `s`** (tex 4150, 4153, 4185–4193, 4391–4406): the tree's
genuine support complex over `G_{K,S₀(s)}` at the precision `s`, with the old local conditions,
no chain index and no relaxed place. Kind: definition. -/
abbrev cx0 (s : ℕ) : GCx (StageRing s) :=
  genCx C.K (N.S₀ s) (N.S₀ s) (famM0 N s) (famConds0 N s) (placeE N s)
    (famXE N s) (famEUE N s) s ∅

end Objects

end ZInQ.Contrib.OneProof.Ms7E9

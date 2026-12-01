import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Pres
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.PinnedStagedBound

/-!
# The residual cohomology of the padless `C_∅`

Manuscript `diophantine_zq.tex`, the old conditions (tex 2743–2760), Lemma `ex:limits-inner-limit`
(tex 4385–4414: finite free models need finite residual cohomology), Lemma
`ex:limits-residual-bound` (tex 4453–4648) and tex 4142–4155 (the unused-prime step,
absent when `U_x = ∅`).

The complex `C_∅ = Ms7E9.cx0 N s` of a no-chain presentation `N` is the tree's genuine support
complex over the text's support `S₀(s)`, with no chain index and no relaxed place. Its residual
cohomology is compared here with that of the standard-old Selmer complex over `A_s`, exactly as the
tree does for its staged `C_∅` (`CloudB3E1Torsion.genCxResidualIso_staged_of_standardOld`,
`CommonCoordinateLeaf.resRk_staged_empty_eq`), with the support `S₀(s)` itself in place of the
staged support (which carries extra places):

* `ncLabel`, `ncIota`, `ncIota_smul`, `ncOldCond` (definitions, PROVED): the reference choices
  (Kummer above `2N`, full elsewhere) and the old condition of `N` against the reference one;
* **`genCxResidualIso_nc`** (PROVED): lane E2's `GenCxResidualIso` for `C_∅`, through the generic
  `St0Shape.genCxResidualIso_of_actualForm` (the empty chain index: no new place);
* **`ncRef_finite`**, **`ncRef_finrank_le`** (PROVED from the prints): the reference complexes have
  finite residual cohomology, bounded in terms of `|S₀(s)|` only;
* **`resRk_nc_eq`** (PROVED): the residual ranks of `C_∅` are those of the reference complex.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  ResidualCohomologyFinite)
open ZInQ.Contrib.CloudB3E2.NormCochain (stageCondsK condK stageIsoA)
open ZInQ.Contrib.CloudB3E2.St0Shape (actualFormConds oldCond GenCxResidualIso
  genCxResidualIso_of_actualForm)
open ZInQ.Contrib.CloudB3E1Torsion (stW stH CondSEquiv kummerAtCond' fullAtCond
  actualForm_residual)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (resRk resRk_eq pkTerm
  actualSelmer_finrank_le_of_places fullAt_residual_bound stW_eq_cubic)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0 famConds0 placeE hwE famXE famEUE famEUE_i
  cx0)
open scoped Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] acoefTop acoefTop_discrete

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ)

/-- The local twist at a place of the support is elliptic. Kind: PROVED. -/
theorem ncTwist_isElliptic (s : ℕ) (v : Places C.K (N.S₀ s)) :
    (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := F) (x := x) (C := C)) v.1).IsElliptic :=
  isElliptic_localTwist _ (ne_zero_of_sqrt (N.sh s) (N.hs s) (N.hs0 s)) v.1

attribute [local instance] ncTwist_isElliptic

/-- **The reference labels**: Kummer (`2`) above `2N`, full (`1`) elsewhere. Kind: definition. -/
def ncLabel (s : ℕ) (v : Places C.K (N.S₀ s)) : ℕ :=
  if v.1 ∈ placesTwoN C.K ℓ then 2 else 1

/-- **The reference coefficient maps**: `kummerIotaS` above `2N`, `0` elsewhere.
Kind: definition. -/
def ncIota (s j : ℕ) (v : Places C.K (N.S₀ s)) :
    TorsAlg (v.1.adicCompletion C.K) (localTwist (stW (ℓ := ℓ) (C := C))
      (stH (Fam := F) (x := x) (C := C)) v.1) (2 ^ (j + 1)) →+
      ResMod (locMap C.K (N.S₀ s) v.1)
        (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1) (N.alphaF s (j + 1))) :=
  if v.1 ∈ placesTwoN C.K ℓ then
    kummerIotaS (Set.Subset.refl (N.S₀ s)) _ (j + 1) (N.sh s) (N.hs s) (N.hs0 s)
      (N.alphaF s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v
  else 0

/-- The reference coefficient maps are equivariant. Kind: PROVED. -/
theorem ncIota_smul (s j : ℕ) (v : Places C.K (N.S₀ s)) (σ : Gloc C.K v.1)
    (t : TorsAlg (v.1.adicCompletion C.K) (localTwist (stW (ℓ := ℓ) (C := C))
      (stH (Fam := F) (x := x) (C := C)) v.1) (2 ^ (j + 1))) :
    ncIota N s j v (σ • t) = σ • ncIota N s j v t := by
  unfold ncIota
  split_ifs with hP
  · exact kummerIotaS_smul (Set.Subset.refl (N.S₀ s)) _ (j + 1) (N.sh s) (N.hs s) (N.hs0 s)
      (N.alphaF s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v
      (ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (j + 1) (N.sh s) (N.hs s)
        (N.hs0 s) (N.ξ s) (N.ψf s (j + 1)) (N.hΨ s (j + 1)) v.1 hP) σ t
  · simp

/-- The coefficient module of the stage `s` at the precision `j + 1`. Kind: definition. -/
abbrev ncM (s j : ℕ) : Type :=
  Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1) (N.alphaF s (j + 1))

omit [(Ecurve ℓ).IsElliptic] in
/-- Its `StageRing`-module structure is that over `A_{j+1}` through `stageEquiv`. Kind: PROVED. -/
theorem ncM_smul (s j : ℕ) (r : StageRing (j + 1)) (m : ncM N s j) :
    r • m = stageEquiv (j + 1) r • m := rfl

/-- **The standard old condition of the reference**, at `v ∈ S₀(s)`. Kind: definition. -/
abbrev ncStd (s j : ℕ) (v : Places C.K (N.S₀ s)) :
    CondAt C.K (N.S₀ s) (Acoef (j + 1))
      (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1) (N.alphaF s (j + 1))) v :=
  standardOldAt C.K (N.S₀ s) (Acoef (j + 1))
    (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1) (N.alphaF s (j + 1))) v
    (ncLabel N s v) (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := F) (x := x) (C := C)) v.1)
    (2 ^ (j + 1)) (ncIota N s j v) (ncIota_smul N s j v)

/-- **The old condition of `N` against the reference one** at `v ∈ S₀(s)`, over
`StageRing (j + 1)` against `A_{j+1}`. Kind: definition. -/
def ncOldCond (s j : ℕ) (v : Places C.K (N.S₀ s)) (h : v.1 ∈ N.S₀ s) :
    CondSEquiv (Set.Subset.refl (N.S₀ s)) (stageEquiv (j + 1)) (ncM N s j) (ncM_smul N s j) v
      (oldCond (Set.Subset.refl (N.S₀ s))
        (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (N.alphaF s s'))
        (famConds0 N s) (j + 1) v h)
      (ncStd N s j v) := by
  by_cases hP : v.1 ∈ placesTwoN C.K ℓ
  · have hα := ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (j + 1) (N.sh s)
      (N.hs s) (N.hs0 s) (N.ξ s) (N.ψf s (j + 1)) (N.hΨ s (j + 1)) v.1 hP
    have e1 : oldCond (Set.Subset.refl (N.S₀ s))
        (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (N.alphaF s s'))
        (famConds0 N s) (j + 1) v h =
        kummerAt (k := StageRing (j + 1)) v (localTwist (stW (ℓ := ℓ) (C := C))
          (stH (Fam := F) (x := x) (C := C)) v.1) (2 ^ (j + 1))
          (kummerIotaS (Set.Subset.refl (N.S₀ s)) _ (j + 1) (N.sh s) (N.hs s) (N.hs0 s)
            (N.alphaF s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v)
          (kummerIotaS_smul (Set.Subset.refl (N.S₀ s)) _ (j + 1) (N.sh s) (N.hs s) (N.hs0 s)
            (N.alphaF s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v hα) := by
      unfold oldCond famConds0 stageCondsK condK
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hP)]
    have e2 : ncStd N s j v =
        kummerAt (k := Acoef (j + 1)) v (localTwist (stW (ℓ := ℓ) (C := C))
          (stH (Fam := F) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (ncIota N s j v)
          (ncIota_smul N s j v) := by
      unfold ncStd standardOldAt ncLabel
      simp only [hP, ↓reduceIte]
      rfl
    rw [e1, e2]
    exact kummerAtCond' (Set.Subset.refl (N.S₀ s)) (stageEquiv (j + 1)) (ncM N s j)
      (ncM_smul N s j) v _ _ _ _ _ _ (fun t => by simp [ncIota, hP])
  · have e1 : oldCond (Set.Subset.refl (N.S₀ s))
        (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (N.alphaF s s'))
        (famConds0 N s) (j + 1) v h =
        fullAt C.K (N.S₀ s) (StageRing (j + 1))
          (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
            (N.alphaF s (j + 1))) v := by
      unfold oldCond famConds0 stageCondsK condK
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hP)]
    have e2 : ncStd N s j v =
        fullAt C.K (N.S₀ s) (Acoef (j + 1))
          (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
            (N.alphaF s (j + 1))) v := by
      unfold ncStd standardOldAt ncLabel
      simp only [hP, ↓reduceIte]
      rfl
    rw [e1, e2]
    exact fullAtCond (Set.Subset.refl (N.S₀ s)) (stageEquiv (j + 1)) (ncM N s j)
      (ncM_smul N s j) v

/-- **The residual comparison at one precision** (tex 4385–4414): the actual-conditions Selmer
complex of `C_∅` over `StageRing (j + 1)` and the reference Selmer complex over `A_{j+1}` have the
same residual finiteness and ranks. Kind: PROVED. -/
theorem nc_residual (s j : ℕ) (n : ℤ) :
    (Module.Finite (ResidueField (StageRing (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (N.S₀ s) (StageRing (j + 1)) (famM0 N s (j + 1))
          (actualFormConds (Set.Subset.refl (N.S₀ s))
            (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (N.alphaF s s'))
            (famConds0 N s) (j + 1)))) n) ↔
      Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (N.alphaF s (j + 1)) (fun v _ => ncStd N s j v))) n)) ∧
    Module.finrank (ResidueField (StageRing (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (N.S₀ s) (StageRing (j + 1)) (famM0 N s (j + 1))
          (actualFormConds (Set.Subset.refl (N.S₀ s))
            (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (N.alphaF s s'))
            (famConds0 N s) (j + 1)))) n) =
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (N.alphaF s (j + 1)) (fun v _ => ncStd N s j v))) n) :=
  actualForm_residual (fun v h => ncOldCond N s j v h) n

/-- **`GenCxResidualIso` for the padless `C_∅`** (tex 4385–4414): from finite residual cohomology of
the reference complexes with ranks `Rk`; the chain index is empty, so there is no new place and no
distinctness condition. Kind: PROVED. -/
theorem genCxResidualIso_nc (s : ℕ) {Rk : ℕ → ℤ → ℕ}
    (hfin : ∀ j n, Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
      (selCx (actualSelData (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
        (N.alphaF s (j + 1)) (fun v _ => ncStd N s j v))) n))
    (hrank : ∀ j n, Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
      (selCx (actualSelData (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
        (N.alphaF s (j + 1)) (fun v _ => ncStd N s j v))) n) = Rk (j + 1) n) :
    GenCxResidualIso C.K (N.S₀ s) (N.S₀ s) (famM0 N s) (famConds0 N s) (placeE N s) (famXE N s)
      (famEUE N s) Rk :=
  genCxResidualIso_of_actualForm (Set.Subset.refl (N.S₀ s))
    (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (N.alphaF s s'))
    (famConds0 N s) (placeE N s) (hwE N s) (famEUE N s) (fun s' j => by rw [famEUE_i]; rfl)
    (fun j _ _ => j.1.elim) (fun _ hv => Or.inl hv)
    (fun s' hs' n => match s', hs' with
      | 0, h => absurd rfl h.ne
      | j + 1, _ => (nc_residual N s j n).1.2 (hfin j n))
    (fun s' hs' n => match s', hs' with
      | 0, h => absurd rfl h.ne
      | j + 1, _ => (nc_residual N s j n).2.trans (hrank j n))

omit [(Ecurve ℓ).IsElliptic] in
/-- `E[2]` is defined over `K_{S₀ s}`. Kind: PROVED. -/
theorem nc_fullTorsion_two (s : ℕ) :
    FullTorsion C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) 2 := by
  simpa using (N.full s).full 1

/-- **The reference complexes have finite residual cohomology** (Milne ADT I.2.1 and I.4.15).
Kind: PROVED from the prints. -/
theorem ncRef_finite (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (s : ℕ) (hSfin : (N.S₀ s).Finite) (j : ℕ) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (N.alphaF s (j + 1)) (fun v _ => ncStd N s j v))) n) := by
  have hT : FullTorsion C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ (j + 1)) :=
    (N.full s).full (j + 1)
  have hM : FullTorsion C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ j) := (N.full s).full j
  have hE2 := nc_fullTorsion_two N s
  have h2 : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ N.S₀ s := fun v hv =>
    ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
      (stW (ℓ := ℓ) (C := C)) v hv
  let A := Acoef (j + 1)
  let M₀ := Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1) (N.alphaF s (j + 1))
  let c := fun (v : Places C.K (N.S₀ s)) (_ : v.1 ∈ N.S₀ s) => ncStd N s j v
  have : Finite A := inferInstanceAs (Finite (Acoef (j + 1)))
  have : Finite M₀ := inferInstanceAs (Finite M₀)
  have hfinRes : ResidualCohomologyFinite (selCx (galoisSelData C.K (N.S₀ s) A
      (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1) (N.alphaF s (j + 1)))
      (actualConditions (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
        (N.alphaF s (j + 1)) c))) := by
    refine ZInQ.Contrib.RC53Assist.ResidualFiniteness.galoisSelmer_residualCohomologyFinite C.K
      (N.S₀ s) (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
        (N.alphaF s (j + 1))) hloc hglob hSfin ?_ _ ?_
    · obtain ⟨e, he⟩ := ZInQ.Contrib.RC53Assist.InnerLimitArith.card_mcoef_eq_two_pow
        (stW (ℓ := ℓ) (C := C)) (j + 1) (N.alphaF s (j + 1))
      intro v hv
      have he' : Nat.card (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (N.alphaF s (j + 1))) = 2 ^ e := he
      rw [he', Nat.cast_pow, Nat.cast_ofNat] at hv
      exact h2 v (v.isPrime.mem_of_pow_mem e hv)
    · intro v
      change ResidualCohomologyFinite (urOutside (Set.Subset.refl (N.S₀ s)) A M₀ c v).U
      have heq : (urOutside (Set.Subset.refl (N.S₀ s)) A M₀ c v).U = (c v v.2).U := by
        simp only [urOutside, dite_eq_left v.2]
      rw [heq]
      exact fun m => (standardOldAt_residual_bound (Set.Subset.refl (N.S₀ s))
        (stW (ℓ := ℓ) (C := C)) j (N.alphaF s (j + 1)) hT hM hE2 v (ncLabel N s v)
        (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := F) (x := x) (C := C)) v.1)
        (2 ^ (j + 1)) (ncIota N s j v) (ncIota_smul N s j v) hloc hlcd m).1
  exact (Module.Finite.equiv_iff (residualHomologyEquiv _ n)).mp (hfinRes n)

/-- **The residual ranks of the padless `C_∅` are those of the reference complex**
(tex 4385–4414). Kind: PROVED. -/
theorem resRk_nc_eq (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (j : ℕ) (hSfin : (N.S₀ (j + 1)).Finite) (n : ℤ) :
    resRk (fun s => cx0 N s) (j + 1) n =
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (Set.Subset.refl (N.S₀ (j + 1))) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (N.alphaF (j + 1) (j + 1)) (fun v _ => ncStd N (j + 1) j v))) n) := by
  have hI := genCxResidualIso_nc N (j + 1)
    (Rk := fun s' n => Module.finrank (ResidueField (Acoef (s' - 1 + 1))) (residualCohomologyAt
        (selCx (actualSelData (Set.Subset.refl (N.S₀ (j + 1))) (stW (ℓ := ℓ) (C := C))
          (s' - 1 + 1) (N.alphaF (j + 1) (s' - 1 + 1))
          (fun v _ => ncStd N (j + 1) (s' - 1) v))) n))
    (fun j' n => ncRef_finite N hloc hglob hlcd (j + 1) hSfin j' n)
    (fun j' n => rfl)
  refine (resRk_eq (fun s => cx0 N s) (j + 1) n).trans ?_
  exact hI.rank_eq (j + 1) n

end ZInQ.Contrib.OneProof.Ms7Mx.E9

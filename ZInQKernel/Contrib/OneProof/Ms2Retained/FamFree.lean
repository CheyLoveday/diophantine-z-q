import ZInQKernel.Contrib.OneProof.MsFamilySelmer.FamilyStageChar
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.KummerFreeStaged

/-!
# The family stage complexes have free terms

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451; "A flat `A`-module
is free, including in infinite rank … A continuous finite-coefficient cochain module is a filtered
union of modules of functions on finite clopen partitions, hence is flat", tex 4409–4414), for the
family stage complexes over `R[G] = (StageRing s)[G]` (tex 2728–2729, 2789–2794, 3430–3440,
3470–3498).

The local-ring facts about `R[G]` (local, with nilpotent maximal ideal) are hypotheses here.

* `famMG_free`, `famMG_flat` (PROVED): the family module is free over `R[G]` (the rank-two basis
  `famBasis` from `scalarBasisA`);
* `free_famLoc`, `free_famGenuineLq` (PROVED): the local continuous cochains of the family module
  at a place of `S s` have free terms (`free_contCochains`);
* **`famCondsG_free`** (PROVED): the family old conditions have free terms: the scalar extension
  `R[G] ⊗_R U_v` of a free `R`-module at a Kummer place (`famConds_free`), the local cochains
  elsewhere;
* **`famCxG_free`**, **`famCxU_free`** (PROVED): the terms of the family stage complexes are free
  over `R[G]` at every stage `s ≠ 0`, for finitely many places of `S₀ s` and finitely many chain
  indices (`free_selmerCochains`, as `genCx_free`);
* `FamRingLocalNil` (definition, the local-ring hypothesis at a stage); **`famCxU_flat_of_finite`**,
  **`famCxU_flat_of_pinned`**, **`famCxU_flat_of_pinned'`** (PROVED): the flat versions, under
  `StagedSupportPinned P S₁` and `[Finite P.ι]`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Retained

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.MsFamilySelmer
open ZInQ.Contrib.OneProof.MsFamilySelmer (famCharStage famCxU SquaresFixedAbove2N)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (free_natX free_contCochains free_selmerCochains)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree (famConds_free s0_finite_of_pinned)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (StagedSupportPinned)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (P : StagedPresentation C D F x Ψ)

section General

variable (s : ℕ) (αG : GKS C.K (P.S₀ s) →* (FamRingA s F.b)ˣ)

/-- **The family module is free over `R[G]`** (tex 2722–2727, 2789): the rank-two basis of
`famBasis` built from the scalar basis `scalarBasisA P s`. Kind: PROVED. -/
theorem famMG_free : Module.Free (FamRing s F.b) (famMG P s αG) :=
  famMcoef_free αG (scalarBasisA P s)

/-- The family module is flat over `R[G]`. Kind: PROVED. -/
theorem famMG_flat : Module.Flat (FamRing s F.b) (famMG P s αG) :=
  have := famMG_free P s αG
  inferInstance

variable [IsOpenKer αG]

/-- **The local continuous cochains of the family module are free** (tex 4409–4414): at a place
`w` of `S s`, `C^•_cont(G_{K_w}, M)` of the flat discrete family module, over the local ring
`R[G]` with nilpotent maximal ideal (`free_contCochains`). Kind: PROVED. -/
theorem free_famLoc [IsLocalRing (FamRing s F.b)]
    (hnil : IsNilpotent (IsLocalRing.maximalIdeal (FamRing s F.b))) (w : Places C.K (P.S s))
    (n : ℤ) : Module.Free (FamRing s F.b)
      ((locAt C.K (P.S s) (FamRing s F.b) (famMG P s αG) w).X n) := by
  have : Module.Flat (FamRing s F.b) (ResMod (locMap C.K (P.S s) w.1) (famMG P s αG)) :=
    famMG_flat P s αG
  exact free_natX _ (fun k => free_contCochains (R := FamRing s F.b) (G := Gloc C.K w.1)
    (M := ResMod (locMap C.K (P.S s) w.1) (famMG P s αG)) hnil k) n

/-- The same for the genuine local complex `genuineLq` at a place of `S s` (tex 3470–3498,
4409–4414). Kind: PROVED. -/
theorem free_famGenuineLq [IsLocalRing (FamRing s F.b)]
    (hnil : IsNilpotent (IsLocalRing.maximalIdeal (FamRing s F.b))) (w : Places C.K (P.S s))
    (n : ℤ) : Module.Free (FamRing s F.b)
      ((genuineLq C.K (P.S s) (FamRing s F.b) (famMG P s αG) w).X n) := by
  have : Module.Flat (FamRing s F.b) (ResMod (locMap C.K (P.S s) w.1) (famMG P s αG)) :=
    famMG_flat P s αG
  exact free_natX _ (fun k => free_contCochains (R := FamRing s F.b) (G := Gloc C.K w.1)
    (M := ResMod (locMap C.K (P.S s) w.1) (famMG P s αG)) hnil k) n

/-- **The family old conditions have free terms** over `R[G]` at every stage `s ≠ 0`
(tex 2743–2760, 3430–3440, 4409–4414): at a Kummer place the condition is the scalar extension
`R[G] ⊗_R U_v` of the address condition, whose terms are free over `R` (`famConds_free`), and a
base change of a free module is free; at the other places it is the full condition, the local
continuous cochains of the free family module (`free_famLoc`). Kind: PROVED. -/
theorem famCondsG_free [NeZero s] [IsLocalRing (FamRing s F.b)]
    (hnil : IsNilpotent (IsLocalRing.maximalIdeal (FamRing s F.b))) (hloc : Loc2NHyp P s αG)
    (v : Places C.K (P.S₀ s)) (n : ℤ) :
    Module.Free (FamRing s F.b) (((famCondsG P s αG hloc).U v).X n) := by
  change Module.Free (FamRing s F.b) ((famCondAt P s αG hloc v).U.X n)
  by_cases hv : v.1 ∈ P.Pk
  · have h : famCondAt P s αG hloc v = bcCond P s αG hloc v hv := dite_eq_left hv
    rw [h]
    have := famConds_free P s v n
    change Module.Free (FamRing s F.b)
      (FamRing s F.b ⊗[StageRing s] (((famConds P s s).U v).X n))
    exact Module.Free.of_basis (Algebra.TensorProduct.basis (FamRing s F.b)
      (Module.Free.chooseBasis (StageRing s) (((famConds P s s).U v).X n)))
  · have h : famCondAt P s αG hloc v =
        fullAt C.K (P.S s) (FamRing s F.b) (famMG P s αG) ⟨v.1, P.hS s v.2⟩ := dite_eq_right hv
    rw [h]
    exact free_famLoc P s αG hnil ⟨v.1, P.hS s v.2⟩ n

/-- **The family support complexes have free terms** over `R[G]` at every stage `s ≠ 0`, for
finitely many places of `S₀ s` and finitely many chain indices (tex 3470–3498, 4391–4414): the
global and local continuous cochains of the free family module are free (`free_contCochains`), the
old conditions are free (`famCondsG_free`), the unramified complexes `[W --(Φ−1)--> W]` of the free
family unramified representations are free (`frobCx_X_free`), hence so are the Selmer cochains
(`free_selmerCochains`); the family analogue of `genCx_free`. Kind: PROVED. -/
theorem famCxG_free [NeZero s] [Fintype (Places C.K (P.S₀ s))] [Fintype P.ι]
    [Module.Injective (FamRing s F.b) (FamRing s F.b)] [IsLocalRing (FamRing s F.b)]
    (hnil : IsNilpotent (IsLocalRing.maximalIdeal (FamRing s F.b))) (hloc : Loc2NHyp P s αG)
    (T : Finset P.ι) (n : ℤ) :
    Module.Free (FamRing s F.b) ((famCxG P s αG hloc T).X n) := by
  have := famMG_flat P s αG
  refine free_selmerCochains hnil _ _ _ _ _ (fun v m => ?_) n
  rcases v with v | j
  · exact famCondsG_free P s αG hnil hloc v m
  · change Module.Free (FamRing s F.b)
      ((condCxS C.K (P.S s) (FamRing s F.b) (famMG P s αG) (P.place s) (famXG P s αG) j
        (decide (j.1 ∈ T))).X m)
    cases decide (j.1 ∈ T)
    · exact frobCx_X_free (frob (eUr C.K (P.place s j).1) (famXG P s αG j)) m
    · exact free_famGenuineLq P s αG hnil (P.place s j) m

end General

section Universal

/-- **The family stage complexes of the universal family character have free terms** over
`R[G] = (StageRing s)[G]` at every stage `s ≠ 0`, for finitely many places of `S₀ s` and finitely
many chain indices, given that `R[G]` is local with nilpotent maximal ideal (tex 2728–2729,
3430–3440, 3470–3498, 4391–4414). Kind: PROVED. -/
theorem famCxU_free (s : ℕ) [NeZero s] [Fintype (Places C.K (P.S₀ s))] [Fintype P.ι]
    [IsLocalRing (FamRing s F.b)] (hnil : IsNilpotent (IsLocalRing.maximalIdeal (FamRing s F.b)))
    (sq : F.Q → KS C.K (P.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (P.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (hfix : SquaresFixedAbove2N P s sq) (T : Finset P.ι) (n : ℤ) :
    Module.Free (FamRing s F.b) ((famCxU P s sq hsq hsq0 hfix T).X n) :=
  famCxG_free P s (famCharStage P s sq hsq hsq0) hnil _ T n

/-- **The flat version for a finite support** (tex 4391–4414). Kind: PROVED. -/
theorem famCxU_flat_of_finite (s : ℕ) [NeZero s] (hS₀ : (P.S₀ s).Finite) [Finite P.ι]
    [IsLocalRing (FamRing s F.b)] (hnil : IsNilpotent (IsLocalRing.maximalIdeal (FamRing s F.b)))
    (sq : F.Q → KS C.K (P.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (P.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (hfix : SquaresFixedAbove2N P s sq) (T : Finset P.ι) (n : ℤ) :
    Module.Flat (FamRing s F.b) ((famCxU P s sq hsq hsq0 hfix T).X n) := by
  let _ : Fintype (Places C.K (P.S₀ s)) := hS₀.fintype
  let _ : Fintype P.ι := Fintype.ofFinite _
  have := famCxU_free P s hnil sq hsq hsq0 hfix T n
  infer_instance

/-- **The family stage complexes have flat terms under a pinned support** (tex 2729–2741,
4391–4414, 4470–4472): with `StagedSupportPinned P S₁` and finitely many chain indices, at a stage
`s ≠ 0` where `R[G]` is local with nilpotent maximal ideal, every term of `famCxU` is flat over
`R[G]`. Kind: PROVED. -/
theorem famCxU_flat_of_pinned [Finite P.ι] {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hpin : StagedSupportPinned P S₁) (s : ℕ) [NeZero s] [IsLocalRing (FamRing s F.b)]
    (hnil : IsNilpotent (IsLocalRing.maximalIdeal (FamRing s F.b)))
    (sq : F.Q → KS C.K (P.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (P.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (hfix : SquaresFixedAbove2N P s sq) (T : Finset P.ι) (n : ℤ) :
    Module.Flat (FamRing s F.b) ((famCxU P s sq hsq hsq0 hfix T).X n) :=
  famCxU_flat_of_finite P s (s0_finite_of_pinned P hpin s) hnil sq hsq hsq0 hfix T n

/-- **The local-ring hypothesis on the family stage ring** `(StageRing s)[G]`: it is local and its
maximal ideal is nilpotent (tex 4385–4391 for the group ring of the finite `2`-group `G` over the
local Artinian `A_s`). Kind: definition (Prop). -/
def FamRingLocalNil (s b : ℕ) : Prop :=
  ∃ h : IsLocalRing (FamRing s b), IsNilpotent (@IsLocalRing.maximalIdeal (FamRing s b) _ h)

/-- **The flatness at every stage under a pinned support** (tex 4391–4414), in the shape of
`stagedCx_flat_of_pinned`: given the local-ring hypothesis at every stage `s ≠ 0`. Kind: PROVED. -/
theorem famCxU_flat_of_pinned' [Finite P.ι] {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hpin : StagedSupportPinned P S₁) (hR : ∀ s [NeZero s], FamRingLocalNil s F.b) :
    ∀ s [NeZero s] (sq : F.Q → KS C.K (P.S₀ s))
      (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (P.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
      (hsq0 : ∀ q : F.Q, sq q ≠ 0) (hfix : SquaresFixedAbove2N P s sq) (T : Finset P.ι) (n : ℤ),
      Module.Flat (FamRing s F.b) ((famCxU P s sq hsq hsq0 hfix T).X n) := by
  intro s _ sq hsq hsq0 hfix T n
  obtain ⟨_, hnil⟩ := hR s
  exact famCxU_flat_of_pinned P hpin s hnil sq hsq hsq0 hfix T n

end Universal

end ZInQ.Contrib.OneProof.Ms2Retained

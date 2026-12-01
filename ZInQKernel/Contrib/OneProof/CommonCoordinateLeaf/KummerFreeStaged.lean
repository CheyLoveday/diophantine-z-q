import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.KummerFreeStage
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.RankBound
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.PinnedStagedBound

/-!
# The staged support complexes have flat terms

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451; "A flat `A`-module
is free, including in infinite rank … A continuous finite-coefficient cochain module is a filtered
union of modules of functions on finite clopen partitions, hence is flat", tex 4409–4414), the old
conditions (tex 2743–2760, 3413–3468) and the support shape (tex 2729–2741, 4470–4472).

* **`famConds_free`** (PROVED): the old conditions of the stage have free terms (the Kummer term
  by `free_kumTerm_stage`);
* **`stagedCx_free_of_hold`**, **`stagedCx_free`**, **`stagedCx_flat_of_finite`** (PROVED): the terms
  of `stagedCx P s T` are free, hence flat, for `s ≠ 0`, finite `S₀ s` and finitely many indices;
* `s0_finite_of_pinned` (PROVED); **`stagedCx_flat_of_pinned`**, **`stagedCx_empty_flat_of_pinned`**
  (PROVED): the flatness inputs `hflat` of `RankBound.lean` and `PinnedRelaxed.lean` under
  `StagedSupportPinned P S₁` and `[Finite P.ι]`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree

open NumberField IsDedekindDomain TensorProduct
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion MilneADT_I_2_8)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef unitPowHom)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage alphaShap stageCondsK stageIsoA
  PsiTrivialAt2N univChar)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (StagedSupportPinned)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

/-- **The old conditions of the staged presentation have free terms** at every stage `s ≠ 0`
(tex 2743–2760, 3413–3438, 4409–4414): at the precision `s` the family `famConds P s` is lane
E2's `stageCondsK` over `StageRing s ≃ A_s`, so `free_condK_X` applies, with `M_s` free over
`StageRing s` (`famM_free`). This is the input `hold` of `genCx_free`. Kind: PROVED. -/
theorem famConds_free (s : ℕ) [NeZero s] (v : Places C.K (P.S₀ s)) (n : ℤ) :
    Module.Free (StageRing s) (((famConds P s s).U v).X n) := by
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
  let _ := acoefTop (j + 1)
  have := acoefTop_discrete (j + 1)
  let _ := stageIsoA (j + 1)
  have : Module.Flat (StageRing (j + 1))
      (Mcoef C.K (P.S₀ (j + 1)) ((Ecurve ℓ).baseChange C.K) (j + 1) (P.alphaF (j + 1) (j + 1))) :=
    inferInstance
  exact free_condK_X (P.hS (j + 1)) ((Ecurve ℓ).baseChange C.K) (j + 1) (P.sh (j + 1))
    (P.hs (j + 1)) (P.hs0 (j + 1)) (HasFullTwoTorsion.full (j + 1)) (P.ξ (j + 1))
    (P.ψf (j + 1) (j + 1)) P.Pk (P.hΨ (j + 1) (j + 1)) (StageRing (j + 1))
    (stageRing_isNilpotent_maximalIdeal (j + 1)) v n

/-- **The staged support complexes have free terms, given free old conditions** (tex 3470–3498,
4391–4414): `genCx_free` at the objects of the stage. Kind: PROVED. -/
theorem stagedCx_free_of_hold (s : ℕ) [NeZero s] [Fintype (Places C.K (P.S₀ s))] [Fintype P.ι]
    (hold : ∀ (v : Places C.K (P.S₀ s)) (m : ℤ),
      Module.Free (StageRing s) (((famConds P s s).U v).X m))
    (T : Finset P.ι) (n : ℤ) : Module.Free (StageRing s) ((stagedCx P s T).X n) :=
  genCx_free C.K (P.S₀ s) (P.S s) (famM P s) (famConds P s) (P.place s) (famX P s) (famEU P s) s
    hold T n

/-- **The staged support complexes have free terms** at every stage `s ≠ 0`, for finitely many
places of `S₀ s` and finitely many chain indices (tex 3470–3498, 4391–4414). Kind: PROVED. -/
theorem stagedCx_free (s : ℕ) [NeZero s] [Fintype (Places C.K (P.S₀ s))] [Fintype P.ι]
    (T : Finset P.ι) (n : ℤ) : Module.Free (StageRing s) ((stagedCx P s T).X n) :=
  stagedCx_free_of_hold P s (famConds_free P s) T n

/-- **The staged support complexes have flat terms** at every stage `s ≠ 0` when `S₀ s` is finite
and the chain has finitely many indices (tex 4391–4414). Kind: PROVED. -/
theorem stagedCx_flat_of_finite (s : ℕ) [NeZero s] (hS₀ : (P.S₀ s).Finite) [Finite P.ι]
    (T : Finset P.ι) (n : ℤ) : Module.Flat (StageRing s) ((stagedCx P s T).X n) := by
  let _ : Fintype (Places C.K (P.S₀ s)) := hS₀.fintype
  let _ : Fintype P.ι := Fintype.ofFinite _
  have := stagedCx_free P s T n
  infer_instance

omit [(Ecurve ℓ).IsElliptic] in
/-- **A pinned support is finite at every stage** (tex 2729–2741, 4470–4472): `S₀ s` lies in the
finite `S₁` together with the places above the moving prime. Kind: PROVED. -/
theorem s0_finite_of_pinned {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hpin : StagedSupportPinned P S₁) (s : ℕ) : (P.S₀ s).Finite := by
  have hr := Ψ.r_prime s
  have hpf : (placesOf C.K ((Ψ.r s : ℕ) : ℤ)).Finite := by
    have := ZInQ.Contrib.CloudB3E1RingClass.finite_setOf_natCast_mem (K := C.K) hr.ne_zero
    simpa [placesOf] using this
  exact (hpin.1.union hpf).subset (hpin.2 s)

/-- **Flatness of the staged terms in the shape the assembly takes** (tex 4391–4414): for the
staged presentation with pinned support and finitely many chain indices, every term of every
staged support complex `stagedCx P s T`, `s ≠ 0`, is flat over `StageRing s`. No further
hypotheses. Kind: PROVED. -/
theorem stagedCx_flat_of_pinned [Finite P.ι] {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hpin : StagedSupportPinned P S₁) :
    ∀ s [NeZero s] (T : Finset P.ι) (m : ℤ), Module.Flat (StageRing s) ((stagedCx P s T).X m) :=
  fun s _ T m => stagedCx_flat_of_finite P s (s0_finite_of_pinned P hpin s) T m

/-- **The same for `C_∅`** (tex 4391–4414): the input `hflat` of `exists_staged_st0_of_bound` and
`exists_staged_st0_of_pinned`. Kind: PROVED. -/
theorem stagedCx_empty_flat_of_pinned [Finite P.ι] {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hpin : StagedSupportPinned P S₁) :
    ∀ s [NeZero s] (m : ℤ), Module.Flat (StageRing s) ((stagedCx P s ∅).X m) :=
  fun s _ m => stagedCx_flat_of_pinned P hpin s ∅ m

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree

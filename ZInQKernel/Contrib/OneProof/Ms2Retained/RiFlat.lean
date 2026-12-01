import ZInQKernel.Contrib.OneProof.MsEq35.Package
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StagedModelsFinal

/-!
# The primitive stage complexes of a ring instance have free terms

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451: "A flat `A`-module
is free, including in infinite rank [...] A continuous finite-coefficient cochain module is a
filtered union of modules of functions on finite clopen partitions, hence is flat", tex 4409–4414),
the coefficients and old conditions of Section `sec:arithmetic` (tex 2720–2760) and the support
of the stage (tex 2729–2741, 4470–4472).

The primitive stage complex `riCx P s` of a ring instance (`MsEq35/Presentation.lean`) is the
support complex `genCx` over `G_{K, S₀ s}` with the old conditions `riConds P s` and no new
places. Its terms are free over the stage ring as soon as `S₀ s` is finite: the coefficient module
is free of rank two, the continuous cochains of a free module over an Artin local ring are free,
and the Kummer condition terms are free (`KummerFree.free_condK_X`).

The presentation `RIPresentation` leaves the support `S₀ s` free (it only contains the moving
support). The text's support is the places above `2N` together with the places above the moving
prime of the stage (tex 2729–2741, 4470–4472). `RISupportPinned P S₁` records this shape, as
`StagedSupportPinned` does for the staged presentations.

* `RISupportPinned P S₁` (definition): `S₁` finite and `S₀ s ⊆ S₁ ∪ {places above r_s}`;
* `riS0_finite_of_pinned` (PROVED);
* **`riConds_free`** (PROVED): the old condition terms are free at every stage `s ≠ 0`;
* **`riCx_free`**, **`riCx_flat_of_finite`**, **`riCx_flat_of_pinned`** (PROVED): the terms of
  `riCx P s` are free, hence flat, over `StageRing s`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Retained

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.MsEq35
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3E2.NormCochain (stageIsoA)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} {h k : ℤ}

/-- **The text's support shape at a ring instance** (tex 2729–2741, 4470–4472): every `S₀ s` lies
in one finite set `S₁` (the places above `2N`) together with the places above the moving prime
`r_s` of the stage. Kind: definition (a proposition). -/
def RISupportPinned (P : RIPresentation ℓ h k) (S₁ : Set (HeightOneSpectrum (𝓞 P.K))) : Prop :=
  S₁.Finite ∧ ∀ s, P.S₀ s ⊆ S₁ ∪ placesOf P.K (P.Ψ.r s : ℤ)

/-- **A pinned support is finite at every stage** (tex 2729–2741). Kind: PROVED. -/
theorem riS0_finite_of_pinned (P : RIPresentation ℓ h k) {S₁ : Set (HeightOneSpectrum (𝓞 P.K))}
    (hpin : RISupportPinned P S₁) (s : ℕ) : (P.S₀ s).Finite := by
  have hr := P.Ψ.r_prime s
  have hpf : (placesOf P.K ((P.Ψ.r s : ℕ) : ℤ)).Finite := by
    have := ZInQ.Contrib.CloudB3E1RingClass.finite_setOf_natCast_mem (K := P.K) hr.ne_zero
    simpa [placesOf] using this
  exact (hpin.1.union hpf).subset (hpin.2 s)

variable [(Ecurve ℓ).IsElliptic] (P : RIPresentation ℓ h k)

/-- **The old conditions of a ring instance have free terms** at every stage `s ≠ 0`
(tex 2743–2760, 4409–4414): at the precision `s` the family `riConds P s` is lane E2's
`stageCondsK`, so `KummerFree.free_condK_X` applies. Kind: PROVED. -/
theorem riConds_free (s : ℕ) [NeZero s] (v : Places P.K (P.S₀ s)) (n : ℤ) :
    Module.Free (StageRing s) (((riConds P s s).U v).X n) := by
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
  let _ := acoefTop (j + 1)
  have := acoefTop_discrete (j + 1)
  let _ := stageIsoA (j + 1)
  have : Module.Flat (StageRing (j + 1))
      (Mcoef P.K (P.S₀ (j + 1)) ((Ecurve ℓ).baseChange P.K) (j + 1) (P.alphaF (j + 1) (j + 1))) :=
    inferInstance
  exact ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree.free_condK_X
    (subset_refl (P.S₀ (j + 1))) ((Ecurve ℓ).baseChange P.K) (j + 1) (P.sh (j + 1))
    (P.hs (j + 1)) (P.hs0 (j + 1)) (HasFullTwoTorsion.full (j + 1)) (P.ξ (j + 1))
    (P.ψf (j + 1) (j + 1)) P.Pk (P.hΨ (j + 1) (j + 1)) (StageRing (j + 1))
    (stageRing_isNilpotent_maximalIdeal (j + 1)) v n

/-- **The primitive stage complexes of a ring instance have free terms** at every stage `s ≠ 0`
when `S₀ s` has finitely many places (tex 2720–2760, 4391–4414): `genCx_free` with no new places.
Kind: PROVED. -/
theorem riCx_free (s : ℕ) [NeZero s] [Fintype (Places P.K (P.S₀ s))] (n : ℤ) :
    Module.Free (StageRing s) ((riCx P s).X n) := by
  let X : ∀ s' (j : Empty × Bool), TopRep.{0} (StageRing s')
      (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr P.K (noPlace P s j).1) := fun _ j => j.1.elim
  have : ∀ s' (j : Empty × Bool), Module.Free (StageRing s') (X s' j).V := fun _ j => j.1.elim
  exact genCx_free P.K (P.S₀ s) (P.S₀ s) (riM P s) (riConds P s) (noPlace P s)
    X (fun _ j => j.1.elim) s (riConds_free P s) ∅ n

/-- **The primitive stage complexes have flat terms** when `S₀ s` is finite (tex 4391–4414).
Kind: PROVED. -/
theorem riCx_flat_of_finite (s : ℕ) [NeZero s] (hS₀ : (P.S₀ s).Finite) (n : ℤ) :
    Module.Flat (StageRing s) ((riCx P s).X n) := by
  let _ : Fintype (Places P.K (P.S₀ s)) := hS₀.fintype
  have := riCx_free P s n
  infer_instance

/-- **Flatness under the pinned support** (tex 2729–2741, 4391–4414): every term of every
primitive stage complex `riCx P s`, `s ≠ 0`, is flat over `StageRing s`. Kind: PROVED. -/
theorem riCx_flat_of_pinned {S₁ : Set (HeightOneSpectrum (𝓞 P.K))} (hpin : RISupportPinned P S₁) :
    ∀ s [NeZero s] (n : ℤ), Module.Flat (StageRing s) ((riCx P s).X n) :=
  fun s _ n => riCx_flat_of_finite P s (riS0_finite_of_pinned P hpin s) n

end ZInQ.Contrib.OneProof.Ms2Retained

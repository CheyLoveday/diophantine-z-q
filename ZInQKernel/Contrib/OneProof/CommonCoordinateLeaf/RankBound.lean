import ZInQKernel.Contrib.CloudB3E1Torsion.RetainedModels
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate16Model
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate19Staged

/-!
# Fixing the model ranks along the ultrafilter, and where the rank bound must come from

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451; the rank sentence
is tex 4401–4406: "For one fixed active support and binary family, retain a tuple whose model
ranks are bounded over the finite coefficient stages. … This assertion imposes no rank bound
uniform over all active supports."), Lemma `ex:limits-residual-bound` (tex 4453–4560), and the
coefficient conventions of tex 2720–2741 (the moving prime `r_i` varies with the precision).

Lane RC31's `exists_gradedModel` gives, at one stage, a model of rank `dim_k Hⁿ(k ⊗ X)` in degree
`n`. The inner limit needs one rank tuple on a set of the ultrafilter. This file proves the
passage from a uniform residual bound to such models, for any family of complexes over the stage
rings, and isolates the bound itself as a statement about the staged presentation.

* `resRk Y s n` (definition): `dim_k Hⁿ(k ⊗ Y s)` at the stages `s ≠ 0`, `0` at `s = 0`.
* **`nonempty_retainedModel_of_residual`** (PROVED): at one stage, flat terms, finite residual
  cohomology vanishing in degrees `−1` and `4` give a retained model whose ranks are the
  residual ranks (lane RC31's model with its standard bases).
* **`exists_minimal_retainedModels_of_bound`** (PROVED): residual ranks bounded by one `B` on a
  `U`-large set of positive stages give one rank tuple `r`, a `U`-large subset `G′` on which the
  residual ranks are `r`, and retained models of these ranks at every stage of `G′`.
* **`exists_shaped_st0_of_bound`** (PROVED): the same for the initial states of the chains (the
  models of `C_∅` in the shape of a block complex), on a `U`-large subset, for any class and
  functional. Unlike `exists_genuine_st0_eventually` it allows the complex to depend on the stage
  in any way, so it applies to `stagedCx P s ∅`, whose support `S₀ s` moves with `s`.
* For the staged presentation: `StagedResidualBound P T G` (definition: one `B` bounds every
  residual rank of `stagedCx P s T` over `s ∈ G`); **`retainedModelsExist_staged_of_bound`**,
  **`exists_staged_st0_of_bound`** (PROVED) reduce the rank fixing to it.

**The obstruction.** `StagedResidualBound` is not a consequence of `StagedPresentation`. The
support `S₀ s` is free data: the only constraints are `Ψ.Sr s ⊆ S₀ s`, the rationality of
`E[2^∞]` over `K_{S₀ s}` and a complex conjugation. Nothing bounds `S₀ s` uniformly in `s`, nor
even makes it finite. The residual cohomology of `stagedCx P s T` is that of `E[2]` with the
full conditions at the places of `S₀ s` outside the Kummer places, so it is expected to grow with
`S₀ s` (the `S₀ s`-unit rank enters `h¹(G_{K,S₀ s}, E[2])`; no lower bound is formalized here). The existing bound for a fixed stage (`standardOld_producerBounds_staged`) depends on
`P.S s` through the global and local rank bounds and a sum over the places of `P.S s`, so it is
not uniform in `s`. The text works with `S₀ = ` the places above `2N`, the moving prime and the
derivative primes (tex 4470–4472), for which the count in the proof of Lemma
`ex:limits-residual-bound` (`h¹(G_{K,S₀}, E[2]) ≤ 4s`, the local table) depends on the moving
prime only through one prime. `StagedSupportPinned P S₁` records that support shape;
`PinnedResidualBoundStatement P` (a statement, NOT proved) is the bound it should give.

Kinds: definitions and PROVED; `PinnedResidualBoundStatement` is a statement.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf

open Filter IsLocalRing
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt GradedModel exists_gradedModel
  bounded_rank_tuples_fixed)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Contrib.CloudB3E1Torsion (fourFreeReindex)

/-! ### At one stage -/

/-- **A retained model of the residual ranks** (tex 4391–4399): over a local ring with nilpotent
maximal ideal, a complex with flat terms and finite residual cohomology, vanishing in degrees `−1`
and `4`, has a retained model with ranks `r i = dim_k Hⁱ(k ⊗ X)` in degrees `0, …, 3`.
Kind: PROVED. -/
theorem nonempty_retainedModel_of_residual {A : Type} [CommRing A] [IsLocalRing A]
    (hnil : IsNilpotent (maximalIdeal A)) (X : GCx A) [∀ n, Module.Flat A (X.X n)]
    (hfin : ∀ n, Module.Finite (ResidueField A) (residualCohomologyAt X n))
    (hlo : Module.finrank (ResidueField A) (residualCohomologyAt X (-1)) = 0)
    (hhi : Module.finrank (ResidueField A) (residualCohomologyAt X 4) = 0)
    (r : Fin 4 → ℕ)
    (h0 : Module.finrank (ResidueField A) (residualCohomologyAt X 0) = r 0)
    (h1 : Module.finrank (ResidueField A) (residualCohomologyAt X 1) = r 1)
    (h2 : Module.finrank (ResidueField A) (residualCohomologyAt X 2) = r 2)
    (h3 : Module.finrank (ResidueField A) (residualCohomologyAt X 3) = r 3) :
    Nonempty (RetainedModel X (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))) := by
  obtain ⟨R, hR⟩ := exists_gradedModel hnil X hfin
  exact ⟨{ Y := R.modelCx
           R := R.retract
           b := fourFreeReindex
            (FourFree.ofMatCx R.rank R.dC R.dC_sq (by rw [hR]; exact hlo) (by rw [hR]; exact hhi))
            (finCongr (by rw [hR]; exact h0)) (finCongr (by rw [hR]; exact h1))
            (finCongr (by rw [hR]; exact h2)) (finCongr (by rw [hR]; exact h3)) }⟩

/-! ### Along the stages -/

/-- **The residual ranks at the stages** (tex 4391–4406): `dim_k Hⁿ(k ⊗ Y s)` at `s ≠ 0`, `0` at
the zero stage. Kind: definition. -/
def resRk (Y : ∀ s, GCx (StageRing s)) (s : ℕ) (n : ℤ) : ℕ :=
  if hs : s = 0 then 0 else
    haveI : NeZero s := ⟨hs⟩
    Module.finrank (ResidueField (StageRing s)) (residualCohomologyAt (Y s) n)

/-- At a positive stage `resRk` is the residual rank. Kind: PROVED. -/
theorem resRk_eq (Y : ∀ s, GCx (StageRing s)) (s : ℕ) [NeZero s] (n : ℤ) :
    resRk Y s n = Module.finrank (ResidueField (StageRing s)) (residualCohomologyAt (Y s) n) := by
  unfold resRk
  rw [dite_eq_right_of_eq_false (eq_false (NeZero.ne s))]

/-- **Retained models of fixed residual ranks along `U`, from a uniform residual bound**
(tex 4391–4406): if on a `U`-large set `G` of positive stages the terms of `Y s` are flat, its
residual cohomology is finite, vanishes in degrees `−1` and `4`, and is bounded by one `B` in every
degree, then there are one rank tuple `r`, a `U`-large `G′ ⊆ G` on which the residual ranks in
degrees `0, …, 3` are `r`, and retained models of `Y s` with these ranks at every `s ∈ G′`.
Kind: PROVED. -/
theorem exists_minimal_retainedModels_of_bound (Y : ∀ s, GCx (StageRing s)) (G : Set ℕ)
    (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (hflat : ∀ s [NeZero s], s ∈ G → ∀ n, Module.Flat (StageRing s) ((Y s).X n))
    (hfin : ∀ s [NeZero s], s ∈ G → ∀ n, Module.Finite (ResidueField (StageRing s))
      (residualCohomologyAt (Y s) n))
    (hout : ∀ s ∈ G, resRk Y s (-1) = 0 ∧ resRk Y s 4 = 0)
    {B : ℕ} (hB : ∀ s ∈ G, ∀ n, resRk Y s n ≤ B) :
    ∃ (r : Fin 4 → ℕ) (G' : Set ℕ), G' ⊆ G ∧ (∀ᶠ s in (U : Filter ℕ), s ∈ G') ∧
      (∀ s ∈ G', ∀ j : Fin 4, resRk Y s ((j : ℕ) : ℤ) = r j) ∧
      Nonempty (∀ s (_ : s ∈ G'), RetainedModel (Y s) (Fin (r 0)) (Fin (r 1)) (Fin (r 2))
        (Fin (r 3))) := by
  classical
  obtain ⟨r₀, -, hr₀⟩ := bounded_rank_tuples_fixed U
    (fun s (j : Fin 4) => if s ∈ G then resRk Y s ((j : ℕ) : ℤ) else 0)
    (fun s j => by
      by_cases h : s ∈ G
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact hB s h _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact Nat.zero_le _)
  refine ⟨r₀, {s | s ∈ G ∧ ∀ j : Fin 4, resRk Y s ((j : ℕ) : ℤ) = r₀ j}, fun s h => h.1, ?_,
    fun s h => h.2, ⟨fun s h => ?_⟩⟩
  · filter_upwards [hr₀, hG] with s hs hsG
    refine ⟨hsG, fun j => ?_⟩
    have e := congrFun hs j
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hsG)] at e
    exact e
  · obtain ⟨hsG, hr⟩ := h
    haveI : NeZero s := ⟨(hpos s hsG).ne'⟩
    haveI := hflat s hsG
    have e : ∀ n, resRk Y s n =
        Module.finrank (ResidueField (StageRing s)) (residualCohomologyAt (Y s) n) :=
      resRk_eq Y s
    refine (nonempty_retainedModel_of_residual (stageRing_isNilpotent_maximalIdeal s) (Y s)
      (hfin s hsG) ((e _).symm.trans (hout s hsG).1) ((e _).symm.trans (hout s hsG).2) r₀
      ?_ ?_ ?_ ?_).some
    · exact (e 0).symm.trans (hr 0)
    · exact (e 1).symm.trans (hr 1)
    · exact (e 2).symm.trans (hr 2)
    · exact (e 3).symm.trans (hr 3)

/-- **Initial states of one shape along `U`, from a uniform residual bound** (tex 4391–4406):
as `exists_genuine_st0_eventually`, for any complexes `Y s` over the stage rings (the complex may
depend on the stage arbitrarily, in particular through a moving support). Kind: PROVED. -/
theorem exists_shaped_st0_of_bound (Y : ∀ s, GCx (StageRing s)) (G : Set ℕ)
    (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (hflat : ∀ s [NeZero s], s ∈ G → ∀ n, Module.Flat (StageRing s) ((Y s).X n))
    (hfin : ∀ s [NeZero s], s ∈ G → ∀ n, Module.Finite (ResidueField (StageRing s))
      (residualCohomologyAt (Y s) n))
    {B : ℕ} (hB : ∀ s ∈ G, ∀ n, resRk Y s n ≤ B)
    (hout : ∀ s ∈ G, ∀ n, n < 0 ∨ 3 < n → resRk Y s n = 0)
    (heul : ∀ᶠ s in (U : Filter ℕ), resRk Y s 0 + resRk Y s 2 = resRk Y s 1 + resRk Y s 3)
    (hh : ∀ᶠ s in (U : Filter ℕ), resRk Y s 0 < resRk Y s 1)
    (z : ∀ s, (Y s).X 1) (hz : ∀ s, (Y s).d 1 2 rfl (z s) = 0)
    (lam : ∀ s, (Y s).X 2 →ₗ[StageRing s] StageRing s)
    (hlam : ∀ s, lam s ∘ₗ (Y s).d 1 2 rfl = 0) :
    ∃ m0 m1 m2 : ℕ, ∀ᶠ s in (U : Filter ℕ), s ∈ G ∧ Nonempty (CMState m0 m1 m2 (Y s) 0) := by
  classical
  set h : ℕ → ℤ → ℕ := fun s n => if s ∈ G then resRk Y s n else 0 with hdef
  have hB' : ∀ s n, h s n ≤ B := fun s n => by
    by_cases hs : s ∈ G
    · simp only [hdef, ite_eq_left_of_eq_true _ _ (eq_true hs)]; exact hB s hs n
    · simp only [hdef, ite_eq_right_of_eq_false _ _ (eq_false hs)]; exact Nat.zero_le _
  have hout' : ∀ s n, n < 0 ∨ 3 < n → h s n = 0 := fun s n hn => by
    by_cases hs : s ∈ G
    · simp only [hdef, ite_eq_left_of_eq_true _ _ (eq_true hs)]; exact hout s hs n hn
    · simp only [hdef, ite_eq_right_of_eq_false _ _ (eq_false hs)]
  have heul' : ∀ᶠ s in (U : Filter ℕ), h s 0 + h s 2 = h s 1 + h s 3 := by
    filter_upwards [heul, hG] with s hs hsG
    simp only [hdef, ite_eq_left_of_eq_true _ _ (eq_true hsG)]; exact hs
  have hh' : ∀ᶠ s in (U : Filter ℕ), h s 0 < h s 1 := by
    filter_upwards [hh, hG] with s hs hsG
    simp only [hdef, ite_eq_left_of_eq_true _ _ (eq_true hsG)]; exact hs
  obtain ⟨m0, m1, m2, hsh⟩ := exists_shape_fixed U h hB' hout' heul' hh'
  refine ⟨m0, m1, m2, ?_⟩
  filter_upwards [hsh, hG] with s hs hsG
  refine ⟨hsG, ?_⟩
  have : NeZero s := ⟨(hpos s hsG).ne'⟩
  have := hflat s hsG
  have e : h s = fun n =>
      Module.finrank (ResidueField (StageRing s)) (residualCohomologyAt (Y s) n) := by
    funext n
    simp only [hdef, ite_eq_left_of_eq_true _ _ (eq_true hsG)]
    exact resRk_eq Y s n
  rw [e] at hs
  exact exists_cmState_of_residual (stageRing_isNilpotent_maximalIdeal s) (Y s) (hfin s hsG) hs
    (z s) (hz s) (lam s) (hlam s)

/-! ### The staged presentation -/

section Staged

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}

/-- **The uniform residual bound for the staged complexes of one support set** (tex 4401–4406):
one `B` bounds the residual ranks `dim_k Hⁿ(k ⊗ stagedCx P s T)` in every degree at every stage
of `G`. Kind: definition (a proposition). -/
def StagedResidualBound (P : StagedPresentation C D Fam x Ψ) (T : Finset P.ι) (G : Set ℕ) :
    Prop :=
  ∃ B : ℕ, ∀ s ∈ G, ∀ n, resRk (fun s => stagedCx P s T) s n ≤ B

/-- **`RetainedModelsExist` for the staged full-support complexes from the uniform residual
bound** (tex 4391–4406), with retained models of the residual ranks. Kind: PROVED. -/
theorem retainedModelsExist_staged_of_bound (P : StagedPresentation C D Fam x Ψ) (n : ℕ)
    (G : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (hflat : ∀ s [NeZero s], s ∈ G → ∀ m,
      Module.Flat (StageRing s) ((stagedCx P s (chainT P.pidx n)).X m))
    (hfin : ∀ s [NeZero s], s ∈ G → ∀ m, Module.Finite (ResidueField (StageRing s))
      (residualCohomologyAt (stagedCx P s (chainT P.pidx n)) m))
    (hout : ∀ s ∈ G, resRk (fun s => stagedCx P s (chainT P.pidx n)) s (-1) = 0 ∧
      resRk (fun s => stagedCx P s (chainT P.pidx n)) s 4 = 0)
    (hB : StagedResidualBound P (chainT P.pidx n) G) :
    RetainedModelsExist (stagedCx P) P.pidx n G U := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨r, G', hG'G, hG', -, ⟨RM⟩⟩ := exists_minimal_retainedModels_of_bound
    (fun s => stagedCx P s (chainT P.pidx n)) G U hpos hG hflat hfin hout hB
  exact ⟨r, G', hG'G, hG', ⟨RM⟩⟩

/-- **Initial states of the staged chains of one shape along `U`, from the uniform residual
bound for `C_∅`** (tex 4391–4406): the models `st0` that `stagedSteps` takes. Kind: PROVED. -/
theorem exists_staged_st0_of_bound (P : StagedPresentation C D Fam x Ψ)
    (G : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (hflat : ∀ s [NeZero s], s ∈ G → ∀ m, Module.Flat (StageRing s) ((stagedCx P s ∅).X m))
    (hfin : ∀ s [NeZero s], s ∈ G → ∀ m, Module.Finite (ResidueField (StageRing s))
      (residualCohomologyAt (stagedCx P s ∅) m))
    (hB : StagedResidualBound P ∅ G)
    (hout : ∀ s ∈ G, ∀ m, m < 0 ∨ 3 < m → resRk (fun s => stagedCx P s ∅) s m = 0)
    (heul : ∀ᶠ s in (U : Filter ℕ), resRk (fun s => stagedCx P s ∅) s 0 +
      resRk (fun s => stagedCx P s ∅) s 2 =
        resRk (fun s => stagedCx P s ∅) s 1 + resRk (fun s => stagedCx P s ∅) s 3)
    (hh : ∀ᶠ s in (U : Filter ℕ),
      resRk (fun s => stagedCx P s ∅) s 0 < resRk (fun s => stagedCx P s ∅) s 1)
    (z : ∀ s, (stagedCx P s ∅).X 1) (hz : ∀ s, (stagedCx P s ∅).d 1 2 rfl (z s) = 0)
    (lam : ∀ s, (stagedCx P s ∅).X 2 →ₗ[StageRing s] StageRing s)
    (hlam : ∀ s, lam s ∘ₗ (stagedCx P s ∅).d 1 2 rfl = 0) :
    ∃ m0 m1 m2 : ℕ, ∀ᶠ s in (U : Filter ℕ), s ∈ G ∧
      Nonempty (CMState m0 m1 m2 (stagedCx P s ∅) 0) := by
  obtain ⟨B, hB⟩ := hB
  exact exists_shaped_st0_of_bound (fun s => stagedCx P s ∅) G U hpos hG hflat hfin hB hout heul
    hh z hz lam hlam

/-- **The text's support shape** (tex 2729–2741, 4470–4472): every `S₀ s` lies in one finite set
`S₁` (the places above `2N` and the derivative primes) together with the places above the moving
prime `r_s` of the stage. `StagedPresentation` does not require this (nor does
`FamilyMovingCharacter` bound its moving support `Sr s`, which only contains the places above
`r_s`). Kind: definition (a proposition). -/
def StagedSupportPinned (P : StagedPresentation C D Fam x Ψ)
    (S₁ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers C.K))) : Prop :=
  S₁.Finite ∧ ∀ s, P.S₀ s ⊆ S₁ ∪ placesOf C.K (Ψ.r s : ℤ)

/-- **The bound the pinned support should give, NOT proved** (tex 4453–4560, p. 61 of the PDF:
"The estimate applies before inverting `t` to the smaller-support model, uniformly in the moving
prime and in the order of its finite character", with the local table for the unramified
conditions at the places of the chain): with the support pinned, the residual ranks of every
staged support complex are bounded uniformly in the stage. The text gives the count (Kummer theory
for `h¹(G_{K,S₀}, E[2]) ≤ 4s`, the global Euler characteristic, the local table); none of it is
formalized uniformly in the support. Kind: definition (a statement, not proved). -/
def PinnedResidualBoundStatement (P : StagedPresentation C D Fam x Ψ) : Prop :=
  ∀ S₁, StagedSupportPinned P S₁ →
    ∀ (T : Finset P.ι) (G : Set ℕ), (∀ s ∈ G, 0 < s) → StagedResidualBound P T G

end Staged

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf

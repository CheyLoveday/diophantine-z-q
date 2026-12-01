import ZInQKernel.Contrib.OneProof.Ms2Retained.RiRetained
import ZInQKernel.Contrib.OneProof.MsEq35.Gap

/-!
# Lane T7b: the outer input `hout` of the (3.5) inputs, reduced

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:limits-uniform-lower-bound`
(tex 4936–4964: the outer switching), with Lemma `ex:limits-derivative-switch` (tex 4834–4935)
for the switches.

The field `hout` asks, for every bound `A`, `OuterPinnedNoGen pkg A`: a label type and a family
`T` of retained switched models over `𝒪` for the companion pairs `CompanionPair W A` and every list
of derivative labels, whose models at the empty list ARE the package's minimal completed models
(as a dependent pair, size and model), with the outer switching data along the fixed nonprincipal
ultrafilter for every sequence of companion pairs.

**An interface gap: one common size.** A family `RetainedOuterModels` has ONE size `nOf []` at the
empty list for all instances, so the pin forces every companion pair at `A` to have minimal
completed models of the same size (`uniformMinimalSize_of_outerPinnedNoGen`, PROVED). The
manuscript fixes the bounded size only "on an outer-large set" of a sequence (tex 4936–4939:
"write their minimal completed models as `[𝒪_j^n --D_j--> 𝒪_j^n]`, fixing the bounded `n` on an
outer-large set"); it does not assert one size for all companion pairs, and Lemma
`ex:limits-inner-limit` states that its rank bound is not uniform over active supports (tex
4404–4407: "This assertion imposes no rank bound uniform over all active supports"). The common size
is kept as the explicit input `UniformMinimalSize` (tag I).

Given the common size, the remaining content splits into (each strictly finer):
* the switched models after at least one switch (data, tex 4940–4953);
* the first switch, from the package's minimal completed models (manuscript, tex 4940–4950);
* every later switch, between switched models only (manuscript, tex 4940–4953).

PROVED: `uniformMinimalSize_of_outerPinnedNoGen` (necessity of the common size),
`patchModels` and `patchModels_pin` (the family with the package's models at the empty list),
**`outerPinnedNoGen_of_outerInputs`** and **`hout_of_outerInputs`** (the adapters), and
**`outerInputs_of_outerPinnedNoGen`** (the converse: the reduction loses nothing).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Eq35

open ZInQ.Manuscript ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.MsEq35 (RingInstancePackage OuterPinnedNoGen FO)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.RC53Assist.OuterRealization (RetainedInstanceModel RetainedOuterModels
  RetainedOuterSwitchData RetainedSwitchStep outerKerDim)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints RetainedPackage)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-! ### The common size -/

/-- **One common size of the minimal completed models of the companion pairs at `A`** (the shape
of `RetainedOuterModels` at the empty list). NOT asserted by the manuscript, which fixes the
bounded size only on an outer-large set of each sequence (tex 4936–4939). Kind: definition (a
statement; tag I). -/
def UniformMinimalSize (pkg : RingInstancePackage W) (A : ℕ) : Prop :=
  ∃ n : ℕ, ∀ i : CompanionPair W A, pkg.n i.toRingInstance = n

/-- **The pinned outer conjunct forces one common size** (the dependent-pair pin at the empty list
equates `pkg.n i` with the family's one size `nOf []` for every companion pair). Kind: PROVED. -/
theorem uniformMinimalSize_of_outerPinnedNoGen {pkg : RingInstancePackage W} {A : ℕ}
    (h : OuterPinnedNoGen pkg A) : UniformMinimalSize pkg A := by
  obtain ⟨Pl, T, hpin, -⟩ := h
  exact ⟨T.nOf [], fun i => (congrArg Sigma.fst (hpin i)).symm⟩

/-! ### The family with the package's models at the empty list -/

section Patch

variable (pkg : RingInstancePackage W) {A : ℕ} {n₀ : ℕ}
  (hn : ∀ i : CompanionPair W A, pkg.n i.toRingInstance = n₀)

/-- **The package's minimal completed model of a companion pair, at the common size.**
Kind: definition. -/
def startModel (i : CompanionPair W A) : RetainedInstanceModel OO FO n₀ :=
  (hn i) ▸ pkg.X i.toRingInstance

/-- Transport of a retained model along an equality of sizes is the same dependent pair.
Kind: PROVED. -/
theorem sigma_eqRec {m n : ℕ} (h : m = n) (X : RetainedInstanceModel OO FO m) :
    (⟨n, h ▸ X⟩ : Σ n, RetainedInstanceModel OO FO n) = ⟨m, X⟩ := by
  subst h
  rfl

/-- The start model is the package's model as a dependent pair. Kind: PROVED. -/
theorem startModel_sigma (i : CompanionPair W A) :
    (⟨n₀, startModel pkg hn i⟩ : Σ n, RetainedInstanceModel OO FO n) =
      ⟨pkg.n i.toRingInstance, pkg.X i.toRingInstance⟩ :=
  sigma_eqRec (hn i) _

variable {Pl : Type}

/-- **The switched family with the package's models at the empty list**: size `n₀` and the
package's models at `[]`, the switched models `T'` at every nonempty list. Kind: definition. -/
def patchModels (T' : RetainedOuterModels OO FO (CompanionPair W A) Pl) :
    RetainedOuterModels OO FO (CompanionPair W A) Pl where
  nOf l := match l with
    | [] => n₀
    | p :: l => T'.nOf (p :: l)
  model i l := match l with
    | [] => startModel pkg hn i
    | p :: l => T'.model i (p :: l)

/-- **The patched family is pinned to the package.** Kind: PROVED. -/
theorem patchModels_pin (T' : RetainedOuterModels OO FO (CompanionPair W A) Pl)
    (i : CompanionPair W A) :
    (⟨(patchModels pkg hn T').nOf [], (patchModels pkg hn T').model i []⟩ :
        Σ n, RetainedInstanceModel OO FO n) =
      ⟨pkg.n i.toRingInstance, pkg.X i.toRingInstance⟩ :=
  startModel_sigma pkg hn i

end Patch

/-! ### The inputs and the adapters -/

/-- **The outer inputs at `A`** (tex 4936–4964), each strictly finer than the conjunct:
* `n₀`, `hn` (interface, tag I; tex 4936–4939): one common size of the package's minimal completed
  models of the companion pairs at `A`;
* `Pl`, `T'` (data; tex 4940–4953): a label type and the retained switched models after at least
  one switch (the values of `T'` at the empty list are not used);
* `first` (manuscript; tex 4940–4950, Lemma `ex:limits-derivative-switch` tex 4834–4935): along
  the fixed nonprincipal ultrafilter, for every sequence of companion pairs whose package models
  have outer kernel dimension `> 1`, a label `p` and a switch step from the package's models to the
  switched models at `[p]`;
* `later` (manuscript; tex 4940–4953): for every sequence and every nonempty list `l` whose
  switched models have outer kernel dimension `> 1`, a label `p` and a switch step from the
  switched models at `l` to those at `l ++ [p]`.
Kind: definition (data). -/
structure OuterInputs (pkg : RingInstancePackage W) (A : ℕ) : Type 1 where
  /-- The common size. -/
  n₀ : ℕ
  /-- Every companion pair has it. -/
  hn : ∀ i : CompanionPair W A, pkg.n i.toRingInstance = n₀
  /-- The labels. -/
  Pl : Type
  /-- The switched models. -/
  T' : RetainedOuterModels OO FO (CompanionPair W A) Pl
  /-- The first switch, from the package's models. -/
  first : ∀ inst : ℕ → CompanionPair W A,
    1 < outerKerDim (Filter.hyperfilter ℕ) (2 : OO) (fun j => (startModel pkg hn (inst j)).M) →
    ∃ p : Pl, Nonempty (RetainedSwitchStep (Filter.hyperfilter ℕ) (2 : OO)
      (fun j => startModel pkg hn (inst j)) (fun j => T'.model (inst j) [p]))
  /-- Every later switch, between switched models. -/
  later : ∀ (inst : ℕ → CompanionPair W A) (p : Pl) (l : List Pl),
    1 < outerKerDim (Filter.hyperfilter ℕ) (2 : OO) (fun j => (T'.model (inst j) (p :: l)).M) →
    ∃ p' : Pl, Nonempty (RetainedSwitchStep (Filter.hyperfilter ℕ) (2 : OO)
      (fun j => T'.model (inst j) (p :: l)) (fun j => T'.model (inst j) (p :: (l ++ [p']))))

/-- **The pinned outer conjunct from the outer inputs**: the patched family, its pin, and the
switching data assembled from the first and later switches. Kind: PROVED (from the inputs). -/
theorem outerPinnedNoGen_of_outerInputs {pkg : RingInstancePackage W} {A : ℕ}
    (I : OuterInputs pkg A) : OuterPinnedNoGen pkg A := by
  refine ⟨I.Pl, patchModels pkg I.hn I.T', patchModels_pin pkg I.hn I.T', fun inst => ⟨?_⟩⟩
  intro l hl
  match l, hl with
  | [], hl => exact I.first inst hl
  | p :: l, hl => exact I.later inst p l hl

/-- **`hout` from the outer inputs at every bound**, for an arbitrary retained package
(tex 4936–4964). Kind: PROVED (from the inputs). -/
theorem hout_of_outerInputs {pr : RIPrints} (Q : RetainedPackage W pr)
    (I : ∀ A, Nonempty (OuterInputs Q.toPackage A)) :
    ∀ A, OuterPinnedNoGen Q.toPackage A :=
  fun A => (I A).elim outerPinnedNoGen_of_outerInputs

/-- **The converse: the outer inputs from the pinned outer conjunct** (the reduction loses
nothing; in particular the common size is necessary). Kind: PROVED. -/
theorem outerInputs_of_outerPinnedNoGen {pkg : RingInstancePackage W} {A : ℕ}
    (h : OuterPinnedNoGen pkg A) : Nonempty (OuterInputs pkg A) := by
  obtain ⟨Pl, T, hpin, hsw⟩ := h
  have hn : ∀ i : CompanionPair W A, pkg.n i.toRingInstance = T.nOf [] :=
    fun i => (congrArg Sigma.fst (hpin i)).symm
  have hst : ∀ i, startModel pkg hn i = T.model i [] := by
    intro i
    have h1 := (startModel_sigma pkg hn i).trans (hpin i).symm
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  refine ⟨⟨T.nOf [], hn, Pl, T, ?_, ?_⟩⟩
  · intro inst hl
    simp only [hst] at hl ⊢
    exact (hsw inst).step [] hl
  · intro inst p l hl
    exact (hsw inst).step (p :: l) hl

end ZInQ.Contrib.OneProof.Ms3Eq35

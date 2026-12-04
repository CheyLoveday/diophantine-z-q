import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.View
import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Tie

/-!
# The genuine tie of a no-chain switch at the view

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4399), Lemma
`ex:limits-derivative-switch` (tex 4834–4933), Proposition `ex:limits-uniform-lower-bound`
(tex 4976–5194), tex 4150 (no chain when `U_x = ∅`).

The tied no-chain leaf of `Ms7E9.NoChain.Tie` at a no-chain view: the switching chains are
started at the view's start stage of a representative at `𝔭` (`View.startStage`), and every
switch is tied to the padless derivative Selmer complexes of a no-chain presentation by main's
predicates `Ms7E9.noChainTieNq`, `Ms7E9.noChainTieQ` (which read no slot).

* **`NoChainSwitchLeaves9V N V`** (definition, Prop);
* **`noChainSwitchLeavesV_of_noChainSwitchLeaves9V`** (PROVED): it gives the view's leaf
  `NoChainSwitchLeavesV`.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches ZInQ.Contrib.OneProof.Ms3Switches
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres noChainTieNq noChainTieQ)
open ZInQ.Manuscript.RC.SelmerComplex (Places)

section Leaves

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite}

/-- **The switching chains at a no-chain view, tied** (tex 4153, 4391–4399, 4976–5194; as
`Ms7E9.NoChainSwitchLeaves9`): at every height-one prime `𝔭 ≠ (2)`, some representative there such
that, where the view's start stage has fibre dimension `≠ 1`, a built nonquadratic or quadratic
switching chain starts at that stage, each switch tied to the padless derivative Selmer complexes
of the no-chain presentation `N`. Definition. -/
def NoChainSwitchLeaves9V (N : NoChainPres C D F x Ψ)
    [∀ s, DecidableEq (Places C.K (N.S₀ s))] (V : View C D F x U hU) : Prop :=
  ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
    ∃ (lamP : cD2 V.m1 V.m2 0 → Localization.AtPrime P) (h : IsRepAt V.X V.start.lam.lam P lamP),
      ∀ (hne : uprimAt V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz (Localization.AtPrime P)
        (FractionRing Lambda) lamP h.1 ≠ 0),
      (V.startStage P hP h hne).fiberDim (resAt P) ≠ 1 →
        Nonempty (BuiltNqChain P hP (V.startStage P hP h hne)
          (noChainTieNq N U (P := P) (hP := hP))) ∨
          Nonempty (BuiltQChain P hP (V.startStage P hP h hne)
            (noChainTieQ N U (P := P) (hP := hP)))

/-- **The tied leaf at a view gives the view's leaf** (as
`Ms7E9.noChainSwitchLeaves_of_noChainSwitchLeaves9`). PROVED. -/
theorem noChainSwitchLeavesV_of_noChainSwitchLeaves9V (N : NoChainPres C D F x Ψ)
    [∀ s, DecidableEq (Places C.K (N.S₀ s))] (V : View C D F x U hU)
    (h : NoChainSwitchLeaves9V N V) : NoChainSwitchLeavesV V := by
  intro P _ hP h2
  obtain ⟨lamP, hr, H⟩ := h P hP h2
  refine ⟨lamP, hr, fun hne h1 => ?_⟩
  rcases H hne h1 with ⟨⟨Ch⟩⟩ | ⟨⟨Ch⟩⟩
  · exact Or.inl ⟨nqChainMapTie (tie' := fun _ => True) (fun _ _ => trivial) Ch⟩
  · exact Or.inr ⟨qChainMapTie (tie' := fun _ => True) (fun _ _ => trivial) Ch⟩

end Leaves

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView

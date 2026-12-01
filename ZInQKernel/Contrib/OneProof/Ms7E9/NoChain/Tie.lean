import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Derivative
import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Switch

/-!
# The genuine tie of a no-chain switch to the padless derivative Selmer complexes

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4399: "Every fixed finite
diagram of maps and homotopies, including the duality and local-condition data used here,
transports to these models"), Lemma `ex:limits-derivative-switch` (tex 4834–4933), Proposition
`ex:limits-uniform-lower-bound` (tex 4976–5194; tex 5108–5112: "Finite Chebotarev and the exact
matrix identity (5.4) realize this choice by a new inert prime, avoiding every previously used
prime"), and tex 4150 (no chain when `U_x = ∅`).

At a chain slot the switches of Proposition 9.6 are tied (the stage data at the chain support
`T = ∅`, the complex `C_∅`) to the derivative Selmer complexes of the staged presentation. At a
no-chain slot the leaf of the tree records no tie (the predicate `True`). Here the tie is stated
over the padless derivative Selmer complexes of the no-chain presentation:

* **`StageTie0`** (definition): the body of the chain-case stage tie, over the padless objects of
  the stage `s` (chain support `∅`);
* **`StageDataAt0 N U U' Dst`** (data): the fields of the chain-case stage data at a chain support,
  over the support `S₀(s)` of the no-chain presentation, the ultrafilter `U` a parameter;
* **`noChainTieNq N U`**, **`noChainTieQ N U`** (definitions): the genuine tie predicates on
  nonquadratic switches and quadratic switch data;
* **`NoChainSwitchLeaves9 N L`** (definition): the no-chain switching leaf of the tree with these
  ties in place of `True`;
* **`noChainSwitchLeaves_of_noChainSwitchLeaves9`** (PROVED): it gives the tree's leaf;
* `finite_setOf_mem_asIdeal`, `noChainPres_S₀_finite` (PROVED): the support `S₀(s)` avoided by
  the new places is finite when the conductor and `h_x` are nonzero;
* `earlierComparisons0_empty`, `StageDataAt0.ofEmpty` (PROVED / definition): at an empty set of
  earlier derivative places the earlier comparisons are inhabited; the remaining fields are the
  genuine demands.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E9

open NumberField IsDedekindDomain Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches
open ZInQ.Contrib.OneProof.Ms3Switches
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (uPrimL startStageL)

section Support

/-- The places containing a nonzero integer of `K` form a finite set. Kind: PROVED. -/
theorem finite_setOf_mem_asIdeal {K : Type} [Field K] [NumberField K] {a : 𝓞 K} (ha : a ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | a ∈ v.asIdeal}.Finite :=
  (Ideal.finite_factors (I := Ideal.span {a})
      (by rwa [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot])).subset
    (fun v hv => Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hv))

/-- **The support of a no-chain stage is finite** when the conductor and `h_x` are nonzero (as
at an admissible family, `Family.h_ne_zero`): the places of `S₀(s)` to be avoided by the new
place of a switch form a finite set. Kind: PROVED. -/
theorem noChainPres_S₀_finite {ℓ : ℕ} {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {D : RCData ℓ} {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
    (N : NoChainPres C D F x Ψ)
    (hN : ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) ≠ 0)
    (hh : F.h x ≠ 0) (s : ℕ) : (N.S₀ s).Finite := by
  rw [N.hS₀ s]
  refine ((finite_setOf_mem_asIdeal ?_).union (finite_setOf_mem_asIdeal ?_)).union
    (Ψ.Sr_finite s)
  · exact_mod_cast mul_ne_zero two_ne_zero hN
  · exact_mod_cast hh

end Support

section Tie

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ) [∀ s, DecidableEq (Places C.K (N.S₀ s))]

/-- **The tie of a stage diagram to the padless derivative Selmer complexes of the stage** (tex
4391–4399, 4834–4882), chain support `∅`: retained models of the actual strict, finite and
singular derivative Selmer complexes in bases in which their differentials are the reductions of
the stage diagram's matrices, and in which the transported change-of-condition maps
`C_str → C_F`, `C_str → C_S` are the standard inclusions in degree one. Kind: definition. -/
def StageTie0 (s : ℕ) (V : Finset (HeightOneSpectrum (𝓞 C.K))) (v : HeightOneSpectrum (𝓞 C.K))
    (iLV : EarlierComparisons0 N s V v)
    (iL : GHom (splitAt0 N s V v)
      (localCx (StageRing s) (GKS C.K (supp0' N s V v)) (Gv0' N s V v) (loc0' N s V v)
        (famM0' N s V v s) none))
    {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (Dst : SwData Lambda ι0 ι1 ι2 ι3) : Prop :=
  ∃ (RMstr : RetainedModel (selCx (derivSelStr0 N s V v iLV iL ∅)) ι0 ι1 ι2 ι3)
    (RMF : RetainedModel (selCx (derivSelF0 N s V v iLV iL ∅)) ι0 (ι1 ⊕ Fin 2) ι2 ι3)
    (RMS : RetainedModel (selCx (derivSelS0 N s V v iLV iL ∅)) ι0 (ι1 ⊕ Fin 2) ι2 ι3),
    matIn RMstr.b.e0 RMstr.b.e1 (RMstr.Y.d 0 1 rfl) = Dst.e0.map (stageMk s) ∧
    matIn RMstr.b.e1 RMstr.b.e2 (RMstr.Y.d 1 2 rfl) = Dst.e1.map (stageMk s) ∧
    matIn RMstr.b.e2 RMstr.b.e3 (RMstr.Y.d 2 3 rfl) = Dst.e2.map (stageMk s) ∧
    matIn RMF.b.e0 RMF.b.e1 (RMF.Y.d 0 1 rfl) =
      (fromRows Dst.e0 (0 : Matrix (Fin 2) ι0 Lambda)).map (stageMk s) ∧
    matIn RMF.b.e1 RMF.b.e2 (RMF.Y.d 1 2 rfl) = (fromCols Dst.e1 Dst.gF).map (stageMk s) ∧
    matIn RMF.b.e2 RMF.b.e3 (RMF.Y.d 2 3 rfl) = Dst.e2.map (stageMk s) ∧
    matIn RMS.b.e0 RMS.b.e1 (RMS.Y.d 0 1 rfl) =
      (fromRows Dst.e0 (0 : Matrix (Fin 2) ι0 Lambda)).map (stageMk s) ∧
    matIn RMS.b.e1 RMS.b.e2 (RMS.Y.d 1 2 rfl) = (fromCols Dst.e1 Dst.gS).map (stageMk s) ∧
    matIn RMS.b.e2 RMS.b.e3 (RMS.Y.d 2 3 rfl) = Dst.e2.map (stageMk s) ∧
    matIn RMstr.b.e1 RMF.b.e1 (RMF.R.p.f 1 1 rfl ∘ₗ
      (selStrToF (baseCond0 N s V v ∅ iLV) iL).f 1 1 rfl ∘ₗ RMstr.R.i.f 1 1 rfl) =
      fromRows (1 : Matrix ι1 ι1 (StageRing s)) 0 ∧
    matIn RMstr.b.e1 RMS.b.e1 (RMS.R.p.f 1 1 rfl ∘ₗ
      (selStrToS (baseCond0 N s V v ∅ iLV) iL).f 1 1 rfl ∘ₗ RMstr.R.i.f 1 1 rfl) =
      fromRows (1 : Matrix ι1 ι1 (StageRing s)) 0

/-- **The stage data of a no-chain switch** (tex 4391–4399, 4808–4830, 5108–5112): the fields of
the chain-case stage data at a chain support, over the support `S₀(s)` of the no-chain
presentation (no pad), with the ultrafilter `U` a parameter: at each stage the earlier derivative
places `V s`, the new place `v s` above an inert prime outside `S₀(s)` and `V s`, the split-model
comparisons; at `U`-many stages the local split-model property and the tie of the diagram `Dst s`
(chain support `∅`). Kind: definition (data). -/
structure StageDataAt0 (U : Ultrafilter ℕ) {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1]
    [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (U' : Ultrafilter ℕ) (Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3) : Type 1 where
  hUeq : U' = U
  V : ℕ → Finset (HeightOneSpectrum (𝓞 C.K))
  v : ℕ → HeightOneSpectrum (𝓞 C.K)
  hv : ∀ s, v s ∉ N.S₀ s ∪ (V s : Set (HeightOneSpectrum (𝓞 C.K)))
  hinert : ∀ s, IsInertPlace (v s)
  iLV : ∀ s, EarlierComparisons0 N s (V s) (v s)
  iL : ∀ s, GHom (splitAt0 N s (V s) (v s))
    (localCx (StageRing s) (GKS C.K (supp0' N s (V s) (v s))) (Gv0' N s (V s) (v s))
      (loc0' N s (V s) (v s)) (famM0' N s (V s) (v s) s) none)
  hloc : ∀ᶠ s in (U : Filter ℕ), SplitLocalModelAt0 N s (V s) (v s) (iL s)
  tie : ∀ᶠ s in (U : Filter ℕ), StageTie0 N s (V s) (v s) (iLV s) (iL s) (Dst s)

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] [∀ s, DecidableEq (Places C.K (N.S₀ s))] in
/-- At an empty set of earlier derivative places (the first switch) the earlier comparisons are
inhabited. Kind: PROVED. -/
theorem earlierComparisons0_empty (s : ℕ) (v : HeightOneSpectrum (𝓞 C.K)) :
    Nonempty (EarlierComparisons0 N s ∅ v) :=
  ⟨fun w => absurd w.2 (Finset.notMem_empty _)⟩

/-- **The stage data with no earlier derivative places**: from the new places outside `S₀(s)`
above inert primes, the split-model comparisons with the local property, and the tie, the earlier
comparisons being the empty family. Kind: definition. -/
def StageDataAt0.ofEmpty (U : Ultrafilter ℕ) {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1]
    [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3) (v : ℕ → HeightOneSpectrum (𝓞 C.K))
    (hv : ∀ s, v s ∉ N.S₀ s) (hinert : ∀ s, IsInertPlace (v s))
    (iL : ∀ s, GHom (splitAt0 N s ∅ (v s))
      (localCx (StageRing s) (GKS C.K (supp0' N s ∅ (v s))) (Gv0' N s ∅ (v s))
        (loc0' N s ∅ (v s)) (famM0' N s ∅ (v s) s) none))
    (hloc : ∀ᶠ s in (U : Filter ℕ), SplitLocalModelAt0 N s ∅ (v s) (iL s))
    (tie : ∀ᶠ s in (U : Filter ℕ),
      StageTie0 N s ∅ (v s) (fun w => absurd w.2 (Finset.notMem_empty _)) (iL s) (Dst s)) :
    StageDataAt0 N U U Dst where
  hUeq := rfl
  V := fun _ => ∅
  v := v
  hv := fun s h => h.elim (hv s) (fun h' => Finset.notMem_empty _ h')
  hinert := hinert
  iLV := fun _ w => absurd w.2 (Finset.notMem_empty _)
  iL := iL
  hloc := hloc
  tie := tie

variable {P : Ideal Lambda} [P.IsPrime] {hP : P.height = 1}

/-- **The genuine tie of a nonquadratic no-chain switch**: stage data over the padless derivative
Selmer complexes of the no-chain presentation, along the switch's ultrafilter and diagrams.
Kind: definition. -/
def noChainTieNq (U : Ultrafilter ℕ) : ∀ {L L' : LimCfg}, BuiltNqSwitch P hP L L' → Prop :=
  fun B => Nonempty (StageDataAt0 N U B.U B.Dst)

/-- **The genuine tie of a quadratic no-chain switch's data.** Kind: definition. -/
def noChainTieQ (U : Ultrafilter ℕ) : ∀ {L L' : LimCfg}, BuiltQData P hP L L' → Prop :=
  fun B => Nonempty (StageDataAt0 N U B.U B.Dst)

end Tie

section Leaves

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite}

/-- **The switching chains at a no-chain address, tied** (tex 4153, 4976–5194): the tree's
no-chain switching leaf with the tie of each switch to the padless derivative Selmer complexes of
the no-chain presentation `N` (`noChainTieNq`, `noChainTieQ`) in place of `True`.
Kind: definition. -/
def NoChainSwitchLeaves9 (N : NoChainPres C D F x Ψ) [∀ s, DecidableEq (Places C.K (N.S₀ s))]
    (L : NoChainAddress C D F x U hU) : Prop :=
  ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
    ∀ hne : uPrimL L.L ≠ 0,
      (startStageL L.L P hP hne).fiberDim (resAt P) ≠ 1 →
        Nonempty (BuiltNqChain P hP (startStageL L.L P hP hne)
          (noChainTieNq N U (P := P) (hP := hP))) ∨
          Nonempty (BuiltQChain P hP (startStageL L.L P hP hne)
            (noChainTieQ N U (P := P) (hP := hP)))

/-- **The tied no-chain leaf gives the tree's no-chain leaf.** Kind: PROVED. -/
theorem noChainSwitchLeaves_of_noChainSwitchLeaves9 (N : NoChainPres C D F x Ψ)
    [∀ s, DecidableEq (Places C.K (N.S₀ s))] (L : NoChainAddress C D F x U hU)
    (h : NoChainSwitchLeaves9 N L) : Ms6Final.EmptyChain.NoChainSwitchLeaves L := by
  intro P _ hP h2 hne h1
  rcases h P hP h2 hne h1 with ⟨⟨Ch⟩⟩ | ⟨⟨Ch⟩⟩
  · exact Or.inl ⟨nqChainMapTie (tie' := fun _ => True) (fun _ _ => trivial) Ch⟩
  · exact Or.inr ⟨qChainMapTie (tie' := fun _ => True) (fun _ _ => trivial) Ch⟩

end Leaves

end ZInQ.Contrib.OneProof.Ms7E9

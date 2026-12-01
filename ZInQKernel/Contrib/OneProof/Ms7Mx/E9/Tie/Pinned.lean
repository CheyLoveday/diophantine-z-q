import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Pres
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Tie.Global
import ZInQKernel.Contrib.OneProof.RCKernelFields.Fields

/-!
# Part C1 at the no-chain presentation of the producer's inputs

Manuscript `diophantine_zq.tex`, tex 2720–2741 (the support `S₀(s) = {v ∣ 2N} ∪ {v ∣ h_x} ∪ Sr(s)`
of `K = ℚ(√k)`), tex 2868–2870, 3490–3495, 5028–5031, 5108–5110.

At the no-chain presentation `noChainPresOf I` of the producer's inputs `I`, the remaining
side inputs of part C1 are discharged:

* **`noChainPresOf_S₀_finite`** (PROVED): `S₀(s)` is finite, from `Ms7E9.noChainPres_S₀_finite`
  (the pinned support is `placesTwoN ∪ placesOf h_x ∪ Sr(s)`), with `N ≠ 0` from BCDT
  (`KernelFields.newformLevel_pos`) and `h_x ≠ 0` from admissibility (`Family.h_ne_zero`);
* `K` quadratic and imaginary are the inputs' fields `I.h2`, `I.htc`;
* **`exists_splitPlace_ofInputs`**, **`StageDataAt0.ofChebI`**, **`noChainTieNq_of_chebI`**,
  **`noChainTieQ_of_chebI`** (PROVED / definition): part C1's results at `noChainPresOf I` with
  no side input other than BCDT; the tie input is `ChebTie0` at the proved comparison and this
  finiteness.

Kinds: PROVED and definition.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms7E9

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The support of the no-chain presentation is finite** (tex 2729–2741): BCDT gives `N ≠ 0`,
admissibility gives `h_x ≠ 0`. Kind: PROVED. -/
theorem noChainPresOf_S₀_finite (bcdt : PoleS12.BCDTThmA) (I : NoChainInputs (D := D) (x := x) G)
    (s : ℕ) : ((noChainPresOf I).S₀ s).Finite :=
  noChainPres_S₀_finite (noChainPresOf I) (KernelFields.newformLevel_pos bcdt I.hℓ).ne'
    (Family.h_ne_zero I.hF x) s

/-- **The new inert place at the no-chain presentation** (tex 2722, 2868–2870, 3490–3495,
5028–5031, 5108–5110): no side input other than BCDT. Kind: PROVED. -/
theorem exists_splitPlace_ofInputs (bcdt : PoleS12.BCDTThmA)
    (I : NoChainInputs (D := D) (x := x) G) (s : ℕ) (V : Finset (HeightOneSpectrum (𝓞 C.K))) :
    ∃ v : HeightOneSpectrum (𝓞 C.K), v ∉ (noChainPresOf I).S₀ s ∪ (V : Set _) ∧
      ZInQ.Contrib.OneProof.Ms2Switches.IsInertPlace v ∧
      SplitPlaceInputs (noChainPresOf I) s V v :=
  haveI := I.htc
  exists_splitPlace_unconditional (noChainPresOf I) I.h2 s (noChainPresOf_S₀_finite bcdt I s) V

variable [∀ s, DecidableEq (Places C.K (PresentationInputs.S₀ G x s))]

/-- **The stage data at the no-chain presentation** (tex 4391–4399, 4808–4830, 5108–5112), from
the tie input `ChebTie0` at the proved comparison and the proved finiteness. Kind: definition. -/
def StageDataAt0.ofChebI (bcdt : PoleS12.BCDTThmA) (I : NoChainInputs (D := D) (x := x) G)
    (U : Ultrafilter ℕ) {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (Dst : ℕ → ZInQ.Contrib.OneProof.Ms2Switches.SwData ZInQ.Manuscript.RC.Uniform.Lambda
      ι0 ι1 ι2 ι3)
    (htie : ChebTie0 (noChainPresOf I) (frobComparison (noChainPresOf I))
      (noChainPresOf_S₀_finite bcdt I) U Dst) :
    StageDataAt0 (noChainPresOf I) U U Dst :=
  haveI := I.htc
  StageDataAt0.ofChebG (noChainPresOf I) (noChainPresOf_S₀_finite bcdt I) I.h2 U Dst htie

variable {P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda} [P.IsPrime] {hP : P.height = 1}

/-- **The genuine tie of a nonquadratic no-chain switch at the no-chain presentation.**
Kind: PROVED. -/
theorem noChainTieNq_of_chebI (bcdt : PoleS12.BCDTThmA) (I : NoChainInputs (D := D) (x := x) G)
    (U : Ultrafilter ℕ) {L L' : ZInQ.Contrib.OneProof.Ms2Switches.LimCfg}
    (B : ZInQ.Contrib.OneProof.Ms2Switches.BuiltNqSwitch P hP L L') (hU : B.U = U)
    (htie : ChebTie0 (noChainPresOf I) (frobComparison (noChainPresOf I))
      (noChainPresOf_S₀_finite bcdt I) U B.Dst) :
    noChainTieNq (noChainPresOf I) U B :=
  haveI := I.htc
  letI : ∀ s, DecidableEq (Places C.K ((noChainPresOf I).S₀ s)) :=
    ‹∀ s, DecidableEq (Places C.K (PresentationInputs.S₀ G x s))›
  noChainTieNq_of_chebG (noChainPresOf I) (noChainPresOf_S₀_finite bcdt I) I.h2 U B hU htie

/-- **The genuine tie of quadratic no-chain switch data at the no-chain presentation.**
Kind: PROVED. -/
theorem noChainTieQ_of_chebI (bcdt : PoleS12.BCDTThmA) (I : NoChainInputs (D := D) (x := x) G)
    (U : Ultrafilter ℕ) {L L' : ZInQ.Contrib.OneProof.Ms2Switches.LimCfg}
    (B : ZInQ.Contrib.OneProof.Ms2Switches.BuiltQData P hP L L') (hU : B.U = U)
    (htie : ChebTie0 (noChainPresOf I) (frobComparison (noChainPresOf I))
      (noChainPresOf_S₀_finite bcdt I) U B.Dst) :
    noChainTieQ (noChainPresOf I) U B :=
  haveI := I.htc
  letI : ∀ s, DecidableEq (Places C.K ((noChainPresOf I).S₀ s)) :=
    ‹∀ s, DecidableEq (Places C.K (PresentationInputs.S₀ G x s))›
  noChainTieQ_of_chebG (noChainPresOf I) (noChainPresOf_S₀_finite bcdt I) I.h2 U B hU htie

end ZInQ.Contrib.OneProof.Ms7Mx.E9

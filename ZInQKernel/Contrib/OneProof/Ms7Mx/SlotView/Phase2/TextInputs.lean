import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.ChainStart
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Pres

/-!
# The text-support re-base of the chain frame: inputs and interface

Manuscript `diophantine_zq.tex`, Section `sec:arithmetic` (tex 2720–2741: the support
`S₀(s) = {v ∣ 2N} ∪ {v ∣ h_x} ∪ Sr(s)`; tex 2778–2788), Lemma `ex:arith-common-coordinate`
(tex 4142–4166: the primitive complex at a chain address over the text's support and the places of
the relaxed unused primes, with the unramified condition there).

The chain frame (`stagedFrame`) is generic in the staged presentation. Its text-support re-base
applies it to a presentation whose support at the stage `s` is the text's support
(`PresentationInputs.S₀ G x s`, the no-chain presentation's) and whose chain places are the places
of the relaxed indices only (no pad). This file fixes the inputs and the interface:

* **`ChainTextInputs`** (data): the binder's staged presentation `P`, with its support the text's
  support (`hS₀`) and no pad (`noPads`), and the inputs the no-chain presentation producer takes
  (`h2`, `htc`, `hF`, `hkS`, `hS2N`, `hℓ`, `hN`, `hex`, `hconj`; no `hU0`);
* `ChainTextInputs.ιT` (definition): the relaxed indices;
* **`inflMap_urFrobElt`** (PROVED): the Frobenius at a place outside two supports is natural under
  inflation (the re-base of `xiFrob`).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms4Address

/-- **The Frobenius at a new place is natural under inflation** (tex 2731–2736): for supports
`S₁ ⊆ S₀` and a place `v` outside both, inflating the Frobenius of `v` over `S₀` gives the
Frobenius of `v` over `S₁`. PROVED. -/
theorem inflMap_urFrobElt (K : Type) [Field K] [NumberField K]
    {S₀ S₁ S S' : Set (HeightOneSpectrum (𝓞 K))} (h : S₁ ⊆ S₀) (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∈ S \ S₀) (hv' : v ∈ S' \ S₁) :
    inflMap K h (urFrobElt K (⟨v, hv⟩ : NewPlaces K S₀ S)) =
      urFrobElt K (⟨v, hv'⟩ : NewPlaces K S₁ S') := by
  obtain ⟨g, hg⟩ := resUr_surjective K v (frobElt (eUr K v))
  change inflMap K h (urFactor K (⟨v, hv⟩ : NewPlaces K S₀ S) (frobElt (eUr K v))) =
    urFactor K (⟨v, hv'⟩ : NewPlaces K S₁ S') (frobElt (eUr K v))
  rw [← hg]
  change inflMap K h (urFactor K (⟨v, hv⟩ : NewPlaces K S₀ S) (urRes K v g)) =
    urFactor K (⟨v, hv'⟩ : NewPlaces K S₁ S') (urRes K v g)
  rw [← urFactor_spec, ← urFactor_spec, locMap_compat]

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The inputs of the text-support re-base at a chain address** (tex 2720–2741, 2778–2788,
4142–4166): the binder's staged presentation (its chain data and address data only) and the
inputs of the no-chain presentation producer other than `hU0`. Definition (data). -/
structure ChainTextInputs (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (x : Addr F.b)
    (G : GenuineFamilyMovingCharacter C.K ℓ F.Q) : Type 1 where
  /-- the binder's staged presentation (chain data and address data read; its support is not) -/
  P : StagedPresentation C D F x G.toFamily
  /-- the address has an unused prime -/
  hne : (unusedAt F x).Nonempty
  /-- the chain places are distinct (the binder's `hpl`) -/
  hpl : Function.Injective P.pl
  /-- the binder's support is the text's support (at the headline: `stagedPresentationOf_S₀`) -/
  hS₀ : ∀ s, P.S₀ s = PresentationInputs.S₀ G x s
  /-- every chain index is relaxed: no pad (at the headline: `stagedPresentationOf_hpidx`) -/
  noPads : ∀ p, ∃ i < P.ps.length, P.pidx i = p
  /-- `K` is quadratic -/
  h2 : Module.finrank ℚ C.K = 2
  /-- `K` is imaginary (tex 2720) -/
  htc : NumberField.IsTotallyComplex C.K
  /-- the family is admissible (tex 2678–2680) -/
  hF : F.Admissible D.S D.kfin
  /-- the primes of `k` lie in `D.S` (tex 2595–2603) -/
  hkS : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ D.kfin → p ∈ D.S
  /-- the primes of `2N` lie in `D.S` -/
  hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S
  /-- `0 < ℓ` -/
  hℓ : 0 < ℓ
  /-- the primes of `3ℓ` divide `2N` -/
  hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ)
  /-- the moving supports are the places above the moving primes (tex 2729–2731) -/
  hex : ∀ i, G.C.Sr (G.r i) = placesOf C.K (G.r i : ℤ)
  /-- the moving exponents are anticyclotomic (tex 2781–2788) -/
  hconj : MovingConjInversion G

namespace ChainTextInputs

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} (I : ChainTextInputs C D F x G)

/-- **The relaxed indices** (tex 4142–4146): the indices of the steps of the chain; no pad.
Definition. -/
abbrev ιT : Type := {p : I.P.ι // ∃ i < I.P.ps.length, I.P.pidx i = p}

/-- **The text's support at the stage `s`** (tex 2729–2741): the no-chain presentation's.
Definition. -/
abbrev S₀T (_I : ChainTextInputs C D F x G) (s : ℕ) : Set (HeightOneSpectrum (𝓞 C.K)) :=
  PresentationInputs.S₀ G x s

end ChainTextInputs

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView

import ZInQKernel.Contrib.OneProof.Ms2Retained.RiFlat

/-!
# The stage support of a ring instance, fixed as in the text

Manuscript `diophantine_zq.tex`: Section `sec:arithmetic` (tex 2724–2741: `M_i = (T₂E ⊗ A_i)(χ_h
Ψ_i)`, `Ψ_i` finite, trivial at `2N`, ramified at a moving conductor prime `r_i`), and the proof of
Lemma `ex:limits-residual-bound` (tex 4468–4470: "Let `S_0` be the finite places of `K` above
`2N`, the moving prime, and the derivative primes"); there are no derivative primes in the
starting model of a ring instance.

`RIPresentation` leaves the support `S₀ s` of the stage free (it only contains the moving support).
The text fixes it. `RISupportText P` records the text's support:

`S₀ s = {places above 2N} ∪ {places above h} ∪ {places above r_s}`.

**The places above `h`.** The text's list at tex 4468–4470 names `2N`, the moving prime and the
derivative primes. The coefficients carry the twist `χ_h` (tex 2724–2727), which is ramified at
the primes of `h` (prime to `2N`, tex 2406–2407), and the presentation records it through
`√h ∈ K_{S₀ s}` (`RIPresentation.sh`). So the support must contain the places above `h`: with the
list of tex 4468–4470 alone the twisted module is not a `G_{K, S₀ s}`-module. The support below
includes them; this is the only addition to the text's list.

PROVED:
* `h_ne_zero_of_presentation`: `h ≠ 0` (from `√h ≠ 0`);
* `placesTwoN_finite` (given `N ≠ 0`), `placesOf_finite`;
* **`riSupportPinned_of_text`**: `RISupportPinned P S₁` with the fixed finite set
  `S₁ = {places above 2N} ∪ {places above h}`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Eq35

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.MsEq35
open ZInQ.Contrib.OneProof.Ms2Retained (RISupportPinned)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)

variable {ℓ : ℕ} {h k : ℤ}

/-- **The text's support of the stage `s`** (tex 2724–2741, 4468–4470): the places above `2N`,
above `h` (the twist `χ_h`) and above the moving prime `r_s`. Kind: definition. -/
def riSupport (P : RIPresentation ℓ h k) (s : ℕ) : Set (HeightOneSpectrum (𝓞 P.K)) :=
  placesTwoN P.K ℓ ∪ placesOf P.K h ∪ placesOf P.K (P.Ψ.r s : ℤ)

/-- **The presentation uses the text's support** at every stage. Kind: definition (a statement
pinning the data `S₀` to the text's definition). -/
def RISupportText (P : RIPresentation ℓ h k) : Prop := ∀ s, P.S₀ s = riSupport P s

/-- **The fixed part of the support**: the places above `2N` and above `h`. Kind: definition. -/
def riFixed (P : RIPresentation ℓ h k) : Set (HeightOneSpectrum (𝓞 P.K)) :=
  placesTwoN P.K ℓ ∪ placesOf P.K h

/-- `h ≠ 0`: the presentation has `√h ≠ 0` in a field. Kind: PROVED. -/
theorem h_ne_zero_of_presentation (P : RIPresentation ℓ h k) : h ≠ 0 := by
  intro h0
  subst h0
  have e := P.hs 0
  rw [Int.cast_zero, map_zero] at e
  exact P.hs0 0 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e)

/-- The places above a nonzero integer are finite. Kind: PROVED. -/
theorem placesOf_finite (K : Type) [Field K] [NumberField K] {n : ℤ} (hn : n ≠ 0) :
    (placesOf K n).Finite := by
  have := ZInQ.Contrib.CloudB3E1RingClass.finite_setOf_natCast_mem (K := K)
    (Int.natAbs_ne_zero.2 hn)
  refine this.subset fun v hv => ?_
  change ((n : ℤ) : 𝓞 K) ∈ v.asIdeal at hv
  change ((n.natAbs : ℕ) : 𝓞 K) ∈ v.asIdeal
  rcases Int.natAbs_eq n with e | e
  · rw [e, Int.cast_natCast] at hv
    exact hv
  · rw [e, Int.cast_neg, Int.cast_natCast] at hv
    exact v.asIdeal.neg_mem_iff.1 hv

/-- The places above `2N` are finite when `N ≠ 0`. Kind: PROVED. -/
theorem placesTwoN_finite (K : Type) [Field K] [NumberField K]
    (hN : newformLevel (Ecurve ℓ) ≠ 0) : (placesTwoN K ℓ).Finite :=
  ZInQ.Contrib.CloudB3E1RingClass.finite_setOf_natCast_mem (K := K)
    (Nat.mul_ne_zero (by norm_num) hN)

/-- **The pinned support** (tex 2729–2741, 4468–4472): under the text's support, every stage
support lies in the one finite set `S₁ = riFixed P` together with the places above the moving
prime. Kind: PROVED. -/
theorem riSupportPinned_of_text (P : RIPresentation ℓ h k) (hN : newformLevel (Ecurve ℓ) ≠ 0)
    (hP : RISupportText P) : RISupportPinned P (riFixed P) := by
  refine ⟨(placesTwoN_finite P.K hN).union (placesOf_finite P.K (h_ne_zero_of_presentation P)),
    fun s => ?_⟩
  rw [hP s]
  exact subset_refl _

end ZInQ.Contrib.OneProof.Ms3Eq35

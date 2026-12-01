import ZInQKernel.Contrib.OneProof.K16Kato134IVV

/-! # The 2-adic image of a non-CM elliptic curve over `ℚ`: Rouse–Zureick-Brown's congruence form

J. Rouse and D. Zureick-Brown, *Elliptic curves over ℚ and 2-adic images of Galois*, Research in Number
Theory 1 (2015), Article 12, p. 2 (verbatim, checked against the page render):

* "Remark 1.2. The level of a subgroup H is the smallest integer 2^k so that H contains all matrices
  M ≡ I (mod 2^k). Also, we consider action of the matrices in GL₂(ℤ₂) on the right. That is, we
  represent elements of E[2^k] as row vectors x⃗, and the image of Galois on an element of E[2^k]
  corresponds to x⃗M."
* "Corollary 1.3. Let E be an elliptic curve over ℚ without complex multiplication. Then the index of
  ρ_{E,2^∞}(G_ℚ) divides 64 or 96; all such indices occur. Moreover, the image of ρ_{E,2^∞}(G_ℚ) is the
  inverse image in GL₂(ℤ₂) of the image of ρ_{E,32}(G_ℚ). For non-CM elliptic curves E/ℚ, there are
  precisely 1208 possible images for ρ_{E,2^∞}."

`RZB15Cor13 E` (PRINTED leaf) states the second sentence of Cor. 1.3 basis-free on `T₂E`: an automorphism
of `T₂E` that agrees modulo `2⁵ = 32` with the action of some `σ` is the action of some `σ'`. Matrices
are not needed. The set of automorphisms congruent to a given one modulo `32` is independent of a basis,
and stable under transposition, so RZB's right action is covered.

**Readings** (TRANSCRIPTIONS, shared with the other rows; not formalized):
* (R1) RZB's `ρ_{E,2^∞}` on `E[2^∞]`, written in a `ℤ₂`-basis of `T₂E`, is `ellTateRep E katoGTOmega` on
  `ellTate E katoGTOmega`;
* (R2) "without complex multiplication" is `EllNoCMQbar E` (`End_{ℚ̄}(E) = ℤ`, TauCeti isogeny form).

PROVED: **`serreOpenImage2_of_rzb`**: `RZB15Cor13 E → SerreOpenImage2 E`, with `k = 5` and `σ = 1`. So
the "open ⇒ congruence subgroup" step of `SerreOpenImage2`'s transcription is no longer needed.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.K16Kato134IVV

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16KatoTwist

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- **Rouse–Zureick-Brown 2015, Cor. 1.3, second sentence, basis-free on `T₂E`** (PRINTED leaf): for `E`
without complex multiplication, the image of `ρ_{E,2^∞}` is the full inverse image of the image of
`ρ_{E,32}`. -/
def RZB15Cor13 : Prop :=
  EllNoCMQbar E → ∀ g : ellTate E katoGTOmega ≃ₗ[ℤ_[2]] ellTate E katoGTOmega,
    (∃ σ, ∀ t, ∃ u, g t = ellTateRep E katoGTOmega σ t + (2 : ℤ_[2]) ^ 5 • u) →
      ∃ σ', ellTateRep E katoGTOmega σ' = g

/-- **`RZB15Cor13 E → SerreOpenImage2 E`** (PROVED: `k = 5`, `σ = 1`). -/
theorem serreOpenImage2_of_rzb (h : RZB15Cor13 E) : SerreOpenImage2 E := by
  intro hN
  refine ⟨5, fun g hg => h hN g ⟨1, fun t => ?_⟩⟩
  obtain ⟨u, hu⟩ := hg t
  refine ⟨u, ?_⟩
  rw [map_one]
  exact hu

end ZInQ.Contrib.K16Kato134IVV

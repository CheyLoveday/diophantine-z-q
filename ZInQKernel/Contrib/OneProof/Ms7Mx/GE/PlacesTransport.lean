import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.FieldTransport
import ZInQKernel.Contrib.OneProof.RC.Wiring.InnerLimitAddressPin
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.FamilyFields

/-!
# G-E, field transport layer 3 applied: the places over an integer

For the moving primes of `cal` (tex 2720–2722, 4142–4146): the places of a quadratic field above
an integer `h` correspond under a `ℚ`-isomorphism of fields. In particular, for `k < 0`, the
places of `quadField (sqrtQbar k)` over `r` and those of `QuadraticField k` over `r` correspond
(along main's `GenuineSelmerW.pinOfSqrt`).

* `intCast_mem_placeEquiv_iff` (PROVED);
* `placeEquiv_image_placesOf` (PROVED): `placeEquiv e '' placesOf K h = placesOf L h`;
* **`ncard_placesOf_eq`** (PROVED);
* **`ncard_placesOf_quadraticField`**, **`two_le_ncard_placesOf_quadraticField`** (PROVED).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open IsDedekindDomain NumberField
open ZInQ.Manuscript.RC.Wiring (placesOf)
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.OneProof.GenuineSelmerW (pinOfSqrt sqrtQbar sqrtQbar_sq)

variable {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]

/-- An integer lies in the transported prime iff it lies in the prime (PROVED). -/
theorem intCast_mem_placeEquiv_iff (e : K ≃ₐ[ℚ] L) (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    (n : 𝓞 L) ∈ (placeEquiv e v).asIdeal ↔ (n : 𝓞 K) ∈ v.asIdeal := by
  rw [mem_placeEquiv_iff, map_intCast]

/-- **The places over `h` correspond** (PROVED). -/
theorem placeEquiv_image_placesOf {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (e : K ≃ₐ[ℚ] L) (h : ℤ) : placeEquiv e '' placesOf K h = placesOf L h := by
  ext w
  rw [mem_image_placeEquiv_iff]
  change (h : 𝓞 K) ∈ ((placeEquiv e).symm w).asIdeal ↔ (h : 𝓞 L) ∈ w.asIdeal
  rw [← intCast_mem_placeEquiv_iff e, Equiv.apply_symm_apply]

/-- **The number of places over `h` is a field invariant** (PROVED). -/
theorem ncard_placesOf_eq {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (e : K ≃ₐ[ℚ] L) (h : ℤ) : (placesOf L h).ncard = (placesOf K h).ncard := by
  rw [← placeEquiv_image_placesOf e h, Set.ncard_image_of_injective _ (placeEquiv e).injective]

/-- **`quadField (sqrtQbar k)` and `QuadraticField k` have the same number of places over `h`**
for `k < 0` (PROVED, along main's `pinOfSqrt`). -/
theorem ncard_placesOf_quadraticField {k : ℤ} (hk : k < 0) (h : ℤ) :
    (placesOf (QuadraticField k) h).ncard =
      (placesOf (ZInQ.Manuscript.RC.TateWiring.quadField (sqrtQbar k)) h).ncard :=
  ncard_placesOf_eq (pinOfSqrt hk (sqrtQbar k) (sqrtQbar_sq k)) h

/-- **Two places over `r` in `quadField (sqrtQbar k)` give two places over `r` in
`QuadraticField k`** for `k < 0` (PROVED). -/
theorem two_le_ncard_placesOf_quadraticField {k : ℤ} (hk : k < 0) (r : ℤ)
    (h2 : 2 ≤ (placesOf (ZInQ.Manuscript.RC.TateWiring.quadField (sqrtQbar k)) r).ncard) :
    2 ≤ (placesOf (QuadraticField k) r).ncard := by
  rw [ncard_placesOf_quadraticField hk r]
  exact h2

end ZInQ.Contrib.OneProof.Ms7Mx.GE

import ZInQKernel.Contrib.OneProof.GaloisConcreteGS

/-!
# The real decomposition group of `G_S` is `G(ℂ/ℝ)`

Reading (b) of NSW (8.6.10)(ii) (`NSW8610ii` / `NSW8610iiZ`): the summand `H^i(k_𝔭, A)` at the
real place `𝔭 = ∞` of `ℚ` is, in NSW's notation, the cohomology of `G(ℂ/ℝ)` acting through the
decomposition group at `∞`; the leaf states it for that decomposition group, `HrealS S`, the image
of `locMapR S : G(ℂ/ℝ) →* G_S` for the fixed embedding. When `2 ∈ S`, complex conjugation acts
nontrivially on `K_S` (`locMapR_conj_ne_one`; `K_S` is totally imaginary, NSW p. 490), so
`locMapR S` is injective (`locMapR_injective`, PROVED). This file records the resulting
isomorphism.

* `nswGalCREquivHrealS` (PROVED): `G(ℂ/ℝ) ≃* HrealS S` for `2 ∈ S`, given by `locMapR S`.
* `nswGalCREquivHrealS_apply`, `nswGalCREquivHrealS_symm_apply` (PROVED): it is `locMapR S`, and
  its inverse sends `locMapR S g` back to `g`.
-/

noncomputable section

namespace ZInQ.Contrib.GaloisPT

/-- **`G(ℂ/ℝ) ≃* HrealS S` when `2 ∈ S`** (PROVED): the corestriction of `locMapR S` to its range,
a bijection because `locMapR S` is injective (`locMapR_injective`). -/
def nswGalCREquivHrealS (S : Finset ℕ) (h2 : 2 ∈ S) : GR ≃* HrealS S :=
  MulEquiv.ofBijective (locMapR S).rangeRestrict
    ⟨fun _ _ hab => locMapR_injective S h2 (congrArg Subtype.val hab),
      (locMapR S).rangeRestrict_surjective⟩

/-- The isomorphism is `locMapR S` (PROVED). -/
theorem nswGalCREquivHrealS_apply (S : Finset ℕ) (h2 : 2 ∈ S) (g : GR) :
    ((nswGalCREquivHrealS S h2 g : HrealS S) : GS S) = locMapR S g :=
  rfl

/-- Its inverse sends `locMapR S g` back to `g` (PROVED). -/
theorem nswGalCREquivHrealS_symm_apply (S : Finset ℕ) (h2 : 2 ∈ S) (g : GR) :
    (nswGalCREquivHrealS S h2).symm ⟨locMapR S g, g, rfl⟩ = g :=
  (MulEquiv.symm_apply_eq _).2 rfl

end ZInQ.Contrib.GaloisPT

end

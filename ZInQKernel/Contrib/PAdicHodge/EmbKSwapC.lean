import ZInQKernel.Contrib.PAdicHodge.DeRham
import ZInQKernel.Contrib.PAdicHodge.BdRInvC

/-!
# `B_dR^{G_K} = K` for the de Rham functor, on the clean base

The interface proposition `BdRInvK p K` of `DeRham.lean` (a `G_K`-invariant element of `B_dR` lies in the image of
`K` under the Hensel embedding `embK`), proved from the clean copy `BdRInvC` of main's `B_dR`-invariants argument and
main's Ax–Sen–Tate theorem. This replaces the earlier swap point that imported main's `BdRInvariants`; the proof is
that file's, with `BdRInv` replaced by `BdRInvC`.

* `exists_embK_eq_of_invariantC`: a `G_K`-invariant element of `B_dR` lies in the image of `K` (PROVED);
* `bdRInvK_clean : BdRInvK p K` (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] K]

/-- **`B_dR^{G_K} = K`**: a `G_K`-invariant element of `B_dR` lies in the image of `K` (PROVED). -/
theorem exists_embK_eq_of_invariantC {x : BdR p} (hx : ∀ σ ∈ GK p K, bdrAct p σ x = x) :
    ∃ k : K, embK p K k = x := by
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [map_zero, hx0]⟩
  obtain ⟨u, rfl⟩ := BdRInvC.key p K x hx0 hx
  have hu : ∀ σ ∈ GK p K, DR.bdrPlusMap p (oAct p σ) (u : BDeRhamPlus 𝓞_ℂ_[p] p) = u :=
    fun σ hσ => BdRInvC.alg_injective p (by rw [← BdRInvC.bdrAct_algebraMap]; exact hx σ hσ)
  have hθ : ∀ σ ∈ K.fixingSubgroup, cpAct p σ (ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp p u) =
      ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp p u := fun σ hσ => by
    rw [← ZInQ.Contrib.G9.thetaPlusCp_bdrPlusMap, hu σ hσ]
  obtain ⟨y, hy⟩ := ZInQ.Contrib.CloudB3W11.axSenTate_proof p K _ hθ
  refine ⟨y, ?_⟩
  by_contra hne
  have hd : embK p K y - algebraMap _ (BdR p) (u : BDeRhamPlus 𝓞_ℂ_[p] p) ≠ 0 := sub_ne_zero.mpr hne
  have hdinv : ∀ σ ∈ GK p K, bdrAct p σ (embK p K y - algebraMap _ (BdR p)
      (u : BDeRhamPlus 𝓞_ℂ_[p] p)) = embK p K y - algebraMap _ (BdR p)
      (u : BDeRhamPlus 𝓞_ℂ_[p] p) := fun σ hσ => by
    rw [map_sub, bdrAct_embK p K hσ, hx σ hσ]
  obtain ⟨v, hv⟩ := BdRInvC.key p K _ hd hdinv
  have hv' : embPlus p K y - (u : BDeRhamPlus 𝓞_ℂ_[p] p) = v :=
    BdRInvC.alg_injective p (by rw [map_sub]; exact hv)
  have h0 : ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp p (v : BDeRhamPlus 𝓞_ℂ_[p] p) = 0 := by
    rw [← hv', map_sub, theta_embPlus, hy, sub_self]
  have h1 := congrArg (ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp p) v.mul_inv
  rw [map_mul, h0, zero_mul, map_one] at h1
  exact zero_ne_one h1

/-- **The interface proposition `B_dR^{G_K} = K` holds** (PROVED, clean). -/
theorem bdRInvK_clean : BdRInvK p K := fun _ hx => exists_embK_eq_of_invariantC p K hx

end ZInQ.Contrib.PAdicHodge

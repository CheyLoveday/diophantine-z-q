import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The central functional is the Kummer-dual functional of the same point

Manuscript `diophantine_zq.tex`, Lemma 8.8 (`ex:arith-central-specialization`, tex 3895–3986),
final computation (tex 3958–3968). With `R₀ = C_U(M)₀`, `R₀ᶜ = C_{cU}(M^*(1))₀`,
`S₀ = C_{U^⊥}(M^*(1))₀`, the ordinary rational Kummer complex `K₀` and its conjugate-dual
transport `K₀ᶜ`, the actual comparison factors as `i : K₀ → R₀`, `s : S₀ → K₀ᶜ`,
`q : K₀ᶜ → R₀ᶜ` with `j₀ = q s`. The retained duality homotopies give
`PD_R(i x, y) = PD_K(x, s y)` and `c(i P) = q c_K(P)`; the boundary (4.5) gives `z₀ = i(LmP)`.
Then

  `(λ_z)₀(i x) = PD_K(x, s (q s)⁻¹ q c_K(LmP)) = PD_K(x, c_K(LmP))`.

This file proves the computation, first for linear maps (`centralFunctional_eq`), then for the
cohomology of genuine cochain maps of complexes of modules, with `j₀` any cochain map with
`j₀ = s ≫ q` and `s`, `q` quasi-isomorphisms in the relevant degree
(`centralFunctional_eq_homology`). The pairings are arbitrary bilinear maps on cohomology: what is
used of them is exactly the two compatibilities displayed in the text.

Kinds: PROVED.
-/

namespace ZInQ.Contrib.OneProof.MsLemma88

open CategoryTheory

section Linear

variable {k : Type*} [CommRing k]
  {HK HR HS HKc HRc : Type*} [AddCommGroup HK] [Module k HK] [AddCommGroup HR] [Module k HR]
  [AddCommGroup HS] [Module k HS] [AddCommGroup HKc] [Module k HKc] [AddCommGroup HRc]
  [Module k HRc]

/-- `s (q s)⁻¹ q = 1` (tex 3964–3966). PROVED. -/
theorem s_jinv_q (s : HS ≃ₗ[k] HKc) (q : HKc →ₗ[k] HRc) (hq : Function.Injective q)
    (j0 : HS ≃ₗ[k] HRc) (hj : ∀ y, j0 y = q (s y)) (w : HKc) :
    s (j0.symm (q w)) = w := by
  apply hq
  rw [← hj, LinearEquiv.apply_symm_apply]

/-- **Lemma 8.8, central computation** (tex 3958–3968): for the factorisation `j₀ = q s`, the
pairing compatibility `PD_R(i x, y) = PD_K(x, s y)`, the transport compatibility
`c(i P) = q c_K(P)` and the boundary `z₀ = i(LmP)`,
`PD_R(i x, j₀⁻¹ c(z₀)) = PD_K(x, c_K(LmP))`. PROVED. -/
theorem centralFunctional_eq (i : HK →ₗ[k] HR) (s : HS ≃ₗ[k] HKc) (q : HKc →ₗ[k] HRc)
    (hq : Function.Injective q) (j0 : HS ≃ₗ[k] HRc) (hj : ∀ y, j0 y = q (s y))
    (PDR : HR →ₗ[k] HS →ₗ[k] k) (PDK : HK →ₗ[k] HKc →ₗ[k] k)
    (hPD : ∀ x y, PDR (i x) y = PDK x (s y))
    (c : HR →ₗ[k] HRc) (cK : HK →ₗ[k] HKc) (hc : ∀ P, c (i P) = q (cK P))
    (z0 : HR) (LmP : HK) (hz : z0 = i LmP) (x : HK) :
    PDR (i x) (j0.symm (c z0)) = PDK x (cK LmP) := by
  rw [hPD, hz, hc, s_jinv_q s q hq j0 hj]

/-- **The central functional on the image of `i`** (tex 3966–3968): the functional
`(λ_z)₀ = PD_R(-, j₀⁻¹ c(z₀))`, precomposed with `i`, is the Kummer-dual functional
`PD_K(-, c_K(LmP))` of the same transported point. PROVED. -/
theorem centralFunctional_comp_eq (i : HK →ₗ[k] HR) (s : HS ≃ₗ[k] HKc) (q : HKc →ₗ[k] HRc)
    (hq : Function.Injective q) (j0 : HS ≃ₗ[k] HRc) (hj : ∀ y, j0 y = q (s y))
    (PDR : HR →ₗ[k] HS →ₗ[k] k) (PDK : HK →ₗ[k] HKc →ₗ[k] k)
    (hPD : ∀ x y, PDR (i x) y = PDK x (s y))
    (c : HR →ₗ[k] HRc) (cK : HK →ₗ[k] HKc) (hc : ∀ P, c (i P) = q (cK P))
    (z0 : HR) (LmP : HK) (hz : z0 = i LmP) :
    (PDR.flip (j0.symm (c z0))).comp i = PDK.flip (cK LmP) := by
  ext x
  exact centralFunctional_eq i s q hq j0 hj PDR PDK hPD c cK hc z0 LmP hz x

end Linear


section Homology

variable {k : Type} [CommRing k] {ι : Type*} {c : ComplexShape ι}
  {K₀ R₀ S₀ K₀c R₀c : HomologicalComplex (ModuleCat.{0} k) c}

/-- The linear equivalence on cohomology induced by a quasi-isomorphism in degree `n`. -/
noncomputable def homologyEquiv {X Y : HomologicalComplex (ModuleCat.{0} k) c} (f : X ⟶ Y) (n : ι)
    [QuasiIsoAt f n] : X.homology n ≃ₗ[k] Y.homology n :=
  (asIso (HomologicalComplex.homologyMap f n)).toLinearEquiv

theorem homologyEquiv_apply {X Y : HomologicalComplex (ModuleCat.{0} k) c} (f : X ⟶ Y) (n : ι)
    [QuasiIsoAt f n] (x : X.homology n) :
    homologyEquiv f n x = (HomologicalComplex.homologyMap f n).hom x :=
  rfl

/-- **Lemma 8.8, central computation on cohomology of cochain maps** (tex 3953–3968): for cochain
maps `i : K₀ → R₀`, `s : S₀ → K₀ᶜ`, `q : K₀ᶜ → R₀ᶜ`, `j₀ = s ≫ q` with `s`, `q`
quasi-isomorphisms in degree `m`, cohomology pairings `PD_R : Hⁿ(R₀) × Hᵐ(S₀) → k`,
`PD_K : Hⁿ(K₀) × Hᵐ(K₀ᶜ) → k` with `PD_R(i x, y) = PD_K(x, s y)`, transports
`c : Hⁿ(R₀) → Hᵐ(R₀ᶜ)`, `c_K : Hⁿ(K₀) → Hᵐ(K₀ᶜ)` with `c(i P) = q c_K(P)`, and `z₀ = i(LmP)`:
`PD_R(i x, j₀⁻¹ c(z₀)) = PD_K(x, c_K(LmP))`. PROVED. -/
theorem centralFunctional_eq_homology (i : K₀ ⟶ R₀) (s : S₀ ⟶ K₀c) (q : K₀c ⟶ R₀c)
    (n m : ι) [QuasiIsoAt s m] [QuasiIsoAt q m]
    (PDR : R₀.homology n →ₗ[k] S₀.homology m →ₗ[k] k)
    (PDK : K₀.homology n →ₗ[k] K₀c.homology m →ₗ[k] k)
    (hPD : ∀ x y, PDR ((HomologicalComplex.homologyMap i n).hom x) y =
      PDK x ((HomologicalComplex.homologyMap s m).hom y))
    (cR : R₀.homology n →ₗ[k] R₀c.homology m) (cK : K₀.homology n →ₗ[k] K₀c.homology m)
    (hc : ∀ P, cR ((HomologicalComplex.homologyMap i n).hom P) =
      (HomologicalComplex.homologyMap q m).hom (cK P))
    (z0 : R₀.homology n) (LmP : K₀.homology n)
    (hz : z0 = (HomologicalComplex.homologyMap i n).hom LmP) (x : K₀.homology n) :
    PDR ((HomologicalComplex.homologyMap i n).hom x) ((homologyEquiv (s ≫ q) m).symm (cR z0)) =
      PDK x (cK LmP) := by
  refine centralFunctional_eq (HomologicalComplex.homologyMap i n).hom (homologyEquiv s m)
    (homologyEquiv q m).toLinearMap (homologyEquiv q m).injective (homologyEquiv (s ≫ q) m)
    (fun y => ?_) PDR PDK hPD cR cK hc z0 LmP hz x
  simp only [homologyEquiv_apply, LinearEquiv.coe_coe, HomologicalComplex.homologyMap_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply]

end Homology

end ZInQ.Contrib.OneProof.MsLemma88

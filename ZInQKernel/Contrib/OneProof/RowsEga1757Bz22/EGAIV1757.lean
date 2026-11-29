import ZInQKernel.Contrib.OneProof.SmoothNormal.Normal
import ZInQKernel.Contrib.CloudR2NOS.Source.Theorems.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime

set_option autoImplicit false
noncomputable section

/-!
# EGA IV₄ (17.5.7), integrally closed case, for a smooth morphism

Proof of the row `Y3Buzzard.SmoothNormal.EGAIV17_5_7` from the compiled ring theorem
`ZInQ.Contrib.CloudW03NeronSurj.FLT.Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime`
(imported, not restated).

Sketch: take affine opens `V ∋ f x` of `Y` and `U ∋ x` of `X` with `U ≤ f⁻¹ V`, and put
`A = Γ(Y, V)`, `B = Γ(X, U)`, so `B` is a smooth `A`-algebra. Let `R = 𝒪_{Y,f x}`, the
localization of `A` at the prime `p` of `f x`, and `S = R ⊗[A] B`, smooth over `R` and the
localization of `B` at the image of `A ∖ p`. The prime `q` of `x` in `B` lies over `p`, so it misses
that submonoid; its image `P` in `S` is prime with preimage `q`, and `S_P` is the localization of
`B` at `q`, that is `𝒪_{X,x}`. The ring theorem at `R`, `S`, `P` gives the claim.
-/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Y3Buzzard.SmoothNormal

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- EGA IV₄ (17.5.7), integrally closed case, for a smooth morphism of schemes: the local ring
of the source at `x` is an integrally closed domain when the local ring of the target at `f x` is
one. -/
theorem egaIV17_5_7_proof : EGAIV17_5_7 := by
  intro X Y f _ x hd hic
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV (V.2.preimage f.continuous)
  let A := Γ(Y, V)
  let B := Γ(X, U)
  let : Algebra A B := (f.appLE V U hUV).hom.toAlgebra
  have : Algebra.Smooth A B := f.smooth_appLE hV hU hUV
  let R := Y.presheaf.stalk (f.base x)
  have : IsDomain R := hd
  have : IsIntegrallyClosed R := hic
  let : Algebra A R := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨f.base x, hUV hxU⟩
  let p := (hV.primeIdealOf ⟨f.base x, hUV hxU⟩).asIdeal
  have : IsLocalization.AtPrime R p := hV.isLocalization_stalk ⟨f.base x, hUV hxU⟩
  let : Algebra B (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  let q := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  have : IsLocalization.AtPrime (X.presheaf.stalk x) q := hU.isLocalization_stalk ⟨x, hxU⟩
  let S := R ⊗[A] B
  let M := Algebra.algebraMapSubmonoid B p.primeCompl
  have : IsLocalization M S := IsLocalization.tensorRight R p.primeCompl
  have hcomap : q.comap (algebraMap A B) = p :=
    congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE V hV U hU hUV hxU)
  have hdisj : Disjoint (M : Set B) (q : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hq
    exact ha (by rw [← hcomap]; exact hq)
  let P : Ideal S := q.map (algebraMap B S)
  have hP : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S q inferInstance hdisj
  have hPq : P.comap (algebraMap B S) = q :=
    IsLocalization.under_map_of_isPrime_disjoint M S inferInstance hdisj
  have : IsScalarTower B S (Localization.AtPrime P) := IsScalarTower.of_algebraMap_eq' rfl
  have hloc : IsLocalization.AtPrime (Localization.AtPrime P) (P.comap (algebraMap B S)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M (Localization.AtPrime P) P
  have hcompl : (P.comap (algebraMap B S)).primeCompl = q.primeCompl :=
    Submonoid.ext fun y => by simp only [Ideal.mem_primeCompl_iff, hPq]
  have hloc' : IsLocalization q.primeCompl (Localization.AtPrime P) := hcompl ▸ hloc
  have key := ZInQ.Contrib.CloudW03NeronSurj.FLT.Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
    R S P (Localization.AtPrime P)
  exact isDomain_isIntegrallyClosed_of_ringEquiv
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime P)
      (X.presheaf.stalk x)).toRingEquiv key

end Y3Buzzard.SmoothNormal

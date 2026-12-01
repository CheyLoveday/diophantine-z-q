import ZInQKernel.Contrib.OneProof.KatoEtaleK16OddInstance
import ZInQKernel.Contrib.OneProof.KatoEtaleClosedPointHb
import ZInQKernel.Contrib.OneProof.FiniteFieldGaloisCohomology

/-! # K16 at the odd places with the closed-point and Galois inputs discharged

Corollaries of `katoK16_H2_exact_oddPlaces`:

* `hb₁`, `hb₂` are supplied by the closed-point stalk theorems `katoClosedPoint_hb₁`,
  `katoClosedPoint_hb₂` (same maps: `katoOddPlaceHensel K v` and `katoHensRing K v` are both
  `katoOddPlaceStrict K v κ(v)`, and the punctures and squares agree);
* `h₂`, `h₃` are supplied by the vanishing of the Galois cohomology of a finite field in
  degrees `≥ 2` on torsion discrete modules (`galois_groupCoh_isZero_of_torsion`); the residue
  field of `𝓞^h_v` is finite, being isomorphic to `𝓞_K/v` with `v ≠ 0`.

`katoK16_H2_exact_oddPlaces_of_stalk_torsion` keeps one explicit hypothesis: the closed-point
stalk `M_v` of `j_{T*}(t_U^* F)` is torsion. `katoK16_H2_exact_oddPlaces_of_nsmul` derives it
from `n • 𝟙 F = 0` for some `n > 0` (for instance `F` killed by `2^k`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open IsLocalRing NumberField
open ZInQ.Contrib.HochschildSerre

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section OddPlaces

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]

/-- The residue field of the henselization at an odd deleted place is finite. -/
theorem katoK16Odd_residueField_finite (v : oddClosedSupport K M) :
    Finite (ResidueField (katoOddPlaceHensel K v)) := by
  have hne : v.1.asIdeal ≠ ⊥ := by
    intro hv
    have hm : (M : 𝓞 K) = 0 := by simpa [hv] using v.2.1
    exact NeZero.ne M (by exact_mod_cast hm)
  have : Finite (𝓞 K ⧸ v.1.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ hne
  exact Finite.of_equiv _
    ((katoOddPlaceQuotientEquiv K v).trans (katoOddPlaceHensel_residueFieldEquiv K v).symm).toEquiv

variable (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))
  {B : DerivedCategory.Plus (EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))}
  (g : (etaleDirectImage (katoFullOpen K M) AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ⟶ B) (h : B ⟶ _)
  (hΔ : Triangle.mk (etaleLocalizationArrow (katoFullOpen K M) F) g h ∈ distTriang _)

include hΔ in
/-- **K16 at the actual odd places, closed-point and Galois inputs discharged.** The image of
`H²(Spec 𝓞_K[1/2], j_* F) → H²(Spec 𝓞_K[1/(2M)], F)` is the kernel of the restrictions to the
generic points of the henselian traits at the odd deleted places, provided the closed-point
stalk of `j_{T*}(t_U^* F)` at every odd place is a torsion group. -/
theorem katoK16_H2_exact_oddPlaces_of_stalk_torsion
    (htors : ∀ (v : oddClosedSupport K M) (x : (katoK16OddStalk K v F).obj.V),
      ∃ n : ℕ, 0 < n ∧ n • x = 0) :
    ∃ hzero : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
        (etaleGlobalLocalizationTriangleD (katoFullOpen K M) F g h).mor₁ ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
        (biproduct.lift fun v : oddClosedSupport K M =>
          DerivedCategory.Plus.ι.map (etaleLocalSquareHom₂ (katoK16OddGeneric K v) F)) = 0,
      (ShortComplex.mk _ _ hzero).Exact := by
  refine katoK16_H2_exact_oddPlaces K F g h hΔ (fun v => katoClosedPoint_hb₁ K v F)
    (fun v => katoClosedPoint_hb₂ K v F) (fun v => ?_) (fun v => ?_)
  · have := katoK16Odd_residueField_finite K v
    exact ZInQ.Contrib.FiniteFieldGalois.galois_groupCoh_isZero_of_torsion _ _ _ (htors v) 2 le_rfl
  · have := katoK16Odd_residueField_finite K v
    exact ZInQ.Contrib.FiniteFieldGalois.galois_groupCoh_isZero_of_torsion _ _ _ (htors v) 3
      (by norm_num)

/-- If `n • 𝟙 F = 0`, every element of the closed-point stalk `M_v` is killed by `n`. -/
theorem katoK16OddStalk_nsmul_eq_zero (v : oddClosedSupport K M) (n : ℕ)
    (hF : n • 𝟙 F = 0) (x : (katoK16OddStalk K v F).obj.V) : n • x = 0 := by
  let Φ := etaleInverseImage (katoK16OddGeneric K v) ⋙
    etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u} ⋙
    henselianGaloisStalk (katoOddPlaceHensel K v) (katoK16OddSepClosure K v) ⋙
    DiscMod.ι _ ⋙ Action.forget AddCommGrpCat.{u} _
  have h1 : Φ.map (n • 𝟙 F) = n • 𝟙 (Φ.obj F) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have h2 : n • 𝟙 (Φ.obj F) = 0 := by rw [← h1, hF, Functor.map_zero]
  have h3 := congrArg (fun f : Φ.obj F ⟶ Φ.obj F => f.hom x) h2
  simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddCommGrpCat.hom_zero] at h3
  exact h3

include hΔ in
/-- The same with the torsion hypothesis on the coefficient sheaf: `n • 𝟙 F = 0` for some
`n > 0` (for the K16 coefficients, `n = 2^k`). -/
theorem katoK16_H2_exact_oddPlaces_of_nsmul (n : ℕ) (hn : 0 < n) (hF : n • 𝟙 F = 0) :
    ∃ hzero : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
        (etaleGlobalLocalizationTriangleD (katoFullOpen K M) F g h).mor₁ ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
        (biproduct.lift fun v : oddClosedSupport K M =>
          DerivedCategory.Plus.ι.map (etaleLocalSquareHom₂ (katoK16OddGeneric K v) F)) = 0,
      (ShortComplex.mk _ _ hzero).Exact :=
  katoK16_H2_exact_oddPlaces_of_stalk_torsion K F g h hΔ
    (fun v x => ⟨n, hn, katoK16OddStalk_nsmul_eq_zero K F v n hF x⟩)

end OddPlaces

end ZInQ.Manuscript.RC.KatoSupport

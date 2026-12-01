import ZInQKernel.Contrib.OneProof.GenuineSelmerB.Core
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate18Retained
import ZInQKernel.Contrib.RC53Assist.CalibrationIntegral.IntegralCentralModel

/-!
# A complex with a four-term free basis computes the matrix cohomology of its matrices

Manuscript `diophantine_zq.tex`, Lemma 9.1 (`ex:limits-inner-limit`, tex 4391–4442): a bounded
finite free model of a complex, with actual inclusion, projection and contraction homotopy; and
Lemma 8.8 (tex 3951–3962), where the central fibre `R₀` is compared with the central fibre of
the step-0 matrix model. The matrix cohomology of a four-term matrix complex `C` (`ker d⁰`,
`matH1 C`, `matH2 C`, `matH3 C`) is the cohomology of any complex `Y` with a four-term free basis
in which the differentials of `Y` are the matrices of `C`:

* `FourModel C` (definition, data): a complex `Y` over `A`, a four-term free basis `b`
  (`FourFree`: `Y⁰ … Y³` free on `ι₀ … ι₃`, `Y⁻¹ = Y⁴ = 0`), and the three identities
  `b(d y) = dᵢ · b(y)`;
* `homologyMidEquiv` (definition, PROVED compatibilities): in a middle degree,
  `Hᵇ(Y) ≃ ker d_B / im d_A`;
* **`FourModel.h0`, `h1`, `h2`, `h3`** (definitions): `H⁰(Y) ≃ ker d⁰`, `Hⁱ(Y) ≃ matHi C`,
  each induced by the coordinates `b`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2CentralFibre

open CategoryTheory Matrix
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.Wiring (FourFree)
open ZInQ.Contrib.OneProof.GenuineSelmerB (matH1 matH2 matH3)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (homologyEquivOfClass)

/-- **A four-term free model of a matrix complex** (tex 4391–4442): a complex `Y`, a four-term free
basis `b`, and the differentials of `Y` read in `b` are the matrices of `C`. Definition (data). -/
structure FourModel {A : Type} [CommRing A] {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1]
    [Fintype ι2] [Fintype ι3] (C : FourCx A ι0 ι1 ι2 ι3) where
  /-- the complex -/
  Y : GCx A
  /-- its four-term free basis -/
  b : FourFree Y ι0 ι1 ι2 ι3
  /-- `d⁰` in the basis -/
  hd0 : ∀ y : Y.X 0, b.e1 (Y.d 0 1 rfl y) = C.d0 *ᵥ b.e0 y
  /-- `d¹` in the basis -/
  hd1 : ∀ y : Y.X 1, b.e2 (Y.d 1 2 rfl y) = C.d1 *ᵥ b.e1 y
  /-- `d²` in the basis -/
  hd2 : ∀ y : Y.X 2, b.e3 (Y.d 2 3 rfl y) = C.d2 *ᵥ b.e2 y

section Mid

variable {K : Type} [Field K] (Y : GCx K)

theorem toCC_d_apply (a b : ℤ) (h : a + 1 = b) (x : Y.X a) :
    (Y.toCC.d a b).hom x = Y.d a b h x :=
  GCx.toCC_d_hom Y a b h x

theorem mem_ker_sc' (a b c : ℤ) (h : b + 1 = c) (x : Y.X b) :
    x ∈ LinearMap.ker (HomologicalComplex.sc' Y.toCC a b c).g.hom ↔ Y.d b c h x = 0 := by
  show (Y.toCC.d b c).hom x = 0 ↔ _
  rw [toCC_d_apply Y b c h]
  exact Iff.rfl

variable {ιa ιb ιc : Type} [Fintype ιa] [Fintype ιb]

/-- The coordinate map from the cycles in degree `b` to `ker d_B / im d_A`. Definition. -/
def midMap (a b c : ℤ) (hbc : b + 1 = c) (eb : Y.X b ≃ₗ[K] (ιb → K))
    (ec : Y.X c ≃ₗ[K] (ιc → K)) (dA : Matrix ιb ιa K) (dB : Matrix ιc ιb K)
    (hB : ∀ y, ec (Y.d b c hbc y) = dB *ᵥ eb y) :
    LinearMap.ker (HomologicalComplex.sc' Y.toCC a b c).g.hom →ₗ[K]
      (LinearMap.ker dB.mulVecLin ⧸ (LinearMap.range dA.mulVecLin).comap
        (LinearMap.ker dB.mulVecLin).subtype) :=
  Submodule.mkQ _ ∘ₗ LinearMap.codRestrict (LinearMap.ker dB.mulVecLin)
    (eb.toLinearMap ∘ₗ (LinearMap.ker (HomologicalComplex.sc' Y.toCC a b c).g.hom).subtype)
    (fun x => by
      have hx : Y.d b c hbc x.1 = 0 := (mem_ker_sc' Y a b c hbc x.1).1 x.2
      exact (fun (y : Y.X b) (hy : Y.d b c hbc y = 0) =>
        show dB *ᵥ eb y = 0 by rw [← hB, hy, map_zero]) x.1 hx)

theorem midMap_apply (a b c : ℤ) (hbc : b + 1 = c) (eb : Y.X b ≃ₗ[K] (ιb → K))
    (ec : Y.X c ≃ₗ[K] (ιc → K)) (dA : Matrix ιb ιa K) (dB : Matrix ιc ιb K)
    (hB : ∀ y, ec (Y.d b c hbc y) = dB *ᵥ eb y)
    (x : LinearMap.ker (HomologicalComplex.sc' Y.toCC a b c).g.hom) :
    ∃ hx : eb x.1 ∈ LinearMap.ker dB.mulVecLin,
      midMap Y a b c hbc eb ec dA dB hB x = Submodule.Quotient.mk ⟨eb x.1, hx⟩ :=
  ⟨_, rfl⟩

/-- **The middle-degree cohomology of a complex with free terms in degrees `a, b, c`**:
`Hᵇ(Y) ≃ ker d_B / im d_A`. Definition. -/
def homologyMidEquiv (a b c : ℤ) (hab : a + 1 = b) (hbc : b + 1 = c)
    (hp : (ComplexShape.up ℤ).prev b = a) (hn : (ComplexShape.up ℤ).next b = c)
    (ea : Y.X a ≃ₗ[K] (ιa → K)) (eb : Y.X b ≃ₗ[K] (ιb → K)) (ec : Y.X c ≃ₗ[K] (ιc → K))
    (dA : Matrix ιb ιa K) (dB : Matrix ιc ιb K)
    (hA : ∀ y, eb (Y.d a b hab y) = dA *ᵥ ea y) (hB : ∀ y, ec (Y.d b c hbc y) = dB *ᵥ eb y) :
    Y.toCC.homology b ≃ₗ[K]
      (LinearMap.ker dB.mulVecLin ⧸ (LinearMap.range dA.mulVecLin).comap
        (LinearMap.ker dB.mulVecLin).subtype) :=
  homologyEquivOfClass Y.toCC a b c hp hn (midMap Y a b c hbc eb ec dA dB hB)
    (by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        have hx : eb.symm v.1 ∈ LinearMap.ker (HomologicalComplex.sc' Y.toCC a b c).g.hom := by
          rw [mem_ker_sc' Y a b c hbc]
          apply ec.injective
          rw [hB, LinearEquiv.apply_symm_apply]
          erw [map_zero]
          exact v.2
        refine ⟨⟨eb.symm v.1, hx⟩, ?_⟩
        change Submodule.Quotient.mk _ = _
        congr 1
        exact Subtype.ext (LinearEquiv.apply_symm_apply eb v.1))
    (by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        rw [LinearMap.mem_ker]
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨ea y, ?_⟩
        exact (fun (z : Y.X a) => show dA *ᵥ ea z = eb ((Y.toCC.d a b).hom z) by
          rw [toCC_d_apply Y a b hab, hA]) y
      · intro hx
        rw [LinearMap.mem_ker] at hx
        change Submodule.Quotient.mk _ = 0 at hx
        rw [Submodule.Quotient.mk_eq_zero] at hx
        obtain ⟨w, hw⟩ := hx
        refine ⟨ea.symm w, Subtype.ext ?_⟩
        change (Y.toCC.d a b).hom (ea.symm w) = x.1
        rw [toCC_d_apply Y a b hab]
        apply eb.injective
        rw [hA, LinearEquiv.apply_symm_apply]
        exact hw)

end Mid

namespace FourModel

variable {K : Type} [Field K] {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  [Fintype ι3] {C : FourCx K ι0 ι1 ι2 ι3} (M : FourModel C)

/-- **`H¹(Y) ≃ matH1 C`**. Definition. -/
def h1 : M.Y.toCC.homology 1 ≃ₗ[K] matH1 C :=
  homologyMidEquiv M.Y 0 1 2 rfl rfl (by simp) (by simp) M.b.e0 M.b.e1 M.b.e2 C.d0 C.d1 M.hd0
    M.hd1

/-- **`H²(Y) ≃ matH2 C`**. Definition. -/
def h2 : M.Y.toCC.homology 2 ≃ₗ[K] matH2 C :=
  homologyMidEquiv M.Y 1 2 3 rfl rfl (by simp) (by simp) M.b.e1 M.b.e2 M.b.e3 C.d1 C.d2 M.hd1
    M.hd2

/-- **`H⁰(Y) ≃ ker d⁰`**. Definition. -/
def h0 : M.Y.toCC.homology 0 ≃ₗ[K] LinearMap.ker C.d0.mulVecLin :=
  homologyEquivOfClass M.Y.toCC (-1) 0 1 (by simp) (by simp)
    (LinearMap.codRestrict (LinearMap.ker C.d0.mulVecLin)
      (M.b.e0.toLinearMap ∘ₗ
        (LinearMap.ker (HomologicalComplex.sc' M.Y.toCC (-1) 0 1).g.hom).subtype)
      (fun x => by
        have hx : M.Y.d 0 1 rfl x.1 = 0 := (mem_ker_sc' M.Y (-1) 0 1 rfl x.1).1 x.2
        exact (fun (y : M.Y.X 0) (hy : M.Y.d 0 1 rfl y = 0) =>
          show C.d0 *ᵥ M.b.e0 y = 0 by rw [← M.hd0, hy, map_zero]) x.1 hx))
    (by
      intro v
      have hx : M.b.e0.symm v.1 ∈
          LinearMap.ker (HomologicalComplex.sc' M.Y.toCC (-1) 0 1).g.hom := by
        rw [mem_ker_sc' M.Y (-1) 0 1 rfl]
        apply M.b.e1.injective
        rw [M.hd0, LinearEquiv.apply_symm_apply]
        erw [map_zero]
        exact v.2
      exact ⟨⟨M.b.e0.symm v.1, hx⟩, Subtype.ext (LinearEquiv.apply_symm_apply M.b.e0 v.1)⟩)
    (by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        obtain rfl : y = 0 := M.b.lo y
        simp only [map_zero, Submodule.zero_mem]
      · intro hx
        rw [LinearMap.mem_ker] at hx
        have h0 : M.b.e0 x.1 = 0 := congrArg Subtype.val hx
        have hx0 : x = 0 := Subtype.ext (by
          rw [Submodule.coe_zero]
          exact M.b.e0.injective (h0.trans (map_zero _).symm))
        exact ⟨0, by rw [hx0, map_zero]⟩)

/-- **`H³(Y) ≃ matH3 C`**. Definition. -/
def h3 : M.Y.toCC.homology 3 ≃ₗ[K] matH3 C :=
  homologyEquivOfClass M.Y.toCC 2 3 4 (by simp) (by simp)
    (Submodule.mkQ _ ∘ₗ M.b.e3.toLinearMap ∘ₗ
      (LinearMap.ker (HomologicalComplex.sc' M.Y.toCC 2 3 4).g.hom).subtype)
    (by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        have hx : M.b.e3.symm v ∈
            LinearMap.ker (HomologicalComplex.sc' M.Y.toCC 2 3 4).g.hom :=
          (mem_ker_sc' M.Y 2 3 4 rfl _).2 (M.b.hi _)
        exact ⟨⟨M.b.e3.symm v, hx⟩, by
          change Submodule.Quotient.mk (M.b.e3 (M.b.e3.symm v)) = _
          rw [LinearEquiv.apply_symm_apply]⟩)
    (by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        rw [LinearMap.mem_ker]
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨M.b.e2 y, ?_⟩
        exact (fun (z : M.Y.X 2) => show C.d2 *ᵥ M.b.e2 z = M.b.e3 ((M.Y.toCC.d 2 3).hom z) by
          rw [toCC_d_apply M.Y 2 3 rfl, M.hd2]) y
      · intro hx
        rw [LinearMap.mem_ker] at hx
        change Submodule.Quotient.mk _ = 0 at hx
        rw [Submodule.Quotient.mk_eq_zero] at hx
        obtain ⟨w, hw⟩ := hx
        refine ⟨M.b.e2.symm w, Subtype.ext ?_⟩
        change (M.Y.toCC.d 2 3).hom (M.b.e2.symm w) = x.1
        rw [toCC_d_apply M.Y 2 3 rfl]
        apply M.b.e3.injective
        rw [M.hd2, LinearEquiv.apply_symm_apply]
        exact hw)

end FourModel

end ZInQ.Contrib.OneProof.Ms2CentralFibre

import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalH2loc

/-! # The kernel of Kato's localisation map

* `katoKLFlatKer`: for a flat `Λ`-algebra `R` and a `Λ`-linear `f : P → Q`,
  `ker (R ⊗ f) ≃ R ⊗ ker f` (`R`-linearly).
* `katoKLKerKato` **(L4)**: let `H` be a `fullIwasawaRing`-module (Kato's global `𝐇^q`, natural
  action) with a `Λ`-linear localisation map `locK : H → 𝐇^q_loc,Kato`, and let
  `eG : R ⊗_cyc lim_k H^q(Y, j_*(A_k ⊗ ℤ[Γ_k])~) ≃ R ⊗_Λ H` be an `R`-linear identification under
  which the base-changed local restriction `katoGPLocLim` corresponds to `R ⊗ locK`
  (hypothesis `hcompat`, through the untwisted `katoKLH2locEquivKato`). If `R` is flat over `Λ`,
  `ker (R ⊗ katoGPLocLim) ≃ R ⊗_Λ ker locK = R ⊗_Λ 𝐇^q_0` (`e₊ = 𝟙`, `katoKLEPlusMap_eq_id_cyc`). -/

open AlgebraicGeometry CategoryTheory

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16Finiteness
  ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro

section Flat

variable {Λ : Type} [CommRing Λ] (R : Type) [CommRing R] [Algebra Λ R] [Module.Flat Λ R]
  {P Q : Type} [AddCommGroup P] [Module Λ P] [AddCommGroup Q] [Module Λ Q] (f : P →ₗ[Λ] Q)

theorem katoKLFlat_injective :
    Function.Injective ((LinearMap.ker f).subtype.baseChange R) := by
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)

theorem katoKLFlat_exact :
    Function.Exact ((LinearMap.ker f).subtype.baseChange R) (f.baseChange R) := by
  rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_exact R (LinearMap.exact_subtype_ker_map f)

/-- **Base change of kernels along a flat algebra**: `ker (R ⊗ f) ≃ R ⊗ ker f`. -/
def katoKLFlatKer : LinearMap.ker (f.baseChange R) ≃ₗ[R] R ⊗[Λ] LinearMap.ker f :=
  ((LinearEquiv.ofInjective _ (katoKLFlat_injective R f)).trans
    (LinearEquiv.ofEq _ _ (katoKLFlat_exact R f).linearMap_ker_eq.symm)).symm

end Flat

section Kernel

/-- The kernel of `g ∘ e` for an equivalence `e` is the kernel of `g`. -/
def katoKLKerCompEquiv {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (e : M ≃ₗ[R] N)
    (g : N →ₗ[R] P) : LinearMap.ker (g ∘ₗ e.toLinearMap) ≃ₗ[R] LinearMap.ker g :=
  LinearEquiv.ofSubmodules e _ _ (by
    rw [LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective e.surjective])

attribute [local instance high] katoKLAlgOfCyc

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (q : ℕ)
  (R : Type) [CommRing R] [Algebra cycIwasawaRing R] (h2 : IsUnit (2 : R))
  (H : Type) [AddCommGroup H] [Module fullIwasawaRing H]
  (locK : H →ₗ[fullIwasawaRing] katoKLHlocKato E χ hχ q)
  (eG : R ⊗[cycIwasawaRing] katoCKLim M E χ hχ q ≃ₗ[R] R ⊗[fullIwasawaRing] H)

/-- The base-changed local restriction `R ⊗ lim H^q(Y, …) ⟶ R ⊗_Λ 𝐇^q_loc,Kato` (through
`katoKLH2locEquivKato`). -/
abbrev katoKLLocKato :
    R ⊗[cycIwasawaRing] katoCKLim M E χ hχ q →ₗ[R] R ⊗[fullIwasawaRing] katoKLHlocKato E χ hχ q :=
  (katoKLH2locEquivKato M E χ hχ q R h2).toLinearMap ∘ₗ
    LinearMap.baseChange R (katoGPLocLim M E χ hχ q)

theorem katoKLLocKato_ker :
    LinearMap.ker (katoKLLocKato M E χ hχ q R h2) =
      LinearMap.ker (LinearMap.baseChange R (katoGPLocLim M E χ hχ q)) :=
  LinearEquiv.ker_comp _ _

/-- **(L4) `ker(loc) ≅ R ⊗ 𝐇^q_0`**, `𝐇^q_0 = ker (locK : H → 𝐇^q_loc,Kato)`: under the
compatibility `hcompat` of the base-changed local restriction with `R ⊗ locK`, for `R` flat over
`Λ`. -/
def katoKLKerKato [Module.Flat fullIwasawaRing R]
    (hcompat : katoKLLocKato M E χ hχ q R h2 = locK.baseChange R ∘ₗ eG.toLinearMap) :
    LinearMap.ker (LinearMap.baseChange R (katoGPLocLim M E χ hχ q)) ≃ₗ[R]
      R ⊗[fullIwasawaRing] LinearMap.ker locK :=
  (LinearEquiv.ofEq _ _ (katoKLLocKato_ker M E χ hχ q R h2).symm).trans
    ((LinearEquiv.ofEq _ _ (congrArg LinearMap.ker hcompat)).trans
      ((katoKLKerCompEquiv eG (locK.baseChange R)).trans (katoKLFlatKer R locK)))

/-- **(L4), `q = 2`.** -/
def katoKLKerKatoTwo (locK : H →ₗ[fullIwasawaRing] katoKLHlocKato E χ hχ 2)
    (eG : R ⊗[cycIwasawaRing] katoCKLim M E χ hχ 2 ≃ₗ[R] R ⊗[fullIwasawaRing] H)
    [Module.Flat fullIwasawaRing R]
    (hcompat : katoKLLocKato M E χ hχ 2 R h2 = locK.baseChange R ∘ₗ eG.toLinearMap) :
    LinearMap.ker (LinearMap.baseChange R (katoGPLocLim M E χ hχ 2)) ≃ₗ[R]
      R ⊗[fullIwasawaRing] LinearMap.ker locK :=
  katoKLKerKato M E χ hχ 2 R h2 H locK eG hcompat

end Kernel

end ZInQ.Manuscript.RC.KatoSupport

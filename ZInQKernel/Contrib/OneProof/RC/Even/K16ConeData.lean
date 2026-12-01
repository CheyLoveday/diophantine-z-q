import ZInQKernel.Contrib.OneProof.RC.Even.K2Length

/-!
# Theorem 5.3, Lane RC11-even: the (K16) cone data at one height-one prime

This is the output of the cohomological part of App E ¶8 (tex 7256–7305) at one height-one prime
`𝔭`, after localizing at `R = A_𝔭`. It consists of:

* the global terms `Mj = H¹(C^{j_*})_𝔭`, `Mfull = H¹(C_{S,x})_𝔭`, `H2j = H²(C^{j_*})_𝔭` and
  `H2full = H²(C_{S,x})_𝔭`;
* the local cones of (K16) at the deleted odd places `q`,
  `[W_q ⊗ A →(1−σ_q⁻¹Fr) W_q ⊗ A]` localized at `𝔭`, given here by `φ q` on the finite free `W q`.
  These stay injective after localization;
* exactness of the long exact sequence of `cone(j_* → full)` in degrees one and two. This gives
  `f₁` injective with cokernel inside `⊕_q ker φ q`, and `H2j → H2full → ⊕_q coker φ q` exact.

`K16ConeData` bundles exactly the inputs of `appE_K2_of_cone` that (K16) provides, and
`K16ConeData.appE_K2` restates the receiver in these terms. The remaining inputs of ¶8 and (E.4a)
come from elsewhere in Appendix E: (K15), (E.1), the local factors `F₂` and `F_bad`, the rank-one
freeness of `Mj`, and the free model of the positive complex. This file uses Mathlib only.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

/-- **The (K16) cone data at one height-one prime** (the output of (K16), tex 7256–7305, after
the passage to `Λ` and localization at `𝔭`). -/
structure K16ConeData (R : Type) [CommRing R] where
  Mj : Type
  Mfull : Type
  H2j : Type
  H2full : Type
  [acgMj : AddCommGroup Mj]
  [modMj : Module R Mj]
  [acgMfull : AddCommGroup Mfull]
  [modMfull : Module R Mfull]
  [acgH2j : AddCommGroup H2j]
  [modH2j : Module R H2j]
  [acgH2full : AddCommGroup H2full]
  [modH2full : Module R H2full]
  ι : Type
  [finι : Fintype ι]
  W : ι → Type
  [acgW : ∀ q, AddCommGroup (W q)]
  [modW : ∀ q, Module R (W q)]
  [freeW : ∀ q, Module.Free R (W q)]
  [finW : ∀ q, Module.Finite R (W q)]
  /-- the local cone `1 − σ_q⁻¹ Fr` at the deleted odd place `q` -/
  φ : ∀ q, W q →ₗ[R] W q
  hφ : ∀ q, Function.Injective (φ q)
  f₁ : Mj →ₗ[R] Mfull
  hf₁ : Function.Injective f₁
  π₁ : Mfull →ₗ[R] (∀ q, LinearMap.ker (φ q))
  h₁ : Function.Exact f₁ π₁
  f₂ : H2j →ₗ[R] H2full
  c₂ : H2full →ₗ[R] (∀ q, W q ⧸ LinearMap.range (φ q))
  hex : Function.Exact f₂ c₂

attribute [instance] K16ConeData.acgMj K16ConeData.modMj K16ConeData.acgMfull
  K16ConeData.modMfull K16ConeData.acgH2j K16ConeData.modH2j K16ConeData.acgH2full
  K16ConeData.modH2full K16ConeData.finι K16ConeData.acgW K16ConeData.modW K16ConeData.freeW
  K16ConeData.finW

/-- **(K2) from the (K16) cone data** (PROVED; `appE_K2_of_cone`): with the remaining ¶8
inputs, `ℓ H²(C_{S,x})_𝔭 ≤ ℓ(H¹(C_{S,x})_𝔭 / R z)`. -/
theorem K16ConeData.appE_K2 {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (C : K16ConeData R) (e : C.Mj ≃ₗ[R] R) (y : C.Mj) (hy : y ≠ 0)
    {H2loc : Type} [AddCommGroup H2loc] [Module R H2loc] (loc : C.H2j →ₗ[R] H2loc)
    (hK15 : Module.length R (LinearMap.ker loc) ≤ Module.length R (R ⧸ Ideal.span {e y}))
    (F₂ : R) (hF₂ : Module.length R H2loc ≤ Module.length R (R ⧸ Ideal.span {F₂}))
    (type : C.ι → OddPrimeType) (E : C.ι → R)
    (hactive : ∀ q, type q = .activeGood → IsUnit (LinearMap.det (C.φ q)))
    (hinactive : ∀ q, type q = .inactiveGood → LinearMap.det (C.φ q) = E q)
    (hE0 : ∀ q, type q = .inactiveGood → E q ≠ 0)
    (Fbad : R) (hFbad0 : Fbad ≠ 0)
    (hFbad : ∑ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
        Module.length R (R ⧸ Ideal.span {LinearMap.det (C.φ q)}) ≤
      Module.length R (R ⧸ Ideal.span {Fbad}))
    (z : C.Mfull)
    (hE1 : z = C.f₁ ((F₂ * Fbad *
      ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) • y)) :
    Module.length R C.H2full ≤ Module.length R (C.Mfull ⧸ Submodule.span R {z}) :=
  appE_K2_of_cone C.φ C.hφ e y hy C.f₁ C.hf₁ C.π₁ C.h₁ C.f₂ C.c₂ C.hex loc hK15 F₂ hF₂ type E
    hactive hinactive hE0 Fbad hFbad0 hFbad z hE1

end ZInQ.Manuscript.RC.Even

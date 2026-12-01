import ZInQKernel.Contrib.OneProof.RC.Even.CharEvalHeightOneCone
import ZInQKernel.Contrib.OneProof.RC.Even.AppELocalFactors
import ZInQKernel.Contrib.OneProof.RC.Even.KatoH1Local

/-!
# Theorem 5.3, Lane RC11-even: `E4aRest` from local inputs

`E4aRest` (`CharEvalHeightOneCone.lean`) lists Elliot's inputs of (E.4a) at one height-one prime
beyond the (K16) cone. Several of its fields are choices, made in tex ¶7–¶8, that are pure algebra
once the right module-theoretic facts are known. This file derives them (all PROVED):

* `e : Mj ≃ R` (rank-one freeness) from `Mj` finitely generated, torsion-free and of rank one, by
  `nonempty_linearEquiv_of_torsionFree_finrank_one`. The tex ¶7 sources: Kato (12.2.1)–(12.2.2) and
  Theorem 13.4(1) for the rank, and the manuscript's torsion-freeness argument;
* `F₂ := aⁿ`, `hF₂0`, `hF₂`, from `a ≠ 0` annihilating `𝐇²_loc` and `n` generators, by
  `length_le_of_annihilator`. Kato (12.2.3) gives finite generation and torsion;
* `hE0` from the injectivity of the local cones (`K16ConeData.hφ`), by
  `det_ne_zero_of_injective`;
* `F_bad := ∏_{old bad} det φ_q`, `hFbad0`, `hFbad`, by `sum_length_le_prod`;
* `k15_forall_of_one`, `det_forall_of_one`: (K15) and the determinant identity do not depend on
  the trivialization `e`.

`E4aRest.ofLocal` takes the remaining inputs unchanged: (K15), the prime types, (E.1), the free
model and the determinant identity.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

/-- **An injective endomorphism of a finite free module over a domain has nonzero determinant**
(PROVED). -/
theorem det_ne_zero_of_injective {R W : Type*} [CommRing R] [IsDomain R] [AddCommGroup W]
    [Module R W] [Module.Free R W] [Module.Finite R W] (φ : W →ₗ[R] W)
    (hφ : Function.Injective φ) : LinearMap.det φ ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis R W
  rw [← LinearMap.det_toMatrix b]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hr : ⇑(b.repr (b.equivFun.symm v)) = v := by
    have := b.equivFun.apply_symm_apply v
    rwa [Module.Basis.equivFun_apply] at this
  have h1 : b.repr (φ (b.equivFun.symm v)) = 0 := by
    ext i
    have := congrFun (LinearMap.toMatrix_mulVec_repr b b φ (b.equivFun.symm v)) i
    rw [← this, hr, hMv]
    rfl
  have h2 : φ (b.equivFun.symm v) = 0 := by
    apply b.repr.injective
    rw [h1, LinearEquiv.map_zero]
  have h3 : b.equivFun.symm v = 0 := hφ (h2.trans φ.map_zero.symm)
  apply hv
  rw [← b.equivFun.apply_symm_apply v, h3, LinearEquiv.map_zero]

/-- **An endomorphism of the zero module has unit determinant** (PROVED): the active-good case
`D_q = 1`. -/
theorem isUnit_det_of_subsingleton {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [Subsingleton W] (φ : W →ₗ[R] W) : IsUnit (LinearMap.det φ) := by
  classical
  have : φ = LinearMap.id := Subsingleton.elim _ _
  rw [this, LinearMap.det_id]
  exact isUnit_one

/-- Two trivializations of a rank-one free module differ by a unit (PROVED). -/
theorem exists_unit_of_trivializations {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e₀ e : M ≃ₗ[R] R) : ∃ u : Rˣ, ∀ m : M, e m = u * e₀ m := by
  let f : R ≃ₗ[R] R := e₀.symm.trans e
  have hf : ∀ r : R, f r = r * f 1 := fun r => by
    rw [← smul_eq_mul, ← f.map_smul, smul_eq_mul, mul_one]
  have hf' : ∀ r : R, f.symm r = r * f.symm 1 := fun r => by
    rw [← smul_eq_mul, ← f.symm.map_smul, smul_eq_mul, mul_one]
  have hu : f 1 * f.symm 1 = 1 := by
    rw [mul_comm, ← hf, f.apply_symm_apply]
  refine ⟨⟨f 1, f.symm 1, hu, by rw [mul_comm]; exact hu⟩, fun m => ?_⟩
  have : e m = f (e₀ m) := by simp [f]
  rw [this, hf, mul_comm]

/-- **(K15) is invariant under the choice of trivialization** (PROVED). -/
theorem k15_forall_of_one {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (y : M) (e₀ : M ≃ₗ[R] R)
    (h : Module.length R N ≤ Module.length R (R ⧸ Ideal.span {e₀ y})) :
    ∀ e : M ≃ₗ[R] R, Module.length R N ≤ Module.length R (R ⧸ Ideal.span {e y}) := by
  intro e
  obtain ⟨u, hu⟩ := exists_unit_of_trivializations e₀ e
  rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit]
  exact h

/-- **The determinant identity is invariant under the choice of trivialization** (PROVED): if it
holds for `e₀` with unit `w₀`, it holds for every `e` with `w = w₀ u⁻¹`. -/
theorem det_forall_of_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (y : M)
    (L K D : R) (e₀ : M ≃ₗ[R] R) (w₀ : Rˣ) (h : L = 2 * (K * e₀ y) * w₀ * D) :
    ∀ e : M ≃ₗ[R] R, ∃ w : Rˣ, L = 2 * (K * e y) * w * D := by
  intro e
  obtain ⟨u, hu⟩ := exists_unit_of_trivializations e₀ e
  refine ⟨w₀ * u⁻¹, ?_⟩
  rw [h, hu, Units.val_mul]
  have : ((u : R) * (u⁻¹ : Rˣ)) = 1 := u.mul_inv
  linear_combination (-(2 * K * e₀ y * w₀ * D)) * this

variable {𝔭 : Ideal lamHalf} [𝔭.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime 𝔭)]

/-- **`E4aRest` from local inputs** (PROVED: assembly). The derived fields are `e`, `F₂`, `hF₂0`,
`hF₂`, `hE0`, `Fbad`, `hFbad0` and `hFbad`. Every other field is passed through unchanged; in
`hE1` and `hdet`, `F₂ = aⁿ` and `F_bad = ∏_{old bad} det φ_q`. The trivialization `e` is chosen,
so (K15) and the determinant identity are asked for every `e`. Both are invariant under changing
`e` by a unit, so each follows from its statement for one `e`: see `k15_forall_of_one` and
`det_forall_of_one`. -/
def E4aRest.ofLocal {ux : PowerSeries ℚ_[2]} (C : K16ConeData (Localization.AtPrime 𝔭))
    [Module.Finite (Localization.AtPrime 𝔭) C.Mj]
    [NoZeroSMulDivisors (Localization.AtPrime 𝔭) C.Mj]
    (hrank : Module.finrank (Localization.AtPrime 𝔭) C.Mj = 1)
    (y : C.Mj) (hy : y ≠ 0)
    (H2loc : Type) [AddCommGroup H2loc] [Module (Localization.AtPrime 𝔭) H2loc]
    (loc : C.H2j →ₗ[Localization.AtPrime 𝔭] H2loc)
    {n : ℕ} (v : Fin n → H2loc) (hv : Submodule.span (Localization.AtPrime 𝔭) (Set.range v) = ⊤)
    (a : Localization.AtPrime 𝔭) (ha : a ≠ 0) (hkill : ∀ m : H2loc, a • m = 0)
    (hK15 : ∀ e : C.Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
      Module.length (Localization.AtPrime 𝔭) (LinearMap.ker loc) ≤
        Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {e y}))
    (type : C.ι → OddPrimeType) (E : C.ι → Localization.AtPrime 𝔭)
    (hactive : ∀ q, type q = .activeGood → IsUnit (LinearMap.det (C.φ q)))
    (hinactive : ∀ q, type q = .inactiveGood → LinearMap.det (C.φ q) = E q)
    (z : C.Mfull)
    (hE1 : z = C.f₁ ((a ^ n * (∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
        LinearMap.det (C.φ q)) *
      ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) • y))
    (F1 F2 : Type) [AddCommGroup F1] [Module (Localization.AtPrime 𝔭) F1] [AddCommGroup F2]
    [Module (Localization.AtPrime 𝔭) F2] (d : F1 →ₗ[Localization.AtPrime 𝔭] F2)
    (κ : Type) [Fintype κ] (bF : Module.Basis κ (Localization.AtPrime 𝔭) F2)
    (hd : Module.finrank (Localization.AtPrime 𝔭) (LinearMap.range d) =
      Module.finrank (Localization.AtPrime 𝔭) F2)
    (eH2 : C.H2full ≃ₗ[Localization.AtPrime 𝔭] (F2 ⧸ LinearMap.range d))
    (num den : lamHalf) (den_ne : den ≠ 0) (hfrac : (den : PowerSeries ℚ_[2]) * ux = num)
    (hdet : ∀ e : C.Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
      ∃ w : (Localization.AtPrime 𝔭)ˣ, algebraMap lamHalf (Localization.AtPrime 𝔭) num *
          ∏ i, Submodule.smithNormalFormCoeffs bF hd i =
        2 * ((a ^ n * (∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
            LinearMap.det (C.φ q)) *
          ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) * e y) * w *
          algebraMap lamHalf (Localization.AtPrime 𝔭) den) :
    E4aRest 𝔭 ux C :=
  let e := Classical.choice (nonempty_linearEquiv_of_torsionFree_finrank_one hrank)
  { H2loc := H2loc
    loc := loc
    e := e
    y := y
    hy := hy
    hK15 := hK15 e
    F₂ := a ^ n
    hF₂0 := pow_ne_zero n ha
    hF₂ := length_le_of_annihilator v hv ha hkill
    type := type
    E := E
    hactive := hactive
    hinactive := hinactive
    hE0 := fun q hq => (hinactive q hq) ▸ det_ne_zero_of_injective (C.φ q) (C.hφ q)
    Fbad := ∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad), LinearMap.det (C.φ q)
    hFbad0 := Finset.prod_ne_zero_iff.mpr fun q _ => det_ne_zero_of_injective (C.φ q) (C.hφ q)
    hFbad := sum_length_le_prod _ _ fun q _ => det_ne_zero_of_injective (C.φ q) (C.hφ q)
    z := z
    hE1 := hE1
    F1 := F1
    F2 := F2
    d := d
    κ := κ
    bF := bF
    hd := hd
    eH2 := eH2
    num := num
    den := den
    den_ne := den_ne
    hfrac := hfrac
    w := Classical.choose (hdet e)
    hdet := Classical.choose_spec (hdet e) }

end ZInQ.Manuscript.RC.Even

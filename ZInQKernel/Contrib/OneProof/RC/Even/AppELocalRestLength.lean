import ZInQKernel.Contrib.OneProof.RC.Even.AppELocalRest

/-!
# Theorem 5.3, Lane RC11-even: the free model and the determinant identity in valuation form

`E4aRest` asks for a finite free model `[F¹ →d F²]` of the positive complex with `H² ≅ coker d`,
and for the determinant identity in Smith form,
`num · ∏ a_i = 2 · (F · e y) · w · den` with `a_i` the Smith entries of `d`. Over the DVR `R = A_𝔭`,
both follow from two simpler inputs. This file derives them (all PROVED):

* `exists_freeModel`: a finitely generated torsion module over a DVR has a finite free model
  `R^κ →d R^κ` with `H ≅ coker d`, from the structure theorem
  (`Module.equiv_directSum_of_isTorsion`, `d` diagonal);
* `exists_unit_of_addVal`: the valuation-form identity
  `v(num) + ℓ_R(H²) = v(2 · F · e y · den)`, which is tex (E.4a) written as
  `v_𝔭(u_x) = v(α) − ℓ_R H²`, gives the Smith-form identity with a unit `w`;
* `E4aRest.ofLength`: `E4aRest` from local inputs. The free model and the Smith form are no longer
  inputs. What remains is that `H²(C_{S,x})_𝔭` is finitely generated and torsion, and the
  valuation-form determinant identity.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open Module

section FreeModel

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- **A finite free model of a finitely generated torsion module over a DVR** (PROVED). -/
theorem exists_freeModel (H : Type) [AddCommGroup H] [Module R H] [Module.Finite R H]
    (hT : Module.IsTorsion R H) :
    ∃ (κ : Type) (_ : Fintype κ) (d : (κ → R) →ₗ[R] (κ → R))
      (_ : Module.finrank R (LinearMap.range d) = Module.finrank R (κ → R)),
      Nonempty (H ≃ₗ[R] ((κ → R) ⧸ LinearMap.range d)) := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion hT
  have hpe : ∀ i, p i ^ e i ≠ 0 := fun i => pow_ne_zero _ (hp i).ne_zero
  let d : (ι → R) →ₗ[R] (ι → R) := LinearMap.pi fun i => (p i ^ e i) • LinearMap.proj i
  have hd_apply : ∀ x i, d x i = p i ^ e i * x i := fun x i => rfl
  have hinj : Function.Injective d := by
    intro x y hxy
    funext i
    have := congrFun hxy i
    rw [hd_apply, hd_apply] at this
    exact mul_left_cancel₀ (hpe i) this
  have hrange : LinearMap.range d = Submodule.pi Set.univ (fun i => Ideal.span {p i ^ e i}) := by
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨y, rfl⟩ i
      rw [hd_apply]
      exact Ideal.mem_span_singleton'.mpr ⟨y i, mul_comm _ _⟩
    · intro hx
      choose y hy using fun i => Ideal.mem_span_singleton'.mp (hx i)
      exact ⟨y, funext fun i => by rw [hd_apply, mul_comm, hy i]⟩
  have hd : Module.finrank R (LinearMap.range d) = Module.finrank R (ι → R) :=
    LinearMap.finrank_range_of_inj hinj
  refine ⟨ι, inferInstance, d, hd, ⟨?_⟩⟩
  exact φ.trans ((DirectSum.linearEquivFunOnFintype R ι fun i => R ⧸ R ∙ p i ^ e i).trans
    ((Submodule.quotientPi fun i => Ideal.span {p i ^ e i}).symm.trans
      (Submodule.quotEquivOfEq _ _ hrange.symm)))

/-- **The Smith-form determinant identity from its valuation form** (PROVED). -/
theorem exists_unit_of_addVal {F2 : Type} [AddCommGroup F2] [Module R F2] {F1 : Type}
    [AddCommGroup F1] [Module R F1] (d : F1 →ₗ[R] F2) {κ : Type} [Fintype κ]
    (bF : Module.Basis κ R F2)
    (hd : Module.finrank R (LinearMap.range d) = Module.finrank R F2) {H : Type} [AddCommGroup H]
    [Module R H] (eH : H ≃ₗ[R] (F2 ⧸ LinearMap.range d)) (num den c : R)
    (hval : IsDiscreteValuationRing.addVal R num + Module.length R H =
      IsDiscreteValuationRing.addVal R (2 * c * den)) :
    ∃ w : Rˣ, num * ∏ i, Submodule.smithNormalFormCoeffs bF hd i = 2 * c * w * den := by
  classical
  have hH : Module.length R H =
      IsDiscreteValuationRing.addVal R (∏ i, Submodule.smithNormalFormCoeffs bF hd i) := by
    rw [eH.length_eq, length_coker_eq_sum_addVal d bF hd, addVal_prod]
  rw [hH, ← IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_eq_iff_associated] at hval
  obtain ⟨u, hu⟩ := hval
  refine ⟨u⁻¹, ?_⟩
  have h1 : num * ∏ i, Submodule.smithNormalFormCoeffs bF hd i =
      2 * c * den * (u⁻¹ : Rˣ) := by
    rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  rw [h1]
  ring

end FreeModel

variable {𝔭 : Ideal lamHalf} [𝔭.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime 𝔭)]

/-- **`E4aRest` from local inputs, with the determinant identity in valuation form** (PROVED:
assembly). This is `E4aRest.ofLocal` with the free model built by `exists_freeModel` from
`H²(C_{S,x})_𝔭` finitely generated and torsion. The Smith-form identity is derived by
`exists_unit_of_addVal` from (E.4a) in valuation form,
`v(num) + ℓ_R H² = v(2 · (F₂ F_bad ∏ E_q) · e y · den)`. -/
def E4aRest.ofLength {ux : PowerSeries ℚ_[2]} (C : K16ConeData (Localization.AtPrime 𝔭))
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
    [Module.Finite (Localization.AtPrime 𝔭) C.H2full]
    (hH2 : Module.IsTorsion (Localization.AtPrime 𝔭) C.H2full)
    (num den : lamHalf) (den_ne : den ≠ 0) (hfrac : (den : PowerSeries ℚ_[2]) * ux = num)
    (hval : ∀ e : C.Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
      IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔭)
          (algebraMap lamHalf (Localization.AtPrime 𝔭) num) +
        Module.length (Localization.AtPrime 𝔭) C.H2full =
      IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔭)
        (2 * ((a ^ n * (∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
            LinearMap.det (C.φ q)) *
          ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) * e y) *
          algebraMap lamHalf (Localization.AtPrime 𝔭) den)) :
    E4aRest 𝔭 ux C :=
  let hfm := exists_freeModel C.H2full hH2
  let κ := Classical.choose hfm
  let hfm1 := Classical.choose_spec hfm
  let fκ : Fintype κ := Classical.choose hfm1
  let hfm2 := Classical.choose_spec hfm1
  let d := Classical.choose hfm2
  let hfm3 := Classical.choose_spec hfm2
  let hd := Classical.choose hfm3
  let eH2 := Classical.choice (Classical.choose_spec hfm3)
  E4aRest.ofLocal C hrank y hy H2loc loc v hv a ha hkill hK15 type E hactive hinactive z hE1
    (κ → Localization.AtPrime 𝔭) (κ → Localization.AtPrime 𝔭) d κ
    (Pi.basisFun (Localization.AtPrime 𝔭) κ) hd eH2 num den den_ne hfrac
    (fun e => exists_unit_of_addVal d (Pi.basisFun (Localization.AtPrime 𝔭) κ) hd eH2 _ _ _
      (by rw [mul_assoc 2]; simpa only [mul_assoc] using hval e))

end ZInQ.Manuscript.RC.Even

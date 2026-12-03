import ZInQKernel.Contrib.OneProof.K16Kato134IVV
import ZInQKernel.Contrib.OneProof.K16MjConcRibetFinal

/-!
# Ribet's vanishing from the open 2-adic image (App E, `hRib` b2)

For an elliptic curve `E` over `ℚ`, `SerreOpenImage2 E` (open image of the 2-adic representation,
for `E` without CM over `ℚ̄`) implies Ribet's vanishing for the subgroup `ribetH s`
(`s ^ 2 ∈ ℚ`): no nonzero vector of `V₂E = ℚ₂ ⊗ T₂E` is fixed by `Gal(ℚ̄/ℚ(s, μ_∞))`.

The argument is a commutator argument. Every commutator `σ τ σ⁻¹ τ⁻¹` fixes `s` and every root of
unity, so it lies in `ribetH s`. The open image contains `1 + a E₀₀` and `1 + a E₀₁`
(`a = 2^(k+1)`), whose commutator is `1 + a² E₀₁`. A vector fixed by it has zero `1`-coordinate; the
swapped basis kills the `0`-coordinate.
-/

noncomputable section

open ZInQ.Contrib.K16Kato134IVV ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.MjTorsionFree
open ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16KatoTwist

namespace ZInQ.Manuscript.RC.AppE.Rib

/-! ## Commutators lie in `ribetH s` -/

/-- A homomorphism to a commutative group kills commutators. -/
theorem map_comm_eq_one {G A : Type*} [Group G] [CommGroup A] (f : G →* A) (σ τ : G) :
    f (σ * τ * σ⁻¹ * τ⁻¹) = 1 := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (f σ) (f τ)]
  group

/-- A square root of a rational number is sent to `±` itself. -/
theorem apply_eq_or_eq_neg (g : Gal(Qb/ℚ)) {s : Qb}
    (hs : s ^ 2 ∈ Set.range (algebraMap ℚ Qb)) : g s = s ∨ g s = -s := by
  obtain ⟨q, hq⟩ := hs
  have h2 : (g s) ^ 2 = s ^ 2 := by rw [← map_pow, ← hq, AlgEquiv.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h2

theorem apply_ratio_fixed (g h : Gal(Qb/ℚ)) {s : Qb} (hs : s ^ 2 ∈ Set.range (algebraMap ℚ Qb))
    (hs0 : s ≠ 0) : g (h s / s) = h s / s := by
  rcases apply_eq_or_eq_neg h hs with e | e
  · rw [e, div_self hs0, map_one]
  · rw [e, neg_div, div_self hs0, map_neg, map_one]

/-- The quadratic character of `s`, as a homomorphism to `Qbˣ`. -/
def sqChar {s : Qb} (hs : s ^ 2 ∈ Set.range (algebraMap ℚ Qb)) (hs0 : s ≠ 0) :
    Gal(Qb/ℚ) →* Qbˣ where
  toFun g := Units.mk0 (g s / s) (div_ne_zero ((map_ne_zero g).mpr hs0) hs0)
  map_one' := by ext; simp [div_self hs0]
  map_mul' g h := by
    ext
    simp only [Units.val_mk0, Units.val_mul, AlgEquiv.mul_apply]
    have e : h s = (h s / s) * s := by field_simp
    calc g (h s) / s = g ((h s / s) * s) / s := by rw [← e]
      _ = (h s / s) * (g s / s) := by rw [map_mul, apply_ratio_fixed g h hs hs0]; ring
      _ = g s / s * (h s / s) := mul_comm _ _

theorem comm_fixes_sqrt (σ τ : Gal(Qb/ℚ)) {s : Qb}
    (hs : s ^ 2 ∈ Set.range (algebraMap ℚ Qb)) : (σ * τ * σ⁻¹ * τ⁻¹) s = s := by
  by_cases hs0 : s = 0
  · rw [hs0, map_zero]
  have h2 := congrArg Units.val (map_comm_eq_one (sqChar hs hs0) σ τ)
  simp only [sqChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Units.val_one] at h2
  exact (div_eq_one_iff_eq hs0).mp h2

theorem comm_fixes_root (σ τ : Gal(Qb/ℚ)) {z : Qb} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    (σ * τ * σ⁻¹ * τ⁻¹) z = z := by
  have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hz⟩
  have : NeZero (orderOf z) := ⟨hfin.orderOf_pos.ne'⟩
  have hprim : IsPrimitiveRoot z (orderOf z) := IsPrimitiveRoot.orderOf z
  have hspec := hprim.autToPow_spec ℚ (σ * τ * σ⁻¹ * τ⁻¹)
  rw [map_comm_eq_one, Units.val_one, ZMod.val_one_eq_one_mod, pow_mod_orderOf, pow_one] at hspec
  exact hspec.symm

/-- Every commutator lies in `ribetH s`. -/
theorem comm_mem_ribetH (σ τ : Gal(Qb/ℚ)) {s : Qb}
    (hs : s ^ 2 ∈ Set.range (algebraMap ℚ Qb)) : σ * τ * σ⁻¹ * τ⁻¹ ∈ ribetH s := by
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · exact (MulAction.mem_stabilizer_iff).mpr (comm_fixes_sqrt σ τ hs)
  · refine Subgroup.mem_iInf.mpr fun z => ?_
    obtain ⟨n, hn, hz⟩ := z.2
    exact (MulAction.mem_stabilizer_iff).mpr (comm_fixes_root σ τ hn hz)

/-! ## A vector fixed by `1 + r E₀₁` has zero `1`-coordinate -/

section Linear

variable {T : Type*} [AddCommGroup T] [Module ℤ_[2] T]

/-- The base change of `E₀₁` is `v ↦ v₁ • e₀` in the base-changed basis. -/
theorem baseChange_elem01 (b : Module.Basis (Fin 2) ℤ_[2] T) (v : TensorProduct ℤ_[2] ℚ_[2] T) :
    LinearMap.baseChange ℚ_[2] (k134Elem b 0 1) v =
      (b.baseChange ℚ_[2]).repr v 1 • (b.baseChange ℚ_[2]) 0 := by
  have hext : LinearMap.baseChange ℚ_[2] (k134Elem b 0 1) =
      ((b.baseChange ℚ_[2]).coord 1).smulRight ((b.baseChange ℚ_[2]) 0) := by
    refine (b.baseChange ℚ_[2]).ext fun i => ?_
    rw [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, k134Elem_basis,
      LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.baseChange_repr_tmul,
      Module.Basis.repr_self, Module.Basis.baseChange_apply]
    fin_cases i <;> simp
  rw [hext, LinearMap.smulRight_apply, Module.Basis.coord_apply]

/-- If the base change of `1 + r E₀₁` (`r ≠ 0`) fixes `v`, the `1`-coordinate of `v` vanishes. -/
theorem coord_one_eq_zero (b : Module.Basis (Fin 2) ℤ_[2] T) {r : ℤ_[2]} (hr : r ≠ 0)
    (v : TensorProduct ℤ_[2] ℚ_[2] T)
    (hv : LinearMap.baseChange ℚ_[2] (LinearMap.id + r • k134Elem b 0 1) v = v) :
    (b.baseChange ℚ_[2]).repr v 1 = 0 := by
  rw [LinearMap.baseChange_add, LinearMap.baseChange_id, LinearMap.baseChange_smul,
    LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, add_eq_left,
    ← algebraMap_smul ℚ_[2], baseChange_elem01, smul_smul] at hv
  have hr' : (algebraMap ℤ_[2] ℚ_[2] r) ≠ 0 := by
    rw [ne_eq, PadicInt.algebraMap_apply, PadicInt.coe_eq_zero]; exact hr
  rcases smul_eq_zero.mp hv with h | h
  · exact (mul_eq_zero.mp h).resolve_left hr'
  · exact absurd h ((b.baseChange ℚ_[2]).ne_zero 0)

end Linear

/-! ## The row -/

/-- **`hRib` b2.** The open 2-adic image gives Ribet's vanishing for `ribetH s`, for every `s` with
`s ^ 2 ∈ ℚ`. Consumed by App E at `E = Ecurve ℓ`, with `EllNoCMQbar (Ecurve ℓ)` from
`ellNoCM_ecurve`. -/
theorem ribetVanishing_of_serreOpenImage2 (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hSerre : SerreOpenImage2 E) (hNoCM : EllNoCMQbar E) (s : Qb)
    (hs : s ^ 2 ∈ Set.range (algebraMap ℚ Qb)) :
    RibetVanishing (fun g => (concσV E g).toAddMonoidHom) (ribetH s) := by
  intro v hv
  obtain ⟨k, hk⟩ := k134_serre_elem E hSerre hNoCM
  obtain ⟨u, hu⟩ := k134_isUnit_one_add k
  have ha0 : (2 : ℤ_[2]) ^ (k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hac : (2 : ℤ_[2]) ^ (k + 1) + -(2 ^ (k + 1) * ↑u⁻¹) + 2 ^ (k + 1) * -(2 ^ (k + 1) * ↑u⁻¹) * 1
      = 0 := by
    have h1 : (↑u⁻¹ : ℤ_[2]) * (1 + 2 ^ (k + 1)) = 1 := by rw [← hu]; exact u.inv_mul
    linear_combination (-(2 : ℤ_[2]) ^ (k + 1)) * h1
  have key : ∀ b : Module.Basis (Fin 2) ℤ_[2] (ellTate E Qb),
      (b.baseChange ℚ_[2]).repr v 1 = 0 := by
    intro b
    obtain ⟨σ, hσ⟩ := hk (k134Elem b 0 0) _ 1 (k134Elem_sq_diag b 0) hac
    obtain ⟨τ, hτ⟩ := hk (k134Elem b 0 1) (-2 ^ (k + 1)) 0
      (k134Elem_sq_offdiag b (by decide)) (by ring)
    have hfix := hv (σ * τ * σ⁻¹ * τ⁻¹) (comm_mem_ribetH σ τ hs)
    have hρ : (↑(ellTateRep E Qb (σ * τ * σ⁻¹ * τ⁻¹)) : ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb) =
        LinearMap.id + ((2 : ℤ_[2]) ^ (k + 1) * 2 ^ (k + 1)) • k134Elem b 0 1 := by
      refine LinearMap.ext fun t => ?_
      have hc' := k134_commutator b _ _ hac t
      rw [← hσ, ← hτ] at hc'
      rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply]
      refine Eq.trans ?_ hc'
      simp only [map_mul, map_inv, LinearEquiv.coe_coe, LinearEquiv.mul_apply]
      rfl
    have hfix' : LinearMap.baseChange ℚ_[2]
        (↑(ellTateRep E Qb (σ * τ * σ⁻¹ * τ⁻¹)) : ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb) v = v :=
      hfix
    rw [hρ] at hfix'
    exact coord_one_eq_zero b (mul_ne_zero ha0 ha0) v hfix'
  set b := k134Basis E
  have h1 := key b
  have h0 := key (b.reindex (Equiv.swap 0 1))
  have hre : (b.reindex (Equiv.swap 0 1)).baseChange ℚ_[2] =
      (b.baseChange ℚ_[2]).reindex (Equiv.swap 0 1) := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    simp [Module.Basis.baseChange_apply, Module.Basis.reindex_apply]
  rw [hre, Module.Basis.repr_reindex_apply] at h0
  refine (b.baseChange ℚ_[2]).ext_elem fun i => ?_
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- The form App E threads: `RibetThm3Row` narrowed to `Ecurve ℓ`, from the print `hSerre` and
`EllNoCMQbar (Ecurve ℓ)`. -/
theorem ribetRow_ecurve {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    (hSerre : SerreOpenImage2 (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))
    (hNoCM : EllNoCMQbar (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :
    ∀ s : Qb, s ^ 2 ∈ Set.range (algebraMap ℚ Qb) →
      RibetVanishing (fun g => (concσV (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) g).toAddMonoidHom)
        (ribetH s) :=
  fun s hs => ribetVanishing_of_serreOpenImage2 _ hSerre hNoCM s hs

end ZInQ.Manuscript.RC.AppE.Rib

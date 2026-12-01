import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateModule

/-!
# The finite levels of the `2`-adic Tate module of an elliptic curve over `ℚ`

Let `E` be an elliptic curve over `ℚ` and `ℚ̄` an algebraic closure of `ℚ`. The Tate module
`T₂E = lim_n E[2^n]` has projections `T₂E → E[2^n]`. This file shows the following.

* Multiplication by `2` maps `E[2^{n+1}]` onto `E[2^n]`. Indeed `#E[2^n] = 4^n` and the kernel
  `E[2]` has `4` elements, so the image has `4^n` elements.
* Hence every projection `T₂E → E[2^n]` is surjective: a point of `E[2^n]` lifts compatibly,
  level by level.
* The kernel of the projection to `E[2^n]` is `2^n T₂E`. If the `n`-th component of `x`
  vanishes, the components `s_k = x_{n+k}` form a point `s` with `2^n s = x`.
* The projection therefore induces `T₂E / 2^n T₂E ≃ E[2^n]`, compatibly with the Galois action
  and with integer scalars.
* The `n`-th component of `t` is `2` times its `(n+1)`-st component.

Here `2^n T₂E` is the submodule `(2 : ℤ₂)^n • ⊤`, with the pointwise action of the scalar
`(2 : ℤ₂)^n`. Without the type ascription, `2 ^ n • ⊤` is read as the `n`-fold sum of `⊤` in the
lattice of submodules, which is `⊤` (`ell_two_pow_nsmul_top`).

## Main results

* `ellTorsion_two_smul_surjective`: `P ↦ 2P` maps `E[2^{k+1}]` onto `E[2^k]`.
* `ellTateProj_surjective`: `T₂E → E[2^n]` is surjective.
* `ker_ellTateProj`, `ker_ellTateProj_eq_two_pow_smul_top`: its kernel is `2^n T₂E`, in the
  `ℕ`-scalar and the `ℤ₂`-scalar forms.
* `ellTateLevelEquiv`: `T₂E / 2^n T₂E ≃ E[2^n]`, with `ellTateLevelEquiv_mk`,
  `ellTateLevelEquiv_mk_ellTateRep` and `ellTateLevelEquiv_mk_zsmul`.
* `coe_ellTateProj_eq_two_zsmul`, `ellTorsionTransition_ellTateProj`: the transitions.
* `ellTorsionCoordEquiv`: for a `ℤ₂`-basis `b` of `T₂E`, `E[2^n] ≃ (ι → ℤ/2^n)` by reducing the
  coordinates.
-/

open WeierstrassCurve

namespace ZInQ.Manuscript.RC.Even

noncomputable section

variable (E : WeierstrassCurve ℚ) (Qbar : Type*) [Field Qbar] [CharZero Qbar] [DecidableEq Qbar]

/-! ### Multiplication by `2` on the torsion tower -/

theorem ell_two_zsmul_mem_ellTorsion (k : ℕ) (P : ellTorsion E Qbar (k + 1)) :
    (2 : ℤ) • (P : ellPoints E Qbar) ∈ ellTorsion E Qbar k := by
  rw [Submodule.mem_torsionBy_iff, smul_smul]
  have hP := (Submodule.mem_torsionBy_iff _ _).mp P.2
  have h2 : ((2 ^ k : ℕ) : ℤ) * 2 = ((2 ^ (k + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [h2, hP]

/-- The map `E[2^{k+1}] → E[2^k]`, `P ↦ 2P`. -/
def ellTorsionTransition (k : ℕ) : ellTorsion E Qbar (k + 1) →+ ellTorsion E Qbar k where
  toFun P := ⟨(2 : ℤ) • (P : ellPoints E Qbar), ell_two_zsmul_mem_ellTorsion E Qbar k P⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' P Q := Subtype.ext (smul_add (2 : ℤ) (P : ellPoints E Qbar) (Q : ellPoints E Qbar))

theorem coe_ellTorsionTransition (k : ℕ) (P : ellTorsion E Qbar (k + 1)) :
    (ellTorsionTransition E Qbar k P : ellPoints E Qbar) = (2 : ℤ) • (P : ellPoints E Qbar) :=
  rfl

/-- On the levels of the Tate-module tower, `ellTorsionTransition` is the tower's transition
map. -/
theorem ellLevelEquiv_tateModuleTransition (k : ℕ)
    (x : TauCeti.TateModuleLevel 2 (ellPoints E Qbar) (k + 1)) :
    ellLevelEquiv E Qbar k (TauCeti.tateModuleTransition 2 (ellPoints E Qbar) k x) =
      ellTorsionTransition E Qbar k (ellLevelEquiv E Qbar (k + 1) x) := by
  apply Subtype.ext
  change ((TauCeti.tateModuleTransition 2 (ellPoints E Qbar) k x : ellPoints E Qbar)) =
    (2 : ℤ) • (x : ellPoints E Qbar)
  rw [TauCeti.tateModuleTransition_apply, two_nsmul, two_zsmul]

section Elliptic

variable [IsAlgClosure ℚ Qbar] [E.IsElliptic]

/-- **Multiplication by `2` maps `E[2^{k+1}]` onto `E[2^k]`.** By counting: `#E[2^k] = 4^k`, and the
kernel of `P ↦ 2P` on `E[2^{k+1}]` lies in `E[2]`, which has `4` elements. -/
theorem ellTorsion_two_smul_surjective (k : ℕ) :
    Function.Surjective (ellTorsionTransition E Qbar k) := by
  intro Q
  obtain ⟨x, hx⟩ := TauCeti.TateModule.tateModuleTransition_surjective_of_natCard two_ne_zero
    (natCard_ellTateModuleLevel E Qbar) k ((ellLevelEquiv E Qbar k).symm Q)
  refine ⟨ellLevelEquiv E Qbar (k + 1) x, ?_⟩
  rw [← ellLevelEquiv_tateModuleTransition, hx, AddEquiv.apply_symm_apply]

/-- **Every projection `T₂E → E[2^n]` is surjective**: points lift compatibly along the
surjections `E[2^{k+1}] → E[2^k]`. -/
theorem ellTateProj_surjective (n : ℕ) : Function.Surjective (ellTateProj E Qbar n) := by
  have htr (k : ℕ) : Function.Surjective (TauCeti.tateModuleTransition 2 (ellPoints E Qbar) k) :=
    TauCeti.TateModule.tateModuleTransition_surjective_of_natCard two_ne_zero
      (natCard_ellTateModuleLevel E Qbar) k
  intro Q
  obtain ⟨t, ht⟩ := TauCeti.TateModule.proj_surjective htr n ((ellLevelEquiv E Qbar n).symm Q)
  refine ⟨t, ?_⟩
  change ellLevelEquiv E Qbar n (TauCeti.TateModule.proj n t) = Q
  rw [ht, AddEquiv.apply_symm_apply]

end Elliptic

/-! ### The kernel of the projection -/

/-- The projection to `E[2^n]` vanishes exactly on `2^n T₂E`. -/
theorem ellTateProj_eq_zero_iff (n : ℕ) (t : ellTate E Qbar) :
    ellTateProj E Qbar n t = 0 ↔ ∃ y : ellTate E Qbar, t = 2 ^ n • y := by
  rw [← TauCeti.TateModule.proj_eq_zero_iff]
  change ellLevelEquiv E Qbar n (TauCeti.TateModule.proj n t) = 0 ↔ _
  rw [AddEquivClass.map_eq_zero_iff]

/-- **The kernel of `T₂E → E[2^n]` is `2^n T₂E`**, as the range of multiplication by the natural
number `2^n`. -/
theorem ker_ellTateProj (n : ℕ) :
    (ellTateProj E Qbar n).ker = (nsmulAddMonoidHom (α := ellTate E Qbar) (2 ^ n)).range := by
  ext t
  rw [AddMonoidHom.mem_ker, ellTateProj_eq_zero_iff, AddMonoidHom.mem_range]
  simp only [nsmulAddMonoidHom_apply]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩

/-- Without a type ascription on the scalar, `2 ^ n • ⊤` denotes the `2^n`-fold sum of `⊤` in the
lattice of submodules, which is `⊤`. The submodule `2^n T₂E` is `(2 : ℤ_[2]) ^ n • ⊤`. -/
theorem ell_two_pow_nsmul_top (n : ℕ) :
    (2 ^ n • ⊤ : Submodule ℤ_[2] (ellTate E Qbar)) = ⊤ := by
  induction n with
  | zero => rw [pow_zero, one_nsmul]
  | succ k ih => rw [pow_succ, mul_nsmul, ih, two_nsmul, Submodule.add_eq_sup, sup_idem]

section Pointwise

open Pointwise

theorem ell_mem_two_pow_smul_top_iff (n : ℕ) (t : ellTate E Qbar) :
    t ∈ ((2 : ℤ_[2]) ^ n • ⊤ : Submodule ℤ_[2] (ellTate E Qbar)) ↔
      ∃ y : ellTate E Qbar, (2 : ℤ_[2]) ^ n • y = t := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy⟩⟩

theorem ell_two_pow_smul_eq_nsmul (n : ℕ) (y : ellTate E Qbar) :
    (2 : ℤ_[2]) ^ n • y = 2 ^ n • y := by
  rw [← Nat.cast_smul_eq_nsmul ℤ_[2], Nat.cast_pow, Nat.cast_ofNat]

theorem ell_mem_two_pow_smul_top_iff_nsmul (n : ℕ) (t : ellTate E Qbar) :
    t ∈ ((2 : ℤ_[2]) ^ n • ⊤ : Submodule ℤ_[2] (ellTate E Qbar)) ↔
      ∃ y : ellTate E Qbar, 2 ^ n • y = t := by
  simp only [ell_mem_two_pow_smul_top_iff, ell_two_pow_smul_eq_nsmul]

/-- **The kernel of `T₂E → E[2^n]` is `2^n T₂E`**, as the `ℤ₂`-submodule `(2 : ℤ_[2]) ^ n • ⊤`. -/
theorem ker_ellTateProj_eq_two_pow_smul_top (n : ℕ) :
    (ellTateProj E Qbar n).ker =
      ((2 : ℤ_[2]) ^ n • ⊤ : Submodule ℤ_[2] (ellTate E Qbar)).toAddSubgroup := by
  ext t
  rw [ker_ellTateProj, AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup,
    ell_mem_two_pow_smul_top_iff_nsmul]
  simp only [nsmulAddMonoidHom_apply]

/-! ### `T₂E / 2^n T₂E ≃ E[2^n]` -/

section Elliptic

variable [IsAlgClosure ℚ Qbar] [E.IsElliptic]

/-- **`T₂E / 2^n T₂E ≃ E[2^n]`**, induced by the projection to the `n`-th level. -/
def ellTateLevelEquiv (n : ℕ) :
    (ellTate E Qbar ⧸ ((2 : ℤ_[2]) ^ n • ⊤ : Submodule ℤ_[2] (ellTate E Qbar))) ≃+
      ellTorsion E Qbar n :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_ellTateProj_eq_two_pow_smul_top E Qbar n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (ellTateProj E Qbar n)
      (ellTateProj_surjective E Qbar n))

theorem ellTateLevelEquiv_mk (n : ℕ) (t : ellTate E Qbar) :
    ellTateLevelEquiv E Qbar n (Submodule.Quotient.mk t) = ellTateProj E Qbar n t :=
  rfl

/-- **Galois equivariance.** The class of `ρ(σ) t` corresponds to `σ` applied to the image of the
class of `t`. -/
theorem ellTateLevelEquiv_mk_ellTateRep (n : ℕ) (σ : Gal(Qbar/ℚ)) (t : ellTate E Qbar) :
    ellTateLevelEquiv E Qbar n (Submodule.Quotient.mk (ellTateRep E Qbar σ t)) =
      σ • ellTateLevelEquiv E Qbar n (Submodule.Quotient.mk t) := by
  rw [ellTateLevelEquiv_mk, ellTateLevelEquiv_mk, ellTateProj_ellTateRep]

/-- Compatibility with integer scalars. -/
theorem ellTateLevelEquiv_mk_zsmul (n : ℕ) (k : ℤ) (t : ellTate E Qbar) :
    ellTateLevelEquiv E Qbar n (Submodule.Quotient.mk (k • t)) =
      k • ellTateLevelEquiv E Qbar n (Submodule.Quotient.mk t) := by
  rw [ellTateLevelEquiv_mk, ellTateLevelEquiv_mk, map_zsmul]

end Elliptic

end Pointwise

/-! ### Reusable forms of the equivariance, and the transitions -/

/-- The level-`n` projection commutes with integer scalars. -/
theorem ellTateProj_zsmul (n : ℕ) (k : ℤ) (t : ellTate E Qbar) :
    ellTateProj E Qbar n (k • t) = k • ellTateProj E Qbar n t :=
  map_zsmul _ k t

/-- The level-`n` projection of `k • ρ(σ) t` is `k • σ • proj_n t`. -/
theorem ellTateProj_zsmul_ellTateRep (n : ℕ) (k : ℤ) (σ : Gal(Qbar/ℚ)) (t : ellTate E Qbar) :
    ellTateProj E Qbar n (k • ellTateRep E Qbar σ t) = k • σ • ellTateProj E Qbar n t := by
  rw [ellTateProj_zsmul, ellTateProj_ellTateRep]

/-- **The transitions.** The `n`-th component of `t` is `2` times its `(n+1)`-st component. -/
theorem coe_ellTateProj_eq_two_zsmul (n : ℕ) (t : ellTate E Qbar) :
    (ellTateProj E Qbar n t : ellPoints E Qbar) =
      (2 : ℤ) • (ellTateProj E Qbar (n + 1) t : ellPoints E Qbar) := by
  rw [coe_ellTateProj, coe_ellTateProj, ← TauCeti.TateModule.proj_succ t n,
    TauCeti.tateModuleTransition_apply, two_nsmul, two_zsmul]

theorem coe_ellTateProj_eq_two_nsmul (n : ℕ) (t : ellTate E Qbar) :
    (ellTateProj E Qbar n t : ellPoints E Qbar) =
      2 • (ellTateProj E Qbar (n + 1) t : ellPoints E Qbar) := by
  rw [coe_ellTateProj_eq_two_zsmul, two_zsmul, two_nsmul]

theorem ellTorsionTransition_ellTateProj (n : ℕ) (t : ellTate E Qbar) :
    ellTorsionTransition E Qbar n (ellTateProj E Qbar (n + 1) t) = ellTateProj E Qbar n t :=
  Subtype.ext (coe_ellTateProj_eq_two_zsmul E Qbar n t).symm


/-! ### Coordinates -/

section Coordinates

variable {E Qbar} {ι : Type*} [Finite ι]

/-- For a `ℤ₂`-basis `b` of `T₂E`: the coordinates with respect to `b`, reduced modulo `2^n`. -/
def ellTateCoordReduction (b : Module.Basis ι ℤ_[2] (ellTate E Qbar)) (n : ℕ) :
    ellTate E Qbar →+ (ι → ZMod (2 ^ n)) where
  toFun t i := PadicInt.toZModPow n (b.repr t i)
  map_zero' := by
    funext i
    rw [map_zero, Finsupp.zero_apply, map_zero, Pi.zero_apply]
  map_add' s t := by
    funext i
    rw [map_add, Finsupp.add_apply, map_add, Pi.add_apply]

omit [Finite ι] in
theorem ellTateCoordReduction_apply (b : Module.Basis ι ℤ_[2] (ellTate E Qbar)) (n : ℕ)
    (t : ellTate E Qbar) (i : ι) :
    ellTateCoordReduction b n t i = PadicInt.toZModPow n (b.repr t i) :=
  rfl

theorem ellTateCoordReduction_surjective (b : Module.Basis ι ℤ_[2] (ellTate E Qbar)) (n : ℕ) :
    Function.Surjective (ellTateCoordReduction b n) := by
  intro c
  refine ⟨b.equivFun.symm fun i => ((c i).val : ℤ_[2]), funext fun i => ?_⟩
  rw [ellTateCoordReduction_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply, map_natCast,
    ZMod.natCast_zmod_val]

open Pointwise in
theorem ker_ellTateCoordReduction (b : Module.Basis ι ℤ_[2] (ellTate E Qbar)) (n : ℕ) :
    (ellTateCoordReduction b n).ker =
      ((2 : ℤ_[2]) ^ n • ⊤ : Submodule ℤ_[2] (ellTate E Qbar)).toAddSubgroup := by
  have hdvd (a : ℤ_[2]) : PadicInt.toZModPow n a = 0 ↔ (2 : ℤ_[2]) ^ n ∣ a := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.cast_ofNat]
  ext t
  rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ell_mem_two_pow_smul_top_iff, funext_iff]
  simp only [ellTateCoordReduction_apply, Pi.zero_apply, hdvd]
  constructor
  · intro h
    choose d hd using h
    refine ⟨b.equivFun.symm d, b.ext_elem fun i => ?_⟩
    rw [map_smul, Finsupp.smul_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply, hd i,
      smul_eq_mul]
  · rintro ⟨y, rfl⟩ i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

open Pointwise in
/-- For a `ℤ₂`-basis `b` of `T₂E`, `T₂E / 2^n T₂E ≃ (ι → ℤ/2^n)` by reducing the coordinates. -/
def ellTateCoordQuotEquiv (b : Module.Basis ι ℤ_[2] (ellTate E Qbar)) (n : ℕ) :
    (ellTate E Qbar ⧸ ((2 : ℤ_[2]) ^ n • ⊤ : Submodule ℤ_[2] (ellTate E Qbar))) ≃+
      (ι → ZMod (2 ^ n)) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_ellTateCoordReduction b n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (ellTateCoordReduction b n)
      (ellTateCoordReduction_surjective b n))

theorem ellTateCoordQuotEquiv_mk (b : Module.Basis ι ℤ_[2] (ellTate E Qbar)) (n : ℕ)
    (t : ellTate E Qbar) :
    ellTateCoordQuotEquiv b n (Submodule.Quotient.mk t) = ellTateCoordReduction b n t :=
  rfl

variable [IsAlgClosure ℚ Qbar] [E.IsElliptic]

/-- **Coordinates on `E[2^n]`.** For a `ℤ₂`-basis `b` of `T₂E`, `E[2^n] ≃ (ι → ℤ/2^n)`: lift a
point to `T₂E` and reduce its coordinates modulo `2^n`. -/
def ellTorsionCoordEquiv (b : Module.Basis ι ℤ_[2] (ellTate E Qbar)) (n : ℕ) :
    ellTorsion E Qbar n ≃+ (ι → ZMod (2 ^ n)) :=
  (ellTateLevelEquiv E Qbar n).symm.trans (ellTateCoordQuotEquiv b n)

theorem ellTorsionCoordEquiv_ellTateProj (b : Module.Basis ι ℤ_[2] (ellTate E Qbar)) (n : ℕ)
    (t : ellTate E Qbar) (i : ι) :
    ellTorsionCoordEquiv b n (ellTateProj E Qbar n t) i = PadicInt.toZModPow n (b.repr t i) := by
  rw [ellTorsionCoordEquiv, AddEquiv.trans_apply, ← ellTateLevelEquiv_mk,
    AddEquiv.symm_apply_apply, ellTateCoordQuotEquiv_mk, ellTateCoordReduction_apply]

end Coordinates

end

end ZInQ.Manuscript.RC.Even

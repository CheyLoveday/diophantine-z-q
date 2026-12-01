import ZInQKernel.Contrib.OneProof.QuaternionDisc6.Steps
import ZInQKernel.HDecomp.QM.Polar

/-!
# The objects of `QuaternionDisc6Steps` are the rows' `B`, `O`, `μ`, `trd` and `*`

`QuaternionDisc6Steps` works in `ℍ[K, 2, -3]` with the order `ordSub K A` spanned by
`1, i, (1+j)/2, (i+ij)/2`, `μ = 2j + ij`, `trd x = 2 re x` and `y* = μ⁻¹ ȳ μ`. The rows
`VoightQMComplexModuliPrint` and `BoutotCarayolPolarizationPrint` are stated with `LeafQM.B`,
`LeafQM.O`, the kernel's `μ` (`RvQMPolar.mu`) and `Y3Hodge.dagO`, and their polarization form is
`RvQMPolar.E0 x y = trd (μ⁻¹ x ȳ)`. This file identifies the two sets of objects:

* `B_eq`, `mu_eq`, `muInv_eq`, `trd_eq`, `dag_eq`: definitional equalities (the rows'
  `Y3Hodge.dagO a` is `⟨RvQMPolar.dag a, _⟩` by its definition);
* `oBasis_eq₀ … oBasis_eq₃`: the kernel's basis of `O` is `e₀, …, e₃`;
* `mem_O_iff_mem_ordSub`, `O_eq_ordSub`: `LeafQM.O = ordSub ℚ ℤ` as sets;
* `E0_eq_psiForm`: `E0 = ψ_{-1/6}`, i.e. the kernel's form is `-1/6` times Boutot–Carayol's
  `ψ₀(x, y) = trd (μ y* x)`;
* `voight_43_6_7_O`, `voight_43_6_7_dual_O`: Voight's Lemma 43.6.7 (`trd (μ O) ⊆ 6ℤ`) for the
  kernel's `O` and `μ`;
* `baseChange`: coordinatewise `ℍ[ℚ, 2, -3] → ℍ[ℚ_ℓ, 2, -3]`; `span_baseChange_O`: the
  `ℤ_ℓ`-span of the image of `O` is `ordSub ℚ_[ℓ] ℤ_[ℓ]`, the order `O ⊗ ℤ_ℓ` of the local
  Boutot–Carayol statements; `baseChange_mu`, `trd_baseChange`.
-/

set_option autoImplicit false

namespace ZInQ.Contrib.QuaternionDisc6

open scoped Quaternion
open QuaternionAlgebra QuaternionDisc6Steps

/-- The kernel's algebra is `ℍ[ℚ, 2, -3]`. -/
theorem B_eq : LeafQM.B = ℍ[ℚ, 2, -3] := rfl

theorem mu_eq : RvQMPolar.mu = mu ℚ := rfl

theorem muInv_eq : RvQMPolar.muInv = muInv ℚ := rfl

theorem trd_eq (x : LeafQM.B) : RvQMPolar.trd x = trd ℚ x := rfl

/-- The kernel's involution `x ↦ μ⁻¹ x̄ μ` is Boutot–Carayol's `x*` with `t = μ`. -/
theorem dag_eq (x : LeafQM.B) : RvQMPolar.dag x = invol ℚ x := rfl

theorem oBasis_eq₀ : RvQMPolar.oBasis 0 = e₀ ℚ := by
  ext <;> simp [RvQMPolar.oBasis, e₀]

theorem oBasis_eq₁ : RvQMPolar.oBasis 1 = e₁ ℚ := rfl

theorem oBasis_eq₂ : RvQMPolar.oBasis 2 = e₂ ℚ := rfl

theorem oBasis_eq₃ : RvQMPolar.oBasis 3 = e₃ ℚ := rfl

/-- **`LeafQM.O = ordSub ℚ ℤ`**, elementwise. -/
theorem mem_O_iff_mem_ordSub (x : LeafQM.B) : x ∈ LeafQM.O ↔ x ∈ ordSub ℚ ℤ := by
  rw [RvQMPolar.mem_O, mem_ordSub_iff]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨⟨n 0, ?_⟩, ⟨n 1, ?_⟩, ⟨n 2, ?_⟩, ⟨n 3, ?_⟩⟩ <;>
      simp [LeafQM.ofInt] <;> ring
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    refine ⟨![a, b, c, d], ?_⟩
    simp only [eq_intCast] at ha hb hc hd
    ext <;> simp [LeafQM.ofInt] <;> linarith

theorem O_eq_ordSub : (LeafQM.O : Set LeafQM.B) = (ordSub ℚ ℤ : Set ℍ[ℚ, 2, -3]) :=
  Set.ext mem_O_iff_mem_ordSub

theorem muInv_eq_smul : muInv ℚ = (-1 / 6 : ℚ) • mu ℚ := by
  ext <;> norm_num [muInv, mu]

/-- **The kernel's polarization form is `-1/6` times Boutot–Carayol's `ψ₀`**:
`E0 x y = trd (μ⁻¹ x ȳ) = -(1/6) · trd (μ y* x)`. -/
theorem E0_eq_psiForm (x y : LeafQM.B) : RvQMPolar.E0 x y = psiForm ℚ (-1 / 6) x y := by
  rw [psiForm_apply, mu_mul_invol_mul, trd_mul_comm, RvQMPolar.E0, trd_eq, muInv_eq,
    muInv_eq_smul, smul_mul_assoc, smul_mul_assoc, trd_smul, mul_assoc]

/-- **Voight, Lemma 43.6.7, for the kernel's `O` and `μ`**: `trd (μ y) ∈ 6ℤ` for `y ∈ O`. -/
theorem voight_43_6_7_O (y : LeafQM.O) : ∃ n : ℤ, RvQMPolar.trd (RvQMPolar.mu * y) = 6 * n :=
  voight_43_6_7_global ((mem_O_iff_mem_ordSub _).1 y.2)

/-- **Voight, Lemma 43.6.7, `μ ∈ 6 O♯`**, with `O = LeafQM.O`. -/
theorem voight_43_6_7_dual_O (y : LeafQM.B) (hy : y ∈ LeafQM.O) :
    trdForm ℚ ((6 : ℚ)⁻¹ • RvQMPolar.mu) y ∈ (1 : Submodule ℤ ℚ) :=
  (LinearMap.BilinForm.mem_dualSubmodule _).1 voight_43_6_7_dual y
    ((mem_O_iff_mem_ordSub y).1 hy)

section Local

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The coordinatewise base change `ℍ[ℚ, 2, -3] → ℍ[ℚ_ℓ, 2, -3]`. -/
noncomputable def baseChange (x : ℍ[ℚ, 2, -3]) : ℍ[ℚ_[ℓ], 2, -3] :=
  ⟨(x.re : ℚ_[ℓ]), (x.imI : ℚ_[ℓ]), (x.imJ : ℚ_[ℓ]), (x.imK : ℚ_[ℓ])⟩

theorem baseChange_mu : baseChange ℓ RvQMPolar.mu = mu ℚ_[ℓ] := by
  ext <;> simp [baseChange, RvQMPolar.mu, mu]

theorem trd_baseChange (x : ℍ[ℚ, 2, -3]) :
    trd ℚ_[ℓ] (baseChange ℓ x) = ((trd ℚ x : ℚ) : ℚ_[ℓ]) := by
  simp [trd, baseChange]

theorem baseChange_mem_ordSub {x : ℍ[ℚ, 2, -3]} (hx : x ∈ LeafQM.O) :
    baseChange ℓ x ∈ ordSub ℚ_[ℓ] ℤ_[ℓ] := by
  rw [RvQMPolar.mem_O] at hx
  obtain ⟨n, rfl⟩ := hx
  rw [mem_ordSub_iff]
  refine ⟨⟨n 0, ?_⟩, ⟨n 1, ?_⟩, ⟨n 2, ?_⟩, ⟨n 3, ?_⟩⟩ <;>
    simp [baseChange, LeafQM.ofInt] <;> ring

/-- **`O ⊗ ℤ_ℓ = ordSub ℚ_[ℓ] ℤ_[ℓ]`**: the `ℤ_ℓ`-span of the image of the kernel's `O` is the
order of the local Boutot–Carayol statements. -/
theorem span_baseChange_O :
    Submodule.span ℤ_[ℓ] (baseChange ℓ '' (LeafQM.O : Set LeafQM.B)) = ordSub ℚ_[ℓ] ℤ_[ℓ] := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact baseChange_mem_ordSub ℓ hx
  · rw [ordSub, Submodule.span_le]
    have h : ∀ k : Fin 4, baseChange ℓ (RvQMPolar.oBasis k) ∈
        Submodule.span ℤ_[ℓ] (baseChange ℓ '' (LeafQM.O : Set LeafQM.B)) := fun k =>
      Submodule.subset_span ⟨RvQMPolar.oBasis k, by
        rw [show RvQMPolar.oBasis k = LeafQM.ofInt (Pi.single k 1) by
          rw [RvQMPolar.ofInt_eq_sum]; simp [Pi.single_apply]]
        exact RvQMPolar.ofInt_mem _, rfl⟩
    have e0 : baseChange ℓ (RvQMPolar.oBasis 0) = e₀ ℚ_[ℓ] := by
      ext <;> simp [baseChange, RvQMPolar.oBasis, e₀]
    have e1 : baseChange ℓ (RvQMPolar.oBasis 1) = e₁ ℚ_[ℓ] := by
      ext <;> simp [baseChange, RvQMPolar.oBasis, e₁]
    have e2 : baseChange ℓ (RvQMPolar.oBasis 2) = e₂ ℚ_[ℓ] := by
      ext <;> simp [baseChange, RvQMPolar.oBasis, e₂]
    have e3 : baseChange ℓ (RvQMPolar.oBasis 3) = e₃ ℚ_[ℓ] := by
      ext <;> simp [baseChange, RvQMPolar.oBasis, e₃]
    rintro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [← e0]; exact h 0
    · rw [← e1]; exact h 1
    · rw [← e2]; exact h 2
    · rw [← e3]; exact h 3

end Local

end ZInQ.Contrib.QuaternionDisc6

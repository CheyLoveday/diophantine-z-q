import ZInQKernel.Contrib.OneProof.Ms2Constituents.ThetaExpansion

/-!
# Independence of weight-two forms with distinct characters

Lane N4-EVEN. The eigen-constituent system of the even model is one family for all tested sets
`U`, so it mixes the characters `ψ_U`, `φ_J` and all levels. The leaves give the basis of
`M_2(N, χ)` for one level and one character; this file proves the passage between characters at
one level (all PROVED, from the transformation laws only):

* `exists_gamma0_lowerRight`: for a unit `u` modulo `N` an element of `Γ₀(N)` with lower row
  `(N, u)`;
* `charOrth`: character orthogonality in the form used below;
* `crossChar`: if functions `F_i` with `q`-expansions `∑ a_i(m) qᵐ` transform under `Γ₀(N)` with
  characters `χ_i` and `∑_i a_i(m) = 0` for every `m ≥ 1`, then for every character `ψ` the sum of
  the `F_i` with `χ_i = ψ` vanishes. First the total sum is the constant `∑_i a_i(0)`, which the
  element `(1 0; N 1)` forces to vanish; then the elements of `Γ₀(N)` with lower-right entry `u`
  and orthogonality separate the characters;
* `hasCharWt2_cusp`: the transformation law of a cusp form in the character space
  `cuspFormCharSpace` (diamond operators).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents

open ZInQ.Contrib.G9.PkgI4 HeckeRing.GL2 UpperHalfPlane CongruenceSubgroup ModularForm

theorem exists_gamma0_lowerRight (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, γ ∈ Gamma0 N ∧ (γ 1 0 : ℤ) = N ∧
      ((γ 1 1 : ℤ) : ZMod N) = u := by
  have hc : Nat.Coprime (u : ZMod N).val N := ZMod.val_coe_unit_coprime u
  have hc' : IsCoprime ((u : ZMod N).val : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  obtain ⟨a, b, hab⟩ := hc'
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![a, -b; (N : ℤ), ((u : ZMod N).val : ℤ)], by
      rw [Matrix.det_fin_two_of]; linear_combination hab⟩
  refine ⟨γ, ?_, ?_, ?_⟩
  · rw [Gamma0_mem]; simp [γ]
  · simp [γ]
  · simp [γ]

theorem cd_ne_zero (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) : cd γ z ≠ 0 := by
  intro h
  apply UpperHalfPlane.denom_ne_zero γ z
  simpa [cd, UpperHalfPlane.denom] using h

theorem exists_gamma0_lowerOne (N : ℕ) : ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    γ ∈ Gamma0 N ∧ (γ 1 1 : ℤ) = 1 ∧ ∀ z : ℍ, N ≠ 0 → cd γ z ^ 2 ≠ 1 := by
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩
  refine ⟨γ, ?_, by simp [γ], fun z hN h => ?_⟩
  · rw [Gamma0_mem]; simp [γ]
  have h1 : cd γ z = (N : ℂ) * z + 1 := by simp [cd, γ]
  rw [h1] at h
  have h2 : ((N : ℂ) * z + 1) ^ 2 - 1 = (N : ℂ) * z * ((N : ℂ) * z + 2) := by ring
  have h3 : (N : ℂ) * z * ((N : ℂ) * z + 2) = 0 := by rw [← h2, h, sub_self]
  rcases mul_eq_zero.mp h3 with h4 | h4
  · rcases mul_eq_zero.mp h4 with h5 | h5
    · exact hN (by exact_mod_cast h5)
    · exact z.ne_zero h5
  · have := congrArg Complex.im h4
    simp at this
    rcases this with h6 | h6
    · exact hN (by exact_mod_cast h6)
    · exact z.im_pos.ne' h6

/-- **Character orthogonality** (PROVED): if `∑_{χ ∈ s} χ(u) F(χ) = 0` for every unit `u`, then
`F(χ) = 0` for every `χ ∈ s`. -/
theorem charOrth {N : ℕ} [NeZero N] (s : Finset (DirichletCharacter ℂ N))
    (F : DirichletCharacter ℂ N → ℂ) (h : ∀ u : (ZMod N)ˣ, ∑ χ ∈ s, χ u * F χ = 0) :
    ∀ χ ∈ s, F χ = 0 := by
  classical
  intro ψ hψ
  have hall : ∀ a : ZMod N, ∑ χ ∈ s, χ a * F χ = 0 := by
    intro a
    by_cases ha : IsUnit a
    · obtain ⟨u, rfl⟩ := ha; exact h u
    · exact Finset.sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit χ ha, zero_mul]
  have key : ∑ a : ZMod N, ψ⁻¹ a * ∑ χ ∈ s, χ a * F χ = 0 := by simp [hall]
  rw [Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _, Finset.sum_comm] at key
  have hterm : ∀ χ ∈ s, ∑ a : ZMod N, ψ⁻¹ a * (χ a * F χ) =
      (if χ = ψ then (Fintype.card (ZMod N)ˣ : ℂ) else 0) * F χ := by
    intro χ _
    have e : ∑ a : ZMod N, ψ⁻¹ a * (χ a * F χ) = (∑ a : ZMod N, (ψ⁻¹ * χ) a) * F χ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by rw [MulChar.mul_apply]; ring
    rw [e]
    split_ifs with hc
    · subst hc; rw [inv_mul_cancel, MulChar.sum_one_eq_card_units]
    · rw [MulChar.sum_eq_zero_of_ne_one]
      intro h1; apply hc
      have := congrArg (fun x => ψ * x) h1
      simpa [← mul_assoc] using this
  rw [Finset.sum_congr rfl hterm] at key
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', hψ, ↓reduceIte] at key
  rcases mul_eq_zero.mp key with h0 | h0
  · exact absurd h0 (by exact_mod_cast Fintype.card_ne_zero)
  · exact h0

/-- **Separation of characters** (PROVED). Functions `F_i` (`i ∈ s`) with absolutely convergent
`q`-expansions `∑ a_i(m) qᵐ`, transforming under `Γ₀(N)` with characters `χ_i` in weight two,
whose coefficient sums vanish at every positive index: for every character `ψ` the sum of the
`F_i` with `χ_i = ψ` vanishes. -/
theorem crossChar {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι)
    (χ : ι → DirichletCharacter ℂ N) (F : ι → ℍ → ℂ) (a : ι → ℕ → ℂ)
    (hF : ∀ i ∈ s, ∀ γ ∈ Gamma0 N, ∀ z,
      F i (γ • z) = χ i ((γ 1 1 : ℤ) : ZMod N) * cd γ z ^ 2 * F i z)
    (ha : ∀ i ∈ s, ∀ z, HasSum (fun m => a i m * qz z ^ m) (F i z))
    (h0 : ∀ m, m ≠ 0 → ∑ i ∈ s, a i m = 0) :
    ∀ ψ z, ∑ i ∈ s with χ i = ψ, F i z = 0 := by
  classical
  have hG : ∀ z, ∑ i ∈ s, F i z = ∑ i ∈ s, a i 0 := by
    intro z
    have h1 : HasSum (fun m => (∑ i ∈ s, a i m) * qz z ^ m) (∑ i ∈ s, F i z) := by
      simpa [Finset.sum_mul] using hasSum_sum fun i hi => ha i hi z
    have h2 : HasSum (fun m => (∑ i ∈ s, a i m) * qz z ^ m) (∑ i ∈ s, a i 0) := by
      have := hasSum_single (f := fun m => (∑ i ∈ s, a i m) * qz z ^ m) 0
        (fun m hm => by rw [h0 m hm, zero_mul])
      simpa using this
    exact h1.unique h2
  have hc : ∑ i ∈ s, a i 0 = 0 := by
    obtain ⟨γ, hγ, h11, hcd⟩ := exists_gamma0_lowerOne N
    have e := hG (γ • UpperHalfPlane.I)
    rw [Finset.sum_congr rfl fun i hi => hF i hi γ hγ UpperHalfPlane.I, h11] at e
    simp only [Int.cast_one, MulChar.map_one, one_mul] at e
    rw [← Finset.mul_sum, hG UpperHalfPlane.I] at e
    have hne := hcd UpperHalfPlane.I (NeZero.ne N)
    have : (cd γ UpperHalfPlane.I ^ 2 - 1) * ∑ i ∈ s, a i 0 = 0 := by rw [sub_mul, e]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  have hG0 : ∀ z, ∑ i ∈ s, F i z = 0 := fun z => (hG z).trans hc
  have htw : ∀ (u : (ZMod N)ˣ) z, ∑ i ∈ s, χ i u * F i z = 0 := by
    intro u z
    obtain ⟨γ, hγ, -, h11⟩ := exists_gamma0_lowerRight N u
    have e := hG0 (γ • z)
    rw [Finset.sum_congr rfl fun i hi => hF i hi γ hγ z, h11] at e
    have e' : cd γ z ^ 2 * ∑ i ∈ s, χ i u * F i z = 0 := by
      rw [Finset.mul_sum, ← e]; exact Finset.sum_congr rfl fun i _ => by ring
    exact (mul_eq_zero.mp e').resolve_left (pow_ne_zero 2 (cd_ne_zero γ z))
  intro ψ z
  have hfib : ∀ u : (ZMod N)ˣ, ∑ φ ∈ s.image χ, φ u * ∑ i ∈ s with χ i = φ, F i z = 0 := by
    intro u
    rw [← htw u z, ← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image χ) (g := χ)
      (fun i hi => Finset.mem_image_of_mem χ hi)]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  by_cases hψ : ψ ∈ s.image χ
  · exact charOrth (s.image χ) (fun φ => ∑ i ∈ s with χ i = φ, F i z) hfib ψ hψ
  · refine Finset.sum_eq_zero fun i hi => absurd ?_ hψ
    rw [← (Finset.mem_filter.mp hi).2]
    exact Finset.mem_image_of_mem χ (Finset.mem_filter.mp hi).1

/-- **A function on `ℍ` that vanishes identically has vanishing `q`-coefficients** (PROVED,
uniqueness of the `q`-expansion applied to the zero form). -/
theorem coeff_eq_zero_of_hasSum_zero (N : ℕ) {c : ℕ → ℂ}
    (h : ∀ z : ℍ, HasSum (fun m => c m * qz z ^ m) 0) (m : ℕ) : c m = 0 := by
  have := ModularFormClass.qExpansion_coeff_unique (k := 2) (c := c)
    (f := (0 : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2)) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N) (fun z => by simpa using h z) m
  rw [this]
  simp [qExpansion_zero]

/-- **The transformation law of a cusp form with character** (PROVED from the diamond
operators): `g(γz) = χ(d) (cz+d)² g(z)` on `Γ₀(N)`. -/
theorem hasCharWt2_cusp {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {g : CF N 2}
    (hg : g ∈ cuspFormCharSpace 2 (MulChar.toUnitHom χ)) :
    ∀ γ ∈ Gamma0 N, ∀ z, g (γ • z) = χ ((γ 1 1 : ℤ) : ZMod N) * cd γ z ^ 2 * g z := by
  intro γ hγ z
  set d := (Gamma0Map N).toHomUnits ⟨γ, hγ⟩ with hd
  have h1 := diamondOpCusp_apply_of_mem_cuspFormCharSpace 2 (MulChar.toUnitHom χ) d hg
  have h2 := coe_diamondOpCusp 2 d ⟨γ, hγ⟩ hd.symm g
  rw [h1] at h2
  have h3 := congrFun h2 z
  have hdz : ((d : ZMod N)) = ((γ 1 1 : ℤ) : ZMod N) := by
    rw [hd]; rfl
  have hden := UpperHalfPlane.denom_ne_zero γ z
  change (↑((MulChar.toUnitHom χ) d) : ℂ) * g z = _ at h3
  rw [MulChar.coe_toUnitHom, hdz] at h3
  have h4 : (⇑g ∣[(2:ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ)) z =
      g (γ • z) * (cd γ z) ^ (-(2 : ℤ)) := by
    have e : (⇑g ∣[(2:ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ)) = (⇑g ∣[(2:ℤ)] γ) :=
      (ModularForm.SL_slash _ _).symm
    rw [e, ModularForm.SL_slash_apply]
    congr 2
  change _ = (⇑g ∣[(2:ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ)) z at h3
  rw [h4] at h3
  have hcd := cd_ne_zero γ z
  rw [zpow_neg, zpow_two] at h3
  field_simp at h3
  rw [← h3]
  ring

end ZInQ.Manuscript.RC.Ms2Constituents

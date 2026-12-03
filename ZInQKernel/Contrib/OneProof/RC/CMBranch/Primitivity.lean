import ZInQKernel.Contrib.OneProof.RC.CMBranch.HeegnerClauses
import ZInQKernel.Contrib.OneProof.RC.CMField2.OrientedIdeals
import ZInQKernel.Contrib.OneProof.RC.CMField2.OrderGenerator
import ZInQKernel.Contrib.OneProof.RC.CMField2.Lattices
import ZInQKernel.Contrib.OneProof.RC.X0Model2.JOrbit
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Theorems.Thm_PeriodPair_jLattice_ofTau

/-! Primitivity of a Heegner form, derived from the singular modulus of its CM point: the lattice
`⟨τ, 1⟩` is homothetic to an invertible ideal of the order, whose multiplier ring is the order. -/

noncomputable section

open ZInQ.Contrib.CloudB3RC53.CST

namespace ZInQ.Manuscript.RC.CMBranch

/-- A CM point is a root of its form. -/
theorem cmPoint_root {A B C d : ℤ} (hA : 0 < A) (hd : d < 0) (hdisc : B ^ 2 - 4 * A * C = d) :
    (A : ℂ) * (cmPoint A B d : ℂ) ^ 2 + B * (cmPoint A B d : ℂ) + C = 0 := by
  set z : ℂ := (cmPoint A B d : ℂ)
  set s : ℂ := ((Real.sqrt (-(d : ℝ)) : ℝ) : ℂ)
  have hs : s ^ 2 = -(d : ℂ) := by
    have hd' : (0 : ℝ) ≤ -(d : ℝ) := by
      have : (d : ℝ) < 0 := by exact_mod_cast hd
      linarith
    simp only [s, ← Complex.ofReal_pow, Real.sq_sqrt hd']
    push_cast
    ring
  have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hz : 2 * (A : ℂ) * z = -B + Complex.I * s := by
    simp only [z, s, CMField2.coe_cmPoint_of_neg hA hd]
    field_simp
  have hdc : (B : ℂ) ^ 2 - 4 * A * C = d := by exact_mod_cast hdisc
  have key : (4 * (A : ℂ)) * ((A : ℂ) * z ^ 2 + B * z + C) = 0 := by
    linear_combination (2 * (A : ℂ) * z + B + Complex.I * s) * hz - hdc - hs +
      s ^ 2 * Complex.I_sq
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h (mul_ne_zero (by norm_num) hAc)
  · exact h

theorem analyticJ_eq_jLattice (τ : UpperHalfPlane) :
    X0Model.analyticJ τ = (PeriodPair.ofTau τ).jLattice :=
  (PeriodPair.jLattice_ofTau τ).symm

theorem lattice_ofTau (τ : UpperHalfPlane) :
    (PeriodPair.ofTau τ).lattice = Submodule.span ℤ {(τ : ℂ), 1} := rfl

theorem coe_lattice_scale (L : PeriodPair) (μ : ℂˣ) :
    ((L.scale μ).lattice : Set ℂ) = (fun z => (μ : ℂ) * z) '' (L.lattice : Set ℂ) :=
  CMField2.lattice_scale L μ

/-- Spans of two pairs related by an invertible integral change of coordinates coincide. -/
theorem span_pair_eq {u v u' v' : ℂ} (hu' : u' ∈ Submodule.span ℤ {u, v})
    (hv' : v' ∈ Submodule.span ℤ {u, v}) (hu : u ∈ Submodule.span ℤ {u', v'})
    (hv : v ∈ Submodule.span ℤ {u', v'}) :
    Submodule.span ℤ ({u', v'} : Set ℂ) = Submodule.span ℤ {u, v} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hu'
    · exact hv'
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hu
    · exact hv

theorem mem_span_pair_of_eq {u v x : ℂ} (a b : ℤ) (hx : x = a * u + b * v) :
    x ∈ Submodule.span ℤ ({u, v} : Set ℂ) := by
  rw [hx]
  refine Submodule.add_mem _ ?_ ?_
  · have := Submodule.smul_mem (Submodule.span ℤ ({u, v} : Set ℂ)) a
      (Submodule.subset_span (Set.mem_insert u {v}))
    simpa [zsmul_eq_mul] using this
  · have := Submodule.smul_mem (Submodule.span ℤ ({u, v} : Set ℂ)) b
      (Submodule.subset_span (Set.mem_insert_of_mem u rfl))
    simpa [zsmul_eq_mul] using this

/-- The period lattice of a pair is homothetic to the lattice `⟨t, 1⟩` of a point of the upper
half-plane. -/
theorem exists_lattice_eq_scale_ofTau (P : PeriodPair) :
    ∃ (t : UpperHalfPlane) (μ : ℂˣ), P.lattice = ((PeriodPair.ofTau t).scale μ).lattice := by
  have hpair := LinearIndependent.pair_iff.mp P.indep
  have h2 : P.ω₂ ≠ 0 := by
    intro h0
    have := hpair 0 1 (by simp [h0])
    norm_num at this
  set w : ℂ := P.ω₁ / P.ω₂
  have hw : P.ω₁ = w * P.ω₂ := by
    simp only [w]
    field_simp
  have him : w.im ≠ 0 := by
    intro h0
    have hre : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    have := hpair 1 (-w.re) (by
      rw [one_smul, hw, hre]
      simp [Complex.real_smul])
    norm_num at this
  let μ : ℂˣ := Units.mk0 P.ω₂ h2
  rcases lt_or_gt_of_ne him with hneg | hpos
  · refine ⟨⟨-w, by simpa using hneg⟩, μ, ?_⟩
    change Submodule.span ℤ {P.ω₁, P.ω₂} = Submodule.span ℤ {(μ : ℂ) * (-w), (μ : ℂ) * 1}
    symm
    apply span_pair_eq
    · exact mem_span_pair_of_eq (-1) 0 (by simp [μ, hw]; ring)
    · exact mem_span_pair_of_eq 0 1 (by simp [μ])
    · exact mem_span_pair_of_eq (-1) 0 (by simp [μ, hw]; ring)
    · exact mem_span_pair_of_eq 0 1 (by simp [μ])
  · refine ⟨⟨w, hpos⟩, μ, ?_⟩
    change Submodule.span ℤ {P.ω₁, P.ω₂} = Submodule.span ℤ {(μ : ℂ) * w, (μ : ℂ) * 1}
    congr 1
    simp [μ, hw, mul_comm]

/-- The lattice of a translate `γτ` is a homothety of the lattice of `τ`. -/
theorem lattice_ofTau_smul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) :
    ∃ μ : ℂˣ, (PeriodPair.ofTau (γ • τ)).lattice = ((PeriodPair.ofTau τ).scale μ).lattice := by
  have hden := UpperHalfPlane.denom_ne_zero γ τ
  let μ : ℂˣ := Units.mk0 (UpperHalfPlane.denom γ τ)⁻¹ (inv_ne_zero hden)
  refine ⟨μ, ?_⟩
  have hdetZ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.det_coe
    rwa [Matrix.det_fin_two] at h
  have hdet : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast hdetZ
  have hγ : ((γ • τ : UpperHalfPlane) : ℂ) =
      UpperHalfPlane.num γ τ / UpperHalfPlane.denom γ τ :=
    UpperHalfPlane.coe_specialLinearGroup_apply γ τ ▸ rfl
  have hnum : UpperHalfPlane.num γ τ = γ 0 0 * τ + γ 0 1 := by
    simp [UpperHalfPlane.num]
  have hdenom : UpperHalfPlane.denom γ τ = γ 1 0 * τ + γ 1 1 := by
    simp [UpperHalfPlane.denom]
  change Submodule.span ℤ {((γ • τ : UpperHalfPlane) : ℂ), 1} =
    Submodule.span ℤ {(μ : ℂ) * τ, (μ : ℂ) * 1}
  simp only [μ, Units.val_mk0, hγ, hnum, hdenom, div_eq_mul_inv]
  set i : ℂ := ((γ 1 0 : ℂ) * τ + γ 1 1)⁻¹ with hi
  have hinv : ((γ 1 0 : ℂ) * τ + γ 1 1) * i = 1 := by
    rw [hdenom] at hden
    exact mul_inv_cancel₀ hden
  apply span_pair_eq
  · exact mem_span_pair_of_eq (γ 0 0) (γ 0 1) (by ring)
  · exact mem_span_pair_of_eq (γ 1 0) (γ 1 1) (by linear_combination -hinv)
  · exact mem_span_pair_of_eq (γ 1 1) (-γ 0 1) (by
      push_cast
      linear_combination (-(τ : ℂ) * i) * hdet + (-(γ 0 1 : ℂ)) * hinv)
  · exact mem_span_pair_of_eq (-γ 1 0) (γ 0 0) (by
      push_cast
      linear_combination (-i) * hdet + (γ 0 0 : ℂ) * hinv)

/-- If `j(τ)` is the `j`-invariant of a period pair, the lattice of the pair is homothetic to
`⟨τ, 1⟩`. -/
theorem lattice_homothetic_of_analyticJ_eq {τ : UpperHalfPlane} {P : PeriodPair}
    (h : X0Model.analyticJ τ = P.jLattice) :
    ∃ ν : ℂ, ν ≠ 0 ∧ (P.lattice : Set ℂ) =
      (fun z => ν * z) '' ((PeriodPair.ofTau τ).lattice : Set ℂ) := by
  obtain ⟨t, μ, hP⟩ := exists_lattice_eq_scale_ofTau P
  have hj : P.jLattice = X0Model.analyticJ t := by
    rw [CMField2.jLattice_eq_of_lattice_eq hP, CMField2.jLattice_scale, analyticJ_eq_jLattice]
  obtain ⟨γ, hγ⟩ := (X0Model2.analyticJ_eq_iff τ t).mp (h.trans hj)
  obtain ⟨μ', hμ'⟩ := lattice_ofTau_smul γ τ
  rw [hγ] at hμ'
  refine ⟨(μ : ℂ) * μ', mul_ne_zero μ.ne_zero μ'.ne_zero, ?_⟩
  rw [hP, coe_lattice_scale, hμ', coe_lattice_scale, Set.image_image]
  simp only [mul_assoc]

/-- An element multiplying an invertible fractional ideal of an order into itself lies in the
order. -/
theorem mem_order_of_mul_mem {K : Type} [Field K] [NumberField K]
    (O : TauCeti.GlobalNumberFields.NumberFieldOrder K) (I : O.invertibleProperFractionalIdeals)
    (x : K) (hx : ∀ y ∈ (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K),
      x * y ∈ (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K)) :
    ∃ x' : O.toSubalgebra, (x' : K) = x := by
  set J : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K := Units.val I
  set J' : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K := Units.val I⁻¹
  have hJJ : J * J' = 1 := Units.mul_inv I
  have hle : FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) x * J ≤ J := by
    rw [FractionalIdeal.mul_le]
    intro a ha b hb
    obtain ⟨z, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp ha
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ z (hx b hb)
  have hle' : FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) x ≤ 1 := by
    have h1 : FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) x * J * J' ≤
        J * J' := mul_le_mul' hle le_rfl
    simp only [mul_assoc, hJJ, mul_one] at h1
    exact h1
  obtain ⟨x', hx'⟩ := (FractionalIdeal.mem_one_iff _).mp
    (hle' (FractionalIdeal.mem_spanSingleton_self _ x))
  exact ⟨x', hx'⟩

/-- **Primitivity of a Heegner form**, from main's singular-modulus statement for its CM point. -/
theorem heegner_primitive {K : Type} [Field K] [NumberField K]
    (O : TauCeti.GlobalNumberFields.NumberFieldOrder K) (hk : Module.finrank ℚ K = 2)
    (hc : NumberField.IsTotallyComplex K) {N : ℕ} [NeZero N] {d A B C : ℤ}
    (hO : O.discr = d) (hd : d < 0) (hcop : IsCoprime d N) (h : IsHeegnerForm N d A B C) :
    Int.gcd (Int.gcd A B) C = 1 := by
  obtain ⟨hA, -, hdisc⟩ := isHeegnerForm_clauses h
  obtain ⟨κ, ω, -, hgen, -, hκω⟩ := CMField2.exists_heegner_generator O hk hc hO hd hdisc
  obtain ⟨I, -, hI, -⟩ :=
    CMField2.exists_heegner_singularModuli_in_embedding O hk hc κ hO hd hcop h
  set τ := cmPoint A B d
  set g : ℕ := Int.gcd (Int.gcd A B) C with hg
  have hgA : (g : ℤ) ∣ A := (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)
  have hgB : (g : ℤ) ∣ B := (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _)
  have hgC : (g : ℤ) ∣ C := Int.gcd_dvd_right _ _
  obtain ⟨a', ha'⟩ := hgA
  obtain ⟨b', hb'⟩ := hgB
  obtain ⟨c', hc'⟩ := hgC
  have hg0 : (g : ℂ) ≠ 0 := by
    have : g ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_mul] at ha'
      exact hA.ne' ha'
    exact_mod_cast this
  -- the lattice `⟨τ, 1⟩` is stable under `a' τ`
  have hroot := cmPoint_root hA hd hdisc
  have hroot' : (a' : ℂ) * (τ : ℂ) * τ = -(b' : ℂ) * τ - c' := by
    have h2 : (g : ℂ) * ((a' : ℂ) * (τ : ℂ) ^ 2 + b' * τ + c') = 0 := by
      have e1 : (A : ℂ) = g * a' := by exact_mod_cast ha'
      have e2 : (B : ℂ) = g * b' := by exact_mod_cast hb'
      have e3 : (C : ℂ) = g * c' := by exact_mod_cast hc'
      rw [e1, e2, e3] at hroot
      linear_combination hroot
    have h3 := (mul_eq_zero.mp h2).resolve_left hg0
    linear_combination h3
  have hstable : ∀ z ∈ (PeriodPair.ofTau τ).lattice,
      (a' : ℂ) * τ * z ∈ (PeriodPair.ofTau τ).lattice := by
    have hle : (PeriodPair.ofTau τ).lattice ≤
        (PeriodPair.ofTau τ).lattice.comap (LinearMap.mulLeft ℤ ((a' : ℂ) * τ)) := by
      rw [lattice_ofTau, Submodule.span_le]
      rintro x (rfl | rfl)
      · rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
        exact mem_span_pair_of_eq (-b') (-c') (by push_cast; linear_combination hroot')
      · rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
        exact mem_span_pair_of_eq a' 0 (by push_cast; ring)
    exact fun z hz => hle hz
  -- `a' τ = κ(ω / g)`
  have hAτ : (A : ℂ) * τ = κ ω := by
    rw [hκω]
    simp only [τ, CMField2.coe_cmPoint_of_neg hA hd]
    have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    field_simp
  have hω' : (a' : ℂ) * τ = κ (ω / g) := by
    rw [map_div₀, map_natCast, ← hAτ]
    have e1 : (A : ℂ) = g * a' := by exact_mod_cast ha'
    rw [e1]
    field_simp
  -- `ω / g` multiplies the ideal into itself
  set P := CMField2.idealPeriod O hk hc κ I
  have hPj : X0Model.analyticJ τ = P.jLattice := hI
  obtain ⟨ν, hν0, hν⟩ := lattice_homothetic_of_analyticJ_eq hPj
  have hlat := CMField2.idealPeriod_lattice O hk hc κ I
  have hmul : ∀ y ∈ (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K),
      ω / g * y ∈ (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) := by
    intro y hy
    have hκy : κ y ∈ (P.lattice : Set ℂ) := by
      rw [hlat]
      exact ⟨y, hy, rfl⟩
    rw [hν] at hκy
    obtain ⟨z, hz, hzy⟩ := hκy
    have hmem : κ (ω / g * y) ∈ (P.lattice : Set ℂ) := by
      rw [hν]
      refine ⟨(a' : ℂ) * τ * z, hstable z hz, ?_⟩
      simp only at hzy ⊢
      rw [map_mul, ← hω', ← hzy]
      ring
    rw [hlat] at hmem
    obtain ⟨y', hy', hy'eq⟩ := hmem
    rw [κ.injective hy'eq] at hy'
    exact hy'
  obtain ⟨x', hx'⟩ := mem_order_of_mul_mem O I (ω / g) hmul
  obtain ⟨u, v, huv⟩ := hgen x'
  -- compare imaginary parts
  have him : (κ ω).im ≠ 0 := by
    rw [hκω]
    have hsq : 0 < Real.sqrt (-(d : ℝ)) := Real.sqrt_pos.mpr (by
      have : (d : ℝ) < 0 := by exact_mod_cast hd
      linarith)
    simp [hsq.ne']
  have hIm := congrArg (fun y => (κ y).im) (hx'.symm.trans huv)
  simp only [map_div₀, map_natCast, map_add, map_intCast, map_mul] at hIm
  have hIm' : (κ ω).im / g = v * (κ ω).im := by
    rw [Complex.div_natCast_im] at hIm
    simpa using hIm
  have hv : (v : ℝ) * g = 1 := by
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 from fun h0 => hg0 (by simp [h0]))
    have h2 : (κ ω).im = v * g * (κ ω).im := by
      have h3 := congrArg (· * (g : ℝ)) hIm'
      rw [div_mul_cancel₀ _ hgR] at h3
      linear_combination h3
    have h4 : ((v : ℝ) * g - 1) * (κ ω).im = 0 := by linear_combination -h2
    have h5 := (mul_eq_zero.mp h4).resolve_right him
    linear_combination h5
  have hvZ : v * (g : ℤ) = 1 := by exact_mod_cast hv
  have := Int.eq_one_of_mul_eq_one_left (by positivity) hvZ
  exact_mod_cast this

end ZInQ.Manuscript.RC.CMBranch

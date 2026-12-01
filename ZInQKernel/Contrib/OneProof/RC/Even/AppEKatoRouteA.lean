import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoPeriodUniform
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoK3Final
import ZInQKernel.Contrib.OneProof.RC.Even.GaussSqrtCyc

/-!
# App E: the period comparison by Route A (core)

Kato's Theorem 6.6 at an auxiliary twist `h₀` of the same sign as `h`, with `L(E^{h₀}, 1) ≠ 0`,
read against the central normalization `L` and the `L_S` reading, gives the period comparison
`Ω_per(σ) = r · Ω^σ · (1 or i)` with `r ∈ ℚ^×`, `σ = sign h` (Route A).

* `routeA_exists_tmul`: a tensor in `X ⊗ Y` with `X` one-dimensional is `v ⊗ y`.
* `routeA_cycSigma_mul`, `routeA_cycSigma_surj`, `routeA_rat_of_fixed`: Galois descent in `ℚ(ζ_D)`.
* `routeA_isotypic`: `Σ_b χ(b) σ_b(y)` lies on the line `ℚ · s` of the square root `s` with character
  `χ` (`cycQuadChar`).
* `routeA_exists_iota`: an embedding `ℚ(ζ_D) → ℂ` with `ζ_D ↦ e^{2πi/D}`.
* `routeA_core`: from Kato 6.6 (combination form) and the period data at the sign of `χ`,
  `t · ι(s) · Ω_per(σ) = L_S(f, χ, 1) · s_F · b_ε` for some `t ∈ ℚ`.
* `routeA_period_of_twist`: with the `L_S` reading, an entire continuation `F` of `L(E^{h₀}, s)`
  with `F(1) ≠ 0` and the anchor of `L`, `Ω_per(σ) = r · Ω^σ · (1 or i)`, `r ∈ ℚ^×`.

Everything here is PROVED from the named inputs (Kato 6.6 as the node field, the `L_S` reading,
the anchor, and the period data of the node).
-/

noncomputable section

open scoped TensorProduct

namespace ZInQ.Manuscript.RC.Even.ExpStar.ZD

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16KatoTwist TensorProduct

/-! ## Linear algebra and Galois descent -/

/-- A tensor in `X ⊗ Y` with `X` one-dimensional, spanned by `v`, is `v ⊗ y` (PROVED). -/
theorem routeA_exists_tmul {X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y]
    [Module ℚ Y] {v : X} (hX : Module.finrank ℚ X = 1) (hv : v ≠ 0) (z : X ⊗[ℚ] Y) :
    ∃ y : Y, z = v ⊗ₜ[ℚ] y := by
  have hspan := (finrank_eq_one_iff_of_nonzero' v hv).mp hX
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨c, rfl⟩ := hspan x
    exact ⟨c • y, TensorProduct.smul_tmul c v y⟩
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨y₁, rfl⟩ := h₁
    obtain ⟨y₂, rfl⟩ := h₂
    exact ⟨y₁ + y₂, (TensorProduct.tmul_add v y₁ y₂).symm⟩

/-- `σ_{ab} = σ_a ∘ σ_b` (PROVED). -/
theorem routeA_cycSigma_mul (D : ℕ) [NeZero D] (a b : (ZMod D)ˣ) (y : CyclotomicField D ℚ) :
    cycSigma D (a * b) y = cycSigma D a (cycSigma D b y) := by
  simp [cycSigma, map_mul]

/-- Every automorphism of `ℚ(ζ_D)` is some `σ_b` (PROVED). -/
theorem routeA_cycSigma_surj (D : ℕ) [NeZero D]
    (φ : CyclotomicField D ℚ ≃ₐ[ℚ] CyclotomicField D ℚ) : ∃ b : (ZMod D)ˣ, cycSigma D b = φ := by
  have _inst : NeZero ((D : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne D⟩
  have _inst2 : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  exact ⟨IsCyclotomicExtension.autEquivPow (CyclotomicField D ℚ)
    (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne D))) φ,
    MulEquiv.symm_apply_apply _ φ⟩

/-- An element of `ℚ(ζ_D)` fixed by every `σ_b` is rational (PROVED). -/
theorem routeA_rat_of_fixed (D : ℕ) [NeZero D] {t : CyclotomicField D ℚ}
    (ht : ∀ b : (ZMod D)ˣ, cycSigma D b t = t) :
    ∃ q : ℚ, t = algebraMap ℚ (CyclotomicField D ℚ) q := by
  have _inst : NeZero ((D : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne D⟩
  have _inst2 : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  have _inst3 : IsGalois ℚ (CyclotomicField D ℚ) := IsCyclotomicExtension.isGalois {D} ℚ _
  have _inst4 : FiniteDimensional ℚ (CyclotomicField D ℚ) :=
    IsCyclotomicExtension.finiteDimensional {D} ℚ _
  have hmem : t ∈ IntermediateField.fixedField
      (⊤ : Subgroup (CyclotomicField D ℚ ≃ₐ[ℚ] CyclotomicField D ℚ)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro φ _
    obtain ⟨b, rfl⟩ := routeA_cycSigma_surj D φ
    exact ht b
  rw [← IntermediateField.fixingSubgroup_bot, IsGalois.fixedField_fixingSubgroup] at hmem
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  exact ⟨q, hq.symm⟩

/-- The values of `cycQuadChar` square to `1` (PROVED). -/
theorem routeA_cycQuadChar_mul_self {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0)
    {q : ℚ} (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) (b : (ZMod D)ˣ) :
    ((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) * ((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) = 1 := by
  classical
  unfold cycQuadChar
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs <;> norm_num

/-- **The `χ`-isotypic line** (PROVED): `Σ_b χ(b) σ_b(y) ∈ ℚ · s` for the quadratic character `χ` of a
square root `s` of a rational number. -/
theorem routeA_isotypic (D : ℕ) [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0) {q₀ : ℚ}
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q₀) (y : CyclotomicField D ℚ) :
    ∃ t : ℚ, ∑ b : (ZMod D)ˣ, algebraMap ℚ (CyclotomicField D ℚ)
        ((cycQuadChar D s hs q₀ hs2 b : ℚˣ) : ℚ) * cycSigma D b y =
      algebraMap ℚ (CyclotomicField D ℚ) t * s := by
  classical
  set χK := cycQuadChar D s hs q₀ hs2 with hχK
  set A := algebraMap ℚ (CyclotomicField D ℚ) with hA
  set g := ∑ b : (ZMod D)ˣ, A ((χK b : ℚˣ) : ℚ) * cycSigma D b y with hg
  have hinv : ∀ a : (ZMod D)ˣ, ((χK a⁻¹ : ℚˣ) : ℚ) = ((χK a : ℚˣ) : ℚ) := by
    intro a
    have h1 : ((χK a⁻¹ : ℚˣ) : ℚ) * ((χK a : ℚˣ) : ℚ) = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    have h2 := routeA_cycQuadChar_mul_self hs hs2 a
    have h3 : ((χK a : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
    have h4 : ((χK a⁻¹ : ℚˣ) : ℚ) * ((χK a : ℚˣ) : ℚ) =
        ((χK a : ℚˣ) : ℚ) * ((χK a : ℚˣ) : ℚ) := by rw [h1, h2]
    exact mul_right_cancel₀ h3 h4
  have hga : ∀ a : (ZMod D)ˣ, cycSigma D a g = A ((χK a : ℚˣ) : ℚ) * g := by
    intro a
    have h1 : cycSigma D a g = ∑ b : (ZMod D)ˣ, A ((χK b : ℚˣ) : ℚ) * cycSigma D (a * b) y := by
      rw [hg, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, AlgEquiv.commutes, routeA_cycSigma_mul]
    have h2 : ∑ b : (ZMod D)ˣ, A ((χK b : ℚˣ) : ℚ) * cycSigma D (a * b) y =
        ∑ c : (ZMod D)ˣ, A ((χK (a⁻¹ * c) : ℚˣ) : ℚ) * cycSigma D c y := by
      rw [← Equiv.sum_comp (Equiv.mulLeft a)
        (fun c => A ((χK (a⁻¹ * c) : ℚˣ) : ℚ) * cycSigma D c y)]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
    have h3 : ∑ c : (ZMod D)ˣ, A ((χK (a⁻¹ * c) : ℚˣ) : ℚ) * cycSigma D c y =
        A ((χK a : ℚˣ) : ℚ) * g := by
      rw [hg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, Units.val_mul, hinv a, map_mul, mul_assoc]
    rw [h1, h2, h3]
  have hneg : -s ≠ s := by
    intro h
    apply hs
    have : (2 : CyclotomicField D ℚ) * s = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h2 | h2
    · exact absurd h2 two_ne_zero
    · exact h2
  have hsa : ∀ a : (ZMod D)ˣ, cycSigma D a s = A ((χK a : ℚˣ) : ℚ) * s := by
    intro a
    rcases cycSigma_sqrt_eq_or a hs2 with h1 | h1
    · have hv : ((χK a : ℚˣ) : ℚ) = 1 := by
        simp only [hχK, cycQuadChar, MonoidHom.coe_mk, OneHom.coe_mk, h1, ite_true, Units.val_one]
      rw [hv, map_one, one_mul, h1]
    · have hv : ((χK a : ℚˣ) : ℚ) = -1 := by
        simp only [hχK, cycQuadChar, MonoidHom.coe_mk, OneHom.coe_mk, h1, hneg, ite_false,
          Units.val_neg, Units.val_one]
      rw [hv, map_neg, map_one, neg_one_mul, h1]
  have hfix : ∀ a : (ZMod D)ˣ, cycSigma D a (g / s) = g / s := by
    intro a
    rw [map_div₀, hga a, hsa a]
    have h0 : A ((χK a : ℚˣ) : ℚ) ≠ 0 := by
      rw [hA, map_ne_zero_iff _ (algebraMap ℚ (CyclotomicField D ℚ)).injective]
      exact Units.ne_zero _
    exact mul_div_mul_left g s h0
  obtain ⟨t, ht⟩ := routeA_rat_of_fixed D hfix
  refine ⟨t, ?_⟩
  rw [← ht, div_mul_cancel₀ g hs]

/-- **An embedding `ι : ℚ(ζ_D) → ℂ` with `ι(ζ_D) = e^{2πi/D}`** (PROVED). -/
theorem routeA_exists_iota (D : ℕ) [NeZero D] :
    ∃ ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ,
      ι (cycZeta D) = Complex.exp (2 * Real.pi * Complex.I / D) := by
  have _inst : NeZero ((D : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne D⟩
  have _inst2 : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  have _inst3 : NeZero ((D : ℕ) : ℂ) := ⟨by exact_mod_cast NeZero.ne D⟩
  have hζ : IsPrimitiveRoot (cycZeta D) D :=
    IsCyclotomicExtension.zeta_spec D ℚ (CyclotomicField D ℚ)
  let pb := hζ.powerBasis ℚ
  have hroot : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / D))
      (minpoly ℚ pb.gen) = 0 := by
    have hgen : pb.gen = cycZeta D := IsPrimitiveRoot.powerBasis_gen ℚ hζ
    rw [hgen, ← Polynomial.cyclotomic_eq_minpoly_rat hζ (Nat.pos_of_ne_zero (NeZero.ne D)),
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact Polynomial.isRoot_cyclotomic_iff.mpr (Complex.isPrimitiveRoot_exp D (NeZero.ne D))
  refine ⟨pb.lift _ hroot, ?_⟩
  have h := pb.lift_gen _ hroot
  rwa [IsPrimitiveRoot.powerBasis_gen ℚ hζ] at h

/-! ## The core identity -/

section Core

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **Route A, core identity** (PROVED from Kato 6.6 for the combination `ξ`, `dim S(f) = 1` and the
period data at the sign of `χ`): `t · ι(s) · Ω_per(σ) = L_S(f, χ, 1) · s_F · b_ε` for some `t ∈ ℚ`,
`χ` the quadratic character of `s`. -/
theorem routeA_core (Z : KatoZetaData W M) (hDR : KatoDeRhamFacts Z) (h66 : KatoThm6_6 Z)
    (D : ℕ) [NeZero D] (c d : ℤ) (S : Finset ℕ)
    (hS : SideS W D S) (hcdS : Disjoint (c * d).natAbs.primeFactors S)
    (hdN : Int.gcd d W.N = 1) (hcN : c ≡ 1 [ZMOD W.N]) (hdN' : d ≡ 1 [ZMOD W.N])
    {s : CyclotomicField D ℚ} (hs : s ≠ 0) {q₀ : ℚ}
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q₀)
    (ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ)
    (hι : ι (cycZeta D) = Complex.exp (2 * Real.pi * Complex.I / D))
    (σ : Bool) (bε : ℚ)
    (hper : pmPart Z (cycQuadDirichlet D s hs q₀ hs2 (-1)) (Z.perf Z.f₀) =
      Z.Ωper σ • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (hδ : pmPart Z (cycQuadDirichlet D s hs q₀ hs2 (-1)) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) =
      (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB σ))
    (heB : Z.eB σ ≠ 0) (sF : ℚ)
    (hsF : ((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (cycQuadDirichlet D s hs q₀ hs2 (c : ZMod D))) *
      ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (cycQuadDirichlet D s hs q₀ hs2 (d : ZMod D))) =
        (sF : ℂ)) :
    ∃ t : ℚ, (t : ℂ) * ι s * Z.Ωper σ =
      Z.LS S D (cycQuadDirichlet D s hs q₀ hs2) * (sF : ℂ) * (bε : ℂ) := by
  obtain ⟨y, hy⟩ := routeA_exists_tmul hDR.1 hDR.2.1 (zdRXiZD Z D c d S)
  obtain ⟨t, ht⟩ := routeA_isotypic D hs hs2 y
  refine ⟨t, ?_⟩
  have hχb : ∀ b : (ZMod D)ˣ, cycQuadDirichlet D s hs q₀ hs2 b =
      (((cycQuadChar D s hs q₀ hs2 b : ℚˣ) : ℚ) : ℂ) := cycQuadDirichlet_apply hs hs2
  set χ := cycQuadDirichlet D s hs q₀ hs2 with hχ
  have h66' := katoThm6_6_xiZD Z h66 χ ι hι hS hcdS hdN hcN hdN'
  have hterm : ∀ b : (ZMod D)ˣ, χ b • pmPart Z (χ (-1))
      (perC Z D ι (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap (zdRXiZD Z D c d S))) =
      pmPart Z (χ (-1)) (perC Z D ι (Z.f₀ ⊗ₜ[ℚ] (algebraMap ℚ (CyclotomicField D ℚ)
        ((cycQuadChar D s hs q₀ hs2 b : ℚˣ) : ℚ) * cycSigma D b y))) := by
    intro b
    rw [hy, LinearMap.lTensor_tmul, AlgEquiv.toLinearMap_apply, perC_tmul, perC_tmul, map_mul,
      AlgHom.commutes, eq_ratCast (algebraMap ℚ ℂ), hχb b]
    simp only [map_smul, smul_smul]
  have hLHS : ∑ b : (ZMod D)ˣ, χ b • pmPart Z (χ (-1))
      (perC Z D ι (LinearMap.lTensor Z.Sf (cycSigma D b).toLinearMap (zdRXiZD Z D c d S))) =
      pmPart Z (χ (-1)) (perC Z D ι (Z.f₀ ⊗ₜ[ℚ] (algebraMap ℚ (CyclotomicField D ℚ) t * s))) := by
    rw [Finset.sum_congr rfl fun b _ => hterm b, ← ht, TensorProduct.tmul_sum, map_sum, map_sum]
  have hβq : perC Z D ι (Z.f₀ ⊗ₜ[ℚ] (algebraMap ℚ (CyclotomicField D ℚ) t * s)) =
      ((t : ℂ) * ι s) • Z.perf Z.f₀ := by
    rw [perC_tmul, map_mul, AlgHom.commutes, eq_ratCast (algebraMap ℚ ℂ)]
  rw [hLHS, hβq, map_smul, hper, hsF, hδ] at h66'
  rw [smul_smul, smul_smul, smul_smul] at h66'
  have hsc := smul_left_injective ℂ (one_tmul_ne_zero heB) h66'
  linear_combination hsc

end Core

/-! ## Arithmetic side conditions -/

/-- `c ≡ 1 mod N` makes `c` prime to `N` (PROVED). -/
theorem routeA_gcd_of_modEq_one {c : ℤ} {N : ℕ} (h : c ≡ 1 [ZMOD N]) : Int.gcd c N = 1 := by
  obtain ⟨k, hk⟩ := Int.ModEq.dvd h
  exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, k, by linarith⟩

/-- **`prime(cd)` misses `prime(2 · 4|h₀| · N)`** (PROVED from `(cd, 6) = 1`, `(d, N) = 1`,
`c ≡ 1 mod N` and `(cd, h₀) = 1`). -/
theorem routeA_disjoint {c d N : ℕ} {h₀ : ℤ}
    (hcd6 : Int.gcd ((c : ℤ) * (d : ℤ)) 6 = 1) (hdN : Int.gcd (d : ℤ) N = 1)
    (hcN : (c : ℤ) ≡ 1 [ZMOD N]) (hcop : Nat.Coprime (c * d) h₀.natAbs) :
    Disjoint ((c : ℤ) * (d : ℤ)).natAbs.primeFactors (2 * (4 * h₀.natAbs) * N).primeFactors := by
  have hnat : ((c : ℤ) * (d : ℤ)).natAbs = c * d := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  rw [hnat]
  apply Nat.Coprime.disjoint_primeFactors
  have h6 : Nat.Coprime (c * d) 6 := by
    have h := hcd6
    rw [Int.gcd_eq_natAbs, hnat] at h
    exact h
  have h2 : Nat.Coprime (c * d) 2 := Nat.Coprime.coprime_dvd_right (by norm_num) h6
  have h4 : Nat.Coprime (c * d) 4 := by
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this]
    exact Nat.Coprime.pow_right 2 h2
  have hcN' : Nat.Coprime c N := by
    have h := routeA_gcd_of_modEq_one hcN
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_natCast] at h
    exact h
  have hdN'' : Nat.Coprime d N := by
    have h := hdN
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_natCast] at h
    exact h
  exact Nat.Coprime.mul_right (Nat.Coprime.mul_right h2 (Nat.Coprime.mul_right h4 hcop))
    (Nat.coprime_mul_iff_left.mpr ⟨hcN', hdN''⟩)

/-- `ℓ h₀` is squarefree for coprime squarefree `ℓ`, `h₀` (PROVED). -/
theorem routeA_squarefree_mul {ℓ : ℕ} (hℓ : Squarefree ℓ) {h₀ : ℤ} (hsq : Squarefree h₀)
    (hcop : Nat.Coprime ℓ h₀.natAbs) : Squarefree ((ℓ : ℤ) * h₀) := by
  rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.squarefree_mul hcop).mpr ⟨hℓ, Int.squarefree_natAbs.mpr hsq⟩

/-- One smoothing factor `n² − n q`, `q = ±1`, `n ≠ 0`, `n² ≠ 1`, is nonzero (PROVED). -/
theorem routeA_smooth_ne {n q : ℚ} (hq : q = 1 ∨ q = -1) (hn0 : n ≠ 0) (hn2 : n ^ 2 ≠ 1) :
    n ^ 2 - n * q ≠ 0 := by
  have hnq : n ≠ q := by
    rintro rfl
    rcases hq with h | h <;> rw [h] at hn2 <;> norm_num at hn2
  have : n ^ 2 - n * q = n * (n - q) := by ring
  rw [this]
  exact mul_ne_zero hn0 (sub_ne_zero.mpr hnq)

/-- **The smoothing factor at `χ = χ_s`** (PROVED): `(c² − c χ̄(c))(d² − d χ̄(d)) = s_F ∈ ℚ^×` for `c`, `d`
prime to `D` with `c² ≠ 1 ≠ d²`. -/
theorem routeA_smoothing {D : ℕ} [NeZero D] {s : CyclotomicField D ℚ} (hs : s ≠ 0) {q : ℚ}
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q) {c d : ℕ}
    (hcD : Nat.Coprime c D) (hdD : Nat.Coprime d D) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hc2 : (c : ℤ) ^ 2 ≠ 1) (hd2 : (d : ℤ) ^ 2 ≠ 1) :
    ∃ sF : ℚ, sF ≠ 0 ∧
      ((((c : ℤ)) : ℂ) ^ 2 - (((c : ℤ)) : ℂ) *
          starRingEnd ℂ (cycQuadDirichlet D s hs q hs2 (((c : ℤ)) : ZMod D))) *
        ((((d : ℤ)) : ℂ) ^ 2 - (((d : ℤ)) : ℂ) *
          starRingEnd ℂ (cycQuadDirichlet D s hs q hs2 (((d : ℤ)) : ZMod D))) = (sF : ℂ) := by
  set qc := ((cycQuadChar D s hs q hs2 (ZMod.unitOfCoprime c hcD) : ℚˣ) : ℚ) with hqc
  set qd := ((cycQuadChar D s hs q hs2 (ZMod.unitOfCoprime d hdD) : ℚˣ) : ℚ) with hqd
  have hχc : cycQuadDirichlet D s hs q hs2 (((c : ℤ)) : ZMod D) = (qc : ℂ) := by
    have h1 : (((c : ℤ)) : ZMod D) = ((ZMod.unitOfCoprime c hcD : (ZMod D)ˣ) : ZMod D) := by
      rw [ZMod.coe_unitOfCoprime, Int.cast_natCast]
    rw [h1]
    exact cycQuadDirichlet_apply hs hs2 _
  have hχd : cycQuadDirichlet D s hs q hs2 (((d : ℤ)) : ZMod D) = (qd : ℂ) := by
    have h1 : (((d : ℤ)) : ZMod D) = ((ZMod.unitOfCoprime d hdD : (ZMod D)ˣ) : ZMod D) := by
      rw [ZMod.coe_unitOfCoprime, Int.cast_natCast]
    rw [h1]
    exact cycQuadDirichlet_apply hs hs2 _
  refine ⟨((((c : ℤ) : ℚ)) ^ 2 - ((c : ℤ) : ℚ) * qc) * ((((d : ℤ) : ℚ)) ^ 2 - ((d : ℤ) : ℚ) * qd),
    ?_, smoothing_eq_rat _ (c : ℤ) (d : ℤ) qc qd hχc hχd⟩
  have hc2' : (((c : ℤ) : ℚ)) ^ 2 ≠ 1 := by
    intro h; apply hc2; exact_mod_cast h
  have hd2' : (((d : ℤ) : ℚ)) ^ 2 ≠ 1 := by
    intro h; apply hd2; exact_mod_cast h
  exact mul_ne_zero
    (routeA_smooth_ne (cycQuadChar_val hs hs2 _) (by exact_mod_cast hc0) hc2')
    (routeA_smooth_ne (cycQuadChar_val hs hs2 _) (by exact_mod_cast hd0) hd2')

/-! ## Route A at an auxiliary twist -/

/-- **Route A** (PROVED from the named inputs): Kato 6.6 at an auxiliary twist `h₀` of the sign of `h`
(odd, squarefree, prime to `cd` and `ℓ`), whose `L`-series has an entire continuation `F` with
`F(1) ≠ 0`, read through the `L_S` reading and the anchor of `L`, gives
`Ω_per(sign h) = r · Ω^{sign h} · (1 or i)` with `r ∈ ℚ^×`. The period data `hper`, `hδ`, `heB` are
those of the node at the sign of `h`. -/
theorem routeA_period_of_twist {ℓ : ℕ} (hAdm : Adm ℓ) [(Ecurve ℓ).IsElliptic]
    {W : KatoNewformRep (Ecurve ℓ)} (hLev : KatoLevelBCDT W) {M : ℕ} [NeZero M]
    (Z : KatoZetaData W M) (hDR2 : KatoDeRhamFacts2 Z) (h66 : KatoThm6_6 Z)
    (hread : ∀ (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D),
      KatoLS.KatoLSReading Z (2 * D * W.N).primeFactors D χ)
    (L : CentralNormalization (Ecurve ℓ))
    (c d : ℕ) (hcd6 : Int.gcd ((c : ℤ) * (d : ℤ)) 6 = 1) (hdN : Int.gcd (d : ℤ) W.N = 1)
    (hcN : (c : ℤ) ≡ 1 [ZMOD W.N]) (hdN' : (d : ℤ) ≡ 1 [ZMOD W.N])
    (hc2 : (c : ℤ) ^ 2 ≠ 1) (hd2 : (d : ℤ) ^ 2 ≠ 1)
    (h : ℤ) (bε : ℚ) (hbε : bε ≠ 0)
    (hper : pmPart Z (if 0 < h then 1 else -1) (Z.perf Z.f₀) =
      Z.Ωper (decide (0 < h)) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))))
    (hδ : pmPart Z (if 0 < h then 1 else -1) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) =
      (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))))
    (heB : Z.eB (decide (0 < h)) ≠ 0)
    (h₀ : ℤ) (hsgn : 0 < h₀ ↔ 0 < h) (hodd : Odd h₀) (hsq : Squarefree h₀)
    (hcop : Nat.Coprime (c * d) h₀.natAbs) (hℓcop : Nat.Coprime ℓ h₀.natAbs)
    (F : ℂ → ℂ) (hF : IsLContinuation (qtwist (Ecurve ℓ) (h₀ : ℚ)) F) (hF1 : F 1 ≠ 0) :
    ∃ r : ℚ, r ≠ 0 ∧ Z.Ωper (decide (0 < h)) =
      (r : ℂ) * (((if 0 < h then L.Ωp else L.Ωm : ℝ)) : ℂ) * (if 0 < h then 1 else Complex.I) := by
  classical
  have hh₀ : h₀ ≠ 0 := hsq.ne_zero
  have hD0 : 4 * h₀.natAbs ≠ 0 := mul_ne_zero four_ne_zero (Int.natAbs_ne_zero.mpr hh₀)
  have : NeZero (4 * h₀.natAbs) := ⟨hD0⟩
  obtain ⟨s, hs, hs2⟩ := gaussSqrt_exists_cyclotomicField hodd hsq
  obtain ⟨ι, hι⟩ := routeA_exists_iota (4 * h₀.natAbs)
  have hN0 : W.N ≠ 0 := KatoLS.level_ne_zero hAdm hLev
  have hWD : 2 * (4 * h₀.natAbs) * W.N ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hD0) hN0
  have hSide : SideS W (4 * h₀.natAbs) (2 * (4 * h₀.natAbs) * W.N).primeFactors :=
    ⟨⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨4 * h₀.natAbs * W.N, by ring⟩, hWD⟩⟩,
      fun _ hq => Nat.prime_of_mem_primeFactors hq, Nat.primeFactors_mono ⟨2, by ring⟩ hWD⟩
  have hcdS := routeA_disjoint hcd6 hdN hcN hcop
  have hsign : cycQuadDirichlet (4 * h₀.natAbs) s hs ((h₀ : ℤ) : ℚ) hs2 (-1) =
      if 0 < h₀ then 1 else -1 := ZD.katoSignLink_cycQuad ι hs hh₀ hs2
  have hif : (if 0 < h₀ then (1 : ℂ) else -1) = if 0 < h then 1 else -1 := by
    by_cases h1 : 0 < h₀
    · rw [ite_eq_left h1, ite_eq_left (hsgn.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hsgn.mpr h2))]
  have hper' := hper
  rw [← hif, ← hsign] at hper'
  have hδ' := hδ
  rw [← hif, ← hsign] at hδ'
  -- `c`, `d` are prime to `D = 4|h₀|`
  have hcdD : Nat.Coprime (c * d) (4 * h₀.natAbs) := by
    have h6 : Nat.Coprime (c * d) 6 := by
      have h' := hcd6
      rw [Int.gcd_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h'
      exact h'
    have h2 : Nat.Coprime (c * d) 2 := Nat.Coprime.coprime_dvd_right (by norm_num) h6
    have h4 : Nat.Coprime (c * d) 4 := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this]
      exact Nat.Coprime.pow_right 2 h2
    exact Nat.Coprime.mul_right h4 hcop
  have hcD : Nat.Coprime c (4 * h₀.natAbs) := Nat.Coprime.coprime_mul_right hcdD
  have hdD : Nat.Coprime d (4 * h₀.natAbs) := Nat.Coprime.coprime_mul_left hcdD
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hcd6
  have hd0 : d ≠ 0 := by
    rintro rfl
    norm_num at hcd6
  obtain ⟨sF, hsF0, hsF⟩ := routeA_smoothing hs hs2 hcD hdD hc0 hd0 hc2 hd2
  obtain ⟨t, ht⟩ := routeA_core Z (katoDeRhamFacts_of_printed Z hDR2) h66 (4 * h₀.natAbs)
    (c : ℤ) (d : ℤ) _ hSide hcdS hdN hcN hdN' hs hs2 ι hι _ bε hper' hδ' heB sF hsF
  have hcsq : Squarefree ((ℓ : ℤ) * h₀) := routeA_squarefree_mul hAdm.2.1 hsq hℓcop
  have hLfun := KatoLS.katoLFunIdentitySq_of_reading hAdm hLev Z hodd hsq s hs hs2 hF hcsq
    one_ne_zero (by ring) (hread (4 * h₀.natAbs) _)
  unfold KatoLFunIdentitySq KatoLFunIdentity at hLfun
  rw [hLfun] at ht
  set e := eulerAtS (twistModel ((ℓ : ℤ) * h₀)) (2 * (4 * h₀.natAbs) * W.N).primeFactors with he
  have he0 : 0 < e :=
    eulerAtS_twistModel_pos _ _ fun _ hq => Nat.prime_of_mem_primeFactors hq
  set Ls : ℚ := L.Lstar h₀ with hLs
  set Ω : ℝ := if 0 < h then L.Ωp else L.Ωm with hΩdef
  have hΩpos : 0 < Ω := by
    rw [hΩdef]
    split_ifs
    · exact L.Ωp_pos
    · exact L.Ωm_pos
  have hΩ0 : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩpos.ne'
  have hanc : ((Ls : ℚ) : ℂ) = (Real.sqrt |(h₀ : ℝ)| : ℂ) * F 1 / (Ω : ℂ) := by
    rw [← Complex.ofReal_ratCast, L.anchor h₀ hh₀ F hF, hΩdef]
    by_cases h1 : 0 < h₀
    · rw [ite_eq_left h1, ite_eq_left (hsgn.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hsgn.mpr h2))]
  set sq : ℂ := (Real.sqrt |(h₀ : ℝ)| : ℂ) with hsqdef
  have hsq0 : sq ≠ 0 := by
    have : 0 < Real.sqrt |(h₀ : ℝ)| :=
      Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast hh₀))
    rw [hsqdef]
    exact_mod_cast this.ne'
  have hsq2 : sq ^ 2 = ((|(h₀ : ℝ)| : ℝ) : ℂ) := by
    rw [hsqdef, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]
  have hι2 : (ι s) ^ 2 = (h₀ : ℂ) := by
    rw [← map_pow, hs2, AlgHom.commutes]
    simp
  have hLsF : (Ls : ℂ) * (Ω : ℂ) = sq * F 1 := by
    rw [hanc]
    field_simp
  have hK0 : ((e * sF * bε : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero he0.ne' hsF0) hbε
  have hmain : (sq * ι s) * (t : ℂ) * Z.Ωper (decide (0 < h)) =
      (Ls : ℂ) * (Ω : ℂ) * ((e * sF * bε : ℚ) : ℂ) := by
    rw [hLsF]
    push_cast
    linear_combination sq * ht
  have hLs0 : (Ls : ℂ) ≠ 0 := by
    rw [hanc]
    exact div_ne_zero (mul_ne_zero hsq0 hF1) hΩ0
  have hRHS0 : (Ls : ℂ) * (Ω : ℂ) * ((e * sF * bε : ℚ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hLs0 hΩ0) hK0
  have ht0 : (t : ℂ) ≠ 0 := by
    intro h0
    apply hRHS0
    rw [← hmain, h0, mul_zero, zero_mul]
  have ht0' : t ≠ 0 := by exact_mod_cast ht0
  have hLs0' : Ls ≠ 0 := by exact_mod_cast hLs0
  have hh0c : (h₀ : ℂ) ≠ 0 := by exact_mod_cast hh₀
  by_cases hpos : 0 < h
  · have hpos0 : 0 < h₀ := hsgn.mpr hpos
    have habs : |(h₀ : ℝ)| = (h₀ : ℝ) := abs_of_pos (by exact_mod_cast hpos0)
    have hw2 : (sq * ι s) ^ 2 = (h₀ : ℂ) ^ 2 := by
      rw [mul_pow, hsq2, hι2, habs]
      push_cast
      ring
    have hw : sq * ι s = (h₀ : ℂ) ∨ sq * ι s = -(h₀ : ℂ) := by
      have h0 : (sq * ι s - h₀) * (sq * ι s + h₀) = 0 := by linear_combination hw2
      rcases mul_eq_zero.mp h0 with h1 | h1
      · left
        linear_combination h1
      · right
        linear_combination h1
    rw [ite_eq_left hpos]
    rcases hw with hw | hw
    · refine ⟨Ls * (e * sF * bε) / (t * h₀), ?_, ?_⟩
      · exact div_ne_zero (mul_ne_zero hLs0' (mul_ne_zero (mul_ne_zero he0.ne' hsF0) hbε))
          (mul_ne_zero ht0' (by exact_mod_cast hh₀))
      · rw [hw] at hmain
        apply mul_left_cancel₀ (mul_ne_zero hh0c ht0)
        rw [hmain]
        push_cast
        field_simp
    · refine ⟨-(Ls * (e * sF * bε) / (t * h₀)), ?_, ?_⟩
      · exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hLs0'
          (mul_ne_zero (mul_ne_zero he0.ne' hsF0) hbε)) (mul_ne_zero ht0' (by exact_mod_cast hh₀)))
      · rw [hw] at hmain
        apply mul_left_cancel₀ (mul_ne_zero hh0c ht0)
        have hm' : (h₀ : ℂ) * t * Z.Ωper (decide (0 < h)) =
            -((Ls : ℂ) * (Ω : ℂ) * ((e * sF * bε : ℚ) : ℂ)) := by linear_combination -hmain
        rw [hm']
        push_cast
        field_simp
  · have hneg0 : h₀ < 0 := lt_of_le_of_ne (not_lt.mp (fun h1 => hpos (hsgn.mp h1))) hh₀
    have habs : |(h₀ : ℝ)| = -(h₀ : ℝ) := abs_of_neg (by exact_mod_cast hneg0)
    have hw2 : (sq * ι s) ^ 2 = (Complex.I * h₀) ^ 2 := by
      rw [mul_pow, hsq2, hι2, habs, mul_pow, Complex.I_sq]
      push_cast
      ring
    have hw : sq * ι s = Complex.I * h₀ ∨ sq * ι s = -(Complex.I * h₀) := by
      have h0 : (sq * ι s - Complex.I * h₀) * (sq * ι s + Complex.I * h₀) = 0 := by
        linear_combination hw2
      rcases mul_eq_zero.mp h0 with h1 | h1
      · left
        linear_combination h1
      · right
        linear_combination h1
    rw [ite_eq_right hpos]
    have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
    rcases hw with hw | hw
    · refine ⟨-(Ls * (e * sF * bε) / (t * h₀)), ?_, ?_⟩
      · exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hLs0'
          (mul_ne_zero (mul_ne_zero he0.ne' hsF0) hbε)) (mul_ne_zero ht0' (by exact_mod_cast hh₀)))
      · rw [hw] at hmain
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hI0 hh0c) ht0)
        rw [hmain]
        push_cast
        field_simp
        linear_combination Complex.I_sq
    · refine ⟨Ls * (e * sF * bε) / (t * h₀), ?_, ?_⟩
      · exact div_ne_zero (mul_ne_zero hLs0' (mul_ne_zero (mul_ne_zero he0.ne' hsF0) hbε))
          (mul_ne_zero ht0' (by exact_mod_cast hh₀))
      · rw [hw] at hmain
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hI0 hh0c) ht0)
        have hm' : Complex.I * (h₀ : ℂ) * t * Z.Ωper (decide (0 < h)) =
            -((Ls : ℂ) * (Ω : ℂ) * ((e * sF * bε : ℚ) : ℂ)) := by linear_combination -hmain
        rw [hm']
        push_cast
        field_simp
        linear_combination -Complex.I_sq

end ZInQ.Manuscript.RC.Even.ExpStar.ZD

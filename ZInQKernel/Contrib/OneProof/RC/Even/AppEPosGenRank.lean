import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterIntegral
import ZInQKernel.Contrib.OneProof.RC.Even.AppEGroupRingLocal
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterLamGroup

/-!
# Theorem 5.3, Lane RC11-even: generic rank from Smith growth (Appendix E, step E8)

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E (tex 7490–7506): the scalar reduction of the
finite free model is a bounded finite free `𝔽₂[[t]]`-complex, its finite cyclotomic specializations
are its quotients by `t^{2^n}`, "torsion disks and their Tor terms contribute bounded dimensions,
while a free cohomology generator contributes `2^n`"; over the local ring `B = 𝒪[G]`, whose residue
field is `𝔽₂((t))`, a minimal model has zero residual differential.

This file proves the algebra of that step for a two-term complex given by a matrix `D`
(degrees `1 → 2`).

* **Part A** (any field `k`). `cokerT D N` and `kerT D N` are the cokernel and kernel of `D mod t^N`
  as `k`-vector spaces.
  - `le_finrank_cokerT_of_not_surjective`: if `D` is not onto over `k((t))`, a left-kernel vector
    `u` with `u j₀ = 1` makes `t ↦ [t e_{j₀}]` injective from `k[[t]]/(t^N)` into the cokernel
    (dually, `u` maps the cokernel onto `k[[t]]/(t^N)`), so its dimension is at least `N`.
  - `surjective_of_finrank_cokerT_bounded`: bounded cokernels force `D` onto over `k((t))`.
  - `finrank_kerT_add`: `dim ker + n₂ N = n₁ N + dim coker`.
  - `eq_add_of_growth`: kernel growth `c · 2^n + O(1)` gives `n₁ = c + n₂`.
* **Part B** (Nakayama). `surjective_of_surjective_residue`: over a local ring, a matrix that is
  onto over the residue field is onto.
* **Part C** (the residue map of `𝒪₀[G]`). `lamTwoGroupResidue`: augmentation, then reduction
  modulo `2` on `𝒪₀ = Λ_{(2)}`, into `𝔽₂((t))`. Its kernel is the maximal ideal
  (`ker_lamTwoGroupResidue`); on `Λ[G]` it is augmentation, reduction modulo `2` and the
  fraction-field embedding (`lamTwoGroupResidue_comp`).
* **Part D** (consumer forms). `surjective_lamTwo_of_residual`, `surjective_lamTwo_of_bounded`.

Everything here is PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.Outer

/-! ## Part A: Smith growth over `k[[t]]` -/

section SmithGrowth

/-- The truncation `k[[t]]/(t^N)`, a `k`-algebra. -/
abbrev truncRing (k : Type*) [Field k] (N : ℕ) : Type _ :=
  PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ N}

variable {k : Type*} [Field k] {n₁ n₂ : ℕ}

/-- The matrix `D mod t^N`. -/
def truncMat (D : Matrix (Fin n₂) (Fin n₁) (PowerSeries k)) (N : ℕ) :
    Matrix (Fin n₂) (Fin n₁) (truncRing k N) :=
  D.map (Ideal.Quotient.mk _)

/-- The cokernel of `D mod t^N`, a `k`-vector space. -/
abbrev cokerT (D : Matrix (Fin n₂) (Fin n₁) (PowerSeries k)) (N : ℕ) : Type _ :=
  (Fin n₂ → truncRing k N) ⧸ LinearMap.range ((truncMat D N).mulVecLin.restrictScalars k)

/-- The kernel of `D mod t^N`, a `k`-vector space. -/
abbrev kerT (D : Matrix (Fin n₂) (Fin n₁) (PowerSeries k)) (N : ℕ) :
    Submodule k (Fin n₁ → truncRing k N) :=
  LinearMap.ker ((truncMat D N).mulVecLin.restrictScalars k)

variable (k) in
/-- The first `N` coefficients, `k[[t]] → k^N`. -/
def truncCoeffs (N : ℕ) : PowerSeries k →ₗ[k] (Fin N → k) :=
  LinearMap.pi fun i => PowerSeries.coeff (i : ℕ)

/-- Every `N`-tuple is the start of a power series. -/
theorem truncCoeffs_surjective (N : ℕ) : Function.Surjective (truncCoeffs k N) := by
  intro f
  refine ⟨PowerSeries.mk fun n => if h : n < N then f ⟨n, h⟩ else 0, funext fun i => ?_⟩
  simp [truncCoeffs, PowerSeries.coeff_mk, i.2]

/-- `f ∈ (t^N)` exactly when its first `N` coefficients vanish. -/
theorem ker_mkₐ_eq_ker_truncCoeffs (N : ℕ) :
    LinearMap.ker
        (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : PowerSeries k) ^ N})).toLinearMap =
      LinearMap.ker (truncCoeffs k N) := by
  ext φ
  rw [LinearMap.mem_ker, LinearMap.mem_ker, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff, funext_iff]
  exact ⟨fun h i => h i i.2, fun h m hm => h ⟨m, hm⟩⟩

variable (k) in
/-- `k[[t]]/(t^N) ≃ k^N`, by the first `N` coefficients. -/
def truncEquiv (N : ℕ) : truncRing k N ≃ₗ[k] (Fin N → k) :=
  ((Ideal.Quotient.mkₐ k _).toLinearMap.quotKerEquivOfSurjective
      (Ideal.Quotient.mkₐ_surjective k _)).symm ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ (ker_mkₐ_eq_ker_truncCoeffs N) ≪≫ₗ
      (truncCoeffs k N).quotKerEquivOfSurjective (truncCoeffs_surjective N))

/-- `k[[t]]/(t^N)` is finite-dimensional over `k`. Not a global instance: it is made a local
instance below, and a consumer adds `attribute [local instance] moduleFinite_truncRing` if needed. -/
theorem moduleFinite_truncRing (N : ℕ) : Module.Finite k (truncRing k N) :=
  Module.Finite.equiv (truncEquiv k N).symm

attribute [local instance] moduleFinite_truncRing

/-- `dim_k k[[t]]/(t^N) = N`. -/
theorem finrank_truncRing (N : ℕ) : Module.finrank k (truncRing k N) = N := by
  rw [(truncEquiv k N).finrank_eq, Module.finrank_fin_fun]

/-- Over a field, a matrix that is not onto has a nonzero left-kernel vector. -/
theorem exists_vecMul_eq_zero_of_not_surjective {K : Type*} [Field K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (h : ¬ Function.Surjective M.mulVecLin) :
    ∃ w : Fin m → K, w ≠ 0 ∧ Matrix.vecMul w M = 0 := by
  classical
  obtain ⟨g, hg0, hgle⟩ := Submodule.exists_le_ker_of_lt_top _
    (lt_top_iff_ne_top.mpr fun ht => h (LinearMap.range_eq_top.mp ht))
  have key : ∀ v : Fin m → K, g v = ∑ j, v j * g (Pi.single j 1) := by
    intro v
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
  refine ⟨fun j => g (Pi.single j 1), fun hw => hg0 (LinearMap.ext fun v => ?_),
    funext fun i => ?_⟩
  · rw [key v, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [congrFun hw j, Pi.zero_apply, mul_zero]
  · have hi := LinearMap.mem_ker.mp (hgle (LinearMap.mem_range_self M.mulVecLin (Pi.single i 1)))
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, key] at hi
    rw [Pi.zero_apply, ← hi]
    simp only [Matrix.vecMul, dotProduct, Matrix.col_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A nonzero left-kernel vector obstructs surjectivity. -/
theorem not_surjective_of_vecMul_eq_zero {R : Type*} [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) {w : Fin m → R} (hw0 : w ≠ 0) (hw : Matrix.vecMul w M = 0) :
    ¬ Function.Surjective M.mulVecLin := by
  classical
  intro hs
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
  obtain ⟨x, hx⟩ := hs (Pi.single j 1)
  rw [Matrix.mulVecLin_apply] at hx
  have h := Matrix.dotProduct_mulVec w M x
  rw [hx, hw, zero_dotProduct, dotProduct_single, mul_one] at h
  exact hj h

/-- **A primitive left-kernel vector** (PROVED): if `D` is not onto over `k((t))`, some `u` with
`u j₀ = 1` has `u D = 0` over `k[[t]]`. Clear denominators, then divide by an entry of least
valuation in the discrete valuation ring `k[[t]]`. -/
theorem exists_left_kernel_one (D : Matrix (Fin n₂) (Fin n₁) (PowerSeries k))
    (hD : ¬ Function.Surjective
      (D.map (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)))).mulVecLin) :
    ∃ (u : Fin n₂ → PowerSeries k) (j₀ : Fin n₂), u j₀ = 1 ∧ Matrix.vecMul u D = 0 := by
  classical
  obtain ⟨v, hv0, hv⟩ := exists_vecMul_eq_zero_of_not_surjective _ hD
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (PowerSeries k))
    Finset.univ v
  choose w hw using fun j => hb j (Finset.mem_univ j)
  have hwD : Matrix.vecMul w D = 0 := by
    funext i
    apply IsFractionRing.injective (PowerSeries k) (FractionRing (PowerSeries k))
    rw [RingHom.map_vecMul, Pi.zero_apply, map_zero]
    have hwv : (⇑(algebraMap (PowerSeries k) (FractionRing (PowerSeries k))) ∘ w) =
        (b : PowerSeries k) • v := funext fun j => hw j
    rw [hwv, Matrix.smul_vecMul, hv, smul_zero, Pi.zero_apply]
  obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hv0
  have hw₁ : w j₁ ≠ 0 := by
    intro h0
    have h := hw j₁
    rw [h0, map_zero, Algebra.smul_def] at h
    exact hj₁ ((mul_eq_zero.mp h.symm).resolve_left
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2))
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ
    (fun j => IsDiscreteValuationRing.addVal (PowerSeries k) (w j)) ⟨j₁, Finset.mem_univ _⟩
  have hw₀ : w j₀ ≠ 0 := by
    intro h0
    apply hw₁
    rw [← IsDiscreteValuationRing.addVal_eq_top_iff] at h0 ⊢
    exact top_le_iff.mp (h0 ▸ hj₀ j₁ (Finset.mem_univ _))
  choose u hu using fun j =>
    IsDiscreteValuationRing.addVal_le_iff_dvd.mp (hj₀ j (Finset.mem_univ _))
  refine ⟨u, j₀, (mul_eq_left₀ hw₀).mp (hu j₀).symm, ?_⟩
  have hwu : w = w j₀ • u := funext fun j => hu j
  rw [hwu, Matrix.smul_vecMul] at hwD
  exact (smul_eq_zero.mp hwD).resolve_left hw₀

/-- **`dim coker (D mod t^N) ≥ N` when `D` is not onto over `k((t))`** (PROVED): with `u` from
`exists_left_kernel_one`, `t ↦ [t e_{j₀}]` is injective, since `u` kills the image of `D mod t^N`
and `u j₀ = 1`. -/
theorem le_finrank_cokerT_of_not_surjective (D : Matrix (Fin n₂) (Fin n₁) (PowerSeries k))
    (hD : ¬ Function.Surjective
      (D.map (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)))).mulVecLin)
    (N : ℕ) : N ≤ Module.finrank k (cokerT D N) := by
  classical
  obtain ⟨u, j₀, hu1, hu⟩ := exists_left_kernel_one D hD
  have hψ : Function.Injective
      ((LinearMap.range ((truncMat D N).mulVecLin.restrictScalars k)).mkQ.comp
        (LinearMap.single k (fun _ : Fin n₂ => truncRing k N) j₀)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range] at ht
    obtain ⟨x, hx⟩ := ht
    rw [LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, LinearMap.single_apply] at hx
    have h0 : Matrix.vecMul (fun j => Ideal.Quotient.mk _ (u j)) (truncMat D N) = 0 := by
      funext i
      have h := RingHom.map_vecMul
        (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ N})) D u i
      rw [hu, Pi.zero_apply, map_zero] at h
      exact h.symm
    have h1 := Matrix.dotProduct_mulVec (fun j => Ideal.Quotient.mk _ (u j)) (truncMat D N) x
    rw [hx, h0, zero_dotProduct, dotProduct_single, hu1, map_one, one_mul] at h1
    exact h1
  calc N = Module.finrank k (truncRing k N) := (finrank_truncRing N).symm
    _ ≤ _ := LinearMap.finrank_le_finrank_of_injective hψ

/-- **Bounded cokernels force full row rank over `k((t))`** (PROVED). -/
theorem surjective_of_finrank_cokerT_bounded (D : Matrix (Fin n₂) (Fin n₁) (PowerSeries k))
    (C : ℕ) (hb : ∀ n : ℕ, Module.finrank k (cokerT D (2 ^ n)) ≤ C) :
    Function.Surjective
      (D.map (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)))).mulVecLin := by
  by_contra hD
  have h1 := le_finrank_cokerT_of_not_surjective D hD (2 ^ C)
  have h2 := hb C
  have h3 : C < 2 ^ C := Nat.lt_two_pow_self
  omega

/-- **Additivity** (PROVED): `dim ker + n₂ N = n₁ N + dim coker` for `D mod t^N`. -/
theorem finrank_kerT_add (D : Matrix (Fin n₂) (Fin n₁) (PowerSeries k)) (N : ℕ) :
    Module.finrank k (kerT D N) + n₂ * N = n₁ * N + Module.finrank k (cokerT D N) := by
  have hdim : ∀ n : ℕ, Module.finrank k (Fin n → truncRing k N) = n * N := fun n => by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, finrank_truncRing]
  have h1 := LinearMap.finrank_range_add_finrank_ker ((truncMat D N).mulVecLin.restrictScalars k)
  have h2 := Submodule.finrank_quotient_add_finrank
    (LinearMap.range ((truncMat D N).mulVecLin.restrictScalars k))
  rw [hdim] at h1 h2
  dsimp only [kerT, cokerT]
  omega

/-- **Kernel growth `c · 2^n` gives `n₁ = c + n₂`** (PROVED). -/
theorem eq_add_of_growth (D : Matrix (Fin n₂) (Fin n₁) (PowerSeries k)) (c C : ℕ)
    (hb : ∀ n : ℕ, Module.finrank k (cokerT D (2 ^ n)) ≤ C)
    (hk : ∀ n : ℕ, Module.finrank k (kerT D (2 ^ n)) ≤ c * 2 ^ n + C)
    (hk' : ∀ n : ℕ, c * 2 ^ n ≤ Module.finrank k (kerT D (2 ^ n))) : n₁ = c + n₂ := by
  have e := finrank_kerT_add D (2 ^ C)
  have h1 := hb C
  have h2 := hk C
  have h3 := hk' C
  have h4 : C < 2 ^ C := Nat.lt_two_pow_self
  rcases lt_trichotomy n₁ (c + n₂) with h | h | h
  · have h5 : (n₁ + 1) * 2 ^ C ≤ (c + n₂) * 2 ^ C := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul, add_mul] at h5
    omega
  · exact h
  · have h5 : (c + n₂ + 1) * 2 ^ C ≤ n₁ * 2 ^ C := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul, add_mul] at h5
    omega

end SmithGrowth

/-! ## Part B: Nakayama -/

/-- **Nakayama for matrices** (PROVED): over a local ring, a matrix that is onto over the residue
field is onto. -/
theorem surjective_of_surjective_residue {B : Type} [CommRing B] [IsLocalRing B] {n₁ n₂ : ℕ}
    (D : Matrix (Fin n₂) (Fin n₁) B)
    (h : Function.Surjective (D.map (IsLocalRing.residue B)).mulVecLin) :
    Function.Surjective D.mulVecLin := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff]
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) fun v _ => ?_
  obtain ⟨y, hy⟩ := h fun j => IsLocalRing.residue B (v j)
  choose x hx using fun i => IsLocalRing.residue_surjective (R := B) (y i)
  have hj : ∀ j, (v - D.mulVec x) j ∈ IsLocalRing.maximalIdeal B := by
    intro j
    rw [← IsLocalRing.ker_residue, RingHom.mem_ker, Pi.sub_apply, map_sub, sub_eq_zero,
      RingHom.map_mulVec]
    have hyj := congrFun hy j
    rw [Matrix.mulVecLin_apply] at hyj
    rw [← hyj]
    exact congrArg (fun z => (D.map (IsLocalRing.residue B)).mulVec z j) (funext hx).symm
  have hmem : v - D.mulVec x ∈ IsLocalRing.maximalIdeal B • (⊤ : Submodule B (Fin n₂ → B)) := by
    rw [← Finset.univ_sum_single (v - D.mulVec x)]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hs : (Pi.single j ((v - D.mulVec x) j) : Fin n₂ → B) =
        (v - D.mulVec x) j • (Pi.single j 1 : Fin n₂ → B) := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [hs]
    exact Submodule.smul_mem_smul (hj j) Submodule.mem_top
  have hv : v = D.mulVecLin x + (v - D.mulVec x) := by
    rw [Matrix.mulVecLin_apply, add_sub_cancel]
  rw [hv]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) hmem

/-! ## Part C: the residue map `𝒪₀[G] → 𝔽₂((t))` -/

section Residue

attribute [local instance] Nat.fact_prime_two isPrime_span_two_lam isLocalRing_lamTwoGroupRing

/-- Reduction modulo `2`, `Λ → 𝔽₂[[t]]`, is onto. -/
theorem redLam_surjective : Function.Surjective redLam :=
  PowerSeries.map_surjective _ fun x =>
    ⟨(x.val : ℤ_[2]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

/-- `Λ → 𝔽₂[[t]] → 𝔽₂((t))`. -/
def lamResidueAux : PowerSeries ℤ_[2] →+* FractionRing (PowerSeries (ZMod 2)) :=
  (algebraMap (PowerSeries (ZMod 2)) (FractionRing (PowerSeries (ZMod 2)))).comp redLam

/-- An element of `Λ` outside `(2)` has nonzero reduction, hence is a unit in `𝔽₂((t))`. -/
theorem lamResidueAux_isUnit (y : (Ideal.span {(2 : PowerSeries ℤ_[2])}).primeCompl) :
    IsUnit (lamResidueAux (y : PowerSeries ℤ_[2])) := by
  refine isUnit_iff_ne_zero.mpr fun h => y.2 ?_
  have h0 : redLam (y : PowerSeries ℤ_[2]) = 0 :=
    IsFractionRing.injective (PowerSeries (ZMod 2)) (FractionRing (PowerSeries (ZMod 2)))
      (h.trans (map_zero _).symm)
  obtain ⟨l, hl⟩ := exists_two_mul_of_redLam_eq_zero h0
  exact Ideal.mem_span_singleton.mpr ⟨l, hl⟩

/-- The residue map `𝒪₀ = Λ_{(2)} → 𝔽₂((t))`. -/
def lamTwoResidue : LamTwo →+* FractionRing (PowerSeries (ZMod 2)) :=
  IsLocalization.lift lamResidueAux_isUnit

/-- **The residue map `𝒪₀[G] → 𝔽₂((t))`**: augmentation, then reduction modulo `2`. -/
def lamTwoGroupResidue (nb : ℕ) : LamTwoGroupRing nb →+* FractionRing (PowerSeries (ZMod 2)) :=
  lamTwoResidue.comp (augmentation LamTwo nb).toRingHom

/-- The residue map is onto `𝔽₂((t))`: every `a / b`, `b ≠ 0`, lifts. -/
theorem lamTwoGroupResidue_surjective (nb : ℕ) : Function.Surjective (lamTwoGroupResidue nb) := by
  intro z
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (PowerSeries (ZMod 2)) z
  obtain ⟨A, rfl⟩ := redLam_surjective a
  obtain ⟨B, rfl⟩ := redLam_surjective b
  have hB : B ∈ (Ideal.span {(2 : PowerSeries ℤ_[2])}).primeCompl := fun hmem => by
    obtain ⟨l, hl⟩ := Ideal.mem_span_singleton.mp hmem
    apply nonZeroDivisors.coe_ne_zero ⟨_, hb⟩
    change redLam B = 0
    rw [hl, map_mul, redLam_two, zero_mul]
  refine ⟨AddMonoidAlgebra.single 0 (IsLocalization.mk' LamTwo A ⟨B, hB⟩), ?_⟩
  have h := augmentation_single (R := LamTwo) (b := nb) 0 (IsLocalization.mk' LamTwo A ⟨B, hB⟩)
  rw [lamTwoGroupResidue, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h,
    lamTwoResidue, IsLocalization.lift_mk'_spec]
  have hB0 :
      algebraMap (PowerSeries (ZMod 2)) (FractionRing (PowerSeries (ZMod 2))) (redLam B) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  exact (mul_div_cancel₀ _ hB0).symm

/-- **The kernel of the residue map is the maximal ideal of `𝒪₀[G]`** (PROVED). -/
theorem ker_lamTwoGroupResidue (nb : ℕ) :
    RingHom.ker (lamTwoGroupResidue nb) = IsLocalRing.maximalIdeal (LamTwoGroupRing nb) :=
  IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective _ (lamTwoGroupResidue_surjective nb))

/-- **On `Λ[G]` the residue map is augmentation, reduction modulo `2`, and `𝔽₂[[t]] ⊆ 𝔽₂((t))`**
(PROVED). -/
theorem lamTwoGroupResidue_comp (nb : ℕ) :
    (lamTwoGroupResidue nb).comp (lamGroupToOuter nb) =
      (algebraMap (PowerSeries (ZMod 2)) (FractionRing (PowerSeries (ZMod 2)))).comp
        ((PowerSeries.map (PadicInt.toZMod (p := 2))).comp
          (charEvalB (PowerSeries ℤ_[2]) 0).toRingHom) := by
  refine RingHom.ext fun l => ?_
  induction l using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | single g r =>
    rw [RingHom.comp_apply, lamGroupToOuter_single, lamTwoGroupResidue, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, augmentation_single, lamTwoResidue,
      IsLocalization.lift_eq, RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, charEvalB_single]
    simp [chi, lamResidueAux]

/-! ## Part D: the consumer forms -/

/-- **Residual full row rank gives surjectivity over `𝒪₀[G]`** (PROVED). -/
theorem surjective_lamTwo_of_residual {nb n₁ n₂ : ℕ}
    (D : Matrix (Fin n₂) (Fin n₁) (LamGroupRing nb))
    (h : Function.Surjective ((D.map ((PowerSeries.map (PadicInt.toZMod (p := 2))).comp
        (charEvalB (PowerSeries ℤ_[2]) 0).toRingHom)).map
        (algebraMap (PowerSeries (ZMod 2)) (FractionRing (PowerSeries (ZMod 2))))).mulVecLin) :
    Function.Surjective (D.map (lamGroupToOuter nb)).mulVecLin := by
  let ι : IsLocalRing.ResidueField (LamTwoGroupRing nb) →+* FractionRing (PowerSeries (ZMod 2)) :=
    Ideal.Quotient.lift _ (lamTwoGroupResidue nb) fun a ha => by
      rwa [← ker_lamTwoGroupResidue, RingHom.mem_ker] at ha
  have hE : ((D.map (lamGroupToOuter nb)).map (IsLocalRing.residue (LamTwoGroupRing nb))).map ι =
      (D.map ((PowerSeries.map (PadicInt.toZMod (p := 2))).comp
        (charEvalB (PowerSeries ℤ_[2]) 0).toRingHom)).map
        (algebraMap (PowerSeries (ZMod 2)) (FractionRing (PowerSeries (ZMod 2)))) := by
    ext i j
    have hij := RingHom.congr_fun (lamTwoGroupResidue_comp nb) (D i j)
    exact hij
  have hres : Function.Surjective
      ((D.map (lamGroupToOuter nb)).map (IsLocalRing.residue (LamTwoGroupRing nb))).mulVecLin := by
    by_contra hns
    obtain ⟨w, hw0, hw⟩ := exists_vecMul_eq_zero_of_not_surjective _ hns
    have h' : Function.Surjective (((D.map (lamGroupToOuter nb)).map
        (IsLocalRing.residue (LamTwoGroupRing nb))).map ι).mulVecLin := by
      rw [hE]
      exact h
    refine not_surjective_of_vecMul_eq_zero _ (w := fun j => ι (w j)) ?_ ?_ h'
    · intro h0
      apply hw0
      funext j
      exact ι.injective ((congrFun h0 j).trans (map_zero ι).symm)
    · funext i
      have h1 := RingHom.map_vecMul ι
        ((D.map (lamGroupToOuter nb)).map (IsLocalRing.residue (LamTwoGroupRing nb))) w i
      rw [hw, Pi.zero_apply, map_zero] at h1
      exact h1.symm
  have key := surjective_of_surjective_residue _ hres
  exact key

/-- **Bounded residual cokernels give surjectivity over `𝒪₀[G]`** (PROVED): Part A over `𝔽₂`,
then `surjective_lamTwo_of_residual`. -/
theorem surjective_lamTwo_of_bounded {nb n₁ n₂ : ℕ}
    (D : Matrix (Fin n₂) (Fin n₁) (LamGroupRing nb)) (C : ℕ)
    (hb : ∀ n : ℕ, Module.finrank (ZMod 2)
      (cokerT (D.map ((PowerSeries.map (PadicInt.toZMod (p := 2))).comp
        (charEvalB (PowerSeries ℤ_[2]) 0).toRingHom)) (2 ^ n)) ≤ C) :
    Function.Surjective (D.map (lamGroupToOuter nb)).mulVecLin := by
  have h := surjective_of_finrank_cokerT_bounded _ C hb
  exact surjective_lamTwo_of_residual D h

end Residue

end ZInQ.Manuscript.RC.Even.AppE

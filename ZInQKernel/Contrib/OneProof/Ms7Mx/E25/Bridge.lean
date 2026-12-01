import ZInQKernel.Contrib.OneProof.HRankTwist.LocalPrints
import ZInQKernel.Contrib.TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Leaves

/-!
# The determinant leaf `CarayolThmADeterminant` from Darmon–Diamond–Taylor, Thm 3.1 (a)

`ZInQ.Manuscript.RC.EvenDensity.Leaves.CarayolThmADeterminant` asks, for a newform `f` of weight
two and level `N` whose coefficient field `K_f` is a number field, a prime `ℓ` and a place `λ ∣ ℓ`
of `K_f`, for some continuous `ρ : G_ℚ → GL₂(K_{f,λ})` that is unramified at every `p ∤ Nℓ`, with
Frobenius trace `a_p` and Frobenius determinant `p χ(p)` there.

`ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae` (Darmon–Diamond–Taylor, Thm 3.1 (a), (e))
gives, for embeddings `ι_∞ : ℚ̄ → ℂ`, `ι_ℓ : ℚ̄ → ℚ̄_ℓ` and a finite extension `K` of `ℚ_ℓ` in `ℚ̄_ℓ`,
a continuous `ρ : G_ℚ → GL₂(ℚ̄_ℓ)` with entries in `ℚ_ℓ(K, ι_ℓ(a_n))`, unramified at `p ∤ Nℓ`, whose
Frobenius at such `p` has characteristic polynomial `X² − ι_ℓ(a_p) X + p ι_ℓ(ψ(p))`.

The coefficient bridge: `K_{f,λ}` is a finite extension of `ℚ_ℓ` (`finiteDimensional_adicCompletion`);
choose a `ℚ_ℓ`-embedding `j : K_{f,λ} → ℚ̄_ℓ` (continuous, `continuous_embL`), choose `ι_∞`, and
extend `j ∘ ι_∞⁻¹` from `ι_∞⁻¹(K_f)` to `ι_ℓ : ℚ̄ → ℚ̄_ℓ`. Then `ι_ℓ(a_n) = j(a_n)`, so with
`K = ℚ_ℓ` the entries of DDT's `ρ` lie in `j(K_{f,λ})`, and `j⁻¹ ∘ ρ` is a continuous
representation into `GL₂(K_{f,λ})` (`j⁻¹` is continuous on the finite-dimensional image). Trace and
determinant are read off the characteristic polynomial and pulled back along `j`.

* `carayolThmADeterminant_of_ddt : DDTThm31ae → CarayolThmADeterminant`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E25

open PkgI4 IsDedekindDomain NumberField Polynomial

/-! ## The `ℓ`-adic place of `ℚ` and `ℚ_ℓ → K_λ` -/

/-- `ℓ` as an element of `Nat.Primes`. -/
def primeL (ℓ : ℕ) [Fact ℓ.Prime] : Nat.Primes := ⟨ℓ, Fact.out⟩

/-- The `ℓ`-adic place of `ℚ`. -/
def vQ (ℓ : ℕ) [Fact ℓ.Prime] : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (primeL ℓ)

/-- `ℚ_ℓ → K_λ` for a place `λ ∣ ℓ`: `ℚ_ℓ ≅ ℚ_{v_ℓ}`, then the completion map `ℚ_{v_ℓ} → K_λ`. -/
def algQl {K : Type} [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]
    (lam : HeightOneSpectrum (𝓞 K)) [lam.asIdeal.LiesOver (vQ ℓ).asIdeal] :
    ℚ_[ℓ] →+* lam.adicCompletion K :=
  ((vQ ℓ).adicCompletionExtension ℚ K lam).comp
    (RingHomClass.toRingHom (Padic.adicCompletionEquiv (𝓞 ℚ) (primeL ℓ)))

theorem continuous_algQl {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
    (lam : HeightOneSpectrum (𝓞 K)) [lam.asIdeal.LiesOver (vQ ℓ).asIdeal] :
    Continuous (algQl ℓ lam) :=
  ((vQ ℓ).continuous_adicCompletionExtension ℚ K lam).comp
    (map_continuous (Padic.adicCompletionEquiv (𝓞 ℚ) (primeL ℓ)))

/-! ## The place `λ ∣ ℓ` lies over `ℓ` -/

/-- A place `λ` of a number field `K` with `ℓ ∈ λ` lies over the `ℓ`-adic place of `ℚ`. -/
theorem liesOver_of_mem {K : Type} [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]
    (lam : HeightOneSpectrum (𝓞 K)) (hl : ((ℓ : ℕ) : 𝓞 K) ∈ lam.asIdeal) :
    lam.asIdeal.LiesOver (vQ ℓ).asIdeal := by
  have hmem : ((ℓ : ℕ) : 𝓞 ℚ) ∈ lam.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) := by
    rw [Ideal.mem_comap, map_natCast]; exact hl
  let w : HeightOneSpectrum (𝓞 ℚ) :=
    { asIdeal := lam.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K))
      isPrime := Ideal.comap_isPrime _ _
      ne_bot := by
        intro h
        rw [h, Ideal.mem_bot] at hmem
        exact (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero) hmem }
  have hw : Rat.HeightOneSpectrum.primesEquiv w = primeL ℓ := by
    have hdvd : Rat.HeightOneSpectrum.natGenerator w ∣ ℓ := by
      rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff]
      have := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) hmem
      rwa [map_natCast] at this
    apply Subtype.ext
    exact (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator w)
      (Fact.out : ℓ.Prime)).1 hdvd
  have hv : vQ ℓ = w := (Equiv.symm_apply_eq _).2 hw.symm
  exact ⟨by rw [hv]⟩

/-! ## `K_λ` as a finite extension of `ℚ_ℓ` -/

section Completion

variable {K : Type} [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]
  (lam : HeightOneSpectrum (𝓞 K)) [lam.asIdeal.LiesOver (vQ ℓ).asIdeal]

/-- The `ℚ_ℓ`-algebra structure of `K_λ` through `algQl`. -/
abbrev algL : Algebra ℚ_[ℓ] (lam.adicCompletion K) := (algQl ℓ lam).toAlgebra

attribute [local instance] algL

theorem algebraMap_ratCast (q : ℚ) :
    algebraMap ℚ_[ℓ] (lam.adicCompletion K) (q : ℚ_[ℓ]) =
      algebraMap K (lam.adicCompletion K) (q : K) := by
  rw [map_ratCast, map_ratCast]

instance continuousSMul_algL : ContinuousSMul ℚ_[ℓ] (lam.adicCompletion K) :=
  ⟨((continuous_algQl lam).comp continuous_fst).mul continuous_snd⟩

/-- The `ℚ_ℓ`-span of the image of `K` in `K_λ`. -/
def spanK : Submodule ℚ_[ℓ] (lam.adicCompletion K) :=
  Submodule.span ℚ_[ℓ] (Set.range fun i => algebraMap K (lam.adicCompletion K)
    (Module.finBasis ℚ K i))

instance : FiniteDimensional ℚ_[ℓ] (spanK ℓ lam) :=
  FiniteDimensional.span_of_finite _ (Set.finite_range _)

theorem algebraMap_mem_spanK (x : K) :
    algebraMap K (lam.adicCompletion K) x ∈ spanK ℓ lam := by
  rw [← (Module.finBasis ℚ K).sum_repr x, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, eq_ratCast, ← algebraMap_ratCast ℓ lam, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem spanK_eq_top : spanK ℓ lam = ⊤ := by
  have hc : IsClosed ((spanK ℓ lam : Submodule ℚ_[ℓ] (lam.adicCompletion K)) :
      Set (lam.adicCompletion K)) :=
    (Submodule.complete_of_finiteDimensional (spanK ℓ lam)).isClosed
  have hd : DenseRange (algebraMap K (lam.adicCompletion K)) :=
    HeightOneSpectrum.denseRange_algebraMap K lam
  rw [eq_top_iff]
  intro x _
  have hsub : Set.range (algebraMap K (lam.adicCompletion K)) ⊆ (spanK ℓ lam : Set _) := by
    rintro _ ⟨y, rfl⟩
    exact algebraMap_mem_spanK ℓ lam y
  have := closure_minimal hsub hc
  exact this (hd x)

/-- **`K_λ` is finite-dimensional over `ℚ_ℓ`.** -/
theorem finiteDimensional_adicCompletion : FiniteDimensional ℚ_[ℓ] (lam.adicCompletion K) := by
  have h := (inferInstance : FiniteDimensional ℚ_[ℓ] (spanK ℓ lam))
  rw [spanK_eq_top] at h
  exact Module.Finite.equiv (Submodule.topEquiv)

attribute [local instance] finiteDimensional_adicCompletion

/-- A `ℚ_ℓ`-embedding `j : K_λ → ℚ̄_ℓ`. -/
def embL : lam.adicCompletion K →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ :=
  haveI : Module.IsTorsionFree ℚ_[ℓ] (lam.adicCompletion K) := DivisionSemiring.to_moduleIsTorsionFree
  haveI : Module.IsTorsionFree ℚ_[ℓ] (PadicAlgCl ℓ) := DivisionSemiring.to_moduleIsTorsionFree
  haveI : Algebra.IsAlgebraic ℚ_[ℓ] (lam.adicCompletion K) := Algebra.IsAlgebraic.of_finite _ _
  IsAlgClosed.lift

theorem continuous_embL : Continuous (embL ℓ lam) :=
  LinearMap.continuous_of_finiteDimensional (embL ℓ lam).toLinearMap

theorem embL_injective : Function.Injective (embL ℓ lam) :=
  (embL ℓ lam).toRingHom.injective

/-- `K_λ` onto the image of `j`, as a linear equivalence. -/
def embEquiv : lam.adicCompletion K ≃ₗ[ℚ_[ℓ]] LinearMap.range (embL ℓ lam).toLinearMap :=
  LinearEquiv.ofInjective (embL ℓ lam).toLinearMap (embL_injective ℓ lam)

/-- The inverse of `j` on its image, continuous. -/
def embInvC : LinearMap.range (embL ℓ lam).toLinearMap →L[ℚ_[ℓ]] lam.adicCompletion K :=
  ((embEquiv ℓ lam).toContinuousLinearEquiv).symm.toContinuousLinearMap

theorem embL_embInvC (x : LinearMap.range (embL ℓ lam).toLinearMap) :
    embL ℓ lam (embInvC ℓ lam x) = x := by
  have h := congrArg Subtype.val ((embEquiv ℓ lam).apply_symm_apply x)
  exact h

open Classical in
/-- `j⁻¹` as a function on `ℚ̄_ℓ` (`0` off the image). -/
def embInv (x : PadicAlgCl ℓ) : lam.adicCompletion K :=
  if h : ∃ y, embL ℓ lam y = x then h.choose else 0

theorem embL_embInv {x : PadicAlgCl ℓ} (h : ∃ y, embL ℓ lam y = x) :
    embL ℓ lam (embInv ℓ lam x) = x := by
  unfold embInv
  split
  · next h' => exact h'.choose_spec
  · contradiction

theorem embInv_embL (y : lam.adicCompletion K) : embInv ℓ lam (embL ℓ lam y) = y :=
  embL_injective ℓ lam (embL_embInv ℓ lam ⟨y, rfl⟩)

theorem embInvC_eq (x : LinearMap.range (embL ℓ lam).toLinearMap) :
    embInvC ℓ lam x = embInv ℓ lam x := by
  obtain ⟨y, hy⟩ := x.2
  apply embL_injective ℓ lam
  rw [embL_embInvC, embL_embInv ℓ lam ⟨y, hy⟩]

end Completion

/-! ## Pulling a representation back along `j` -/

section Pullback

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
  (lam : HeightOneSpectrum (𝓞 K)) [lam.asIdeal.LiesOver (vQ ℓ).asIdeal]

attribute [local instance] algL finiteDimensional_adicCompletion

/-- The entries of `ρ` lie in the image of `j`. -/
def EntriesIn (ρ : GaloisRep ℓ 2) : Prop :=
  ∀ (σ : GQ) (i j : Fin 2), ∃ y, embL ℓ lam y = ρ.mat σ i j

variable {lam}

/-- The matrix `j⁻¹(ρ(σ))`. -/
def pullMat (ρ : GaloisRep ℓ 2) (σ : GQ) : Matrix (Fin 2) (Fin 2) (lam.adicCompletion K) :=
  (ρ.mat σ).map (embInv ℓ lam)

theorem map_pullMat {ρ : GaloisRep ℓ 2} (hρ : EntriesIn lam ρ) (σ : GQ) :
    (pullMat (lam := lam) ρ σ).map (embL ℓ lam) = ρ.mat σ := by
  ext i j
  exact embL_embInv ℓ lam (hρ σ i j)

theorem mapMatrix_injective :
    Function.Injective fun M : Matrix (Fin 2) (Fin 2) (lam.adicCompletion K) =>
      M.map (embL ℓ lam) := by
  intro M M' h
  exact Matrix.ext fun i j => embL_injective ℓ lam (congrFun (congrFun h i) j)

theorem mat_mul (ρ : GaloisRep ℓ 2) (σ τ : GQ) : ρ.mat (σ * τ) = ρ.mat σ * ρ.mat τ := by
  simp only [GaloisRep.mat, map_mul, Units.val_mul]

theorem mat_one (ρ : GaloisRep ℓ 2) : ρ.mat 1 = 1 := by
  simp only [GaloisRep.mat, map_one, Units.val_one]

/-- `σ ↦ j⁻¹(ρ(σ))` as a monoid hom into matrices. -/
def pullHom (ρ : GaloisRep ℓ 2) (hρ : EntriesIn lam ρ) :
    GQ →* Matrix (Fin 2) (Fin 2) (lam.adicCompletion K) where
  toFun := pullMat ρ
  map_one' := mapMatrix_injective (by
    simp only
    rw [map_pullMat hρ, mat_one, Matrix.map_one _ (map_zero _) (map_one _)])
  map_mul' σ τ := mapMatrix_injective (by
    simp only
    rw [map_pullMat hρ, Matrix.map_mul, map_pullMat hρ, map_pullMat hρ, mat_mul])

/-- **`j⁻¹ ∘ ρ : G_ℚ → GL₂(K_λ)`.** -/
def pullRep (ρ : GaloisRep ℓ 2) (hρ : EntriesIn lam ρ) : GQ →* GL (Fin 2) (lam.adicCompletion K) :=
  (pullHom ρ hρ).toHomUnits

theorem pullRep_val (ρ : GaloisRep ℓ 2) (hρ : EntriesIn lam ρ) (σ : GQ) :
    ((pullRep ρ hρ σ : GL (Fin 2) (lam.adicCompletion K)) :
      Matrix (Fin 2) (Fin 2) (lam.adicCompletion K)) = pullMat ρ σ := rfl

theorem continuous_mat_entry (ρ : GaloisRep ℓ 2) (i j : Fin 2) :
    Continuous fun σ : GQ => ρ.mat σ i j := by
  have h : Continuous fun σ : GQ => ρ.mat σ :=
    Units.continuous_val.comp ρ.continuous_toHom
  exact (continuous_apply j).comp ((continuous_apply i).comp h)

theorem continuous_pullRep (ρ : GaloisRep ℓ 2) (hρ : EntriesIn lam ρ) :
    Continuous (pullRep ρ hρ) := by
  have hval : Continuous fun σ : GQ =>
      ((pullRep ρ hρ σ : GL (Fin 2) (lam.adicCompletion K)) :
        Matrix (Fin 2) (Fin 2) (lam.adicCompletion K)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hc : Continuous fun σ : GQ =>
        embInvC ℓ lam ⟨ρ.mat σ i j, by
          obtain ⟨y, hy⟩ := hρ σ i j
          exact ⟨y, hy⟩⟩ :=
      (embInvC ℓ lam).continuous.comp
        ((continuous_mat_entry ρ i j).subtype_mk _)
    refine hc.congr fun σ => ?_
    rw [embInvC_eq]
    rfl
  rw [Units.continuous_iff]
  refine ⟨hval, ?_⟩
  have hinv : (fun σ : GQ => (((pullRep ρ hρ σ)⁻¹ : GL (Fin 2) (lam.adicCompletion K)) :
      Matrix (Fin 2) (Fin 2) (lam.adicCompletion K))) =
      fun σ => ((pullRep ρ hρ σ⁻¹ : GL (Fin 2) (lam.adicCompletion K)) :
        Matrix (Fin 2) (Fin 2) (lam.adicCompletion K)) :=
    funext fun σ => by rw [map_inv]
  rw [hinv]
  exact hval.comp continuous_inv

theorem pullRep_eq_one {ρ : GaloisRep ℓ 2} (hρ : EntriesIn lam ρ) {σ : GQ}
    (h : ρ.toHom σ = 1) : pullRep ρ hρ σ = 1 := by
  apply Units.ext
  rw [pullRep_val, Units.val_one]
  refine mapMatrix_injective (ℓ := ℓ) (lam := lam) ?_
  simp only
  rw [map_pullMat hρ, Matrix.map_one _ (map_zero _) (map_one _)]
  show ((ρ.toHom σ : GL (Fin 2) (PadicAlgCl ℓ)) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = 1
  rw [h, Units.val_one]

theorem embL_trace_pullRep {ρ : GaloisRep ℓ 2} (hρ : EntriesIn lam ρ) (σ : GQ) :
    embL ℓ lam ((pullRep ρ hρ σ : GL (Fin 2) (lam.adicCompletion K)) :
      Matrix (Fin 2) (Fin 2) (lam.adicCompletion K)).trace = (ρ.mat σ).trace := by
  rw [pullRep_val, ← map_pullMat hρ σ, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.map_apply, map_add]

theorem embL_det_pullRep {ρ : GaloisRep ℓ 2} (hρ : EntriesIn lam ρ) (σ : GQ) :
    embL ℓ lam ((pullRep ρ hρ σ : GL (Fin 2) (lam.adicCompletion K)) :
      Matrix (Fin 2) (Fin 2) (lam.adicCompletion K)).det = (ρ.mat σ).det := by
  rw [pullRep_val, ← map_pullMat hρ σ, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.map_apply, map_sub, map_mul]

end Pullback

/-! ## Trace and determinant from a characteristic polynomial -/

theorem trace_det_of_charpoly' {F : Type*} [CommRing F] (M : Matrix (Fin 2) (Fin 2) F) (a b : F)
    (h : M.charpoly = X ^ 2 - C a * X + C b) : M.trace = a ∧ M.det = b := by
  have h1 := Matrix.trace_eq_neg_charpoly_coeff M
  have h0 := Matrix.det_eq_sign_charpoly_coeff M
  rw [h] at h1 h0
  constructor
  · rw [h1]
    simp [coeff_X_pow, coeff_C]
  · rw [h0]
    simp [coeff_X_pow, coeff_C]

/-! ## The embeddings `ι_∞`, `ι_ℓ` and the algebraic coefficients -/

section Embeddings

/-- An embedding `ι_∞ : ℚ̄ → ℂ`. -/
def iotaC : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift

theorem isIntegral_dirichlet {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (n : ℕ) :
    IsIntegral ℚ (χ n) := by
  by_cases h : IsUnit (n : ZMod N)
  · obtain ⟨u, hu⟩ := h
    have hk : 0 < orderOf u := orderOf_pos u
    refine IsIntegral.of_pow hk ?_
    rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
    exact isIntegral_one
  · rw [MulChar.map_nonunit χ h]
    exact isIntegral_zero

/-- **Choice of `ι_ℓ`.** For an embedding `τ : K → ℚ̄_ℓ` of a number field `K ⊆ ℂ`, there is an
embedding `ι_ℓ : ℚ̄ → ℚ̄_ℓ` with `ι_ℓ ∘ ι_∞⁻¹ = τ` on `K`. -/
theorem exists_iotaL {ℓ : ℕ} [Fact ℓ.Prime] (ιC : Qbar →ₐ[ℚ] ℂ) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (τ : K →+* PadicAlgCl ℓ) :
    ∃ ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ, ∀ x : K, ιL (DSCoeffExt.pre ιC K x) = τ x := by
  let g : K →ₐ[ℚ] Qbar := (DSCoeffExt.preHom ιC K).toRatAlgHom
  let e : K ≃ₐ[ℚ] g.fieldRange := AlgEquiv.ofInjectiveField g
  let f0 : g.fieldRange →ₐ[ℚ] PadicAlgCl ℓ := τ.toRatAlgHom.comp e.symm.toAlgHom
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits' (E := Qbar) f0
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩)
  refine ⟨φ, fun x => ?_⟩
  have h1 : DSCoeffExt.pre ιC K x = ((e x : g.fieldRange) : Qbar) := rfl
  have h2 : φ ((e x : g.fieldRange) : Qbar) = f0 (e x) := by
    rw [← hφ]
    rfl
  rw [h1, h2]
  show τ (e.symm (e x)) = τ x
  rw [AlgEquiv.symm_apply_apply]

end Embeddings

/-! ## The bridge -/

section Main

open ZInQ.Manuscript.PoleS12.HRankTwist.Local (DDTThm31ae)
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA (chiF natCast_mul_chiF)

attribute [local instance] algL finiteDimensional_adicCompletion

/-- **`CarayolThmADeterminant` from Darmon–Diamond–Taylor, Thm 3.1 (a).** For `f`, `ℓ`, `λ`:
take `j : K_{f,λ} → ℚ̄_ℓ` (`embL`), any `ι_∞`, and `ι_ℓ` extending `j ∘ ι_∞⁻¹` (`exists_iotaL`);
apply `DDTThm31ae` with `K = ℚ_ℓ`; the entries of its `ρ` lie in `j(K_{f,λ})`, and `j⁻¹ ∘ ρ`
(`pullRep`) satisfies the leaf, trace and determinant being pulled back along the injective `j`. -/
theorem carayolThmADeterminant_of_ddt (hD : DDTThm31ae) :
    ZInQ.Manuscript.RC.EvenDensity.Leaves.CarayolThmADeterminant := by
  intro N _ f _ ℓ _ lam hl
  have := liesOver_of_mem ℓ lam hl
  let ιC : Qbar →ₐ[ℚ] ℂ := iotaC
  let α : ℕ → Qbar := fun n => DSCoeffExt.pre ιC (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
    ⟨coeff (f.toCuspForm : CF N 2) n, DSCoeffExt.coeff_mem_coeffField _ n⟩
  have hα : ∀ n : ℕ, ιC (α n) = (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n := fun n =>
    DSCoeffExt.ιC_pre ιC _ _
  have hβex : ∀ n : ℕ, ∃ y : Qbar, ιC y = f.dirichletLift n := fun n =>
    AlgHom.mem_fieldRange.1 (DSCoeffExt.mem_fieldRange_of_isIntegral ιC (isIntegral_dirichlet _ n))
  choose β hβ using hβex
  obtain ⟨ιL, hιL⟩ := exists_iotaL ιC (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
    ((embL ℓ lam).toRingHom.comp
      (algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
        (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))))
  obtain ⟨ρ, hent, ha, -⟩ := hD N f ℓ ιC ιL α β hα hβ ⊥ inferInstance
  have hle : IntermediateField.adjoin ℚ_[ℓ]
      (((⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) : Set (PadicAlgCl ℓ)) ∪
        Set.range fun n => ιL (α n)) ≤ (embL ℓ lam).fieldRange := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨n, rfl⟩)
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact ⟨algebraMap _ _ r, (embL ℓ lam).commutes r⟩
    · exact ⟨_, (hιL _).symm⟩
  have hρ : EntriesIn lam ρ := fun σ i j => AlgHom.mem_fieldRange.1 (hle (hent σ i j))
  refine ⟨pullRep ρ hρ, continuous_pullRep ρ hρ, fun p hp hpN hpℓ => ?_⟩
  have hpNℓ : ¬ p ∣ N * ℓ := fun h =>
    (hp.dvd_mul.1 h).elim (fun h' => (Nat.Prime.coprime_iff_not_dvd hp).1 hpN h') hpℓ
  obtain ⟨hun, hfr⟩ := ha p hp hpNℓ
  refine ⟨fun v hv σ hσ => pullRep_eq_one hρ (hun v hv σ hσ), fun v σ hv hσ => ?_⟩
  have htd := trace_det_of_charpoly' _ _ _ (hfr v σ hv hσ)
  let c : DSCoeffExt.coeffField (f.toCuspForm : CF N 2) := (p : _) * chiF f p
  have hc : (c : ℂ) = (p : ℂ) * ((f.χ (ZMod.unitOfCoprime p hpN) : ℂˣ) : ℂ) :=
    natCast_mul_chiF f hp hpN
  have hpre : DSCoeffExt.pre ιC _ c = (p : Qbar) * β p := by
    apply DSCoeffExt.pre_eq
    rw [map_mul, map_natCast, hβ, hc, HeckeRing.GL2.Newform.dirichletLift_apply_of_coprime f hpN]
  refine ⟨embL_injective ℓ lam ?_, c, hc, embL_injective ℓ lam ?_⟩
  · rw [embL_trace_pullRep, htd.1]
    exact hιL _
  · rw [embL_det_pullRep, htd.2]
    have h := hιL c
    change ιL _ = embL ℓ lam _ at h
    rw [← h, hpre, map_mul, map_natCast]

end Main

end ZInQ.Contrib.OneProof.Ms7Mx.E25

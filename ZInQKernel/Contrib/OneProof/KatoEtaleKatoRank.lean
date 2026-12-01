import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLiterature
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # The augmentation prime of Kato's Iwasawa algebra and generic ranks after base change

Commutative algebra for `KatoLam = ℤ₂[Δ][[T]]` (`Δ` of order two, generator `δ`) and its augmentation
`katoAug : KatoLam → ℤ₂[[T]]`, `δ ↦ 1`. All PROVED, Mathlib only beyond the two imported files.

* (R1) `katoRkPlus = ker katoAug` (`𝔮₊`) is prime (`katoRkPlus_isPrime`), equals `(1 − δ)`
  (`katoRkPlus_eq_span`) and has height `0` (`katoRkPlus_height`): a prime inside `𝔮₊` contains
  `(1 + δ)(1 − δ) = 0` but not `1 + δ`.
* `KatoLam_{𝔮₊}` is a fraction field of `ℤ₂[[T]]` (`katoRk_isLocalization`, `katoRk_isField`).
* (R2) For `R` whose structure map is `ψ ∘ katoAug`: `δ` acts as `1` on `R ⊗ X`
  (`katoRk_delta_smul`), `R ⊗ X ≅ R ⊗ (X ⧸ 𝔮₊ X) = R ⊗ (X ⧸ (1 − δ) X)` (`katoRkPlusQuotEquiv`,
  `katoRkDeltaQuotEquiv`), and if `2 ∈ Rˣ`, `R ⊗ (1 + δ) X ≅ R ⊗ X` (`katoRkPlusPartEquiv`).
* (R3) `rank_R (R ⊗ X) = dim X_{𝔮₊}` when `R` embeds in a fraction field of `ℤ₂[[T]]` compatibly
  (`katoRk_finrank_eq_of_injective`, `katoRk_finrank_eq`, `katoRk_finrank_eq_localization`).
* (R4) Consequences of Kato (12.2.1)–(12.2.3) and torsion of `𝐇²`: `katoRk_finrank_H1`,
  `katoRk_finite_H`, `katoRk_torsion_H2`, `katoRk_global`, `katoRk_local`, and the `…_of_prop`
  forms from the literal statements.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even PowerSeries

attribute [local instance] Nat.fact_prime_two

/-- `δ ∈ KatoLam`, the generator of `Δ` as a constant power series. -/
def katoRkDelta : KatoLam := PowerSeries.C (MonoidAlgebra.single deltaGen (1 : ℤ_[2]))

/-- `𝔮₊ = ker (katoAug)`, the augmentation prime `δ ↦ 1`. -/
def katoRkPlus : Ideal KatoLam := RingHom.ker katoAug

/-- `δ ≠ 1` in `Δ`. -/
theorem katoRk_deltaGen_ne_one : deltaGen ≠ 1 := by decide

/-- `katoAug δ = 1`. -/
theorem katoRk_katoAug_delta : katoAug katoRkDelta = 1 := by
  rw [katoRkDelta, katoAug, PowerSeries.map_C]
  change PowerSeries.C (deltaAug (MonoidAlgebra.single deltaGen 1)) = 1
  rw [deltaAug_single, map_one]

/-- `katoSum = 1 + δ`. -/
theorem katoRk_katoSum_eq : katoSum = 1 + katoRkDelta := by
  rw [katoSum, katoRkDelta, deltaSumG, map_add]
  rfl

/-- `δ² = 1`. -/
theorem katoRk_delta_mul_self : katoRkDelta * katoRkDelta = 1 := by
  rw [katoRkDelta, ← map_mul, MonoidAlgebra.single_mul_single, deltaGen_mul_self, mul_one]
  rfl

/-- Decomposition in `ℤ₂[Δ]`: `c = aug(c) + c_δ (δ − 1)`. -/
theorem katoRk_groupRing_decomp (c : KatoGroupRing) :
    c = algebraMap ℤ_[2] KatoGroupRing (deltaAug c) +
      (MonoidAlgebra.single deltaGen (c.coeff deltaGen) - MonoidAlgebra.single 1 (c.coeff deltaGen)) := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    conv_lhs => rw [ha, hb]
    rw [map_add, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.single_add,
      MonoidAlgebra.single_add]
    abel
  | single g r =>
    have hcases : g = 1 ∨ g = deltaGen := by
      rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (Multiplicative.toAdd g) with h | h
      · exact Or.inl (Multiplicative.toAdd.injective (h.trans toAdd_one.symm))
      · exact Or.inr (Multiplicative.toAdd.injective h)
    rw [deltaAug_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coe_algebraMap,
      Function.comp_apply]
    rcases hcases with rfl | rfl
    · simp [katoRk_deltaGen_ne_one.symm]
    · simp

/-- Decomposition in `KatoLam`: `x = katoAug x + b (δ − 1)` with `b` the `δ`-coefficients. -/
theorem katoRk_decomp (x : KatoLam) :
    x = katoIncl (katoAug x) +
      katoIncl (PowerSeries.mk fun n => (coeff n x).coeff deltaGen) * (katoRkDelta - 1) := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add, katoRkDelta, ← map_one PowerSeries.C, ← map_sub, PowerSeries.coeff_mul_C]
  simp only [katoIncl, katoAug, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  have h : ∀ r : ℤ_[2], algebraMap ℤ_[2] KatoGroupRing r * (MonoidAlgebra.single deltaGen 1 - 1) =
      MonoidAlgebra.single deltaGen r - MonoidAlgebra.single 1 r := by
    intro r
    rw [mul_sub, mul_one, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
      MonoidAlgebra.single_mul_single, one_mul, mul_one]
    simp
  rw [h]
  exact katoRk_groupRing_decomp _


/-- **(R1)** `𝔮₊` is prime (`ℤ₂[[T]]` is a domain). -/
scoped instance katoRkPlus_isPrime : katoRkPlus.IsPrime := RingHom.ker_isPrime katoAug

/-- Membership in `𝔮₊`. -/
theorem katoRk_mem_plus_iff {x : KatoLam} : x ∈ katoRkPlus ↔ katoAug x = 0 := RingHom.mem_ker

/-- `1 − δ ∈ 𝔮₊`. -/
theorem katoRk_one_sub_delta_mem : 1 - katoRkDelta ∈ katoRkPlus := by
  rw [katoRk_mem_plus_iff, map_sub, map_one, katoRk_katoAug_delta, sub_self]

/-- `1 + δ ∉ 𝔮₊` (its augmentation is `2`). -/
theorem katoRk_katoSum_notMem : katoSum ∉ katoRkPlus := by
  rw [katoRk_mem_plus_iff, katoAug_katoSum]
  intro h
  have h3 := congrArg PowerSeries.constantCoeff h
  rw [map_zero, map_ofNat] at h3
  exact two_ne_zero h3

/-- **(R1)** `𝔮₊ = (1 − δ)`. -/
theorem katoRkPlus_eq_span : katoRkPlus = Ideal.span {1 - katoRkDelta} := by
  apply le_antisymm
  · intro x hx
    rw [katoRk_mem_plus_iff] at hx
    rw [katoRk_decomp x, hx, map_zero, zero_add, Ideal.mem_span_singleton']
    exact ⟨-katoIncl (PowerSeries.mk fun n => (coeff n x).coeff deltaGen), by ring⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact katoRk_one_sub_delta_mem

/-- `(1 + δ)(1 − δ) = 0`. -/
theorem katoRk_katoSum_mul_one_sub : katoSum * (1 - katoRkDelta) = 0 :=
  katoSum_mul_eq_zero (katoRk_mem_plus_iff.mp katoRk_one_sub_delta_mem)

/-- `𝔮₊` is a minimal prime. -/
theorem katoRkPlus_mem_minimalPrimes : katoRkPlus ∈ minimalPrimes KatoLam := by
  refine ⟨⟨katoRkPlus_isPrime, bot_le⟩, fun q hq hle => ?_⟩
  have h0 : katoSum * (1 - katoRkDelta) ∈ q := by
    rw [katoRk_katoSum_mul_one_sub]; exact q.zero_mem
  rcases hq.1.mem_or_mem h0 with h | h
  · exact absurd (hle h) katoRk_katoSum_notMem
  · rw [katoRkPlus_eq_span, Ideal.span_le, Set.singleton_subset_iff]
    exact h

/-- **(R1)** `𝔮₊` has height `0`. -/
theorem katoRkPlus_height : katoRkPlus.height = 0 :=
  Ideal.height_eq_zero_iff.mpr katoRkPlus_mem_minimalPrimes


/-! ## The localization at `𝔮₊` is the fraction field of `ℤ₂[[T]]` -/

section Localization

/-- Any fraction field of `ℤ₂[[T]]`, viewed over `KatoLam` through the augmentation, is a
localization of `KatoLam` at `𝔮₊`. -/
theorem katoRk_isLocalization (K : Type) [Field K] [Algebra (PowerSeries ℤ_[2]) K]
    [IsFractionRing (PowerSeries ℤ_[2]) K] [Algebra KatoLam K]
    (hK : algebraMap KatoLam K = (algebraMap (PowerSeries ℤ_[2]) K).comp katoAug) :
    IsLocalization.AtPrime K katoRkPlus := by
  rw [IsLocalization.AtPrime, isLocalization_iff]
  refine ⟨fun s => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · rw [hK, RingHom.comp_apply]
    refine IsUnit.mk0 _ ?_
    rw [map_ne_zero_iff _ (IsFractionRing.injective _ K)]
    exact fun h => s.2 (katoRk_mem_plus_iff.mpr h)
  · obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries ℤ_[2])) z
    refine ⟨⟨katoIncl a, ⟨katoIncl b, ?_⟩⟩, ?_⟩
    · change katoIncl b ∉ katoRkPlus
      rw [katoRk_mem_plus_iff, katoAug_katoIncl]
      exact nonZeroDivisors.coe_ne_zero b
    · simp only [hK, RingHom.comp_apply, katoAug_katoIncl]
      exact hab
  · rw [hK, RingHom.comp_apply, RingHom.comp_apply] at h
    have h' := IsFractionRing.injective _ K h
    refine ⟨⟨katoSum, katoRk_katoSum_notMem⟩, ?_⟩
    have : katoSum * (x - y) = 0 := katoSum_mul_eq_zero (by rw [map_sub, h', sub_self])
    rw [mul_sub, sub_eq_zero] at this
    exact this

/-- `KatoLam_{𝔮₊}` is a field. -/
theorem katoRk_isField : IsField (Localization.AtPrime katoRkPlus) := by
  let _ : Algebra KatoLam (FractionRing (PowerSeries ℤ_[2])) :=
    ((algebraMap (PowerSeries ℤ_[2]) (FractionRing (PowerSeries ℤ_[2]))).comp katoAug).toAlgebra
  have := katoRk_isLocalization (FractionRing (PowerSeries ℤ_[2])) rfl
  exact MulEquiv.isField (Field.toIsField _)
    (IsLocalization.algEquiv katoRkPlus.primeCompl (Localization.AtPrime katoRkPlus)
      (FractionRing (PowerSeries ℤ_[2]))).toMulEquiv

/-- `KatoLam_{𝔮₊}` is a domain. -/
theorem katoRk_isDomain : IsDomain (Localization.AtPrime katoRkPlus) :=
  katoRk_isField.isDomain

end Localization

/-! ## Base change along the augmentation -/

section BaseChange

open TensorProduct

/-- `𝔮₊` maps to zero in any `KatoLam`-algebra whose structure map factors through `katoAug`. -/
theorem katoRk_algebraMap_eq_zero (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug)
    {x : KatoLam} (hx : x ∈ katoRkPlus) : algebraMap KatoLam R x = 0 := by
  rw [hψ, RingHom.comp_apply, katoRk_mem_plus_iff.mp hx, map_zero]

/-- `δ ↦ 1`. -/
theorem katoRk_algebraMap_delta (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug) :
    algebraMap KatoLam R katoRkDelta = 1 := by
  rw [hψ, RingHom.comp_apply, katoRk_katoAug_delta, map_one]

/-- `1 + δ ↦ 2`. -/
theorem katoRk_algebraMap_katoSum (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug) :
    algebraMap KatoLam R katoSum = 2 := by
  rw [katoRk_katoSum_eq, map_add, map_one, katoRk_algebraMap_delta R ψ hψ, one_add_one_eq_two]

/-- **(R2) `δ` acts as `1` on `R ⊗ X`.** -/
theorem katoRk_delta_smul (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug)
    (X : Type) [AddCommGroup X] [Module KatoLam X] (z : R ⊗[KatoLam] X) :
    katoRkDelta • z = z := by
  rw [← algebraMap_smul R katoRkDelta z, katoRk_algebraMap_delta R ψ hψ, one_smul]

/-- If `I` maps to zero in `R`, then `r ⊗ n = 0` for `n ∈ I X`. -/
theorem katoRk_tmul_eq_zero_of_mem (R : Type) [CommRing R] [Algebra KatoLam R]
    (I : Ideal KatoLam) (hI : ∀ x ∈ I, algebraMap KatoLam R x = 0)
    {X : Type} [AddCommGroup X] [Module KatoLam X] (r : R) {n : X}
    (hn : n ∈ I • (⊤ : Submodule KatoLam X)) : r ⊗ₜ[KatoLam] n = 0 := by
  refine Submodule.smul_induction_on (p := fun n => r ⊗ₜ[KatoLam] n = 0) hn ?_ ?_
  · intro i hi x _
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, hI i hi, zero_mul, TensorProduct.zero_tmul]
  · intro x y hx hy
    rw [TensorProduct.tmul_add, hx, hy, add_zero]

/-- **Base change kills `I X`**: if `I` maps to zero in `R`, then
`R ⊗ X ≅ R ⊗ (X ⧸ I X)` (`R`-linearly). -/
def katoRkQuotEquiv (R : Type) [CommRing R] [Algebra KatoLam R]
    (I : Ideal KatoLam) (hI : ∀ x ∈ I, algebraMap KatoLam R x = 0)
    (X : Type) [AddCommGroup X] [Module KatoLam X] :
    R ⊗[KatoLam] X ≃ₗ[R] R ⊗[KatoLam] (X ⧸ I • (⊤ : Submodule KatoLam X)) :=
  LinearEquiv.ofBijective
    (AlgebraTensorModule.lTensor R R (I • (⊤ : Submodule KatoLam X)).mkQ)
    (by
      have hf : ⇑(AlgebraTensorModule.lTensor R R (I • (⊤ : Submodule KatoLam X)).mkQ) =
          ⇑(LinearMap.lTensor R (I • (⊤ : Submodule KatoLam X)).mkQ) := rfl
      rw [hf]
      refine ⟨(injective_iff_map_eq_zero
        (LinearMap.lTensor R (I • (⊤ : Submodule KatoLam X)).mkQ)).mpr fun z hz => ?_,
        LinearMap.lTensor_surjective R (Submodule.mkQ_surjective _)⟩
      have hz' : z ∈ LinearMap.ker (LinearMap.lTensor R (I • (⊤ : Submodule KatoLam X)).mkQ) := hz
      rw [lTensor_mkQ] at hz'
      obtain ⟨w, rfl⟩ := hz'
      clear hz
      induction w using TensorProduct.inductionOn with
      | tmul r n =>
        rw [LinearMap.lTensor_tmul]
        exact katoRk_tmul_eq_zero_of_mem R I hI r n.2
      | add a b ha hb => rw [map_add, ha, hb, add_zero])

/-- **(R2)** `R ⊗ X ≅ R ⊗ (X ⧸ 𝔮₊ X)` when the structure map of `R` factors through `katoAug`. -/
def katoRkPlusQuotEquiv (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug)
    (X : Type) [AddCommGroup X] [Module KatoLam X] :
    R ⊗[KatoLam] X ≃ₗ[R] R ⊗[KatoLam] (X ⧸ katoRkPlus • (⊤ : Submodule KatoLam X)) :=
  katoRkQuotEquiv R katoRkPlus (fun _ hx => katoRk_algebraMap_eq_zero R ψ hψ hx) X

/-- **(R2)** `R ⊗ X ≅ R ⊗ (X ⧸ (1 − δ) X)` when the structure map of `R` factors through `katoAug`. -/
def katoRkDeltaQuotEquiv (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug)
    (X : Type) [AddCommGroup X] [Module KatoLam X] :
    R ⊗[KatoLam] X ≃ₗ[R]
      R ⊗[KatoLam] (X ⧸ Ideal.span {1 - katoRkDelta} • (⊤ : Submodule KatoLam X)) :=
  katoRkQuotEquiv R (Ideal.span {1 - katoRkDelta})
    (fun _ hx => katoRk_algebraMap_eq_zero R ψ hψ (katoRkPlus_eq_span ▸ hx)) X

/-- `(1 + δ) X ⊆ X`, the image of multiplication by `1 + δ` (integrally, `e₊ X` up to the factor
`2`). -/
abbrev katoRkPlusPart (X : Type) [AddCommGroup X] [Module KatoLam X] : Submodule KatoLam X :=
  LinearMap.range (katoSum • LinearMap.id : X →ₗ[KatoLam] X)

/-- `2⁻¹ (2 r) = r`. -/
theorem katoRk_two_mul_inv (R : Type) [CommRing R] (h2 : IsUnit (2 : R)) (r : R) :
    (↑h2.unit⁻¹ : R) * (2 * r) = r := by
  rw [← mul_assoc, h2.val_inv_mul, one_mul]

/-- **(R2, `e₊` form)** If moreover `2` is invertible in `R`, then the inclusion
`(1 + δ) X ⊆ X` induces `R ⊗ (1 + δ) X ≅ R ⊗ X`; the inverse is `r ⊗ x ↦ r/2 ⊗ (1 + δ) x`. -/
def katoRkPlusPartEquiv (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug)
    (h2 : IsUnit (2 : R)) (X : Type) [AddCommGroup X] [Module KatoLam X] :
    R ⊗[KatoLam] katoRkPlusPart X ≃ₗ[R] R ⊗[KatoLam] X :=
  LinearEquiv.ofLinearMap
    (AlgebraTensorModule.lTensor R R (katoRkPlusPart X).subtype)
    ((↑h2.unit⁻¹ : R) •
      AlgebraTensorModule.lTensor R R (katoSum • LinearMap.id : X →ₗ[KatoLam] X).rangeRestrict)
    (LinearMap.ext fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul r x =>
        rw [LinearMap.comp_apply, LinearMap.smul_apply, AlgebraTensorModule.lTensor_tmul,
          map_smul, AlgebraTensorModule.lTensor_tmul, Submodule.subtype_apply,
          LinearMap.codRestrict_apply, LinearMap.smul_apply, LinearMap.id_apply,
          ← TensorProduct.smul_tmul, Algebra.smul_def, katoRk_algebraMap_katoSum R ψ hψ,
          TensorProduct.smul_tmul', smul_eq_mul, katoRk_two_mul_inv R h2, LinearMap.id_apply]
      | add a b ha hb => rw [map_add, ha, hb, map_add])
    (LinearMap.ext fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul r n =>
        have hn : (katoSum • LinearMap.id : X →ₗ[KatoLam] X).rangeRestrict
            ((katoRkPlusPart X).subtype n) = katoSum • n :=
          Subtype.ext (by
            rw [LinearMap.codRestrict_apply, LinearMap.smul_apply, LinearMap.id_apply,
              Submodule.subtype_apply, Submodule.coe_smul])
        have hs : katoSum • r = 2 * r := by
          rw [Algebra.smul_def, katoRk_algebraMap_katoSum R ψ hψ]
        rw [LinearMap.comp_apply, LinearMap.smul_apply, AlgebraTensorModule.lTensor_tmul,
          AlgebraTensorModule.lTensor_tmul, hn, ← TensorProduct.smul_tmul, hs,
          TensorProduct.smul_tmul', smul_eq_mul,
          katoRk_two_mul_inv R h2, LinearMap.id_apply]
      | add a b ha hb => rw [map_add, ha, hb, map_add])

end BaseChange

/-! ## Rank -/

section Rank

open TensorProduct

/-- Rank is preserved by base change to a domain containing `R`. -/
theorem katoRk_finrank_tensor (R T : Type) [CommRing R] [CommRing T] [IsDomain T] [Algebra R T]
    (hinj : Function.Injective (algebraMap R T)) (M : Type) [AddCommGroup M] [Module R M] :
    Module.finrank T (T ⊗[R] M) = Module.finrank R M := by
  have : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr hinj
  exact (TensorProduct.isBaseChange R M T).finrank_eq

/-- **Rank, core form.** If `R` is a `KatoLam`-algebra embedded in `KatoLam_{𝔮₊}` compatibly, then
`rank_R (R ⊗ X) = dim X_{𝔮₊}` for every `KatoLam`-module `X`. -/
theorem katoRk_finrank_core (R : Type) [CommRing R] [Algebra KatoLam R]
    [Algebra R (Localization.AtPrime katoRkPlus)]
    [IsScalarTower KatoLam R (Localization.AtPrime katoRkPlus)]
    (hinj : Function.Injective (algebraMap R (Localization.AtPrime katoRkPlus)))
    (X : Type) [AddCommGroup X] [Module KatoLam X] :
    Module.finrank R (R ⊗[KatoLam] X) = katoLitDim katoRkPlus X := by
  have := katoRk_isDomain
  have h1 := katoRk_finrank_tensor R (Localization.AtPrime katoRkPlus) hinj (R ⊗[KatoLam] X)
  have e2 : (Localization.AtPrime katoRkPlus) ⊗[R] (R ⊗[KatoLam] X) ≃ₗ[Localization.AtPrime katoRkPlus]
      (Localization.AtPrime katoRkPlus) ⊗[KatoLam] X :=
    AlgebraTensorModule.cancelBaseChange KatoLam R (Localization.AtPrime katoRkPlus)
      (Localization.AtPrime katoRkPlus) X
  have e3 : (Localization.AtPrime katoRkPlus) ⊗[KatoLam] X ≃ₗ[Localization.AtPrime katoRkPlus]
      LocalizedModule katoRkPlus.primeCompl X :=
    (IsLocalizedModule.isBaseChange katoRkPlus.primeCompl
      (Localization.AtPrime katoRkPlus) (LocalizedModule.mkLinearMap katoRkPlus.primeCompl X)).equiv
  rw [← h1, katoLitDim, ← e3.finrank_eq, e2.finrank_eq]

/-- **Rank (R3).** Let `R` be a `KatoLam`-algebra whose structure map is `ψ ∘ katoAug`, and let `K`
be a field containing `R` which is a fraction field of `ℤ₂[[T]]` compatibly with `ψ`. Then for every
`KatoLam`-module `X`, `rank_R (R ⊗ X) = dim X_{𝔮₊}`. -/
theorem katoRk_finrank_eq_of_injective (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug)
    (K : Type) [Field K] [Algebra R K] [Algebra (PowerSeries ℤ_[2]) K]
    [IsFractionRing (PowerSeries ℤ_[2]) K]
    (hRK : Function.Injective (algebraMap R K))
    (hK : (algebraMap R K).comp ψ = algebraMap (PowerSeries ℤ_[2]) K)
    (X : Type) [AddCommGroup X] [Module KatoLam X] :
    Module.finrank R (R ⊗[KatoLam] X) = katoLitDim katoRkPlus X := by
  let _ : Algebra KatoLam K := ((algebraMap R K).comp (algebraMap KatoLam R)).toAlgebra
  have hK' : algebraMap KatoLam K = (algebraMap (PowerSeries ℤ_[2]) K).comp katoAug := by
    rw [← hK, RingHom.comp_assoc, ← hψ]
    rfl
  have := katoRk_isLocalization K hK'
  let e : Localization.AtPrime katoRkPlus ≃ₐ[KatoLam] K :=
    IsLocalization.algEquiv katoRkPlus.primeCompl _ K
  let _ : Algebra R (Localization.AtPrime katoRkPlus) :=
    (e.symm.toRingHom.comp (algebraMap R K)).toAlgebra
  have : IsScalarTower KatoLam R (Localization.AtPrime katoRkPlus) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change _ = e.symm (algebraMap R K (algebraMap KatoLam R x))
      rw [← e.symm.commutes x]
      rfl
  exact katoRk_finrank_core R (e.symm.injective.comp hRK) X

/-- **Rank (R3), fraction-field form**: as `katoRk_finrank_eq_of_injective`, with `K` a fraction
field of `R`. -/
theorem katoRk_finrank_eq (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug)
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra (PowerSeries ℤ_[2]) K]
    [IsFractionRing (PowerSeries ℤ_[2]) K]
    (hK : (algebraMap R K).comp ψ = algebraMap (PowerSeries ℤ_[2]) K)
    (X : Type) [AddCommGroup X] [Module KatoLam X] :
    Module.finrank R (R ⊗[KatoLam] X) = katoLitDim katoRkPlus X :=
  katoRk_finrank_eq_of_injective R ψ hψ K (IsFractionRing.injective R K) hK X

/-- **Rank (R3), localization form**: `R` a localization of `ℤ₂[[T]]` at a submonoid (e.g. `ℤ₂[[T]]_𝔭`
for a prime `𝔭`), viewed over `KatoLam` through the augmentation, and `K` a fraction field of
`ℤ₂[[T]]` over `R`. -/
theorem katoRk_finrank_eq_localization (M : Submonoid (PowerSeries ℤ_[2])) (R : Type) [CommRing R]
    [Algebra (PowerSeries ℤ_[2]) R] [IsLocalization M R] [Algebra KatoLam R]
    (hψ : algebraMap KatoLam R = (algebraMap (PowerSeries ℤ_[2]) R).comp katoAug)
    (K : Type) [Field K] [Algebra (PowerSeries ℤ_[2]) K] [IsFractionRing (PowerSeries ℤ_[2]) K]
    [Algebra R K] [IsScalarTower (PowerSeries ℤ_[2]) R K]
    (X : Type) [AddCommGroup X] [Module KatoLam X] :
    Module.finrank R (R ⊗[KatoLam] X) = katoLitDim katoRkPlus X := by
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M R K
  exact katoRk_finrank_eq R (algebraMap (PowerSeries ℤ_[2]) R) hψ K
    (IsScalarTower.algebraMap_eq (PowerSeries ℤ_[2]) R K).symm X

end Rank

/-! ## Consequences for Kato's modules -/

section Consequences

open TensorProduct

/-- A non-zero-divisor of `KatoLam` lies outside `𝔮₊`. -/
theorem katoRk_notMem_of_mem_nonZeroDivisors {x : KatoLam} (hx : x ∈ nonZeroDivisors KatoLam) :
    x ∉ katoRkPlus := fun h => katoLit_katoAug_ne_zero hx (katoRk_mem_plus_iff.mp h)

/-- A torsion `KatoLam`-module vanishes at `𝔮₊`. -/
theorem katoRk_localized_subsingleton_of_torsion (N : Type) [AddCommGroup N] [Module KatoLam N]
    (hN : Module.IsTorsion KatoLam N) :
    Subsingleton (LocalizedModule katoRkPlus.primeCompl N) := by
  have hz : ∀ z : LocalizedModule katoRkPlus.primeCompl N, z = 0 := by
    intro z
    induction z using LocalizedModule.induction_on with
    | h m s =>
      obtain ⟨⟨t, ht⟩, htm⟩ := hN (x := m)
      rw [← LocalizedModule.zero_mk (1 : katoRkPlus.primeCompl), LocalizedModule.mk_eq]
      refine ⟨⟨t, katoRk_notMem_of_mem_nonZeroDivisors ht⟩, ?_⟩
      rw [one_smul, smul_zero, smul_zero]
      exact htm
  exact ⟨fun a b => by rw [hz a, hz b]⟩

/-- A torsion `KatoLam`-module has dimension `0` at `𝔮₊`. -/
theorem katoRk_dim_eq_zero_of_torsion (N : Type) [AddCommGroup N] [Module KatoLam N]
    (hN : Module.IsTorsion KatoLam N) : katoLitDim katoRkPlus N = 0 := by
  have := katoRk_localized_subsingleton_of_torsion N hN
  exact Module.finrank_zero_of_subsingleton

/-- **(R4, hrank)** From (12.2.2) with `rank T⁻ = 1` and torsion of `𝐇²`:
`rank_R (R ⊗ 𝐇¹) = 1`. -/
theorem katoRk_finrank_H1 (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug)
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra (PowerSeries ℤ_[2]) K]
    [IsFractionRing (PowerSeries ℤ_[2]) K]
    (hK : (algebraMap R K).comp ψ = algebraMap (PowerSeries ℤ_[2]) K)
    (H : ℕ → Type) [∀ q, AddCommGroup (H q)] [∀ q, Module KatoLam (H q)]
    (h22 : Kato1222 H 1) (htor : KatoH2Torsion H) :
    Module.finrank R (R ⊗[KatoLam] H 1) = 1 := by
  rw [katoRk_finrank_eq R ψ hψ K hK]
  have h := h22.euler katoRkPlus katoRkPlus_height
  rw [katoRk_dim_eq_zero_of_torsion (H 2) htor, Nat.cast_zero, sub_zero] at h
  exact_mod_cast h

/-- `R` is a domain and `ψ` is injective, in the fraction-field setting. -/
theorem katoRk_isDomain_injective (R : Type) [CommRing R]
    (ψ : PowerSeries ℤ_[2] →+* R)
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra (PowerSeries ℤ_[2]) K]
    [IsFractionRing (PowerSeries ℤ_[2]) K]
    (hK : (algebraMap R K).comp ψ = algebraMap (PowerSeries ℤ_[2]) K) :
    IsDomain R ∧ Function.Injective ψ := by
  refine ⟨Function.Injective.isDomain (algebraMap R K) (IsFractionRing.injective R K), ?_⟩
  have h : Function.Injective ((algebraMap R K).comp ψ) := by
    rw [hK]; exact IsFractionRing.injective _ K
  exact Function.Injective.of_comp h

/-- Non-zero-divisors of `KatoLam` map to non-zero-divisors of `R`. -/
theorem katoRk_map_nonZeroDivisors (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug)
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra (PowerSeries ℤ_[2]) K]
    [IsFractionRing (PowerSeries ℤ_[2]) K]
    (hK : (algebraMap R K).comp ψ = algebraMap (PowerSeries ℤ_[2]) K)
    (x : KatoLam) (hx : x ∈ nonZeroDivisors KatoLam) :
    algebraMap KatoLam R x ∈ nonZeroDivisors R := by
  obtain ⟨hdom, hinj⟩ := katoRk_isDomain_injective R ψ K hK
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rw [hψ, RingHom.comp_apply, map_ne_zero_iff ψ hinj]
  exact katoLit_katoAug_ne_zero hx

/-- **(R4, finite)** `R ⊗ 𝐇¹` and `R ⊗ 𝐇²` are finitely generated over `R`. -/
theorem katoRk_finite_H (R : Type) [CommRing R] [Algebra KatoLam R]
    (H : ℕ → Type) [∀ q, AddCommGroup (H q)] [∀ q, Module KatoLam (H q)] (h21 : Kato1221 H) :
    Module.Finite R (R ⊗[KatoLam] H 1) ∧ Module.Finite R (R ⊗[KatoLam] H 2) := by
  have := h21.fg_one
  have := h21.fg_two
  exact ⟨katoLit_finite_baseChange R (H 1), katoLit_finite_baseChange R (H 2)⟩

/-- **(R4, torsion)** `R ⊗ 𝐇²` is `R`-torsion. -/
theorem katoRk_torsion_H2 (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug)
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra (PowerSeries ℤ_[2]) K]
    [IsFractionRing (PowerSeries ℤ_[2]) K]
    (hK : (algebraMap R K).comp ψ = algebraMap (PowerSeries ℤ_[2]) K)
    (H : ℕ → Type) [∀ q, AddCommGroup (H q)] [∀ q, Module KatoLam (H q)]
    (htor : KatoH2Torsion H) :
    Module.IsTorsion R (R ⊗[KatoLam] H 2) :=
  katoLit_torsion_baseChange R (katoRk_map_nonZeroDivisors R ψ hψ K hK) (H 2) htor

/-- A finitely generated torsion module over a domain is killed by one nonzero element, with an
explicit finite generating family. -/
theorem katoRk_exists_annihilator (R : Type) [CommRing R] [IsDomain R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] (hM : Module.IsTorsion R M) :
    ∃ (n : ℕ) (g : Fin n → M), Submodule.span R (Set.range g) = ⊤ ∧
      ∃ a : R, a ≠ 0 ∧ ∀ z : M, a • z = 0 := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  refine ⟨n, g, hg, ?_⟩
  choose b hb using fun i => hM (x := g i)
  refine ⟨∏ i, (b i : R), Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.coe_ne_zero (b i),
    fun z => ?_⟩
  have hle : Submodule.span R (Set.range g) ≤
      LinearMap.ker ((∏ i, (b i : R)) • (LinearMap.id : M →ₗ[R] M)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
    change _ • ((b i) • g i) = 0
    rw [hb i, smul_zero]
  have hz : z ∈ LinearMap.ker ((∏ i, (b i : R)) • (LinearMap.id : M →ₗ[R] M)) :=
    hle (hg ▸ Submodule.mem_top)
  exact hz

/-- **(R4, local)** From (12.2.3): `rank_R (R ⊗ 𝐇¹_loc) = rank T`, and `R ⊗ 𝐇²_loc` is finitely
generated (by `n` explicit elements) and killed by a single nonzero `a ∈ R`. -/
theorem katoRk_local (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug)
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra (PowerSeries ℤ_[2]) K]
    [IsFractionRing (PowerSeries ℤ_[2]) K]
    (hK : (algebraMap R K).comp ψ = algebraMap (PowerSeries ℤ_[2]) K)
    (Hloc : ℕ → Type) [∀ q, AddCommGroup (Hloc q)] [∀ q, Module KatoLam (Hloc q)] (rkT : ℕ)
    (h23 : Kato1223 Hloc rkT) :
    Module.finrank R (R ⊗[KatoLam] Hloc 1) = rkT ∧
      Module.Finite R (R ⊗[KatoLam] Hloc 2) ∧
      ∃ (n : ℕ) (g : Fin n → R ⊗[KatoLam] Hloc 2), Submodule.span R (Set.range g) = ⊤ ∧
        ∃ a : R, a ≠ 0 ∧ ∀ z : R ⊗[KatoLam] Hloc 2, a • z = 0 := by
  have := h23.fg_two
  have hfin : Module.Finite R (R ⊗[KatoLam] Hloc 2) := katoLit_finite_baseChange R (Hloc 2)
  obtain ⟨hdom, -⟩ := katoRk_isDomain_injective R ψ K hK
  have h0 : Module.finrank R (R ⊗[KatoLam] Hloc 2) = 0 := by
    rw [katoRk_finrank_eq R ψ hψ K hK]
    exact h23.dim_two katoRkPlus katoRkPlus_height
  refine ⟨?_, hfin, katoRk_exists_annihilator R _ (Module.finrank_eq_zero_iff_isTorsion.mp h0)⟩
  rw [katoRk_finrank_eq R ψ hψ K hK]
  exact h23.dim_one katoRkPlus katoRkPlus_height

/-- **(R4, global, bundled)** From (12.2.1), (12.2.2) with `rank T⁻ = 1`, and torsion of `𝐇²`:
`rank_R (R ⊗ 𝐇¹) = 1`, `R ⊗ 𝐇¹` and `R ⊗ 𝐇²` are finitely generated, and `R ⊗ 𝐇²` is torsion. -/
theorem katoRk_global (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug)
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra (PowerSeries ℤ_[2]) K]
    [IsFractionRing (PowerSeries ℤ_[2]) K]
    (hK : (algebraMap R K).comp ψ = algebraMap (PowerSeries ℤ_[2]) K)
    (H : ℕ → Type) [∀ q, AddCommGroup (H q)] [∀ q, Module KatoLam (H q)]
    (h21 : Kato1221 H) (h22 : Kato1222 H 1) (htor : KatoH2Torsion H) :
    Module.finrank R (R ⊗[KatoLam] H 1) = 1 ∧ Module.Finite R (R ⊗[KatoLam] H 1) ∧
      Module.Finite R (R ⊗[KatoLam] H 2) ∧ Module.IsTorsion R (R ⊗[KatoLam] H 2) :=
  ⟨katoRk_finrank_H1 R ψ hψ K hK H h22 htor, (katoRk_finite_H R H h21).1,
    (katoRk_finite_H R H h21).2, katoRk_torsion_H2 R ψ hψ K hK H htor⟩

/-- `katoRk_global` from the literal statements (12.2.1), (12.2.2) and Kato's hypotheses on `T`. -/
theorem katoRk_global_of_prop (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug)
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra (PowerSeries ℤ_[2]) K]
    [IsFractionRing (PowerSeries ℤ_[2]) K]
    (hK : (algebraMap R K).comp ψ = algebraMap (PowerSeries ℤ_[2]) K)
    (Ω : Type) [Field Ω] [Algebra ℚ Ω] (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
    (ρ : (Ω ≃ₐ[ℚ] Ω) →* (T →ₗ[ℤ_[2]] T))
    (H : ℕ → Type) [∀ q, AddCommGroup (H q)] [∀ q, Module KatoLam (H q)]
    (hP21 : KatoProp1221 Ω T ρ H) (hP22 : KatoProp1222 Ω T ρ H 1) (hT : KatoGlobalTHyp Ω T ρ)
    (htor : KatoH2Torsion H) :
    Module.finrank R (R ⊗[KatoLam] H 1) = 1 ∧ Module.Finite R (R ⊗[KatoLam] H 1) ∧
      Module.Finite R (R ⊗[KatoLam] H 2) ∧ Module.IsTorsion R (R ⊗[KatoLam] H 2) :=
  katoRk_global R ψ hψ K hK H (hP21 hT) (hP22 hT) htor

/-- `katoRk_local` from the literal statement (12.2.3) and Kato's local hypotheses on `T`. -/
theorem katoRk_local_of_prop (R : Type) [CommRing R] [Algebra KatoLam R]
    (ψ : PowerSeries ℤ_[2] →+* R) (hψ : algebraMap KatoLam R = ψ.comp katoAug)
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra (PowerSeries ℤ_[2]) K]
    [IsFractionRing (PowerSeries ℤ_[2]) K]
    (hK : (algebraMap R K).comp ψ = algebraMap (PowerSeries ℤ_[2]) K)
    (Ω₂ : Type) [Field Ω₂] [Algebra ℚ_[2] Ω₂] (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
    (ρ : (Ω₂ ≃ₐ[ℚ_[2]] Ω₂) →* (T →ₗ[ℤ_[2]] T))
    (Hloc : ℕ → Type) [∀ q, AddCommGroup (Hloc q)] [∀ q, Module KatoLam (Hloc q)] (rkT : ℕ)
    (hP23 : KatoProp1223 Ω₂ T ρ Hloc rkT) (hT : KatoLocalTHyp Ω₂ T ρ) :
    Module.finrank R (R ⊗[KatoLam] Hloc 1) = rkT ∧
      Module.Finite R (R ⊗[KatoLam] Hloc 2) ∧
      ∃ (n : ℕ) (g : Fin n → R ⊗[KatoLam] Hloc 2), Submodule.span R (Set.range g) = ⊤ ∧
        ∃ a : R, a ≠ 0 ∧ ∀ z : R ⊗[KatoLam] Hloc 2, a • z = 0 :=
  katoRk_local R ψ hψ K hK Hloc rkT (hP23 hT)

end Consequences

end ZInQ.Manuscript.RC.KatoSupport

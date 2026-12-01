import ZInQKernel.Contrib.OneProof.AppEK1.KatoReciprocityCentral
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

/-!
# Local input at two for the central identification

Three local facts behind the identification of the central coefficients `E[2^i](χ_h)` of the
reciprocity clause R2 with the `2`-power torsion of the local twist `B_τ = E^{(r_τ)}` over
`G_{ℚ₂}` (manuscript `diophantine_zq.tex`, App. E, paragraph 6, tex 7108–7204, where `loc₂` is
restriction to the decomposition group at `2`).

* **Square roots at two.** An integer `a ≡ 1 (mod 8)` is a square in `ℚ₂`
  (`exists_sq_padic_of_mod_eight`, Hensel's lemma in `ℤ₂`; `exists_sq_qTwo`, read in
  `QTwo = placeTwo.adicCompletion ℚ` through Mathlib's `padicEquiv`). For odd `h` and
  `r_τ = h mod 8` this gives `h r_τ ∈ ℚ₂ˣ²`, so `χ_h = χ_{r_τ}` on `G_{ℚ₂}`.
* **The embedding `ℚ̄ → ℚ̄₂`.** `embAlg K v` is the embedding of algebraic closures behind
  Mathlib's `Field.absoluteGaloisGroup.map`, hence behind the repository's `decompMap` and
  `locMap`; `embAlg_decomp`: `embAlg (decompMap σ z) = σ (embAlg z)`. On `ℚ_S` it gives
  `embS S : ℚ_S → ℚ̄₂` with `embS (locMap σ · y) = σ (embS y)` (`embS_galS`), and on points
  `map_embS_galS`.
* **The twisting isomorphism.** For `t ∈ ℚ̄₂ˣ` with `t² = d`, the change of variables
  `(x, y) ↦ (t² x, t³ (y + (a₁x + a₃)/2))` (`twistChange`) carries `E` to the repository's
  quadratic twist `qtwist E d` over `ℚ̄₂` (`twistChange_smul`); `twistCore` is the induced
  isomorphism of point groups (the vendored `addEquivVariableChange`), and `twistCore_galois`:
  if `σ t = ε t` (`ε = ±1`), then `twistCore (σ P) = ε · σ (twistCore P)`. This is the twisting
  isomorphism `E^{(d)} ≅ E` over `ℚ(√d)` and its compatibility with the quadratic character.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open NumberField IsDedekindDomain WeierstrassCurve Polynomial
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53 (qtwist)

/-- `ℚ̄₂`, the algebraic closure of `QTwo`. -/
abbrev QbarTwo : Type := AlgebraicClosure QTwo

/-! ### Square roots at two -/

/-- **Hensel at two**: `a ≡ 1 (mod 8)` is a square in `ℚ_p` for `p = 2`. -/
theorem exists_sq_padic_of_mod_eight {p : ℕ} [Fact p.Prime] (hp : p = 2) {a : ℤ}
    (ha : a % 8 = 1) : ∃ z : ℚ_[p], z ^ 2 = (a : ℚ_[p]) := by
  subst hp
  have h8 : ((2 : ℕ) : ℤ) ^ 3 ∣ 1 - a := by
    have : (8 : ℤ) ∣ 1 - a := Int.dvd_of_emod_eq_zero (by omega)
    simpa using this
  have hn1 : ‖(((1 - a : ℤ)) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(3 : ℤ)) :=
    PadicInt.norm_int_le_pow_iff_dvd.mpr h8
  have hn2 : ‖((2 : ℕ) : ℤ_[2])‖ = ((2 : ℕ) : ℝ)⁻¹ := PadicInt.norm_p
  obtain ⟨z, hz, -⟩ := hensels_lemma (p := 2) (R := ℤ_[2]) (F := X ^ 2 - C (a : ℤ_[2])) (a := 1)
    (by
      simp only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        one_pow, derivative_X_pow, derivative_C, sub_zero, map_mul, map_natCast]
      norm_num at hn1 hn2 ⊢
      rw [hn2]
      linarith)
  refine ⟨(z : ℚ_[2]), ?_⟩
  have hz' : z ^ 2 = (a : ℤ_[2]) := by
    simpa [sub_eq_zero] using hz
  have := congrArg (fun w : ℤ_[2] => (w : ℚ_[2])) hz'
  simpa using this

/-- `placeTwo` lies above the rational prime `2`. -/
theorem natGenerator_placeTwo : Rat.HeightOneSpectrum.natGenerator placeTwo = 2 := by
  have hdvd : Rat.HeightOneSpectrum.natGenerator placeTwo ∣ 2 := by
    rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff]
    have h := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) two_mem_placeTwo
    rw [map_ofNat] at h
    exact_mod_cast h
  exact (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator placeTwo)
    Nat.prime_two).mp hdvd

/-- **An integer `≡ 1 (mod 8)` is a square in `QTwo`.** -/
theorem exists_sq_qTwo {a : ℤ} (ha : (a : ZMod 8) = 1) : ∃ u : QTwo, u ^ 2 = (a : QTwo) := by
  have ha' : a % 8 = 1 := by
    have := (ZMod.intCast_eq_intCast_iff' a 1 8).mp (by simpa using ha)
    simpa using this
  obtain ⟨z, hz⟩ := exists_sq_padic_of_mod_eight
    (p := (Rat.HeightOneSpectrum.primesEquiv placeTwo : ℕ)) natGenerator_placeTwo ha'
  let _ : Algebra ℚ QTwo := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo
  refine ⟨(Rat.HeightOneSpectrum.adicCompletion.padicEquiv placeTwo).symm z, ?_⟩
  rw [← map_pow, hz, map_intCast]

/-! ### The embedding `ℚ̄ → ℚ̄₂` behind `locMap` -/

section Embedding

variable (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- **The embedding `K̄ → K̄_v`** used by Mathlib's `Field.absoluteGaloisGroup.map` along
`K → K_v`, hence by `decompMap` and `locMap`. -/
def embAlg : AlgebraicClosure K →+* AlgebraicClosure (v.adicCompletion K) :=
  letI : Algebra K (v.adicCompletion K) := (algebraMap K (v.adicCompletion K)).toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)).toRingHom

/-- `embAlg ∘ decompMap σ = σ ∘ embAlg`. -/
theorem embAlg_decomp (σ : Gloc K v) (z : AlgebraicClosure K) :
    embAlg K v ((decompMap K v σ).toAlgHom z) = σ.toAlgHom (embAlg K v z) := by
  let _ : Algebra K (v.adicCompletion K) := (algebraMap K (v.adicCompletion K)).toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K) := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K)) := g.toAlgebra
  exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) (AlgebraicClosure K) z

/-- On `K_S`, `locMap σ` acts as `decompMap σ`. -/
theorem coe_galS_locMap (S : Set (HeightOneSpectrum (𝓞 K))) (σ : Gloc K v) (y : KS K S) :
    ((galS K S (locMap K S v σ) y : KS K S) : AlgebraicClosure K) =
      (decompMap K v σ).toAlgHom (y : AlgebraicClosure K) :=
  AlgEquiv.restrictNormal_commutes (F := K) (K₁ := AlgebraicClosure K)
    (K₂ := AlgebraicClosure K) (decompMap K v σ) (KS K S) y

end Embedding

section Points

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

/-- **`ℚ_S → ℚ̄₂`**, the restriction of `embAlg ℚ placeTwo`. -/
def embS : KS ℚ S →ₐ[ℚ] QbarTwo :=
  ((embAlg ℚ placeTwo).comp (algebraMap (KS ℚ S) (AlgebraicClosure ℚ))).toRatAlgHom

/-- `embS` is `embAlg` on the underlying element of `ℚ̄`. -/
theorem embS_apply (y : KS ℚ S) : embS S y = embAlg ℚ placeTwo (y : AlgebraicClosure ℚ) := rfl

/-- `embS ∘ locMap σ = σ ∘ embS`. -/
theorem embS_galS (σ : GTwo) (y : KS ℚ S) :
    embS S (galS ℚ S (locMap ℚ S placeTwo σ) y) = σ.toAlgHom (embS S y) := by
  rw [embS_apply, embS_apply, coe_galS_locMap, embAlg_decomp]

open scoped Classical in
/-- The point map along `embS` is equivariant along `locMap`. -/
theorem map_embS_galS (E : WeierstrassCurve ℚ) (σ : GTwo)
    (P : (E.baseChange (KS ℚ S)).toAffine.Point) :
    Affine.Point.map (W' := E) (embS S)
        (Affine.Point.map (W' := E) (galS ℚ S (locMap ℚ S placeTwo σ)).toAlgHom P) =
      Affine.Point.map (W' := E) (σ.toAlgHom.restrictScalars ℚ)
        (Affine.Point.map (W' := E) (embS S) P) := by
  have h : (embS S).comp (galS ℚ S (locMap ℚ S placeTwo σ)).toAlgHom =
      (σ.toAlgHom.restrictScalars ℚ).comp (embS S) :=
    AlgHom.ext fun y => embS_galS S σ y
  rw [Affine.Point.map_map, Affine.Point.map_map, h]

end Points

/-! ### The twisting isomorphism over `ℚ̄₂` -/

section Twist

variable (E : WeierstrassCurve ℚ) (d : ℚ) {t : QbarTwo}

/-- The change of variables `(x, y) ↦ (t² x, t³ y + t³ a₁/2 x + t³ a₃/2)` (`u = t`, `r = 0`). -/
def twistChange (ht : t ≠ 0) : VariableChange QbarTwo where
  u := Units.mk0 t ht
  r := 0
  s := t * algebraMap ℚ QbarTwo E.a₁ / 2
  t := t ^ 3 * algebraMap ℚ QbarTwo E.a₃ / 2

/-- `C_t • qtwist E d = E` over `ℚ̄₂`. -/
theorem twistChange_smul (ht : t ≠ 0) (htd : t ^ 2 = algebraMap ℚ QbarTwo d) :
    twistChange E ht • ((qtwist E d).baseChange QTwo).baseChange QbarTwo =
      E.baseChange QbarTwo := by
  have hd : ((d : ℚ) : QbarTwo) = t ^ 2 := by rw [htd, eq_ratCast]
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, twistChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, qtwist, baseChange,
    Units.val_inv_eq_inv_val, Units.val_mk0, b₂, b₄, b₆] <;>
    simp only [eq_ratCast, map_ratCast, map_div₀, map_mul, map_pow, map_ofNat, map_add, map_zero,
      hd] <;>
    field_simp <;> ring

open scoped Classical in
/-- **The twisting isomorphism** `E(ℚ̄₂) ≅ (qtwist E d)(ℚ̄₂)` for `t² = d`. -/
def twistCore (ht : t ≠ 0) (htd : t ^ 2 = algebraMap ℚ QbarTwo d) :
    (E.baseChange QbarTwo).toAffine.Point ≃+
      (((qtwist E d).baseChange QTwo).baseChange QbarTwo).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve QbarTwo ↦ V.toAffine.Point)
    (twistChange_smul E d ht htd).symm).trans
    (Affine.Point.addEquivVariableChange _ (twistChange E ht))

open scoped Classical in
/-- **Compatibility with the quadratic character**: if `σ t = ε t`, then
`twistCore (σ P) = ε · σ (twistCore P)`. -/
theorem twistCore_galois (ht : t ≠ 0) (htd : t ^ 2 = algebraMap ℚ QbarTwo d) (σ : GTwo)
    (e : ℤˣ) (hσ : σ.toAlgHom t = (e : ℤ) • t) (P : (E.baseChange QbarTwo).toAffine.Point) :
    twistCore E d ht htd (Affine.Point.map (W' := E) (σ.toAlgHom.restrictScalars ℚ) P) =
      (e : ℤ) • Affine.Point.map (W' := (qtwist E d).baseChange QTwo) σ.toAlgHom
        (twistCore E d ht htd P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, smul_zero]
  · rw [Affine.Point.map_some]
    simp only [twistCore, AddEquiv.trans_apply, AddEquiv.cast_apply,
      Affine.Point.coe_addEquivVariableChange]
    rw [Affine.Point.cast_some (twistChange_smul E d ht htd).symm,
      Affine.Point.cast_some (twistChange_smul E d ht htd).symm,
      Affine.Point.equivVariableChange_some, Affine.Point.equivVariableChange_some,
      Affine.Point.map_some]
    have hq : ∀ q : ℚ, σ.toAlgHom (algebraMap ℚ QbarTwo q) = algebraMap ℚ QbarTwo q := by
      intro q
      rw [eq_ratCast, map_ratCast]
    rcases Int.units_eq_one_or e with rfl | rfl
    · have h1 : σ.toAlgHom t = t := by simpa using hσ
      rw [Units.val_one, one_smul, Affine.Point.some.injEq]
      simp only [twistChange, Units.val_mk0, AlgHom.restrictScalars_apply, map_add, map_mul,
        map_pow, map_div₀, map_zero, map_ofNat, h1, hq]
      exact ⟨trivial, trivial⟩
    · have h1 : σ.toAlgHom t = -t := by simpa using hσ
      rw [Units.val_neg, Units.val_one, neg_one_zsmul, Affine.Point.neg_some,
        Affine.Point.some.injEq]
      simp only [twistChange, Units.val_mk0, AlgHom.restrictScalars_apply, map_add, map_mul,
        map_pow, map_div₀, map_zero, map_ofNat, h1, hq, Affine.negY]
      have ha1 : (((qtwist E d).baseChange QTwo).baseChange QbarTwo).a₁ = 0 := by
        simp [qtwist, baseChange]
      have ha3 : (((qtwist E d).baseChange QTwo).baseChange QbarTwo).a₃ = 0 := by
        simp [qtwist, baseChange]
      erw [ha1, ha3]
      constructor <;> ring

end Twist

end ZInQ.Manuscript.AppEK1

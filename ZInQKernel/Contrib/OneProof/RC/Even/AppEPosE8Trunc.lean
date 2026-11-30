import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCycTrunc
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTower

/-!
# Appendix E: the level-`n` truncation of the coefficient tower

`levelTruncHom nb h : R_k → 𝔽₂[[t]]/t^{2^n}` (for `n ≤ k + 1`): the trivial character on `G`, the
reduction `(ℤ/2^{k+1})[ℤ/2^{k+1}] → 𝔽₂[ℤ/2^n]` and `cycTruncAlgEquiv`. Composed with
`towLam : Λ[G] → R_k` it is the specialization used in E8, `Λ[G] → 𝔽₂[[t]] → 𝔽₂[[t]]/t^{2^n}`
(trivial character, coefficients mod two, truncation): `levelTruncHom_comp_towLam` (PROVED).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow

/-- Reduction of the coefficients `ℤ/2^{k+1} → ℤ/2`. -/
def zmodTwoOfPow (k : ℕ) : ZMod (2 ^ (k + 1)) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2)

/-- The reduction `ℤ/2^{k+1} → ℤ/2^n` of the cyclic groups, `n ≤ k + 1`. -/
def cycGroupRed {k n : ℕ} (h : n ≤ k + 1) : CycGroup (k + 1) →* CycGroup n :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ n))).toAddMonoidHom

theorem cycGroupRed_generator {k n : ℕ} (h : n ≤ k + 1) :
    cycGroupRed h (cycGenerator (k + 1)) = cycGenerator n := by
  change Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ n)) 1) =
    Multiplicative.ofAdd 1
  rw [map_one]

/-- `(ℤ/2^{k+1})[ℤ/2^{k+1}] → 𝔽₂[ℤ/2^n]`. -/
def cycLevelRed {k n : ℕ} (h : n ≤ k + 1) :
    cycLevel (k + 1) →+* MonoidAlgebra (ZMod 2) (CycGroup n) :=
  (MonoidAlgebra.mapDomainRingHom (ZMod 2) (cycGroupRed h)).comp
    (MonoidAlgebra.mapRingHom (CycGroup (k + 1)) (zmodTwoOfPow k))

theorem cycLevelRed_single {k n : ℕ} (h : n ≤ k + 1) (g : CycGroup (k + 1))
    (a : ZMod (2 ^ (k + 1))) :
    cycLevelRed h (MonoidAlgebra.single g a) = MonoidAlgebra.single (cycGroupRed h g) (zmodTwoOfPow k a) := by
  rw [cycLevelRed, RingHom.comp_apply, MonoidAlgebra.mapRingHom_single,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

/-- **The level-`n` truncation** `R_k → 𝔽₂[[t]]/t^{2^n}` at the trivial character. -/
def levelTruncHom (nb : ℕ) {k n : ℕ} (h : n ≤ k + 1) : towR nb k →+* truncRing (ZMod 2) (2 ^ n) :=
  (cycTruncAlgEquiv n).toRingEquiv.toRingHom.comp ((cycLevelRed h).comp (charTow 0 k))

/-- On the Iwasawa algebra: `ℤ₂[[T]] → (ℤ/2^{k+1})[ℤ/2^{k+1}] → 𝔽₂[ℤ/2^n] ≅ 𝔽₂[[t]]/t^{2^n}` is
reduction mod two followed by truncation (PROVED). -/
theorem levelTrunc_iwasawa {k n : ℕ} (h : n ≤ k + 1) :
    (cycTruncAlgEquiv n).toRingEquiv.toRingHom.comp ((cycLevelRed h).comp (iwasawaLevelMap (k + 1))) =
      (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod 2)) ^ (2 ^ n)})).comp
        (PowerSeries.map (PadicInt.toZMod (p := 2))) := by
  set φ₁ := (cycTruncAlgEquiv n).toRingEquiv.toRingHom.comp
    ((cycLevelRed h).comp (iwasawaLevelMap (k + 1)))
  set φ₂ := (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod 2)) ^ (2 ^ n)})).comp
    (PowerSeries.map (PadicInt.toZMod (p := 2)))
  have hX1 : φ₁ PowerSeries.X = truncT (2 ^ n) := by
    simp only [φ₁, RingHom.comp_apply, iwasawaLevelMap_X, iwasawaT, map_sub, map_one,
      MonoidAlgebra.of_apply, cycLevelRed_single, cycGroupRed_generator, map_one]
    change cycTruncAlgEquiv n (MonoidAlgebra.of (ZMod 2) (CycGroup n) (cycGenerator n)) - 1 = _
    rw [cycTruncAlgEquiv_generator, add_sub_cancel_left]
  have hX2 : φ₂ PowerSeries.X = truncT (2 ^ n) := by
    simp only [φ₂, RingHom.comp_apply, PowerSeries.map_X]
  have hC : ∀ a : ℤ_[2], φ₁ (PowerSeries.C a) = φ₂ (PowerSeries.C a) := by
    intro a
    simp only [φ₁, φ₂, RingHom.comp_apply, iwasawaLevelMap_C, iwasawaCoeffMap, PowerSeries.map_C]
    have e1 : (algebraMap (ZMod (2 ^ (k + 1))) (cycLevel (k + 1))) ((PadicInt.toZModPow (k + 1)) a) =
        MonoidAlgebra.single 1 ((PadicInt.toZModPow (k + 1)) a) := rfl
    have e2 : zmodTwoOfPow k ((PadicInt.toZModPow (k + 1)) a) = PadicInt.toZMod a := by
      rw [zmodTwoOfPow, ZMod.castHom_apply]
      exact PadicInt.cast_toZModPow_eq_toZMod (Nat.succ_ne_zero k) a
    have e3 : (MonoidAlgebra.single (1 : CycGroup n) (PadicInt.toZMod a) :
        MonoidAlgebra (ZMod 2) (CycGroup n)) = algebraMap (ZMod 2) _ (PadicInt.toZMod a) := rfl
    rw [e1, cycLevelRed_single, map_one, e2, e3]
    change (cycTruncAlgEquiv n) (algebraMap (ZMod 2) _ (PadicInt.toZMod a)) = _
    rw [AlgEquiv.commutes]
    rfl
  have hpoly : ∀ p : Polynomial ℤ_[2], φ₁ (p : PowerSeries ℤ_[2]) = φ₂ (p : PowerSeries ℤ_[2]) := by
    have hext : φ₁.comp Polynomial.coeToPowerSeries.ringHom = φ₂.comp Polynomial.coeToPowerSeries.ringHom :=
      Polynomial.ringHom_ext (fun a => by
        simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
        exact hC a) (by
        simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
        rw [hX1, hX2])
    intro p
    exact RingHom.congr_fun hext p
  ext f
  obtain ⟨g, hg⟩ : (PowerSeries.X : PowerSeries ℤ_[2]) ^ (2 ^ n) ∣
      f - ((PowerSeries.trunc (2 ^ n) f : Polynomial ℤ_[2]) : PowerSeries ℤ_[2]) :=
    PowerSeries.X_pow_dvd_iff.mpr fun m hm => by
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      simp [hm]
  have hf : f = ((PowerSeries.trunc (2 ^ n) f : Polynomial ℤ_[2]) : PowerSeries ℤ_[2]) +
      PowerSeries.X ^ (2 ^ n) * g := by
    rw [← hg]
    ring
  have h1 : φ₁ (PowerSeries.X ^ (2 ^ n)) = 0 := by rw [map_pow, hX1, truncT_pow]
  have h2 : φ₂ (PowerSeries.X ^ (2 ^ n)) = 0 := by rw [map_pow, hX2, truncT_pow]
  rw [hf, map_add, map_add, map_mul, map_mul, h1, h2, zero_mul, zero_mul, add_zero, add_zero]
  exact hpoly _

/-- **The truncation of the tower is the E8 specialization** (PROVED):
`Λ[G] → R_k → 𝔽₂[[t]]/t^{2^n}` equals `Λ[G] → 𝔽₂[[t]] → 𝔽₂[[t]]/t^{2^n}` (trivial character,
coefficients mod two, truncation). -/
theorem levelTruncHom_comp_towLam (nb : ℕ) {k n : ℕ} (h : n ≤ k + 1) :
    (levelTruncHom nb h).comp (towLam nb k) =
      (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod 2)) ^ (2 ^ n)})).comp
        ((PowerSeries.map (PadicInt.toZMod (p := 2))).comp
          (Outer.charEvalB (PowerSeries ℤ_[2]) (0 : Fin nb → ZMod 2)).toRingHom) := by
  have hiw := levelTrunc_iwasawa h
  refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) (fun g => ?_)
  · have hl : towLam nb k (AddMonoidAlgebra.single 0 r) =
        AddMonoidAlgebra.single 0 (iwasawaLevelMap (k + 1) r) :=
      AddMonoidAlgebra.mapRingHom_single _ _ _
    have hc : charTow (0 : Fin nb → ZMod 2) k
        (AddMonoidAlgebra.single 0 (iwasawaLevelMap (k + 1) r)) = iwasawaLevelMap (k + 1) r := by
      change charTowAlg (0 : Fin nb → ZMod 2) k
        (AddMonoidAlgebra.single 0 (iwasawaLevelMap (k + 1) r)) = _
      simp [charTowAlg, AddMonoidAlgebra.lift_single, sgnChar]
    have hr : (Outer.charEvalB (PowerSeries ℤ_[2]) (0 : Fin nb → ZMod 2))
        (AddMonoidAlgebra.single 0 r) = r := by
      rw [Outer.charEvalB_single]
      simp [chi]
    rw [RingHom.comp_apply, RingHom.comp_apply, hl, levelTruncHom, RingHom.comp_apply,
      RingHom.comp_apply, hc, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hr]
    exact RingHom.congr_fun hiw r
  · have hl : towLam nb k (AddMonoidAlgebra.single g 1) = AddMonoidAlgebra.single g 1 := by
      rw [towLam, AddMonoidAlgebra.mapRingHom_single, map_one]
    have hc : charTow (0 : Fin nb → ZMod 2) k (AddMonoidAlgebra.single g (1 : cycLevel (k + 1))) =
        1 := by
      change charTowAlg (0 : Fin nb → ZMod 2) k (AddMonoidAlgebra.single g 1) = _
      simp [charTowAlg, AddMonoidAlgebra.lift_single, sgnChar]
    have hr : (Outer.charEvalB (PowerSeries ℤ_[2]) (0 : Fin nb → ZMod 2))
        (AddMonoidAlgebra.single g 1) = 1 := by
      rw [Outer.charEvalB_single]
      simp [chi]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hl, levelTruncHom,
      hc, hr, map_one]

/-- The level truncation is onto (PROVED). -/
theorem levelTruncHom_surjective (nb : ℕ) {k n : ℕ} (h : n ≤ k + 1) :
    Function.Surjective (levelTruncHom nb h) := by
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨F, hF⟩ := PowerSeries.map_surjective (PadicInt.toZMod (p := 2))
    (ZMod.ringHom_surjective _) f
  refine ⟨towLam nb k (AddMonoidAlgebra.single 0 F), ?_⟩
  have := RingHom.congr_fun (levelTruncHom_comp_towLam nb h) (AddMonoidAlgebra.single 0 F)
  rw [RingHom.comp_apply] at this
  rw [this, RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Outer.charEvalB_single]
  simp [chi, hF]

/-- The specialized matrices agree (PROVED): for a matrix `DA` over `Λ[G]`,
`(DA mod R_k) mod t^{2^n}` is `truncMat` of the E8 specialization of `DA`. -/
theorem levelTrunc_matrix (nb : ℕ) {k n : ℕ} (h : n ≤ k + 1) {n₁ n₂ : ℕ}
    (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb)) :
    (DA.map (towLam nb k)).map (levelTruncHom nb h) =
      truncMat (DA.map ((PowerSeries.map (PadicInt.toZMod (p := 2))).comp
        (Outer.charEvalB (PowerSeries ℤ_[2]) (0 : Fin nb → ZMod 2)).toRingHom)) (2 ^ n) := by
  ext i j
  simp only [Matrix.map_apply, truncMat]
  exact RingHom.congr_fun (levelTruncHom_comp_towLam nb h) (DA i j)

end ZInQ.Manuscript.RC.Even.AppE

end

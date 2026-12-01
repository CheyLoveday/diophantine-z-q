import ZInQKernel.Contrib.OneProof.K16KatoSpPin

/-!
# The level-`n` projection `Λ → ℤ₂[G_n]`

`katoTheta n : fullIwasawaRing →+* ℤ_[2][G_n]` (`G_n = (ℤ/2^{n+2})ˣ`), characterized by
`katoTheta_red`: its reduction mod `2^k` is C2's `katoKOTheta n k`. Coefficients are the `2`-adic
limits (`PadicInt.lift`) of the compatible sequences of coefficients of `katoKOTheta n k`;
ring-hom-ness follows from the injectivity of the family of reductions (`katoTheta_ext`).

* `katoTheta_five`: `katoTheta n [5] = [5]`; `katoTheta_sign`: `katoTheta n [−1] = [−1]`.
* `katoNAH_smul_lvl`: `s ∈ Λ` acts on Kato's level `(n, k)` as
  `Σ_γ (katoTheta n s)_γ · katoKOActK σ_γ⁻¹` (coefficients mod `2^k`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- Compatible sequences in `∏_k ℤ/2^k`. -/
def katoZpSeq : Subring (∀ k : ℕ, ZMod (2 ^ k)) where
  carrier := {x | ∀ k1 k2 (h : k1 ≤ k2), ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ k1)) (x k2) = x k1}
  mul_mem' {a b} ha hb k1 k2 h := by
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, map_mul] at ha hb ⊢
    rw [ha k1 k2 h, hb k1 k2 h]
  one_mem' k1 k2 h := by simp only [Pi.one_apply, map_one]
  add_mem' {a b} ha hb k1 k2 h := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add] at ha hb ⊢
    rw [ha k1 k2 h, hb k1 k2 h]
  zero_mem' k1 k2 h := by simp only [Pi.zero_apply, map_zero]
  neg_mem' {a} ha k1 k2 h := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, map_neg] at ha ⊢
    rw [ha k1 k2 h]

/-- The `k`-th projection. -/
def katoZpSeqProj (k : ℕ) : katoZpSeq →+* ZMod (2 ^ k) :=
  (Pi.evalRingHom (fun k : ℕ => ZMod (2 ^ k)) k).comp katoZpSeq.subtype

theorem katoZpSeqProj_compat (k1 k2 : ℕ) (h : k1 ≤ k2) :
    (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ k1))).comp (katoZpSeqProj k2) = katoZpSeqProj k1 :=
  RingHom.ext fun x => x.2 k1 k2 h

/-- The `2`-adic limit of a compatible sequence. -/
def katoZpLim : katoZpSeq →+* ℤ_[2] := PadicInt.lift katoZpSeqProj_compat

theorem katoZpLim_spec (k : ℕ) (x : katoZpSeq) :
    PadicInt.toZModPow k (katoZpLim x) = (x : ∀ k : ℕ, ZMod (2 ^ k)) k :=
  RingHom.congr_fun (PadicInt.lift_spec katoZpSeqProj_compat k) x

/-- Reduction of `ℤ_[2][G_n]` mod `2^k`. -/
abbrev katoThetaRed (n k : ℕ) : MonoidAlgebra ℤ_[2] (FullGroup n) →+* MonoidAlgebra (ZMod (2 ^ k)) (FullGroup n) :=
  MonoidAlgebra.mapRingHom (FullGroup n) (PadicInt.toZModPow k)

theorem katoKOTheta_cast (n : ℕ) {k1 k2 : ℕ} (h : k1 ≤ k2) (s : fullIwasawaRing) :
    MonoidAlgebra.mapRingHom (FullGroup n) (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ k1)))
      (katoKOTheta n k2 s) = katoKOTheta n k1 s := by
  rw [katoKOTheta_eq n k2 (max n k2) (le_max_left _ _) (le_max_right _ _),
    katoKOTheta_eq n k1 (max n k2) (le_max_left _ _) (h.trans (le_max_right _ _)), ← RingHom.comp_apply]
  congr 1
  refine katoKO_ringHom_ext fun u r => ?_
  rw [RingHom.comp_apply, katoKORed_single, katoKORed_single, MonoidAlgebra.mapRingHom_single,
    ← RingHom.comp_apply]
  congr 1
  exact RingHom.congr_fun (RingHom.ext_zmod _ _) r

/-- The coefficient sequence of `s` at `γ`. -/
def katoThetaCoeff (n : ℕ) (s : fullIwasawaRing) (γ : FullGroup n) : katoZpSeq :=
  ⟨fun k => (katoKOTheta n k s).coeff γ, fun k1 k2 h => by
    have := congrArg (fun u : MonoidAlgebra (ZMod (2 ^ k1)) (FullGroup n) => u.coeff γ)
      (katoKOTheta_cast n h s)
    simpa only [MonoidAlgebra.coeff_mapRingHom] using this⟩

/-- The underlying function of `katoTheta n`. -/
def katoThetaFun (n : ℕ) (s : fullIwasawaRing) : MonoidAlgebra ℤ_[2] (FullGroup n) :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun γ => katoZpLim (katoThetaCoeff n s γ))

theorem katoThetaFun_red (n k : ℕ) (s : fullIwasawaRing) :
    katoThetaRed n k (katoThetaFun n s) = katoKOTheta n k s := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun γ => ?_)
  rw [MonoidAlgebra.coeff_mapRingHom]
  change PadicInt.toZModPow k (katoZpLim (katoThetaCoeff n s γ)) = _
  rw [katoZpLim_spec]
  rfl

/-- **Elements of `ℤ_[2][G_n]` are determined by their reductions.** -/
theorem katoTheta_ext {n : ℕ} {u v : MonoidAlgebra ℤ_[2] (FullGroup n)}
    (h : ∀ k, katoThetaRed n k u = katoThetaRed n k v) : u = v := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun γ => ?_)
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  have := congrArg (fun w : MonoidAlgebra (ZMod (2 ^ k)) (FullGroup n) => w.coeff γ) (h k)
  simpa only [MonoidAlgebra.coeff_mapRingHom] using this

/-- **The level-`n` projection `Λ → ℤ_[2][G_n]`.** -/
def katoTheta (n : ℕ) : fullIwasawaRing →+* MonoidAlgebra ℤ_[2] (FullGroup n) where
  toFun := katoThetaFun n
  map_one' := katoTheta_ext fun k => by rw [katoThetaFun_red, map_one, map_one]
  map_mul' s s' := katoTheta_ext fun k => by
    rw [map_mul, katoThetaFun_red, katoThetaFun_red, katoThetaFun_red, map_mul]
  map_zero' := katoTheta_ext fun k => by rw [katoThetaFun_red, map_zero, map_zero]
  map_add' s s' := katoTheta_ext fun k => by
    rw [map_add, katoThetaFun_red, katoThetaFun_red, katoThetaFun_red, map_add]

/-- **`katoTheta n` reduces to `katoKOTheta n k`.** -/
theorem katoTheta_red (n k : ℕ) (s : fullIwasawaRing) :
    katoThetaRed n k (katoTheta n s) = katoKOTheta n k s :=
  katoThetaFun_red n k s

theorem katoTheta_single_of {n : ℕ} {s : fullIwasawaRing} {γ : FullGroup n}
    (h : ∀ k, katoKOTheta n k s = MonoidAlgebra.single γ 1) :
    katoTheta n s = MonoidAlgebra.single γ 1 :=
  katoTheta_ext fun k => by rw [katoTheta_red, h k, MonoidAlgebra.mapRingHom_single, map_one]

/-- `katoTheta n [5] = [5]`. -/
theorem katoTheta_five (n : ℕ) : katoTheta n fullFiveLim = MonoidAlgebra.single (fullFive n) 1 :=
  katoTheta_single_of fun k => katoKOTheta_fullFiveLim n k

/-- `katoTheta n [−1] = [−1]`. -/
theorem katoTheta_sign (n : ℕ) : katoTheta n fullSign = MonoidAlgebra.single (-1) 1 :=
  katoTheta_single_of fun k => katoKOTheta_fullSign n k

/-- `katoTheta n (katoFullEquiv (1 + X)) = [5]`. -/
theorem katoTheta_one_add_X (n : ℕ) :
    katoTheta n (katoFullEquiv (1 + PowerSeries.X)) = MonoidAlgebra.single (fullFive n) 1 := by
  rw [katoFullEquiv_one_add_X, katoTheta_five]

/-- `katoTheta n (katoFullEquiv (C δ)) = [−1]`. -/
theorem katoTheta_deltaGen (n : ℕ) :
    katoTheta n (katoFullEquiv (PowerSeries.C (MonoidAlgebra.single deltaGen 1))) =
      MonoidAlgebra.single (-1) 1 := by
  rw [katoFullEquiv_C_deltaGen, katoTheta_sign]

variable (M : ℕ) [NeZero M] (q : ℕ) {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
  {t : ∀ m, A (m + 1) ⟶ A m} (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- **`s` acts on Kato's level `(n, k)` through `katoTheta n s`.** -/
theorem katoNAH_smul_lvl (s : fullIwasawaRing) (n k : ℕ) (x : katoNAHMod M q t hA) :
    ((s • x : katoNAHMod M q t hA) : katoKOH M q A t).1 n k =
      ∑ γ : FullGroup n, (PadicInt.toZModPow k ((katoTheta n s).coeff γ)).val •
        (katoKOActK M q n ((deltaCChi n).symm γ)⁻¹ ((katoKOSheaf M).obj (A k))).hom
          ((x : katoKOH M q A t).1 n k) := by
  change katoKOLevelAct k (katoKOLevel_torsion M q hA n k) (katoNAKatoG M q A n k)
      (katoKOTheta n k s) _ = _
  have hsum : katoTheta n s = ∑ γ : FullGroup n, MonoidAlgebra.single γ ((katoTheta n s).coeff γ) :=
    MonoidAlgebra.coeff_injective (by
      rw [MonoidAlgebra.coeff_sum]
      simp only [MonoidAlgebra.coeff_single]
      exact (Finsupp.univ_sum_single _).symm)
  conv_lhs => rw [← katoTheta_red n k s, hsum, map_sum, map_sum]
  erw [AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [MonoidAlgebra.mapRingHom_single]
  exact katoKOLevelAct_single _ _ _ _ _ _

end ZInQ.Manuscript.RC.KatoSupport

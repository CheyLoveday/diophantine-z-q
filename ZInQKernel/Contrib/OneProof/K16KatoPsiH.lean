import ZInQKernel.Contrib.OneProof.K16KatoPsiLevel

/-! # Twisting Kato's global objects by a character of `Gal(ℚ(ζ₈)/ℚ)`: cohomology and limits

Continuation of `K16KatoPsiLevel` (same conventions). PROVED:

* `katoPsiNu n m`, the level characters `γ ↦ ψ̄(γ mod 8) ∈ ℤ/2^m`, and **`katoPsiTau ψ̄`**, the
  ring automorphism of `Λ = fullIwasawaRing` which is `katoTwistBy (katoPsiNu k k)` on
  `ℤ/2^k[G_k]` (`katoPsiTau_proj`); with `katoTwistBy_single` it sends `[γ]_k ↦ ψ̄(γ mod 8)[γ]_k`;
* `katoPsiTheta n m`: `H^q(Y, j_* galoisSheaf Φ)` on our levels, compatible with both transitions
  and with the `ℤ/2^m[G_n]`-actions up to the twist;
* `katoPsiThetaD`: the induced map of diagonal limits, semilinear for `katoPsiTau`, injective;
* **`katoPsiTwH`**: `katoNATH M T ρ₀ hc₀ q →ₛₗ[katoPsiTau ψ̄] katoNATH M T ρ₁ hc₁ q` (natural
  action), **`katoPsiTwH_injective`**, and `katoPsiTwH_smul_lam` over `KatoLam`;
* `katoPsi_continuous`: `ψ · ρ₀` is continuous when `ρ₀` is.

Local instances: `galoisSheaf` and `H^q(Y, j_* -)` are additive.
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open CategoryTheory Opposite
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit
  ZInQ.Contrib.K16KatoModular ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois

/-! ## The ring automorphism -/

section Tau

variable (ψb : FullGroup 1 →* ℤˣ)

/-- `γ ↦ ψ̄(γ mod 8)` in `ℤ/2^m` on `G_n` (trivial for `n = 0`). -/
def katoPsiNu (n m : ℕ) : FullGroup n →* ZMod (2 ^ m) :=
  ((Int.castRingHom (ZMod (2 ^ m))).toMonoidHom.comp (Units.coeHom ℤ)).comp (katoPsiC ψb n)

theorem katoPsiNu_apply (n m : ℕ) (γ : FullGroup n) :
    katoPsiNu ψb n m γ = ((katoPsiC ψb n γ : ℤ) : ZMod (2 ^ m)) :=
  rfl

theorem katoPsiNu_compat (k : ℕ) (u : FullGroup (k + 1)) :
    cycCoeffReduction k (katoPsiNu ψb (k + 1) (k + 1) u) =
      katoPsiNu ψb k k (fullGroupReduction k u) := by
  rcases k with _ | k
  · have : Subsingleton (ZMod (2 ^ 0)) := ZMod.subsingleton_iff.mpr (by norm_num)
    exact Subsingleton.elim _ _
  · rw [katoPsiNu_apply, katoPsiNu_apply, map_intCast, ← katoKOGroupRed_succ, katoPsiC_red]

theorem katoPsiNu_mul_self (k : ℕ) : katoPsiNu ψb k k * katoPsiNu ψb k k = 1 := by
  ext γ
  rw [MonoidHom.mul_apply, katoPsiNu_apply, ← Int.cast_mul, katoPsi_units_mul_self, Int.cast_one,
    MonoidHom.one_apply]

/-- **The twist `[γ] ↦ ψ̄(γ mod 8) [γ]` of `Λ`** (an involution). -/
def katoPsiTau : fullIwasawaRing ≃+* fullIwasawaRing :=
  RingEquiv.ofRingHom (katoTwLim (fun k => katoPsiNu ψb k k) (katoPsiNu_compat ψb))
    (katoTwLim (fun k => katoPsiNu ψb k k) (katoPsiNu_compat ψb))
    (RingHom.ext fun l => Subtype.ext (funext fun k => by
      change katoTwistBy (katoPsiNu ψb k k) (katoTwistBy (katoPsiNu ψb k k)
        (seqRingLimProj fullTransition k l)) = seqRingLimProj fullTransition k l
      rw [katoTwistBy_comp, katoPsiNu_mul_self, katoTwistBy_one]))
    (RingHom.ext fun l => Subtype.ext (funext fun k => by
      change katoTwistBy (katoPsiNu ψb k k) (katoTwistBy (katoPsiNu ψb k k)
        (seqRingLimProj fullTransition k l)) = seqRingLimProj fullTransition k l
      rw [katoTwistBy_comp, katoPsiNu_mul_self, katoTwistBy_one]))

/-- `katoPsiTau` on the level `ℤ/2^k[G_k]`. -/
theorem katoPsiTau_proj (k : ℕ) (l : fullIwasawaRing) :
    seqRingLimProj fullTransition k (katoPsiTau ψb l) =
      katoTwistBy (katoPsiNu ψb k k) (seqRingLimProj fullTransition k l) :=
  rfl

/-- `katoKORed k k k` is the identity. -/
theorem katoPsi_red_refl (k : ℕ) (x : fullLevel k) : katoKORed k k k le_rfl le_rfl x = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact map_zero _
  | add a b ha hb => rw [map_add, ha, hb]
  | single u r =>
    rw [katoKORed_single]
    congr 1
    · apply Units.ext
      change ZMod.castHom _ (ZMod (2 ^ (k + 2))) (u : ZMod (2 ^ (k + 2))) = (u : ZMod (2 ^ (k + 2)))
      rw [ZMod.castHom_apply, ZMod.cast_id', id]
    · rw [ZMod.castHom_apply, ZMod.cast_id', id]

theorem katoPsiTau_theta (k : ℕ) (l : fullIwasawaRing) :
    katoKOTheta k k (katoPsiTau ψb l) = katoTwistBy (katoPsiNu ψb k k) (katoKOTheta k k l) := by
  rw [katoKOTheta_eq k k k le_rfl le_rfl, katoKOTheta_eq k k k le_rfl le_rfl, katoPsiTau_proj,
    katoPsi_red_refl, katoPsi_red_refl]

/-- `ι ∘ τ ∘ ι = τ` (`ψ̄(γ⁻¹) = ψ̄(γ)`). -/
theorem katoPsiTau_inv (l : fullIwasawaRing) :
    katoNAInv (katoPsiTau ψb (katoNAInv l)) = katoPsiTau ψb l := by
  apply Subtype.ext
  funext k
  change katoNAInvLevel k (katoTwistBy (katoPsiNu ψb k k) (katoNAInvLevel k
    (seqRingLimProj fullTransition k l))) = katoTwistBy (katoPsiNu ψb k k)
      (seqRingLimProj fullTransition k l)
  generalize seqRingLimProj fullTransition k l = x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single u r =>
    rw [katoNAInvLevel_single, katoTwistBy_single, katoNAInvLevel_single, inv_inv,
      katoTwistBy_single, katoPsiNu_apply, katoPsiNu_apply, katoPsiC_inv]

end Tau

variable (M : ℕ) [NeZero M] (q : ℕ)

/-- `galoisSheaf` is additive (local instance). -/
local instance katoPsiSheaf_additive : (katoKOSheaf M).Additive := by
  have := (genericAdjunction (katoGTEtaQ M) katoGTOmega).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

/-- `H^q(Y, j_*(-))` is additive (local instance). -/
local instance katoPsiHqY_additive : (katoK16HqY ℚ M q).Additive := katoK16HqY_additive ℚ M q

variable (ψb : FullGroup 1 →* ℤˣ) (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hψ : ∀ σ, ψ σ = ψb (deltaCChi 1 (katoGBQ 1 σ)))
  (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ₀ ρ₁ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (hρ : ∀ σ, ρ₁ σ = (((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • ρ₀ σ)
  (hc₀ : KatoContinuous T ρ₀) (hc₁ : KatoContinuous T ρ₁)

/-! ## Our levels -/

/-- **`Θ = H^q(Y, j_* galoisSheaf Φ)`** on our level `(n, m)`. -/
def katoPsiTheta (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) :
    katoKOOursLevel M q (katoNATA T ρ₀ hc₀) n m ⟶ katoKOOursLevel M q (katoNATA T ρ₁ hc₁) n m :=
  (katoK16HqY ℚ M q).map ((katoKOSheaf M).map (katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn))

/-- **Translation**: `g₁(γ) ∘ Θ = c(γ) · Θ ∘ g₀(γ)`. -/
theorem katoPsiTheta_act (n m : ℕ) (hn : 1 ≤ n ∨ m = 0) (γ : FullGroup n)
    (y : katoKOOursLevel M q (katoNATA T ρ₀ hc₀) n m) :
    katoKOOursG M q (katoNATA T ρ₁ hc₁) n m γ
        ((katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn).hom y) =
      katoPsiCG ψb n ((deltaCChi n).symm γ) •
        (katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn).hom
          (katoKOOursG M q (katoNATA T ρ₀ hc₀) n m γ y) := by
  rw [katoKOOursG, katoKOOursG, katoKOGroupHom_apply, katoKOGroupHom_apply, katoPsiTheta,
    ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, katoPsiPhi_translate, Functor.map_zsmul,
    Functor.map_zsmul]
  rfl

/-- **The `ℤ/2^m[G_n]`-actions**: `Θ ∘ a = twist(a) ∘ Θ`. -/
theorem katoPsiTheta_levelAct (n m : ℕ) (hn : 1 ≤ n ∨ m = 0)
    (a : MonoidAlgebra (ZMod (2 ^ m)) (FullGroup n))
    (y : katoKOOursLevel M q (katoNATA T ρ₀ hc₀) n m) :
    (katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn).hom
        (katoKOLevelAct m (katoKOOurs_torsion M q (katoNATA_tors T ρ₀ hc₀) n m)
          (katoKOOursG M q (katoNATA T ρ₀ hc₀) n m) a y) =
      katoKOLevelAct m (katoKOOurs_torsion M q (katoNATA_tors T ρ₁ hc₁) n m)
        (katoKOOursG M q (katoNATA T ρ₁ hc₁) n m) (katoTwistBy (katoPsiNu ψb n m) a)
        ((katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn).hom y) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact map_zero _
  | add a b ha hb =>
    rw [map_add, map_add, map_add]
    change (katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn).hom (_ + _) = _ + _
    rw [map_add]
    exact congrArg₂ (· + ·) ha hb
  | single γ r =>
    rw [katoTwistBy_single, katoKOLevelAct_single, katoKOLevelAct_single, map_nsmul,
      katoPsiTheta_act]
    have hc : katoPsiCG ψb n ((deltaCChi n).symm γ) = (katoPsiC ψb n γ : ℤ) := by
      rw [katoPsiCG, MulEquiv.apply_symm_apply]
    rw [hc, ← natCast_zsmul, ← natCast_zsmul, smul_smul]
    refine katoPsi_zsmul_congr (katoKOOurs_torsion M q (katoNATA_tors T ρ₁ hc₁) n m) ?_ _
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, katoPsiNu_apply, mul_assoc, ← Int.cast_mul, katoPsi_units_mul_self,
      Int.cast_one, mul_one]

/-- **Tower transitions**. -/
theorem katoPsiTheta_tn (n m : ℕ) (hn : 1 ≤ n ∨ m = 0)
    (y : katoKOOursLevel M q (katoNATA T ρ₀ hc₀) (n + 1) m) :
    (katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn).hom
        (katoKOOursTn M q (katoNATA T ρ₀ hc₀) n m y) =
      katoKOOursTn M q (katoNATA T ρ₁ hc₁) n m
        ((katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (n + 1) m (Or.inl (by omega))).hom y) := by
  rw [katoKOOursTn, katoKOOursTn, katoPsiTheta, katoPsiTheta]
  change ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOBProj n).app _)) ≫
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        (katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn))).hom y =
    ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
      (katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (n + 1) m (Or.inl (by omega)))) ≫
        (katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOBProj n).app _))).hom y
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    katoPsiPhi_proj]

/-- **Coefficient transitions**. -/
theorem katoPsiTheta_tm (n m : ℕ) (hn : 1 ≤ n)
    (y : katoKOOursLevel M q (katoNATA T ρ₀ hc₀) n (m + 1)) :
    (katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m (Or.inl hn)).hom
        (katoKOOursTm M q (katoNATA T ρ₀ hc₀) (katoNATτ T ρ₀ hc₀) n m y) =
      katoKOOursTm M q (katoNATA T ρ₁ hc₁) (katoNATτ T ρ₁ hc₁) n m
        ((katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n (m + 1) (Or.inl hn)).hom y) := by
  rw [katoKOOursTm, katoKOOursTm, katoPsiTheta, katoPsiTheta]
  change ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
      ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoNATτ T ρ₀ hc₀ m))) ≫
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        (katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m (Or.inl hn)))).hom y =
    ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
      (katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n (m + 1) (Or.inl hn))) ≫
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoNATτ T ρ₁ hc₁ m)))).hom y
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    katoPsiPhi_red ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ n m hn]

theorem katoPsi_diag_hn (k : ℕ) : 1 ≤ k ∨ k = 0 := by omega

/-! ## The diagonal limits -/

/-- **The induced map of diagonal limits.** -/
def katoPsiThetaD (y : katoTwDiag M q T ρ₀ hc₀) : katoTwDiag M q T ρ₁ hc₁ :=
  ⟨fun k => (katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k (katoPsi_diag_hn k)).hom (y.1 k),
    (mem_seqLim _).mpr fun k => by
      have hy := (katoKODbl_diagStep _ _ k _).symm.trans ((mem_seqLim _).mp y.2 k)
      refine (katoKODbl_diagStep _ _ k _).trans ?_
      change katoKOOursTn M q (katoNATA T ρ₁ hc₁) k k (katoKOOursTm M q (katoNATA T ρ₁ hc₁)
          (katoNATτ T ρ₁ hc₁) (k + 1) k ((katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (k + 1) (k + 1)
            (katoPsi_diag_hn (k + 1))).hom (y.1 (k + 1)))) =
        (katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k (katoPsi_diag_hn k)).hom (y.1 k)
      exact ((congrArg (katoKOOursTn M q (katoNATA T ρ₁ hc₁) k k)
        (katoPsiTheta_tm M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (k + 1) k (by omega) (y.1 (k + 1))).symm).trans
          (katoPsiTheta_tn M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k (katoPsi_diag_hn k) _).symm).trans
        (congrArg _ hy)⟩

theorem katoPsiThetaD_smul (l : fullIwasawaRing) (y : katoTwDiag M q T ρ₀ hc₀) :
    katoPsiThetaD M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (l • y) =
      katoPsiTau ψb l • katoPsiThetaD M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ y := by
  apply Subtype.ext
  funext k
  change (katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k (katoPsi_diag_hn k)).hom
      (katoKOLevelAct k (katoKOOurs_torsion M q (katoNATA_tors T ρ₀ hc₀) k k)
        (katoKOOursG M q (katoNATA T ρ₀ hc₀) k k) (katoKOTheta k k l) (y.1 k)) =
    katoKOLevelAct k (katoKOOurs_torsion M q (katoNATA_tors T ρ₁ hc₁) k k)
      (katoKOOursG M q (katoNATA T ρ₁ hc₁) k k) (katoKOTheta k k (katoPsiTau ψb l))
      ((katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k (katoPsi_diag_hn k)).hom (y.1 k))
  refine (katoPsiTheta_levelAct M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k _ _ _).trans ?_
  exact congrArg (fun a => katoKOLevelAct k (katoKOOurs_torsion M q (katoNATA_tors T ρ₁ hc₁) k k)
      (katoKOOursG M q (katoNATA T ρ₁ hc₁) k k) a
        ((katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k (katoPsi_diag_hn k)).hom (y.1 k)))
    (katoPsiTau_theta ψb k l).symm

theorem katoPsiThetaD_add (y y' : katoTwDiag M q T ρ₀ hc₀) :
    katoPsiThetaD M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (y + y') =
      katoPsiThetaD M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ y + katoPsiThetaD M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ y' :=
  Subtype.ext (funext fun _ => map_add _ _ _)

include hρ in
theorem katoPsi_hρ_symm (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    ρ₀ σ = (((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • ρ₁ σ := by
  rw [hρ, smul_smul, ← Int.cast_mul, katoPsi_units_mul_self, Int.cast_one, one_smul]

theorem katoPsiThetaD_injective :
    Function.Injective (katoPsiThetaD M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁) := by
  intro y y' hy
  apply Subtype.ext
  funext k
  have hk := congrArg (fun z : katoTwDiag M q T ρ₁ hc₁ => z.1 k) hy
  have e : katoPsiPhi ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k (katoPsi_diag_hn k) ≫
      katoPsiPhi ψb ψ hψ T ρ₁ ρ₀ (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀ k k (katoPsi_diag_hn k) =
        𝟙 _ := by
    ext f
    revert f
    intro (f : katoTowG k → katoNATLevel T ρ₀ k)
    funext x
    change katoPsiCG ψb k x • katoTwCast T k ρ₁ ρ₀ (katoPsiCG ψb k x • katoTwCast T k ρ₀ ρ₁ (f x)) =
      f x
    rw [map_zsmul, katoTwCast_cast, smul_smul, katoPsiCG_mul_self, one_smul]
  have e2 : katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k (katoPsi_diag_hn k) ≫
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map (katoPsiPhi ψb ψ hψ T ρ₁ ρ₀
        (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀ k k (katoPsi_diag_hn k))) = 𝟙 _ := by
    rw [katoPsiTheta, ← Functor.map_comp, ← Functor.map_comp, e, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  have hz : ∀ z, ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map (katoPsiPhi ψb ψ hψ T ρ₁ ρ₀
      (fun σ => katoPsi_hρ_symm ψ T ρ₀ ρ₁ hρ σ) hc₁ hc₀ k k (katoPsi_diag_hn k)))).hom
        ((katoPsiTheta M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ k k (katoPsi_diag_hn k)).hom z) = z :=
    fun z => congrArg (fun g => g.hom z) e2
  rw [← hz (y.1 k), ← hz (y'.1 k)]
  exact congrArg _ hk

/-! ## Kato's objects -/

theorem katoTwToKO_smul_full (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (hc : KatoContinuous T ρ) (l : fullIwasawaRing) (x : katoNATH M T ρ hc q) :
    katoTwToKO M q T ρ hc (l • x) = katoNAInv l • katoTwToKO M q T ρ hc x := by
  apply (katoNAHModAddEquiv M q (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)).injective
  rw [katoTwToKO, katoTwToKO, AddEquiv.apply_symm_apply, katoNAHModAddEquiv_smul,
    AddEquiv.apply_symm_apply, katoNAInv_invol]

theorem katoTwE_smul_full (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (hc : KatoContinuous T ρ) (l : fullIwasawaRing) (x : katoNATH M T ρ hc q) :
    katoTwE M q T ρ hc (l • x) = katoNAInv l • katoTwE M q T ρ hc x := by
  rw [katoTwE, katoTwToKO_smul_full, LinearEquiv.map_smul]
  rfl

theorem katoTwE_map_add (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (hc : KatoContinuous T ρ) (x x' : katoNATH M T ρ hc q) :
    katoTwE M q T ρ hc (x + x') = katoTwE M q T ρ hc x + katoTwE M q T ρ hc x' := by
  rw [katoTwE, katoTwToKO, map_add, LinearEquiv.map_add]
  rfl

/-- **The twist map `𝐇^q(T, ρ₀) → 𝐇^q(T, ψ ρ₀)`**, `katoPsiTau`-semilinear (natural action). -/
def katoPsiTwH :
    katoNATH M T ρ₀ hc₀ q →ₛₗ[(katoPsiTau ψb : fullIwasawaRing →+* fullIwasawaRing)]
      katoNATH M T ρ₁ hc₁ q where
  toFun x := katoTwEInv M q T ρ₁ hc₁
    (katoPsiThetaD M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (katoTwE M q T ρ₀ hc₀ x))
  map_add' x x' := by
    apply katoTwE_injective M q T ρ₁ hc₁
    rw [katoTwE_map_add, katoTwE_map_add, katoTwE_inv, katoTwE_inv, katoTwE_inv, katoPsiThetaD_add]
  map_smul' l x := by
    apply katoTwE_injective M q T ρ₁ hc₁
    change katoTwE M q T ρ₁ hc₁ (katoTwEInv M q T ρ₁ hc₁ _) =
      katoTwE M q T ρ₁ hc₁ (katoPsiTau ψb l • katoTwEInv M q T ρ₁ hc₁ _)
    rw [katoTwE_smul_full, katoTwE_smul_full, katoTwE_inv, katoTwE_inv, katoPsiThetaD_smul,
      ← katoPsiTau_inv ψb l, katoNAInv_invol]

theorem katoPsiTwH_injective : Function.Injective (katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁) := by
  intro x x' h
  have h' := congrArg (katoTwE M q T ρ₁ hc₁) h
  change katoTwE M q T ρ₁ hc₁ (katoTwEInv M q T ρ₁ hc₁ _) =
    katoTwE M q T ρ₁ hc₁ (katoTwEInv M q T ρ₁ hc₁ _) at h'
  rw [katoTwE_inv, katoTwE_inv] at h'
  exact katoTwE_injective M q T ρ₀ hc₀ (katoPsiThetaD_injective M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ h')

/-- The same over `KatoLam` (through `katoFullEquiv`). -/
theorem katoPsiTwH_smul_lam (r : KatoLam) (x : katoNATH M T ρ₀ hc₀ q) :
    katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (r • x) =
      (katoFullEquiv.symm (katoPsiTau ψb (katoFullEquiv r))) •
        katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x := by
  change katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (katoFullEquiv r • x) =
    katoFullEquiv (katoFullEquiv.symm (katoPsiTau ψb (katoFullEquiv r))) • _
  rw [RingEquiv.apply_symm_apply, LinearMap.map_smulₛₗ]
  rfl

/-! ## Continuity -/

include hψ hρ in
/-- **`ψ · ρ₀` is continuous when `ρ₀` is.** -/
theorem katoPsi_continuous (hc : KatoContinuous T ρ₀) : KatoContinuous T ρ₁ := by
  refine katoTw_continuous_smul hc ((Units.map (Int.castRingHom ℤ_[2]).toMonoidHom).comp ψ)
    (fun n => ?_) (fun σ => by rw [hρ]; rfl)
  have e : {σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega | PadicInt.toZModPow n
      ((((Units.map (Int.castRingHom ℤ_[2]).toMonoidHom).comp ψ) σ : ℤ_[2]ˣ) : ℤ_[2]) = 1} =
      katoGBQ 1 ⁻¹' {x | PadicInt.toZModPow n (((ψb (deltaCChi 1 x) : ℤ) : ℤ_[2])) = 1} := by
    ext σ
    change PadicInt.toZModPow n (((ψ σ : ℤ) : ℤ_[2])) = 1 ↔ _
    rw [hψ]
    rfl
  rw [e]
  exact (isOpen_discrete _).preimage (katoGBQ_continuous 1)

end ZInQ.Contrib.K16KatoTwist

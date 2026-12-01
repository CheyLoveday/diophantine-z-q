import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosEllTower
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosE8Wire

/-!
# Appendix E: the level-`n` coefficients of the tower of `E_ℓ` are two induced modules

For the tower of `E_ℓ` (`ellTowerData`) and the level truncation `f_n : R_n → 𝔽₂[[t]]/t^{2^n}`
(`levelTruncHom`), `M_n ⊗_{R_n} 𝔽₂[[t]]/t^{2^n} ≅ Ind_n × Ind_n` as `G_S`-modules
(`nonempty_ellLevelCoef_equiv`, PROVED):
* coordinates in the basis `t_i ⊗ 1` (`towMCoord`); `G_S` acts on them by the weight `f_n(wt σ)`,
  because it acts trivially on `T_n / 2` (the rational two-torsion, E7.4);
* `f_n(wt σ) = [κ̄(σ)]⁻¹` with `κ̄ = κ_n mod 2^n` (`levelTruncHom_wt`);
* `𝔽₂[[t]]/t^{2^n} ≅ 𝔽₂[ℤ/2^n] ≅ Ind_n`, `a ↦ (x ↦ a(κ̄'(x)⁻¹))`, where `κ̄' : G_S/H_n ≅ ℤ/2^n`
  (`ker κ̄ = H_n`).
This discharges the input `hcoef` of `e8_tower` (`ellTower_hcoef`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.EtaleGaloisComparison TensorProduct

attribute [local instance high] ZInQ.Contrib.GaloisPT.ksDecEq

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.zmodTwoAlgebra
  ZInQ.Manuscript.RC.Even.AppE.ellT.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.ellT.instModule
  ZInQ.Manuscript.RC.Even.AppE.ellT.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.ellT.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.ellT.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.ellT.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.ellT.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.ellT.instFinite
  ZInQ.Manuscript.RC.Even.AppE.ellTorsionOne.instModule
  ZInQ.Manuscript.RC.Even.AppE.ellTorsionOne.instModuleTow
  ZInQ.Manuscript.RC.Even.AppE.ellTorsionOne.instIsScalarTower
  ZInQ.Manuscript.RC.Even.AppE.isLocalHom_towAug
  ZInQ.Manuscript.RC.Even.AppE.towM_smulCommClass
  ZInQ.Manuscript.RC.Even.AppE.tensorDistribMulAction

attribute [local instance] tensorTopologicalSpace tensorDiscreteTopology
  tensorSMulCommClass tensorContinuousSMul

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalRing_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalHom_towRho
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM

attribute [local instance] ZInQ.Manuscript.RC.Even.E7.indAddCommGroup
  ZInQ.Manuscript.RC.Even.E7.indModule ZInQ.Manuscript.RC.Even.E7.indTop
  ZInQ.Manuscript.RC.Even.E7.indDiscrete ZInQ.Manuscript.RC.Even.E7.indAction
  ZInQ.Manuscript.RC.Even.E7.indSMulComm ZInQ.Manuscript.RC.Even.E7.indContSMulR
  ZInQ.Manuscript.RC.Even.E7.indContSMul ZInQ.Manuscript.RC.Even.E7.indFinite

section Coord

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (k : ℕ) {A : Type} [CommRing A]
  (φ : towR nb k →+* A)

/-- The coordinates of `t ⊗ r` in the basis `t_i ⊗ 1` (PROVED). -/
theorem towBasis_repr_tmul (t : D.T k) (r : towR nb k) (i : Fin 2) :
    (towBasis D k).repr (TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) t r) i =
      r * algebraMap (ZMod (2 ^ (k + 1))) (towR nb k) ((towBasisT D k).repr t i) := by
  rw [towBasis, TwTensor.basis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm]
  change ((Algebra.TensorProduct.basis (towR nb k) (towBasisT D k)).repr (r ⊗ₜ t)) i = _
  rw [Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
    smul_eq_mul]

/-- **The coordinates of `M_k ⊗_{R_k} A`** in the basis `t_i ⊗ 1`. -/
def towMCoord : TensorProduct (towR nb k) (towM D k) (E5.resS φ) ≃ₗ[towR nb k] (Fin 2 → E5.resS φ) :=
  (TensorProduct.congr (towBasis D k).equivFun (LinearEquiv.refl _ _)) ≪≫ₗ
    TensorProduct.comm _ _ _ ≪≫ₗ TensorProduct.piScalarRight (towR nb k) (towR nb k) (E5.resS φ) (Fin 2)

theorem towMCoord_tmul (m : towM D k) (a : E5.resS φ) (i : Fin 2) :
    towMCoord D k φ (m ⊗ₜ a) i = (show A from φ ((towBasis D k).repr m i) * (show A from a)) := by
  simp [towMCoord]
  rfl

/-- **`G_S` acts on the coordinates through the weight** (PROVED), provided it acts trivially on the
basis coordinates of `T_k` after `φ`. -/
theorem towMCoord_gsmul
    (hT : ∀ (σ : GS S) (t : D.T k) (i : Fin 2),
      φ (algebraMap (ZMod (2 ^ (k + 1))) (towR nb k) ((towBasisT D k).repr (σ • t) i)) =
        φ (algebraMap (ZMod (2 ^ (k + 1))) (towR nb k) ((towBasisT D k).repr t i)))
    (σ : GS S) (x : TensorProduct (towR nb k) (towM D k) (E5.resS φ)) (i : Fin 2) :
    (show A from towMCoord D k φ (σ • x) i) = φ (D.wt k σ) * (show A from towMCoord D k φ x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul m a =>
    induction m using TwTensor.induction with
    | tmul t r =>
      rw [tensor_smul_tmul, towM_gsmul_tmul, towMCoord_tmul, towMCoord_tmul, towBasis_repr_tmul,
        towBasis_repr_tmul]
      simp only [map_mul, hT, mul_assoc]
      exact mul_assoc _ _ (show A from a)
    | add m₁ m₂ h₁ h₂ =>
      have e1 : towMCoord D k φ (σ • ((m₁ + m₂) ⊗ₜ[towR nb k] a)) i =
          towMCoord D k φ (σ • (m₁ ⊗ₜ[towR nb k] a)) i +
            towMCoord D k φ (σ • (m₂ ⊗ₜ[towR nb k] a)) i := by
        rw [TensorProduct.add_tmul, smul_add, map_add, Pi.add_apply]
      have e2 : towMCoord D k φ ((m₁ + m₂) ⊗ₜ[towR nb k] a) i =
          towMCoord D k φ (m₁ ⊗ₜ[towR nb k] a) i + towMCoord D k φ (m₂ ⊗ₜ[towR nb k] a) i := by
        rw [TensorProduct.add_tmul, map_add, Pi.add_apply]
      change (show A from towMCoord D k φ (σ • ((m₁ + m₂) ⊗ₜ[towR nb k] a)) i) =
        φ (D.wt k σ) * (show A from towMCoord D k φ ((m₁ + m₂) ⊗ₜ[towR nb k] a) i)
      rw [e1, e2]
      change (show A from towMCoord D k φ (σ • (m₁ ⊗ₜ[towR nb k] a)) i) +
          (show A from towMCoord D k φ (σ • (m₂ ⊗ₜ[towR nb k] a)) i) =
        φ (D.wt k σ) * ((show A from towMCoord D k φ (m₁ ⊗ₜ[towR nb k] a) i) +
          (show A from towMCoord D k φ (m₂ ⊗ₜ[towR nb k] a) i))
      rw [h₁, h₂, mul_add]
  | add x y hx hy =>
    have e1 : towMCoord D k φ (σ • (x + y)) i =
        towMCoord D k φ (σ • x) i + towMCoord D k φ (σ • y) i := by
      rw [smul_add, map_add, Pi.add_apply]
    have e2 : towMCoord D k φ (x + y) i = towMCoord D k φ x i + towMCoord D k φ y i := by
      rw [map_add, Pi.add_apply]
    change (show A from towMCoord D k φ (σ • (x + y)) i) =
      φ (D.wt k σ) * (show A from towMCoord D k φ (x + y) i)
    rw [e1, e2]
    change (show A from towMCoord D k φ (σ • x) i) + (show A from towMCoord D k φ (σ • y) i) =
      φ (D.wt k σ) * ((show A from towMCoord D k φ x i) + (show A from towMCoord D k φ y i))
    rw [hx, hy, mul_add]

end Coord

section ModTwo

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (k : ℕ)

/-- The coordinates of `T_k ⊗ ℤ/2` (PROVED): reduction of the basis coordinates. -/
def towTModTwoCoord : TensorProduct (ZMod (2 ^ (k + 1))) (D.T k) (ZMod 2) ≃ₗ[ZMod (2 ^ (k + 1))]
    (Fin 2 → ZMod 2) :=
  (TensorProduct.congr (towBasisT D k).equivFun (LinearEquiv.refl _ _)) ≪≫ₗ
    TensorProduct.comm _ _ _ ≪≫ₗ TensorProduct.piScalarRight _ _ (ZMod 2) (Fin 2)

theorem towTModTwoCoord_tmul (t : D.T k) (i : Fin 2) :
    towTModTwoCoord D k (t ⊗ₜ (1 : ZMod 2)) i =
      ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2) ((towBasisT D k).repr t i) := by
  simp [towTModTwoCoord]
  rw [Algebra.smul_def, mul_one]
  rfl

/-- **Trivial action modulo two forces the coordinates to agree modulo two** (PROVED). -/
theorem cast_repr_gsmul_of_triv
    (htriv : ∀ (σ : GS S) (t : D.T k), (σ • t) ⊗ₜ[ZMod (2 ^ (k + 1))] (1 : ZMod 2) =
      t ⊗ₜ[ZMod (2 ^ (k + 1))] (1 : ZMod 2))
    (σ : GS S) (t : D.T k) (i : Fin 2) :
    ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2) ((towBasisT D k).repr (σ • t) i) =
      ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2) ((towBasisT D k).repr t i) := by
  rw [← towTModTwoCoord_tmul, ← towTModTwoCoord_tmul, htriv]

end ModTwo

section Weight

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb)

theorem intCast_unit_eq_one_of_two (A : Type) [Ring A] [Algebra (ZMod 2) A] (u : ℤˣ) :
    ((u : ℤ) : A) = 1 := by
  rcases Int.units_eq_one_or u with h | h
  · rw [h, Units.val_one, Int.cast_one]
  · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    have h1 : (-1 : A) = algebraMap (ZMod 2) A (-1) := by rw [map_neg, map_one]
    rw [h1, show (-1 : ZMod 2) = 1 by decide, map_one]

/-- **The weight after the level truncation** (PROVED): `f_n(wt σ) = [κ̄(σ)]⁻¹`. -/
theorem levelTruncHom_wt (n : ℕ) (σ : GS S) :
    levelTruncHom nb (Nat.le_succ n) (D.wt n σ) =
      cycTruncAlgEquiv n (MonoidAlgebra.of (ZMod 2) (IwasawaLimit.CycGroup n)
        (cycGroupRed (Nat.le_succ n) (D.κ n σ))⁻¹) := by
  have hs : sgnChar (0 : Fin nb → ZMod 2) (D.ψ σ) = 1 := by
    ext
    simp [sgnChar]
  have h1 : charTow (0 : Fin nb → ZMod 2) n (D.wt n σ) =
      ((D.χ₀ σ : ℤ) : IwasawaLimit.cycLevel (n + 1)) *
        MonoidAlgebra.of (ZMod (2 ^ (n + 1))) (IwasawaLimit.CycGroup (n + 1)) (D.κ n σ)⁻¹ := by
    rw [PosTowerData.wt_apply, map_mul, map_mul, map_intCast, charTow_of, hs, charTow_algebraMap,
      Units.val_one, Int.cast_one, mul_one]
  have h2 : cycLevelRed (Nat.le_succ n) (((D.χ₀ σ : ℤ) : IwasawaLimit.cycLevel (n + 1)) *
        MonoidAlgebra.of (ZMod (2 ^ (n + 1))) (IwasawaLimit.CycGroup (n + 1)) (D.κ n σ)⁻¹) =
      MonoidAlgebra.of (ZMod 2) (IwasawaLimit.CycGroup n) (cycGroupRed (Nat.le_succ n) (D.κ n σ))⁻¹ := by
    rw [map_mul, map_intCast, intCast_unit_eq_one_of_two, one_mul, MonoidAlgebra.of_apply,
      cycLevelRed_single, map_inv, map_one, MonoidAlgebra.of_apply]
  change (cycTruncAlgEquiv n) (cycLevelRed (Nat.le_succ n) (charTow 0 n (D.wt n σ))) = _
  rw [h1, h2]

end Weight

section Ind

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

/-- `κ̄ = κ_n mod 2^n`. -/
abbrev ellKappaBar : GS S →* IwasawaLimit.CycGroup n :=
  (cycGroupRed (Nat.le_succ n)).comp (ellKappa h2 n)

theorem ellKappaBar_eq_iff (a b : GS S) :
    ellKappaBar h2 n a = ellKappaBar h2 n b ↔ a⁻¹ * b ∈ E7.HE7 h2 n := by
  rw [← ellKappaRed_ker h2 (Nat.le_succ n), MonoidHom.mem_ker, map_mul, map_inv,
    inv_mul_eq_one]

/-- **`G_S / H_n ≅ ℤ/2^n` through `κ̄`** (PROVED: `ker κ̄ = H_n`, `κ̄` onto). -/
def ellQuotEquiv : GS S ⧸ E7.HE7 h2 n ≃ IwasawaLimit.CycGroup n :=
  Equiv.ofBijective
    (fun x => Quotient.liftOn' x (ellKappaBar h2 n) (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab
      exact (ellKappaBar_eq_iff h2 n a b).mpr hab))
    ⟨fun x y hxy => by
      induction x using QuotientGroup.induction_on with
      | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
      exact QuotientGroup.eq.mpr ((ellKappaBar_eq_iff h2 n a b).mp hxy),
    fun c => by
      obtain ⟨a, rfl⟩ := ellKappaRed_surjective h2 (Nat.le_succ n) c
      exact ⟨(a : GS S ⧸ E7.HE7 h2 n), rfl⟩⟩

theorem ellQuotEquiv_mk (a : GS S) :
    ellQuotEquiv h2 n (a : GS S ⧸ E7.HE7 h2 n) = ellKappaBar h2 n a := rfl

theorem ellQuotEquiv_smul (σ : GS S) (x : GS S ⧸ E7.HE7 h2 n) :
    ellQuotEquiv h2 n (σ⁻¹ • x) = (ellKappaBar h2 n σ)⁻¹ * ellQuotEquiv h2 n x := by
  induction x using QuotientGroup.induction_on with
  | H a =>
  rw [MulAction.Quotient.smul_mk, ellQuotEquiv_mk, ellQuotEquiv_mk, smul_eq_mul, map_mul, map_inv]

/-- **`𝔽₂[[t]]/t^{2^n} ≅ Ind_n`**, `s ↦ (x ↦ coefficient of s at κ̄'(x)⁻¹)`. -/
def ellIndEquiv : truncRing (ZMod 2) (2 ^ n) ≃+ E7.IndE7 h2 n :=
  (cycTruncAlgEquiv n).symm.toAddEquiv.trans (MonoidAlgebra.coeffAddEquiv.trans
    ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (IwasawaLimit.CycGroup n)).toAddEquiv.trans
      ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
        ((ellQuotEquiv h2 n).trans (Equiv.inv _))).toAddEquiv.trans (AddEquiv.refl _))))

theorem indEv_ellIndEquiv (s : truncRing (ZMod 2) (2 ^ n)) (x : GS S ⧸ E7.HE7 h2 n) :
    E7.indEv h2 n (ellIndEquiv h2 n s) x =
      ((cycTruncAlgEquiv n).symm s).coeff (ellQuotEquiv h2 n x)⁻¹ := rfl

/-- **The induced identification is equivariant** (PROVED): multiplication by `[κ̄(σ)]⁻¹`
corresponds to the action of `σ` on `Ind_n`. -/
theorem ellIndEquiv_mul (σ : GS S) (s : truncRing (ZMod 2) (2 ^ n)) :
    ellIndEquiv h2 n (cycTruncAlgEquiv n (MonoidAlgebra.of (ZMod 2) (IwasawaLimit.CycGroup n)
      (ellKappaBar h2 n σ)⁻¹) * s) = σ • ellIndEquiv h2 n s := by
  refine E7.ind_ext h2 n fun x => ?_
  rw [E7.indEv_smul, indEv_ellIndEquiv, indEv_ellIndEquiv, map_mul, AlgEquiv.symm_apply_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_inv,
    ellQuotEquiv_smul, mul_inv_rev, inv_inv, mul_comm]

end Ind

section Ell

variable (ℓ : ℕ) {N : ℕ} (fam : BinaryFamily N) (hℓ : ℓ ≠ 0)
  [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)

/-- `G_S` acts trivially on `T_n ⊗ ℤ/2` (PROVED, the rational two-torsion). -/
theorem ellTower_triv (n : ℕ) (σ : GS (k16S (ellFamilyM ℓ fam)))
    (t : (ellTowerData ℓ fam hℓ hM W hW hgood).T n) :
    (σ • t) ⊗ₜ[ZMod (2 ^ (n + 1))] (1 : ZMod 2) = t ⊗ₜ[ZMod (2 ^ (n + 1))] (1 : ZMod 2) := by
  have h := ellT_modTwo_triv_gsmul _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood hℓ n σ
    (t ⊗ₜ[ZMod (2 ^ (n + 1))] (1 : ZMod 2))
  exact (ellT_modTwo_triv _ ℓ hM W hW (two_mem_ellS ℓ fam hℓ) hgood hℓ n).injective h

/-- The truncation on scalars from `ℤ/2^{n+1}` is reduction mod two (PROVED). -/
theorem levelTruncHom_algebraMap (nb n : ℕ) (z : ZMod (2 ^ (n + 1))) :
    levelTruncHom nb (Nat.le_succ n) (algebraMap (ZMod (2 ^ (n + 1))) (towR nb n) z) =
      algebraMap (ZMod 2) (truncRing (ZMod 2) (2 ^ n))
        (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero n)) (ZMod 2) z) := by
  have h := RingHom.ext_zmod ((levelTruncHom nb (Nat.le_succ n)).comp
    (algebraMap (ZMod (2 ^ (n + 1))) (towR nb n)))
    ((algebraMap (ZMod 2) (truncRing (ZMod 2) (2 ^ n))).comp
      (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero n)) (ZMod 2)))
  exact RingHom.congr_fun h z

/-- The hypothesis of `towMCoord_gsmul` for the tower of `E_ℓ` (PROVED). -/
theorem ellTower_hT (n : ℕ) (σ : GS (k16S (ellFamilyM ℓ fam)))
    (t : (ellTowerData ℓ fam hℓ hM W hW hgood).T n) (i : Fin 2) :
    levelTruncHom fam.b (Nat.le_succ n) (algebraMap (ZMod (2 ^ (n + 1))) (towR fam.b n)
      ((towBasisT (ellTowerData ℓ fam hℓ hM W hW hgood) n).repr (σ • t) i)) =
    levelTruncHom fam.b (Nat.le_succ n) (algebraMap (ZMod (2 ^ (n + 1))) (towR fam.b n)
      ((towBasisT (ellTowerData ℓ fam hℓ hM W hW hgood) n).repr t i)) := by
  rw [levelTruncHom_algebraMap, levelTruncHom_algebraMap,
    cast_repr_gsmul_of_triv _ n (ellTower_triv ℓ fam hℓ hM W hW hgood n) σ t i]

/-- **The level coefficients of the tower of `E_ℓ` are two induced modules**. -/
def ellLevelCoefEquiv (n : ℕ) :
    TensorProduct (towR fam.b n) (towM (ellTowerData ℓ fam hℓ hM W hW hgood) n)
      (E5.resS (levelTruncHom fam.b (Nat.le_succ n))) ≃+
      (E7.IndE7 (two_mem_ellS ℓ fam hℓ) n × E7.IndE7 (two_mem_ellS ℓ fam hℓ) n) :=
  (towMCoord _ n _).toAddEquiv.trans
    ((LinearEquiv.piFinTwo (towR fam.b n)
      (fun _ => E5.resS (levelTruncHom fam.b (Nat.le_succ n)))).toAddEquiv.trans
      (AddEquiv.prodCongr (ellIndEquiv (two_mem_ellS ℓ fam hℓ) n)
        (ellIndEquiv (two_mem_ellS ℓ fam hℓ) n)))

/-- The identification is `G_S`-equivariant (PROVED). -/
theorem ellLevelCoefEquiv_smul (n : ℕ) (σ : GS (k16S (ellFamilyM ℓ fam)))
    (x : TensorProduct (towR fam.b n) (towM (ellTowerData ℓ fam hℓ hM W hW hgood) n)
      (E5.resS (levelTruncHom fam.b (Nat.le_succ n)))) :
    ellLevelCoefEquiv ℓ fam hℓ hM W hW hgood n (σ • x) =
      σ • ellLevelCoefEquiv ℓ fam hℓ hM W hW hgood n x := by
  have hc : ∀ i : Fin 2, (show truncRing (ZMod 2) (2 ^ n) from
      towMCoord _ n (levelTruncHom fam.b (Nat.le_succ n)) (σ • x) i) =
      cycTruncAlgEquiv n (MonoidAlgebra.of (ZMod 2) (IwasawaLimit.CycGroup n)
        (ellKappaBar (two_mem_ellS ℓ fam hℓ) n σ)⁻¹) *
        (show truncRing (ZMod 2) (2 ^ n) from towMCoord _ n _ x i) := fun i => by
    have h := towMCoord_gsmul _ n (levelTruncHom fam.b (Nat.le_succ n))
      (ellTower_hT ℓ fam hℓ hM W hW hgood n) σ x i
    rw [levelTruncHom_wt] at h
    exact h
  refine Prod.ext ?_ ?_
  · exact (congrArg (ellIndEquiv (two_mem_ellS ℓ fam hℓ) n) (hc 0)).trans
      (ellIndEquiv_mul (two_mem_ellS ℓ fam hℓ) n σ _)
  · exact (congrArg (ellIndEquiv (two_mem_ellS ℓ fam hℓ) n) (hc 1)).trans
      (ellIndEquiv_mul (two_mem_ellS ℓ fam hℓ) n σ _)

/-- **The coefficient input `hcoef` of `e8_tower`, for the tower of `E_ℓ`** (PROVED). -/
theorem ellTower_hcoef (n : ℕ) (i : ℤ) :
    Nonempty ((posC (k16S (ellFamilyM ℓ fam)) (towR fam.b n)
      (TensorProduct (towR fam.b n) (towM (ellTowerData ℓ fam hℓ hM W hW hgood) n)
        (E5.resS (levelTruncHom fam.b (Nat.le_succ n))))).homology i ≃+
      ((posC (k16S (ellFamilyM ℓ fam)) (ZMod 2) (E7.IndE7 (two_mem_ellS ℓ fam hℓ) n)).homology i ×
        (posC (k16S (ellFamilyM ℓ fam)) (ZMod 2) (E7.IndE7 (two_mem_ellS ℓ fam hℓ) n)).homology i)) :=
  nonempty_hcoef_of_equiv (two_mem_ellS ℓ fam hℓ) n (ellLevelCoefEquiv ℓ fam hℓ hM W hW hgood n)
    (ellLevelCoefEquiv_smul ℓ fam hℓ hM W hW hgood n) i

/-- **E5 and E8 for the coefficient tower of `E_ℓ`** (PROVED): compatible minimal two-term models of
the positive complexes at every level, with one matrix `DA` over `Λ[G]`, such that `DA ⊗ 𝒪₀[G]` is
onto and `n₁ = 2 + n₂`.

Explicit inputs: the printed leaves NSW (8.6.10)(ii), (8.3.4), (8.3.11)(ii), (iii) and Weber's
theorem (`hN`, `hL1`–`hL3`, `hWeb`); the integral finiteness of `H¹`, `H²` of `G_S` with the level
coefficients (`h1`, `h2`, supplied by 2.13(a) and the printed 2.9 leaf); and the inputs of the
`T`-side (Milne's 8.1 for `E_ℓ`, an integral model, good reduction outside `S`). -/
theorem ellTower_e5_e8 (hN : NSW8610ii (k16S (ellFamilyM ℓ fam)))
    (hL1 : E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ n, E7.NSW8311ii (two_mem_ellS ℓ fam hℓ) n)
    (hL3 : ∀ n, E7.NSW8311iii (two_mem_ellS ℓ fam hℓ) n)
    (hWeb : E7.WeberE7 (two_mem_ellS ℓ fam hℓ))
    (h1 : ∀ k, Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1
      (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
        (towM (ellTowerData ℓ fam hℓ hM W hW hgood) k)))))
    (h2 : ∀ k, Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 2
      (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
        (towM (ellTowerData ℓ fam hℓ hM W hW hgood) k))))) :
    ∃ (n₁ n₂ : ℕ) (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing fam.b))
      (Dk : ∀ k, Matrix (Fin n₂) (Fin n₁) (towR fam.b k))
      (g : ∀ k, twoTermComplex (Dk k) ⟶ posC (k16S (ellFamilyM ℓ fam)) (towR fam.b k)
        (towM (ellTowerData ℓ fam hℓ hM W hW hgood) k)),
      (∀ k, QuasiIso (g k)) ∧ (∀ k, (Dk k).map (IsLocalRing.residue (towR fam.b k)) = 0) ∧
      (∀ k, DA.map (towLam fam.b k) = Dk k) ∧
      Function.Surjective (DA.map (Outer.lamGroupToOuter fam.b)).mulVecLin ∧ n₁ = 2 + n₂ := by
  obtain ⟨n₁, n₂, DA, Dk, g, hg, hres, hDA, -⟩ :=
    exists_tower_twoTerm_models (ellTowerData ℓ fam hℓ hM W hW hgood) hN (two_mem_ellS ℓ fam hℓ)
      h1 h2 (fun k i hi1 hi2 => ellTowerData_hresZ ℓ fam hℓ hM W hW hgood hN k i hi1 hi2)
  obtain ⟨hsurj, hn⟩ := e8_tower (ellTowerData ℓ fam hℓ hM W hW hgood) (two_mem_ellS ℓ fam hℓ) hN
    hL1 hL2 hL3 hWeb DA Dk hDA g hg (ellTower_hcoef ℓ fam hℓ hM W hW hgood)
  exact ⟨n₁, n₂, DA, Dk, g, hg, hres, hDA, hsurj, hn⟩

end Ell

end ZInQ.Manuscript.RC.Even.AppE

end

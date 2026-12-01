import ZInQKernel.Contrib.OneProof.GaloisTpRealLevels
import ZInQKernel.Contrib.OneProof.GaloisSixTermHypW
import ZInQKernel.Contrib.OneProof.GaloisSixTermWitness
import ZInQKernel.Contrib.OneProof.GaloisCentralEll
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowerReal
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowerEllT
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowerGal
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCoeff
import ZInQKernel.Contrib.OneProof.RC.Even.K16CoeffActions
import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateLevelsTwist
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneEcurve
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilne81All
import ZInQKernel.Contrib.OneProof.RC.Even.ConstituentOutputConcrete
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteATwist

/-! # The real eigenbasis of the twisted curve and the module `T_p` of the six-term construction

* `realCoordsOfBasis`, `exists_realCoords_ecurve`: real coordinates on the 2-power torsion tower of `E_ℓ` over
  `K_S`, from the real eigenbasis `ellRealSplit_basis` (complex conjugation `= diag(1, -1)`, compatible along
  the tower);
* `TwistData.ψ`, `RealCoords.twist`: transport to the quadratic twist `E_h = ellE ℓ h` through `Q̄`
  (`E_h[2ⁿ] ≅ E_ℓ[2ⁿ]` as groups, complex conjugation acting by `χ(c) · conj` with `χ` the quadratic character
  of `√h`, i.e. by `sign(h) · conj`; for `h < 0` the two coordinates are exchanged);
* `TwistData.untwistWP`: the Weil pairing data of `E_ℓ` from that of the twist;
* for the six-term construction `hS.toHyp.C` (`S = ellS N h U`), for either sign of `h`:
  `EllSixTermHypW.tp_equiv` (`T_p` cyclic over `ℤ₂` and `T_p ≃ ℤ₂` sending the generator to `1`),
  `EllSixTermHypW.tp_cyclic` (cyclic with a nonzero generator), `EllSixTermHypW.natCard_HR0`
  (`#H⁰(G_ℝ, E_h[2ⁿ⁺¹]) = 2ⁿ⁺²`), `EllSixTermHypW.natCard_A` (`#E_h[2ⁿ] = 4ⁿ`), and the full real 2-torsion
  `EllSixTermHypW.conj_two_torsion` / `EllSixTermHypW.realCoords`.
-/

set_option autoImplicit false

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53

noncomputable section

namespace ZInQ.Contrib.GaloisPT.TpReal

open ZInQ.Contrib.GaloisPT

attribute [local instance] AppE.ellT.instAddCommGroup AppE.ellT.instModule AppE.ellT.instDistribMulAction
  AppE.ellT.instSMulCommClass

/-! ### Level zero -/

section
attribute [local instance 2000] ksDecEq

theorem towerA_zero_eq_zero (S : Finset ℕ) (E : WeierstrassCurve ℚ) (P : ↑(towerA S E 0).obj.V) : P = 0 := by
  have h := (Submodule.mem_torsionBy_iff _ _).1 P.2
  simp only [pow_zero, Nat.cast_one] at h
  exact Subtype.ext ((one_smul ℤ _).symm.trans h)

end

theorem subsingleton_zmod_two_pow_zero : Subsingleton (ZMod (2 ^ 0)) :=
  ZMod.subsingleton_iff.2 (pow_zero 2)

attribute [local instance] subsingleton_zmod_two_pow_zero

/-- The coordinates at level zero (both sides are trivial). -/
def zeroCoord (S : Finset ℕ) (E : WeierstrassCurve ℚ) :
    ↑(towerA S E 0).obj.V ≃+ ZMod (2 ^ 0) × ZMod (2 ^ 0) where
  toFun _ := 0
  invFun _ := 0
  left_inv P := (towerA_zero_eq_zero S E P).symm
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := (add_zero 0).symm

/-! ### Untwisted coordinates from the real eigenbasis -/

section Untwisted

variable (S : Finset ℕ) (ℓ : ℕ)

theorem basis_two_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin 2) R M) (x : M) : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
  conv_lhs => rw [← b.sum_repr x]
  rw [Fin.sum_univ_two]

theorem basis_two_repr {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin 2) R M) (a c : R) :
    b.repr (a • b 0 + c • b 1) 0 = a ∧ b.repr (a • b 0 + c • b 1) 1 = c := by
  simp

/-- The transition `ellTau` reduces scalars. -/
theorem ellTau_smul (k : ℕ) (a : ZMod (2 ^ (k + 1 + 1))) (x : AppE.ellT S ℓ (k + 1)) :
    AppE.ellTau S ℓ k (a • x) =
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 1))) (ZMod (2 ^ (k + 1))) a • AppE.ellTau S ℓ k x := by
  rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul, map_nsmul, ZMod.natCast_zmod_val a,
    ZMod.castHom_apply, ZMod.cast_eq_val, Nat.cast_smul_eq_nsmul]

variable {S ℓ}

/-- Coordinates at level `k + 1` from a basis of `ellT S ℓ k`. -/
def basisCoord {k : ℕ} (b : Module.Basis (Fin 2) (ZMod (2 ^ (k + 1))) (AppE.ellT S ℓ k)) :
    AppE.ellT S ℓ k ≃+ ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1)) :=
  b.equivFun.toAddEquiv.trans (LinearEquiv.finTwoArrow (ZMod (2 ^ (k + 1))) (ZMod (2 ^ (k + 1)))).toAddEquiv

theorem basisCoord_apply {k : ℕ} (b : Module.Basis (Fin 2) (ZMod (2 ^ (k + 1))) (AppE.ellT S ℓ k))
    (x : AppE.ellT S ℓ k) : basisCoord b x = (b.repr x 0, b.repr x 1) := rfl

theorem basisCoord_conj {k : ℕ} (b : Module.Basis (Fin 2) (ZMod (2 ^ (k + 1))) (AppE.ellT S ℓ k))
    (hb : E7.conjE7 S • b 0 = b 0 ∧ E7.conjE7 S • b 1 = -(b 1)) (x : AppE.ellT S ℓ k) :
    basisCoord b (E7.conjE7 S • x) = ((basisCoord b x).1, -(basisCoord b x).2) := by
  rw [basisCoord_apply, basisCoord_apply]
  conv_lhs => rw [basis_two_eq b x]
  rw [smul_add, smul_comm, smul_comm (E7.conjE7 S) _ (b 1), hb.1, hb.2, smul_neg,
    ← neg_smul, (basis_two_repr b _ _).1, (basis_two_repr b _ _).2]

theorem basisCoord_tau {k : ℕ} (b : (k : ℕ) → Module.Basis (Fin 2) (ZMod (2 ^ (k + 1))) (AppE.ellT S ℓ k))
    (htau : ∀ k i, AppE.ellTau S ℓ k (b (k + 1) i) = b k i) (x : AppE.ellT S ℓ (k + 1)) :
    basisCoord (b k) (AppE.ellTau S ℓ k x) =
      (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 1))) (ZMod (2 ^ (k + 1))) (basisCoord (b (k + 1)) x).1,
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 1))) (ZMod (2 ^ (k + 1))) (basisCoord (b (k + 1)) x).2) := by
  rw [basisCoord_apply, basisCoord_apply]
  conv_lhs => rw [basis_two_eq (b (k + 1)) x]
  rw [map_add, ellTau_smul, ellTau_smul, htau, htau, (basis_two_repr (b k) _ _).1,
    (basis_two_repr (b k) _ _).2]

/-- **Real coordinates on the untwisted tower**, from a real eigenbasis compatible along the tower. -/
def realCoordsOfBasis (b : (k : ℕ) → Module.Basis (Fin 2) (ZMod (2 ^ (k + 1))) (AppE.ellT S ℓ k))
    (hconj : ∀ k, E7.conjE7 S • b k 0 = b k 0 ∧ E7.conjE7 S • b k 1 = -(b k 1))
    (htau : ∀ k i, AppE.ellTau S ℓ k (b (k + 1) i) = b k i) : RealCoords S (Ecurve ℓ) where
  coord n := match n with
    | 0 => zeroCoord S (Ecurve ℓ)
    | k + 1 => basisCoord (b k)
  coord_conj n P := by
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ k => exact basisCoord_conj (b k) (hconj k) P
  coord_trans n P := by
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ k => exact basisCoord_tau b htau P

/-- **Real coordinates on the tower of `E_ℓ`** (from `ellRealSplit_basis`). -/
theorem exists_realCoords_ecurve [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) S)
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ) (h2 : 2 ∈ S)
    (hgood : ∀ p, Nat.Prime p → p ∉ S → padicValRat p (Ecurve ℓ).Δ = 0)
    (hWP : (n : ℕ) → 2 ≤ n → WeilPairingData S (Ecurve ℓ) n) : Nonempty (RealCoords S (Ecurve ℓ)) := by
  obtain ⟨b, hconj, htau⟩ := AppE.ellRealSplit_basis S ℓ hM W hW h2 hgood hWP
  exact ⟨realCoordsOfBasis b hconj htau⟩

end Untwisted

/-! ### Transport to the quadratic twist -/

attribute [local instance 2000] ksDecEq

/-- Level `n` of the tower over `K_S`, as a subgroup of points (definitionally the tower level). -/
abbrev Lvl (S : Finset ℕ) (E : WeierstrassCurve ℚ) (n : ℕ) : Type :=
  ↥(@ellTorsion E ↥(KS S) _ _ (ksDecEq S) n)

/-- The coordinates of `RealCoords` on the subgroup-of-points form of the levels. -/
def RealCoords.lcoord {S : Finset ℕ} {E : WeierstrassCurve ℚ} (C : RealCoords S E) (n : ℕ) :
    Lvl S E n ≃+ ZMod (2 ^ n) × ZMod (2 ^ n) :=
  C.coord n

theorem RealCoords.lcoord_conj {S : Finset ℕ} {E : WeierstrassCurve ℚ} (C : RealCoords S E) (n : ℕ)
    (P : Lvl S E n) :
    C.lcoord n (ksGalTors S E n (E7.conjE7 S) P) = ((C.lcoord n P).1, -(C.lcoord n P).2) :=
  C.coord_conj n P

theorem RealCoords.lcoord_trans {S : Finset ℕ} {E : WeierstrassCurve ℚ} (C : RealCoords S E) (n : ℕ)
    (P : Lvl S E (n + 1)) :
    C.lcoord n (towerMap S E (towerU S E n) P) =
      (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n)) (C.lcoord (n + 1) P).1,
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n)) (C.lcoord (n + 1) P).2) :=
  C.coord_trans n P

/-- The data of the twist transport at a prime set `S`: models, Milne 8.1 and good reduction outside `S` for
`E_ℓ` and its twist `E_h`, and a square root of `h` in `Q̄`. -/
structure TwistData (S : Finset ℕ) (ℓ : ℕ) (h : ℤ) [(Ecurve ℓ).IsElliptic] [(ellE ℓ h).IsElliptic] where
  hM : MilneEC2Prop81C (Ecurve ℓ) S
  W : WeierstrassCurve ℤ
  hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ
  hM' : MilneEC2Prop81C (ellE ℓ h) S
  W' : WeierstrassCurve ℤ
  hW' : W'.map (Int.castRingHom ℚ) = ellE ℓ h
  h2 : 2 ∈ S
  hgood : ∀ p, Nat.Prime p → p ∉ S → padicValRat p (Ecurve ℓ).Δ = 0
  hgood' : ∀ p, Nat.Prime p → p ∉ S → padicValRat p (ellE ℓ h).Δ = 0
  s : ZInQ.Contrib.K16CoeffSheaf.Qb
  hs : s ^ 2 = ((h : ℚ) : ZInQ.Contrib.K16CoeffSheaf.Qb)
  hs0 : s ≠ 0

/-- On points over `Q̄`, the transition of the tower is multiplication by 2. -/
theorem coe_ksTorsMap_towerMap {S : Finset ℕ} (E : WeierstrassCurve ℚ) (n : ℕ) (Q : Lvl S E (n + 1)) :
    ((ksTorsMap S E n (towerMap S E (towerU S E n) Q) : _) : ellPoints E ZInQ.Contrib.K16CoeffSheaf.Qb) =
      (2 : ℤ) • ((ksTorsMap S E (n + 1) Q : _) : ellPoints E ZInQ.Contrib.K16CoeffSheaf.Qb) := by
  change ksPtMap S E ((towerMap S E (towerU S E n) Q : Lvl S E n) : ellPoints E ↥(KS S)) =
    (2 : ℤ) • ksPtMap S E ((Q : Lvl S E (n + 1)) : ellPoints E ↥(KS S))
  rw [coe_towerU_apply]
  exact map_zsmul (ksPtMap S E) 2 _

theorem ecurve_a₁ (ℓ : ℕ) : (Ecurve ℓ).a₁ = 0 := rfl

theorem ecurve_a₃ (ℓ : ℕ) : (Ecurve ℓ).a₃ = 0 := rfl

namespace TwistData

variable {S : Finset ℕ} {ℓ : ℕ} {h : ℤ} [(Ecurve ℓ).IsElliptic] [(ellE ℓ h).IsElliptic]
  (T : TwistData S ℓ h)

/-- **The twist isomorphism** `E_ℓ[2ⁿ](K_S) ≃ E_h[2ⁿ](K_S)` (through `Q̄`). -/
def ψ (n : ℕ) : Lvl S (Ecurve ℓ) n ≃+ Lvl S (ellE ℓ h) n :=
  ((ksTorsEquiv S (Ecurve ℓ) T.hM T.W T.hW T.h2 T.hgood n).trans
    (ellTorsionTwistEquiv (Ecurve ℓ) ZInQ.Contrib.K16CoeffSheaf.Qb n (quadChar T.s T.hs T.hs0))).trans
    (ExpStar.coeffLevelEquiv ℓ h S T.hM' T.W' T.hW' T.h2 T.hgood' T.s T.hs T.hs0 n)

theorem ksTorsMap_ψ (n : ℕ) (P : Lvl S (Ecurve ℓ) n) :
    ksTorsMap S (ellE ℓ h) n (T.ψ n P) =
      ExpStar.qtwistTwistEquiv (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) T.s T.hs T.hs0 n
        (ellTorsionTwistEquiv (Ecurve ℓ) ZInQ.Contrib.K16CoeffSheaf.Qb n (quadChar T.s T.hs T.hs0)
          (ksTorsMap S (Ecurve ℓ) n P)) :=
  ExpStar.ksTorsMap_coeffLevelEquiv ℓ h S T.hM' T.W' T.hW' T.h2 T.hgood' T.s T.hs T.hs0 n _

/-- **Galois equivariance of the twist where the quadratic character is trivial.** -/
theorem ψ_galois_one (n : ℕ) (τ : Gal(ZInQ.Contrib.K16CoeffSheaf.Qb/ℚ))
    (hτ : quadChar T.s T.hs T.hs0 τ = 1) (P : Lvl S (Ecurve ℓ) n) :
    ksGalTors S (ellE ℓ h) n (resKS S τ) (T.ψ n P) = T.ψ n (ksGalTors S (Ecurve ℓ) n (resKS S τ) P) := by
  apply ksTorsMap_injective S (ellE ℓ h) n
  rw [ExpStar.ksTorsMap_resKS_smul, T.ksTorsMap_ψ, T.ksTorsMap_ψ, ExpStar.ksTorsMap_resKS_smul,
    ← ExpStar.qtwistTwistEquiv_smul]
  congr 1
  apply ellTorsionTwist.ext
  rw [coe_smul_ellTorsionTwist, hτ, Units.val_one, one_smul]
  exact (coe_smul_ellTorsion _ _ _ _ _).symm

/-- **Galois equivariance of the twist up to sign where the quadratic character is nontrivial.** -/
theorem ψ_galois_neg (n : ℕ) (τ : Gal(ZInQ.Contrib.K16CoeffSheaf.Qb/ℚ))
    (hτ : quadChar T.s T.hs T.hs0 τ = -1) (P : Lvl S (Ecurve ℓ) n) :
    ksGalTors S (ellE ℓ h) n (resKS S τ) (T.ψ n P) = T.ψ n (-ksGalTors S (Ecurve ℓ) n (resKS S τ) P) := by
  apply ksTorsMap_injective S (ellE ℓ h) n
  rw [ExpStar.ksTorsMap_resKS_smul, T.ksTorsMap_ψ, T.ksTorsMap_ψ, map_neg, ExpStar.ksTorsMap_resKS_smul,
    ← ExpStar.qtwistTwistEquiv_smul]
  congr 1
  apply ellTorsionTwist.ext
  rw [coe_smul_ellTorsionTwist, hτ, Units.val_neg, Units.val_one, neg_one_zsmul]
  exact congrArg Neg.neg (coe_smul_ellTorsion _ _ _ _ _).symm

omit [(Ecurve ℓ).IsElliptic] [(ellE ℓ h).IsElliptic] in
theorem coe_pt_ellTorsionTwistEquiv (n : ℕ) (χ : Gal(ZInQ.Contrib.K16CoeffSheaf.Qb/ℚ) →* ℤˣ)
    (Q : ↥(ellTorsion (Ecurve ℓ) ZInQ.Contrib.K16CoeffSheaf.Qb n)) :
    (((ellTorsionTwistEquiv (Ecurve ℓ) ZInQ.Contrib.K16CoeffSheaf.Qb n χ Q).pt : _) :
      ellPoints (Ecurve ℓ) ZInQ.Contrib.K16CoeffSheaf.Qb) = (Q : ellPoints (Ecurve ℓ) ZInQ.Contrib.K16CoeffSheaf.Qb) :=
  rfl

/-- The twist commutes with the transitions (multiplication by 2). -/
theorem ψ_trans (n : ℕ) (P : Lvl S (Ecurve ℓ) (n + 1)) :
    towerMap S (ellE ℓ h) (towerU S (ellE ℓ h) n) (T.ψ (n + 1) P) =
      T.ψ n (towerMap S (Ecurve ℓ) (towerU S (Ecurve ℓ) n) P) := by
  apply ksTorsMap_injective S (ellE ℓ h) n
  apply Subtype.ext
  rw [coe_ksTorsMap_towerMap, T.ksTorsMap_ψ (n + 1), T.ksTorsMap_ψ n, ExpStar.coe_qtwistTwistEquiv,
    ExpStar.coe_qtwistTwistEquiv, coe_pt_ellTorsionTwistEquiv, coe_pt_ellTorsionTwistEquiv,
    coe_ksTorsMap_towerMap, map_zsmul]

theorem ψ_symm_trans (n : ℕ) (x : Lvl S (ellE ℓ h) (n + 1)) :
    (T.ψ n).symm (towerMap S (ellE ℓ h) (towerU S (ellE ℓ h) n) x) =
      towerMap S (Ecurve ℓ) (towerU S (Ecurve ℓ) n) ((T.ψ (n + 1)).symm x) := by
  have h1 := T.ψ_trans n ((T.ψ (n + 1)).symm x)
  rw [AddEquiv.apply_symm_apply] at h1
  rw [h1, AddEquiv.symm_apply_apply]

/-- The Galois element of complex conjugation in `Gal(Q̄/ℚ)`. -/
abbrev ct : Gal(ZInQ.Contrib.K16CoeffSheaf.Qb/ℚ) := (galToQbar ℝ ℂ) Complex.conjAe

theorem ψ_symm_conj_one (hct : quadChar T.s T.hs T.hs0 ct = 1) (n : ℕ) (x : Lvl S (ellE ℓ h) n) :
    (T.ψ n).symm (ksGalTors S (ellE ℓ h) n (E7.conjE7 S) x) =
      ksGalTors S (Ecurve ℓ) n (E7.conjE7 S) ((T.ψ n).symm x) := by
  have h1 := T.ψ_galois_one n ct hct ((T.ψ n).symm x)
  rw [AddEquiv.apply_symm_apply, ← AppE.conjE7_eq] at h1
  rw [h1, AddEquiv.symm_apply_apply]

theorem ψ_symm_conj_neg (hct : quadChar T.s T.hs T.hs0 ct = -1) (n : ℕ) (x : Lvl S (ellE ℓ h) n) :
    (T.ψ n).symm (ksGalTors S (ellE ℓ h) n (E7.conjE7 S) x) =
      -ksGalTors S (Ecurve ℓ) n (E7.conjE7 S) ((T.ψ n).symm x) := by
  have h1 := T.ψ_galois_neg n ct hct ((T.ψ n).symm x)
  rw [AddEquiv.apply_symm_apply, ← AppE.conjE7_eq] at h1
  rw [h1, AddEquiv.symm_apply_apply]

theorem ψ_galois_neg' (n : ℕ) (τ : Gal(ZInQ.Contrib.K16CoeffSheaf.Qb/ℚ))
    (hτ : quadChar T.s T.hs T.hs0 τ = -1) (P : Lvl S (Ecurve ℓ) n) :
    T.ψ n (ksGalTors S (Ecurve ℓ) n (resKS S τ) P) = -ksGalTors S (ellE ℓ h) n (resKS S τ) (T.ψ n P) := by
  rw [T.ψ_galois_neg n τ hτ P, AddEquiv.map_neg, neg_neg]

/-! #### Real coordinates on the twist -/

theorem coord_conj_one (C : RealCoords S (Ecurve ℓ)) (hct : quadChar T.s T.hs T.hs0 ct = 1) (n : ℕ)
    (x : Lvl S (ellE ℓ h) n) :
    ((T.ψ n).symm.trans (C.lcoord n)) (ksGalTors S (ellE ℓ h) n (E7.conjE7 S) x) =
      ((((T.ψ n).symm.trans (C.lcoord n)) x).1, -(((T.ψ n).symm.trans (C.lcoord n)) x).2) := by
  simp only [AddEquiv.trans_apply]
  rw [T.ψ_symm_conj_one hct, C.lcoord_conj]

theorem coord_conj_neg (C : RealCoords S (Ecurve ℓ)) (hct : quadChar T.s T.hs T.hs0 ct = -1) (n : ℕ)
    (x : Lvl S (ellE ℓ h) n) :
    (((T.ψ n).symm.trans (C.lcoord n)).trans AddEquiv.prodComm) (ksGalTors S (ellE ℓ h) n (E7.conjE7 S) x) =
      (((((T.ψ n).symm.trans (C.lcoord n)).trans AddEquiv.prodComm) x).1,
        -((((T.ψ n).symm.trans (C.lcoord n)).trans AddEquiv.prodComm) x).2) := by
  simp only [AddEquiv.trans_apply]
  rw [T.ψ_symm_conj_neg hct, AddEquiv.map_neg, C.lcoord_conj]
  exact Prod.ext (neg_neg _) rfl

theorem coord_trans_one (C : RealCoords S (Ecurve ℓ)) (n : ℕ) (x : Lvl S (ellE ℓ h) (n + 1)) :
    ((T.ψ n).symm.trans (C.lcoord n)) (towerMap S (ellE ℓ h) (towerU S (ellE ℓ h) n) x) =
      (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))
          (((T.ψ (n + 1)).symm.trans (C.lcoord (n + 1))) x).1,
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))
          (((T.ψ (n + 1)).symm.trans (C.lcoord (n + 1))) x).2) := by
  simp only [AddEquiv.trans_apply]
  rw [T.ψ_symm_trans, C.lcoord_trans]

theorem coord_trans_neg (C : RealCoords S (Ecurve ℓ)) (n : ℕ) (x : Lvl S (ellE ℓ h) (n + 1)) :
    (((T.ψ n).symm.trans (C.lcoord n)).trans AddEquiv.prodComm) (towerMap S (ellE ℓ h) (towerU S (ellE ℓ h) n) x) =
      (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))
          ((((T.ψ (n + 1)).symm.trans (C.lcoord (n + 1))).trans AddEquiv.prodComm) x).1,
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))
          ((((T.ψ (n + 1)).symm.trans (C.lcoord (n + 1))).trans AddEquiv.prodComm) x).2) := by
  simp only [AddEquiv.trans_apply]
  rw [T.ψ_symm_trans, C.lcoord_trans]
  rfl

/-! #### The Weil pairing of `E_ℓ` from that of the twist -/

theorem pair_neg_neg {A M : Type*} [AddCommGroup A] [AddCommGroup M] (e : A →+ A →+ M) (a b : A) :
    e (-a) (-b) = e a b := by
  simp only [map_neg, AddMonoidHom.neg_apply, neg_neg]

/-- The pairing of `E_ℓ` obtained from a pairing of the twist through `ψ`. -/
def untwistPair (n : ℕ) (ep : WeilPairingData S (ellE ℓ h) n) :
    Lvl S (Ecurve ℓ) n →+ Lvl S (Ecurve ℓ) n →+ ↑(μS S).obj.V :=
  (ep.1.comp (T.ψ n).toAddMonoidHom).compl₂ (T.ψ n).toAddMonoidHom

theorem untwistPair_apply (n : ℕ) (ep : WeilPairingData S (ellE ℓ h) n) (x y : Lvl S (Ecurve ℓ) n) :
    T.untwistPair n ep x y = ep.1 (T.ψ n x) (T.ψ n y) := rfl

theorem untwistPair_bijective (n : ℕ) (ep : WeilPairingData S (ellE ℓ h) n) :
    Function.Bijective (T.untwistPair n ep) := by
  obtain ⟨hinj, hsurj⟩ := ep.2.1
  refine ⟨fun x x' hxx => (T.ψ n).injective (hinj (AddMonoidHom.ext fun (a : Lvl S (ellE ℓ h) n) => ?_)),
    fun f => ?_⟩
  · have h1 := DFunLike.congr_fun hxx ((T.ψ n).symm a)
    rw [untwistPair_apply, untwistPair_apply, AddEquiv.apply_symm_apply] at h1
    exact h1
  · obtain ⟨a, ha⟩ := hsurj (f.comp (T.ψ n).symm.toAddMonoidHom)
    refine ⟨(T.ψ n).symm a, AddMonoidHom.ext fun y => ?_⟩
    have h2 := DFunLike.congr_fun ha (T.ψ n y)
    rw [untwistPair_apply]
    exact (congrArg (fun z => ep.1 z (T.ψ n y)) ((T.ψ n).apply_symm_apply a)).trans
      (h2.trans (congrArg f ((T.ψ n).symm_apply_apply y)))

/-- **The Weil pairing data of `E_ℓ` from that of the twist**: `e(x, y) := e_h(ψ x, ψ y)`; Galois equivariance
holds since `ψ` intertwines the actions up to a sign `±1`, which cancels in the pairing. -/
def untwistWP (n : ℕ) (ep : WeilPairingData S (ellE ℓ h) n) : WeilPairingData S (Ecurve ℓ) n :=
  ⟨T.untwistPair n ep, T.untwistPair_bijective n ep, fun g x y => by
    obtain ⟨τ, rfl⟩ := surjective_resKS S g
    have key := ep.2.2 (resKS S τ) (T.ψ n x) (T.ψ n y)
    rcases Int.units_eq_one_or (quadChar T.s T.hs T.hs0 τ) with hτ | hτ
    · exact (congrArg₂ (fun a b => ep.1 a b) (T.ψ_galois_one n τ hτ x).symm
        (T.ψ_galois_one n τ hτ y).symm).trans key
    · exact ((congrArg₂ (fun a b => ep.1 a b) (T.ψ_galois_neg' n τ hτ x) (T.ψ_galois_neg' n τ hτ y)).trans
        (pair_neg_neg ep.1 _ _)).trans key⟩

end TwistData

open Classical in
/-- **Real coordinates on the tower of the twist** `E_h`, for either sign of `h`: the coordinates of `E_ℓ`
transported by `ψ`; where complex conjugation acts on the twist through `-conj` (`h < 0`), the two coordinates
are exchanged, so that conjugation is `diag(1, -1)` again. -/
def RealCoords.twist {S : Finset ℕ} {ℓ : ℕ} {h : ℤ} [(Ecurve ℓ).IsElliptic] [(ellE ℓ h).IsElliptic]
    (C : RealCoords S (Ecurve ℓ)) (T : TwistData S ℓ h) : RealCoords S (ellE ℓ h) :=
  if hct : quadChar T.s T.hs T.hs0 TwistData.ct = 1 then
    { coord := fun n => (T.ψ n).symm.trans (C.lcoord n)
      coord_conj := fun n x => T.coord_conj_one C hct n x
      coord_trans := fun n x => T.coord_trans_one C n x }
  else
    { coord := fun n => ((T.ψ n).symm.trans (C.lcoord n)).trans AddEquiv.prodComm
      coord_conj := fun n x => T.coord_conj_neg C ((Int.units_eq_one_or _).resolve_left hct) n x
      coord_trans := fun n x => T.coord_trans_neg C n x }

end ZInQ.Contrib.GaloisPT.TpReal

/-! ### The six-term construction at `S = ellS N h U` -/

namespace ZInQ.Contrib.GaloisPT.EllSixTermHypW

open ZInQ.Contrib.GaloisPT.TpReal

variable {ℓ N : ℕ} {hNp : EllPinnedN ℓ N} {h : ℤ} {U : Finset ℕ} [(ellE ℓ h).IsElliptic]
  [HasDerivedCategory AddCommGrpCat]

/-- Good reduction of `E_ℓ` outside `ellS N h U` (from the twist by `1`). -/
theorem hgood_ecurve (hS : EllSixTermHypW (h := h) hNp U) (p : ℕ) (hp : Nat.Prime p) (hpS : p ∉ ellS N h U) :
    padicValRat p (Ecurve ℓ).Δ = 0 := by
  have hsub : p ∉ ellS N 1 ∅ := by
    intro hmem
    apply hpS
    simp only [ellS, activePrimes, Int.natAbs_one, Nat.primeFactors_one, Finset.filter_empty,
      Finset.empty_union, Finset.union_empty] at hmem
    exact Finset.mem_union_right _ hmem
  have h1 := hgood_ell hS.hℓ hNp (h := 1) one_ne_zero ∅ p hp hsub
  rwa [ExpStar.routeA_qtwist_Δ, Int.cast_one, one_pow, one_mul] at h1

theorem exists_sqrt (hS : EllSixTermHypW (h := h) hNp U) :
    ∃ s : ZInQ.Contrib.K16CoeffSheaf.Qb, s ^ 2 = ((h : ℚ) : ZInQ.Contrib.K16CoeffSheaf.Qb) ∧ s ≠ 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((h : ℚ) : ZInQ.Contrib.K16CoeffSheaf.Qb) two_pos
  refine ⟨s, hs, fun h0 => hS.hh ?_⟩
  rw [h0, zero_pow two_ne_zero] at hs
  exact_mod_cast hs.symm

/-- `E_ℓ` is elliptic (`ℓ ≠ 0`). -/
theorem ecurve_isElliptic (hS : EllSixTermHypW (h := h) hNp U) : (Ecurve ℓ).IsElliptic := by
  have : NeZero ℓ := ⟨hS.hℓ⟩
  exact ecurveZ_map ℓ ▸ ecurveZ_isElliptic (ℓ := ℓ)

/-- The twist-transport data at `ellS N h U`. -/
def twistData [(Ecurve ℓ).IsElliptic] (hS : EllSixTermHypW (h := h) hNp U) (hM81 : MilneEC2Prop81All) :
    TwistData (ellS N h U) ℓ h where
  hM := hM81 (Ecurve ℓ) (ellS N h U)
  W := ecurveZ ℓ
  hW := ecurveZ_map ℓ
  hM' := hS.hM
  W' := ecurveTwistZ ℓ h
  hW' := ecurveTwistZ_map ℓ h
  h2 := two_mem_ellS hNp.ne_zero h U
  hgood := hS.hgood_ecurve
  hgood' := hgood_ell hS.hℓ hNp hS.hh U
  s := Classical.choose hS.exists_sqrt
  hs := (Classical.choose_spec hS.exists_sqrt).1
  hs0 := (Classical.choose_spec hS.exists_sqrt).2

/-- **Real coordinates on the tower of `E_h` over `K_S`**, `S = ellS N h U`, for either sign of `h`: the full real
2-torsion of `E_h : y² = x(x − hℓ)(x + 3hℓ)` (complex conjugation `= diag(1, -1)` in coordinates compatible
along the tower). -/
theorem realCoords (hS : EllSixTermHypW (h := h) hNp U) (hM81 : MilneEC2Prop81All) :
    Nonempty (RealCoords (ellS N h U) (ellE ℓ h)) := by
  have := hS.ecurve_isElliptic
  obtain ⟨C⟩ := exists_realCoords_ecurve (S := ellS N h U) (ℓ := ℓ) (hS.twistData hM81).hM
    (hS.twistData hM81).W (hS.twistData hM81).hW (hS.twistData hM81).h2 (hS.twistData hM81).hgood
    (fun n _ => (hS.twistData hM81).untwistWP n (hS.ep n))
  exact ⟨C.twist (hS.twistData hM81)⟩

/-- **Full real 2-torsion**: complex conjugation fixes every 2-torsion point of `E_h` over `K_S`, for either sign
of `h` (`E_h : y² = x(x − hℓ)(x + 3hℓ)` has the three real roots `0, hℓ, −3hℓ`). -/
theorem conj_two_torsion (hS : EllSixTermHypW (h := h) hNp U) (hM81 : MilneEC2Prop81All)
    (P : ↑(towerA (ellS N h U) (ellE ℓ h) 1).obj.V) : conjMap (ellS N h U) (ellE ℓ h) 1 P = P := by
  obtain ⟨C⟩ := hS.realCoords hM81
  apply (C.coord 1).injective
  rw [C.coord_conj]
  exact Prod.ext rfl (ZMod.neg_eq_self_mod_two _)

/-- **(I2a)** `#E_h[2ⁿ](K_S) = 4ⁿ`. -/
theorem natCard_A (hS : EllSixTermHypW (h := h) hNp U)
    (invv : (v : placesS (ellS N h U)) → Abelian.Ext (trivialZDisc (GvS (ellS N h U) v))
      ((pullbackDisc (φvS (ellS N h U) v)).obj (μS (ellS N h U))) 2 →+ Λ₂)
    (invR : Abelian.Ext (trivialZDisc ↥(HrealS (ellS N h U)))
      ((pullbackDisc (subgroupIncl (HrealS (ellS N h U)))).obj (μS (ellS N h U))) 2 →+ Λ₂) (n : ℕ) :
    Nat.card ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).A n).obj.V = 4 ^ n :=
  natCard_towerA (ellS N h U) (ellE ℓ h) hS.hM (ecurveTwistZ ℓ h) (ecurveTwistZ_map ℓ h)
    (two_mem_ellS hNp.ne_zero h U) (hgood_ell hS.hℓ hNp hS.hh U) n

/-- **(I2b)** `#H⁰(G_ℝ, E_h[2ⁿ⁺¹]) = 2ⁿ⁺²` at every level, for every `invv`, `invR`. -/
theorem natCard_HR0 (hS : EllSixTermHypW (h := h) hNp U) (hM81 : MilneEC2Prop81All)
    (invv : (v : placesS (ellS N h U)) → Abelian.Ext (trivialZDisc (GvS (ellS N h U) v))
      ((pullbackDisc (φvS (ellS N h U) v)).obj (μS (ellS N h U))) 2 →+ Λ₂)
    (invR : Abelian.Ext (trivialZDisc ↥(HrealS (ellS N h U)))
      ((pullbackDisc (subgroupIncl (HrealS (ellS N h U)))).obj (μS (ellS N h U))) 2 →+ Λ₂) (n : ℕ) :
    Nat.card ((gsDataS (ellS N h U) invv invR).HR 0 ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).A (n + 1))) =
      2 ^ (n + 2) := by
  obtain ⟨C⟩ := hS.realCoords hM81
  exact C.natCard_HR0 invv invR n

/-- **(I1)** `T_p` of the six-term construction is cyclic over `ℤ₂`, with a nonzero generator. -/
theorem tp_cyclic (hS : EllSixTermHypW (h := h) hNp U) (hM81 : MilneEC2Prop81All) :
    ∃ t₀ : hS.toHyp.C.Tp, ℤ_[2] ∙ t₀ = ⊤ ∧ t₀ ≠ 0 := by
  obtain ⟨C⟩ := hS.realCoords hM81
  exact C.tp_cyclic hS.toHyp.invv hS.toHyp.invR (finiteCohReal_S _ _ _)

/-- **(I1′)** `T_p ≃ ℤ₂`, sending a spanning element to `1` (the form consumed by `centralLength_bases_of`). -/
theorem tp_equiv (hS : EllSixTermHypW (h := h) hNp U) (hM81 : MilneEC2Prop81All) :
    ∃ t₀ : hS.toHyp.C.Tp, ℤ_[2] ∙ t₀ = ⊤ ∧ ∃ e : hS.toHyp.C.Tp ≃ₗ[ℤ_[2]] ℤ_[2], e t₀ = 1 := by
  obtain ⟨C⟩ := hS.realCoords hM81
  obtain ⟨t₀, hspan, -, e, he⟩ := C.tp_equiv hS.toHyp.invv hS.toHyp.invR (finiteCohReal_S _ _ _)
  exact ⟨t₀, hspan, e, he⟩

end ZInQ.Contrib.GaloisPT.EllSixTermHypW

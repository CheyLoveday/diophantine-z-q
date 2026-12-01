import ZInQKernel.Contrib.OneProof.K16PlaceInvLift

/-!
# The inverse of the odd residue cardinality: `hqinv` at the K16 place

For an odd `q`:
* `k16Odd_isUnit_padicInt`: `(q : ℤ₂)` is a unit;
* `k16OddQinvZ2 q := Ring.inverse (q : ℤ₂)` with `k16OddQinvZ2_mul : (q : ℤ₂) * k16OddQinvZ2 q = 1`
  (the `ℤ₂`-form `hqinv` of `inactive_cycCone_det`, `inactive_hφ`);
* `k16OddLevelQinv q n := (toZModPow n (k16OddQinvZ2 q)).val`, a uniform choice of level inverses:
  `k16OddLevelQinv_cast : ((k16OddLevelQinv q n * q : ℕ) : ZMod 2ⁿ) = 1`, and
  `k16OddLevelQinv_smul : (k16OddLevelQinv q n * q) • a = a` on every group killed by `2ⁿ` (the
  `ℕ`-form `hqinv` of the level files); `toZModPow_k16OddLevelQinv`: it reduces to the `ℤ₂`-inverse;
* `k16_frModMatrix_smul_congr`, `k16_frModMatrix_levelQinv`: `frModMatrix b ((qinvₙ : ℤ₂) • Fr) n =
  frModMatrix b (qinv • Fr) n`, so the level Frobenius matrices come from one `ℤ₂`-endomorphism.

At the K16 place (`q = #κ`, odd by `k16Place_q_odd`), with `k16PlaceQinvZ2`, `k16PlaceLevelQinv`:
* `k16Place_levelCohEquiv_frob_inv_twoPow` (`N` killed by `2ᵏ`),
  `k16Place_levelCycEquiv_frob_sub_qinv`, `k16Place_levelCycEquiv_frob_sub_deck_qinv`: the level
  consumers with `hqinv` discharged;
* `k16Place_levelCycEquiv_frob_sub_tate`: the same for `N = T/2ⁿT` with the coordinates
  `tateCoordEquiv b n`, where `hFr` is derived from `ρT Φ = Fr₀` and the matrix is that of the single
  `ℤ₂`-endomorphism `k16PlaceQinvZ2 • Fr₀`;
* `k16Place_inactive_cycCone_det`, `k16Place_inactive_hφ` (and `_ofCurve`), and
  `k16Odd_inactive_cycCone_det_ofCurve`, `k16Odd_inactive_hφ_ofCurve` (any odd `q`): the `ℤ₂`-form
  `hqinv` discharged.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory IsLocalRing ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.TwistedCoefficients
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.DiscreteTensor Polynomial

/-! ### Odd integers in `ℤ₂` and level inverses -/

section Odd

/-- An odd natural number is a unit of `ℤ₂`. -/
theorem k16Odd_isUnit_padicInt {q : ℕ} (hq : Odd q) : IsUnit (q : ℤ_[2]) := by
  by_contra hu
  have hn : (q : ℤ_[2]) ∈ nonunits ℤ_[2] := hu
  rw [PadicInt.mem_nonunits] at hn
  have h2 : ((2 : ℕ) : ℤ) ∣ (q : ℤ) := by
    rw [← PadicInt.norm_int_lt_one_iff_dvd]
    exact_mod_cast hn
  have h2' : 2 ∣ q := by exact_mod_cast h2
  exact (Nat.not_even_iff_odd.mpr hq) (even_iff_two_dvd.mpr h2')

/-- The inverse of `q` in `ℤ₂` (`Ring.inverse`; a genuine inverse for odd `q`). -/
def k16OddQinvZ2 (q : ℕ) : ℤ_[2] := Ring.inverse (q : ℤ_[2])

/-- **`ℤ₂`-form `hqinv`**: `(q : ℤ₂) * qinv = 1` for odd `q`. -/
theorem k16OddQinvZ2_mul {q : ℕ} (hq : Odd q) : (q : ℤ_[2]) * k16OddQinvZ2 q = 1 :=
  Ring.mul_inverse_cancel _ (k16Odd_isUnit_padicInt hq)

/-- The level-`n` inverse of `q`: the reduction of `k16OddQinvZ2 q` mod `2ⁿ`, as a natural number. -/
def k16OddLevelQinv (q n : ℕ) : ℕ := (PadicInt.toZModPow n (k16OddQinvZ2 q)).val

/-- The level inverse reduces to the `ℤ₂`-inverse modulo `2ⁿ`. -/
theorem toZModPow_k16OddLevelQinv (q n : ℕ) :
    PadicInt.toZModPow n ((k16OddLevelQinv q n : ℕ) : ℤ_[2]) =
      PadicInt.toZModPow n (k16OddQinvZ2 q) := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  rw [map_natCast, k16OddLevelQinv, ZMod.natCast_zmod_val]

theorem k16OddLevelQinv_cast {q : ℕ} (hq : Odd q) (n : ℕ) :
    ((k16OddLevelQinv q n * q : ℕ) : ZMod (2 ^ n)) = 1 := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  rw [Nat.cast_mul, k16OddLevelQinv, ZMod.natCast_zmod_val,
    ← map_natCast (PadicInt.toZModPow n) q, ← map_mul, mul_comm, k16OddQinvZ2_mul hq, map_one]

/-- **`ℕ`-form `hqinv`**: `(qinvₙ * q) • a = a` on every group killed by `2ⁿ`. -/
theorem k16OddLevelQinv_smul {q : ℕ} (hq : Odd q) {A : Type u} [AddCommGroup A] (n : ℕ)
    (hk : ∀ a : A, 2 ^ n • a = 0) (a : A) : (k16OddLevelQinv q n * q) • a = a := by
  have hcast := k16OddLevelQinv_cast hq n
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at hcast
  rw [← Nat.div_add_mod (k16OddLevelQinv q n * q) (2 ^ n), hcast, add_smul, mul_smul, hk,
    zero_add]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have ha : a = 0 := by simpa using hk a
    rw [ha, smul_zero]
  · rw [Nat.one_mod_eq_one.mpr (Nat.one_lt_two_pow_iff.mpr hpos.ne').ne', one_smul]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℤ_[2] W]
  (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W)

/-- Scalars congruent mod `2ⁿ` give the same level matrix. -/
theorem k16_frModMatrix_smul_congr (n : ℕ) {c c' : ℤ_[2]}
    (h : PadicInt.toZModPow n c = PadicInt.toZModPow n c') :
    frModMatrix b (c • Fr) n = frModMatrix b (c' • Fr) n := by
  ext i j
  simp only [frModMatrix, Matrix.map_apply, map_smul, Matrix.smul_apply, smul_eq_mul, map_mul, h]

/-- The level-`n` matrix of `qinvₙ • Fr` is that of `qinv • Fr` for the `ℤ₂`-inverse. -/
theorem k16_frModMatrix_levelQinv (q n : ℕ) :
    frModMatrix b (((k16OddLevelQinv q n : ℕ) : ℤ_[2]) • Fr) n =
      frModMatrix b (k16OddQinvZ2 q • Fr) n :=
  k16_frModMatrix_smul_congr b Fr n (toZModPow_k16OddLevelQinv q n)

end Odd

/-! ### The `hFr` input for `T/2ⁿT` from `ρT Φ = Fr₀` -/

section TateFr

variable {D : Type} [Group D] [TopologicalSpace D] {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
  (ρT : D →* AddMonoid.End T) (hT : IsTwoAdicContinuous ρT)

/-- **`hFr` for `N = T/2ⁿT`** with coordinates `tateCoordEquiv b n`, from `ρT Φ = Fr₀` alone:
`eN (qinv • Φ·m) = [qinv · Fr₀ mod 2ⁿ] · eN m`. -/
theorem k16Tate_hFr {Φ : D} {Fr₀ : T →ₗ[ℤ_[2]] T} (hfrob : ∀ x : T, ρT Φ x = Fr₀ x)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[2] T) (n qinv : ℕ)
    (m : (tateLevel ρT hT n).obj.V) :
    tateCoordEquiv b n (qinv • ((tateLevel ρT hT n).obj.ρ Φ).asHom.hom m) =
      (frModMatrix b ((qinv : ℤ_[2]) • Fr₀) n).mulVec (tateCoordEquiv b n m) := by
  induction m using QuotientAddGroup.induction_on with
  | H x =>
    have e1 : qinv • ((tateLevel ρT hT n).obj.ρ Φ).asHom.hom (x : T ⧸ twoPowSub T n) =
        (((qinv : ℤ_[2]) • Fr₀) x : T ⧸ twoPowSub T n) := by
      rw [tateLevel_ρ_mk, hfrob, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
      rfl
    rw [e1, tateCoordEquiv_mk, tateCoordEquiv_mk, tateCoordHom_linear]

/-- `hFr` with the level inverse of an odd `q`, in terms of the `ℤ₂`-endomorphism
`k16OddQinvZ2 q • Fr₀` (independent of `n`). -/
theorem k16Tate_hFr_levelQinv {Φ : D} {Fr₀ : T →ₗ[ℤ_[2]] T} (hfrob : ∀ x : T, ρT Φ x = Fr₀ x)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[2] T) (q n : ℕ)
    (m : (tateLevel ρT hT n).obj.V) :
    tateCoordEquiv b n (k16OddLevelQinv q n • ((tateLevel ρT hT n).obj.ρ Φ).asHom.hom m) =
      (frModMatrix b (k16OddQinvZ2 q • Fr₀) n).mulVec (tateCoordEquiv b n m) := by
  rw [k16Tate_hFr ρT hT hfrob b n, k16_frModMatrix_levelQinv]

end TateFr

/-! ### At the K16 place -/

section Place

variable (K : Type) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

attribute [local instance] k16Place_compactSpace k16Place_t2Space
  k16Place_totallyDisconnectedSpace

/-- The inverse of `q = #κ` in `ℤ₂`. -/
def k16PlaceQinvZ2 : ℤ_[2] := k16OddQinvZ2 (Nat.card (ResidueField (katoOddPlaceLocalRing K v)))

include Ω Ω' in
/-- **`hqinv`, `ℤ₂`-form, at the K16 place**: `(#κ : ℤ₂) * qinv = 1`. -/
theorem k16Place_q_mul_qinvZ2 :
    ((Nat.card (ResidueField (katoOddPlaceLocalRing K v)) : ℕ) : ℤ_[2]) * k16PlaceQinvZ2 K v = 1 :=
  k16OddQinvZ2_mul (k16Place_q_odd K v Ω Ω')

/-- The level-`n` inverse of `q = #κ`. -/
def k16PlaceLevelQinv (n : ℕ) : ℕ :=
  k16OddLevelQinv (Nat.card (ResidueField (katoOddPlaceLocalRing K v))) n

include Ω Ω' in
/-- **`hqinv`, `ℕ`-form, at the K16 place**: `(qinvₙ * #κ) • a = a` on every group killed by
`2ⁿ`. -/
theorem k16Place_levelQinv_smul {A : Type u} [AddCommGroup A] (n : ℕ)
    (hk : ∀ a : A, 2 ^ n • a = 0) (a : A) :
    (k16PlaceLevelQinv K v n * Nat.card (ResidueField (katoOddPlaceLocalRing K v))) • a = a :=
  k16OddLevelQinv_smul (k16Place_q_odd K v Ω Ω') n hk a

/-- **`k16Place_levelCohEquiv_frob_inv` with `hqinv` discharged**, for `N` killed by `2ᵏ`. -/
theorem k16Place_levelCohEquiv_frob_inv_twoPow (P : DiscMod (katoOddPlaceD K v Ω Ω' ⧸
      katoOddPlaceI K v Ω Ω')) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
    (N : DiscMod (katoOddPlaceD K v Ω Ω'))
    (htriv : ∀ (g : katoOddPlaceI K v Ω Ω') (m : N.obj.V), g • m = m) (hN : IsTwoPrimary N.obj.V)
    (k : ℕ) (hk : ∀ m : N.obj.V, 2 ^ k • m = 0)
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (z : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (levelTwist (katoOddPlaceI K v Ω Ω') P N)).obj.V) :
    levelCohEquiv (katoOddPlaceI K v Ω Ω') P (k16Place_hq K v Ω Ω') N htriv hN
        (((subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (levelTwist (katoOddPlaceI K v Ω Ω') P N)).obj.ρ
          (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom z) =
      TensorProduct.map (k16PlaceLevelQinv K v k • rhoL N.obj Φ)
        (rhoL P.obj (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω'))
        (levelCohEquiv (katoOddPlaceI K v Ω Ω') P (k16Place_hq K v Ω Ω') N htriv hN z) :=
  k16Place_levelCohEquiv_frob_inv K v Ω Ω' P N htriv hN Φ hΦ (k16PlaceLevelQinv K v k)
    (k16Place_levelQinv_smul K v Ω Ω' k hk) z

/-- **`k16Place_levelCycEquiv_frob_sub` with `hqinv` discharged** (`qinv = k16PlaceLevelQinv n`). -/
theorem k16Place_levelCycEquiv_frob_sub_qinv (P : DiscMod (katoOddPlaceD K v Ω Ω' ⧸
      katoOddPlaceI K v Ω Ω')) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
    {ι : Type} [Fintype ι] (n : ℕ) {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
    (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)
    (N : DiscMod (katoOddPlaceD K v Ω Ω'))
    (htriv : ∀ (g : katoOddPlaceI K v Ω Ω') (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (hFr : ∀ m : N.obj.V, eN (k16PlaceLevelQinv K v n • (N.obj.ρ Φ).asHom.hom m) =
      (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : katoOddPlaceD K v Ω Ω' ⧸
        katoOddPlaceI K v Ω Ω')).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (z : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (levelTwist (katoOddPlaceI K v Ω Ω') P N)).obj.V) :
    levelCycEquiv (katoOddPlaceI K v Ω Ω') P n (k16Place_hq K v Ω Ω') N htriv eN eP
        (((subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (levelTwist (katoOddPlaceI K v Ω Ω') P N)).obj.ρ
          (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom z - z) =
      -cycConeN b Fr σ n
        (levelCycEquiv (katoOddPlaceI K v Ω Ω') P n (k16Place_hq K v Ω Ω') N htriv eN eP z) :=
  k16Place_levelCycEquiv_frob_sub K v Ω Ω' P n b Fr σ N htriv eN eP Φ hΦ (k16PlaceLevelQinv K v n)
    (k16Place_levelQinv_smul K v Ω Ω' n (two_pow_smul_eq_zero_of_coord n eN)) hFr hP z

/-- **`k16Place_levelCycEquiv_frob_sub_deck` with `hqinv` discharged.** -/
theorem k16Place_levelCycEquiv_frob_sub_deck_qinv (P : DiscMod (katoOddPlaceD K v Ω Ω' ⧸
      katoOddPlaceI K v Ω Ω')) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
    {ι : Type} [Fintype ι] (n : ℕ) {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
    (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W)
    (N : DiscMod (katoOddPlaceD K v Ω Ω'))
    (htriv : ∀ (g : katoOddPlaceI K v Ω Ω') (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (hFr : ∀ m : N.obj.V, eN (k16PlaceLevelQinv K v n • (N.obj.ρ Φ).asHom.hom m) =
      (frModMatrix b Fr n).mulVec (eN m))
    (χ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω' →* (ZMod (2 ^ (n + 2)))ˣ)
    (hPdeck : ∀ g y, eP ((P.obj.ρ g).asHom.hom (eP.symm y)) = deckActInt n χ g y)
    (hχΦ : (χ (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') : ZMod (2 ^ (n + 2))) =
      Nat.card (ResidueField (katoOddPlaceLocalRing K v)))
    (z : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (levelTwist (katoOddPlaceI K v Ω Ω') P N)).obj.V) :
    levelCycEquiv (katoOddPlaceI K v Ω Ω') P n (k16Place_hq K v Ω Ω') N htriv eN eP
        (((subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (levelTwist (katoOddPlaceI K v Ω Ω') P N)).obj.ρ
          (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom z - z) =
      -cycConeN b Fr (cycFrobUnit (Nat.card (ResidueField (katoOddPlaceLocalRing K v)) : ℤ)
          ((Int.odd_coe_nat _).2 (k16Place_q_odd K v Ω Ω'))) n
        (levelCycEquiv (katoOddPlaceI K v Ω Ω') P n (k16Place_hq K v Ω Ω') N htriv eN eP z) :=
  k16Place_levelCycEquiv_frob_sub_deck K v Ω Ω' P n b Fr N htriv eN eP Φ hΦ
    (k16PlaceLevelQinv K v n)
    (k16Place_levelQinv_smul K v Ω Ω' n (two_pow_smul_eq_zero_of_coord n eN)) hFr χ hPdeck hχΦ z

/-- **The level Frobenius statement for `N = T/2ⁿT`**, with `hqinv` discharged and `hFr` derived
from `ρT Φ = Fr₀`: in the coordinates `tateCoordEquiv b n`, `Φ - 1` on `W(N ⊗ P)` is
`-cycConeN b (k16PlaceQinvZ2 • Fr₀) σ n`, with the single `ℤ₂`-endomorphism
`k16PlaceQinvZ2 • Fr₀` for every `n`. -/
theorem k16Place_levelCycEquiv_frob_sub_tate (P : DiscMod (katoOddPlaceD K v Ω Ω' ⧸
      katoOddPlaceI K v Ω Ω')) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
    {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    (ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T) (hT : IsTwoAdicContinuous ρT)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[2] T) (Fr₀ : T →ₗ[ℤ_[2]] T)
    (n : ℕ) (σ : cycIwasawaRingˣ)
    (htriv : ∀ (g : katoOddPlaceI K v Ω Ω') (m : (tateLevel ρT hT n).obj.V), g • m = m)
    (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (hfrob : ∀ x : T, ρT Φ x = Fr₀ x)
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : katoOddPlaceD K v Ω Ω' ⧸
        katoOddPlaceI K v Ω Ω')).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (z : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1
      (levelTwist (katoOddPlaceI K v Ω Ω') P (tateLevel ρT hT n))).obj.V) :
    levelCycEquiv (katoOddPlaceI K v Ω Ω') P n (k16Place_hq K v Ω Ω') (tateLevel ρT hT n) htriv
        (tateCoordEquiv b n) eP
        (((subgroupCoh (katoOddPlaceI K v Ω Ω') 1
          (levelTwist (katoOddPlaceI K v Ω Ω') P (tateLevel ρT hT n))).obj.ρ
          (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom z - z) =
      -cycConeN b (k16PlaceQinvZ2 K v • Fr₀) σ n
        (levelCycEquiv (katoOddPlaceI K v Ω Ω') P n (k16Place_hq K v Ω Ω') (tateLevel ρT hT n)
          htriv (tateCoordEquiv b n) eP z) :=
  k16Place_levelCycEquiv_frob_sub_qinv K v Ω Ω' P n b (k16PlaceQinvZ2 K v • Fr₀) σ
    (tateLevel ρT hT n) htriv (tateCoordEquiv b n) eP Φ hΦ
    (k16Tate_hFr_levelQinv ρT hT hfrob b _ n) hP z

include Ω Ω' in
/-- **`inactive_cycCone_det` at the K16 place**, `hqinv` discharged (`q = #κ`,
`qinv = k16PlaceQinvZ2`). -/
theorem k16Place_inactive_cycCone_det {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
    (b : Module.Basis (Fin 2) ℤ_[2] T) (Fr₀ : T →ₗ[ℤ_[2]] T) (a : ℤ_[2])
    (hchar : Fr₀.charpoly = X ^ 2 - C a * X +
      C ((Nat.card (ResidueField (katoOddPlaceLocalRing K v)) : ℕ) : ℤ_[2]))
    (χq : ℤ_[2]) (hχ : χq ^ 2 = 1) (σ : cycIwasawaRingˣ) :
    LinearMap.det (cycCone (inactiveFr Fr₀ χq (k16PlaceQinvZ2 K v)) σ) =
      1 - algebraMap ℤ_[2] cycIwasawaRing (a * χq * k16PlaceQinvZ2 K v) *
          ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) +
        algebraMap ℤ_[2] cycIwasawaRing (k16PlaceQinvZ2 K v) *
          ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) ^ 2 :=
  inactive_cycCone_det b Fr₀ a _ hchar χq _ hχ (k16Place_q_mul_qinvZ2 K v Ω Ω') σ

/-- **`inactive_hφ` at the K16 place**, `hqinv` and the oddness of `q = #κ` discharged. -/
theorem k16Place_inactive_hφ {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
    (b : Module.Basis (Fin 2) ℤ_[2] T) (Fr₀ : T →ₗ[ℤ_[2]] T) (a : ℤ_[2])
    (hchar : Fr₀.charpoly = X ^ 2 - C a * X +
      C ((Nat.card (ResidueField (katoOddPlaceLocalRing K v)) : ℕ) : ℤ_[2]))
    (χq : ℤ_[2]) (hχ : χq ^ 2 = 1)
    (hq1 : ((Nat.card (ResidueField (katoOddPlaceLocalRing K v)) : ℕ) : ℤ) ^ 2 ≠ 1)
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) :
    Function.Injective
      ((cycCone (inactiveFr Fr₀ χq (k16PlaceQinvZ2 K v))
        (cycFrobUnit ((Nat.card (ResidueField (katoOddPlaceLocalRing K v)) : ℕ) : ℤ)
          ((Int.odd_coe_nat _).2 (k16Place_q_odd K v Ω Ω')))).baseChange R) :=
  inactive_hφ b Fr₀ a _ hchar χq _ hχ (k16Place_q_mul_qinvZ2 K v Ω Ω')
    ((Int.odd_coe_nat _).2 (k16Place_q_odd K v Ω Ω')) hq1 R hR

section Curve

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  {ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T} {Fr₀ : T →ₗ[ℤ_[2]] T} {a : ℤ} {q : ℕ}
  {Φ : katoOddPlaceD K v Ω Ω'} {good active : Prop} {ε : katoOddPlaceD K v Ω Ω' →* ℤˣ}

variable {K v Ω Ω'}

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- `inactive_cycCone_det_ofCurve` with `hqinv` discharged, for any odd `q`. -/
theorem k16Odd_inactive_cycCone_det_ofCurve
    (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε) (hg : good) (hq : Odd q)
    (b : Module.Basis (Fin 2) ℤ_[2] T) (χq : ℤ_[2]) (hχ : χq ^ 2 = 1) (σ : cycIwasawaRingˣ) :
    LinearMap.det (cycCone (inactiveFr Fr₀ χq (k16OddQinvZ2 q)) σ) =
      1 - algebraMap ℤ_[2] cycIwasawaRing (((a : ℤ) : ℤ_[2]) * χq * k16OddQinvZ2 q) *
          ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) +
        algebraMap ℤ_[2] cycIwasawaRing (k16OddQinvZ2 q) *
          ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) ^ 2 :=
  inactive_cycCone_det_ofCurve h hg b χq _ hχ (k16OddQinvZ2_mul hq) σ

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- `inactive_hφ_ofCurve` with `hqinv` discharged, for any odd `q`. -/
theorem k16Odd_inactive_hφ_ofCurve
    (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε) (hg : good) (hq : Odd q)
    (b : Module.Basis (Fin 2) ℤ_[2] T) (χq : ℤ_[2]) (hχ : χq ^ 2 = 1) (hq1 : (q : ℤ) ^ 2 ≠ 1)
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) :
    Function.Injective
      ((cycCone (inactiveFr Fr₀ χq (k16OddQinvZ2 q))
        (cycFrobUnit (q : ℤ) ((Int.odd_coe_nat q).2 hq))).baseChange R) :=
  inactive_hφ_ofCurve h hg b χq _ hχ (k16OddQinvZ2_mul hq) ((Int.odd_coe_nat q).2 hq) hq1 R hR

end Curve

end Place

end ZInQ.Contrib.K16LocalCone

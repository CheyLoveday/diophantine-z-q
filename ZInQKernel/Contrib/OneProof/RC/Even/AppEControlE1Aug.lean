import ZInQKernel.Contrib.OneProof.KatoEtaleAugSpecialize
import ZInQKernel.Contrib.OneProof.K16KatoE1

/-! # App. E control step, steps 1 and 6 (part 1): the augmentation at the trivial character

Kato's norm relation (E.1) lives in `𝐇¹_nat = katoNAHMod M 1 t hA`, a module over
`Λ = fullIwasawaRing`. The specialization `katoSpecialize : 𝐇¹_nat → lim_m H¹(U, F̃_m)` of
`KatoEtaleAugSpecialize` is `Λ`-linear when `Λ` acts on the target through the augmentations
`ε_m = katoSpAug m (FullGroup 0) ∘ katoKOTheta 0 m : Λ → ℤ/2^m` (every group element `[γ] ↦ 1`;
the trivial character `δ ↦ 1`, `t = 0`). Here these are assembled into one `ℤ₂`-valued map.

* `trivAug : fullIwasawaRing →+* ℤ_[2]`, defined in Kato's coordinates `Λ ≅ ℤ₂[Δ]⟦T⟧` as
  `δ ↦ 1` followed by the constant coefficient (`T ↦ 0`); `trivAug_toZModPow`: its reduction
  mod `2^m` is `ε_m`. `trivAug_toZModPow_level`: the same on the level-`m` component.
* `spLevelZ2`, `spLimZ2`: `ℤ₂` acting on the levels `H¹(U, F̃_m)` (killed by `2^m`) through
  `ℤ₂ → ℤ/2^m`, and levelwise on `lim_m H¹(U, F̃_m)` (`spLimModule`: the module structure).
* **`katoSpecialize_smul`**: `katoSpecialize (l • x) = trivAug l • katoSpecialize x`.
* **`trivAug_katoEulerFull`**: `ε(1 − a c ℓ⁻¹ [ℓ]⁻¹ + ℓ⁻¹ [ℓ]⁻²) = 1 − a c ℓ⁻¹ + ℓ⁻¹`, and the
  `katoEulerFullD` forms.
-/

universe u

open CategoryTheory

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.EtaleFieldGalois

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

/-! ## The augmentation `ε : Λ → ℤ₂` -/

section Aug

/-- **The augmentation at the trivial character** `ε : Λ → ℤ₂`: in Kato's coordinates
`Λ ≅ ℤ₂[Δ]⟦T⟧` (`katoFullEquiv`), `δ ↦ 1` (`katoAug`) and then `T ↦ 0`. -/
def trivAug : fullIwasawaRing →+* ℤ_[2] :=
  (PowerSeries.constantCoeff.comp katoAug).comp katoFullEquiv.symm.toRingHom

theorem trivAug_apply (l : fullIwasawaRing) :
    trivAug l = PowerSeries.constantCoeff (katoAug (katoFullEquiv.symm l)) :=
  rfl

/-- **The reduction of `ε` mod `2^m` is the augmentation `ε_m`** of the specialization. -/
theorem trivAug_toZModPow (m : ℕ) (l : fullIwasawaRing) :
    PadicInt.toZModPow m (trivAug l) = katoSpAug m (FullGroup 0) (katoKOTheta 0 m l) := by
  have h := katoSpAug_katoFullEquiv m (katoFullEquiv.symm l)
  rw [RingEquiv.apply_symm_apply] at h
  rw [h, trivAug_apply]

/-- `ε(l) mod 2^m` is the augmentation of the level-`m` component of `l`. -/
theorem trivAug_toZModPow_level (m : ℕ) (l : fullIwasawaRing) :
    PadicInt.toZModPow m (trivAug l) = katoSpAug m (FullGroup m) ((l : ∀ n, fullLevel n) m) := by
  rw [trivAug_toZModPow, katoKOTheta_eq 0 m m (Nat.zero_le m) le_rfl, katoSpAug_red]
  rfl

/-- `ε` is the only ring map `Λ → ℤ₂` whose reductions mod `2^m` are the augmentations `ε_m`. -/
theorem trivAug_unique (φ : fullIwasawaRing →+* ℤ_[2])
    (hφ : ∀ m l, PadicInt.toZModPow m (φ l) = katoSpAug m (FullGroup 0) (katoKOTheta 0 m l)) :
    φ = trivAug :=
  RingHom.ext fun l => PadicInt.ext_of_toZModPow.mp fun m => by rw [hφ, trivAug_toZModPow]

/-- `ε` is `ℤ₂`-linear: `ε(a · 1) = a`. -/
theorem trivAug_algebraMap (r : ℤ_[2]) : trivAug (algebraMap ℤ_[2] fullIwasawaRing r) = r := by
  refine PadicInt.ext_of_toZModPow.mp fun m => ?_
  rw [trivAug_toZModPow_level, algebraMap_fullIwasawaRing_apply_coe, katoSpAug_single]

/-- `ε([ℓ]^{±1}) = 1`. -/
theorem trivAug_fullFrobElt (q : ℕ) (hq : Odd q) (b : Bool) : trivAug (fullFrobElt q hq b) = 1 := by
  refine PadicInt.ext_of_toZModPow.mp fun m => ?_
  rw [trivAug_toZModPow_level, map_one]
  exact katoSpAug_single m _ 1

theorem trivAug_fullFrobUnit (q : ℕ) (hq : Odd q) :
    trivAug ((fullFrobUnit q hq : fullIwasawaRingˣ) : fullIwasawaRing) = 1 :=
  trivAug_fullFrobElt q hq false

theorem trivAug_fullFrobUnit_inv (q : ℕ) (hq : Odd q) :
    trivAug (((fullFrobUnit q hq)⁻¹ : fullIwasawaRingˣ) : fullIwasawaRing) = 1 :=
  trivAug_fullFrobElt q hq true

/-- **`ε` of Kato's Euler factor**: `ε(1 − a c ℓ⁻¹ [ℓ]⁻¹ + ℓ⁻¹ [ℓ]⁻²) = 1 − a c ℓ⁻¹ + ℓ⁻¹`. -/
theorem trivAug_katoEulerFull (a : ℤ) (c : ℤ_[2]) (q : ℕ) (hq : Odd q) :
    trivAug (katoEulerFull a c q hq) = 1 - (a : ℤ_[2]) * c * qinvZ2 q hq + qinvZ2 q hq := by
  rw [katoEulerFull, map_add, map_sub, map_one, map_mul trivAug, map_mul trivAug, map_pow trivAug,
    trivAug_algebraMap, trivAug_algebraMap, trivAug_fullFrobUnit_inv, mul_one, one_pow, mul_one]

/-- **`ε` of the Euler factor at an odd `ℓ`**: `1 − a c ℓ⁻¹ + ℓ⁻¹`. -/
theorem trivAug_katoEulerFullD_of_odd (a : ℤ) (c : ℤ_[2]) {ℓ : ℕ} (hℓ : Odd ℓ) :
    trivAug (katoEulerFullD a c ℓ) = 1 - (a : ℤ_[2]) * c * qinvZ2 ℓ hℓ + qinvZ2 ℓ hℓ := by
  simp only [katoEulerFullD, hℓ, ↓reduceDIte]
  exact trivAug_katoEulerFull a c ℓ hℓ

theorem trivAug_katoEulerFullD_of_not_odd (a : ℤ) (c : ℤ_[2]) {ℓ : ℕ} (hℓ : ¬Odd ℓ) :
    trivAug (katoEulerFullD a c ℓ) = 1 := by
  simp only [katoEulerFullD, hℓ, ↓reduceDIte, map_one]

/-- `ℓ · (1 − a c ℓ⁻¹ + ℓ⁻¹) = ℓ − a c + 1`. -/
theorem trivAug_katoEulerFullD_mul_of_odd (a : ℤ) (c : ℤ_[2]) {ℓ : ℕ} (hℓ : Odd ℓ) :
    trivAug (katoEulerFullD a c ℓ) * ℓ = ℓ - (a : ℤ_[2]) * c + 1 := by
  have hinv : (ℓ : ℤ_[2]) * qinvZ2 ℓ hℓ = 1 := IsUnit.mul_val_inv _
  rw [trivAug_katoEulerFullD_of_odd a c hℓ]
  linear_combination (1 - (a : ℤ_[2]) * c) * hinv

end Aug

/-! ## The `ℤ₂`-action on `lim_m H¹(U, F̃_m)` and the semilinearity -/

/-- On a group killed by `2^m`, `N • z = (N mod 2^m) • z`. -/
theorem nsmul_mod_of_two_pow_nsmul {X : Type u} [AddCommGroup X] {m : ℕ} {z : X}
    (hz : (2 ^ m : ℕ) • z = 0) (N : ℕ) : N • z = (N % 2 ^ m) • z := by
  conv_lhs => rw [← Nat.mod_add_div N (2 ^ m)]
  rw [add_nsmul, mul_comm, mul_smul, hz, smul_zero, add_zero]

section Module

variable (M : ℕ) [NeZero M]
  {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (t : ∀ m, A (m + 1) ⟶ A m)
  (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- `ℤ₂` acting on the level `H¹(U, F̃_m)` (killed by `2^m`) through `ℤ₂ → ℤ/2^m`. -/
def spLevelZ2 (m : ℕ) : ℤ_[2] →+* AddMonoid.End (katoSpT M A m) :=
  (katoKOScalar m (katoSpT_torsion M hA m)).comp (PadicInt.toZModPow m)

theorem spLevelZ2_apply (m : ℕ) (r : ℤ_[2]) (y : katoSpT M A m) :
    spLevelZ2 M hA m r y = (PadicInt.toZModPow m r).val • y := by
  rw [spLevelZ2, RingHom.comp_apply, katoKOScalar_apply]

/-- The level actions commute with the coefficient maps `H¹(U, F̃_{m+1}) → H¹(U, F̃_m)`. -/
theorem spLevelZ2_tm (m : ℕ) (r : ℤ_[2]) (y : katoSpT M A (m + 1)) :
    katoSpTm M t m (spLevelZ2 M hA (m + 1) r y) = spLevelZ2 M hA m r (katoSpTm M t m y) := by
  rw [spLevelZ2_apply, spLevelZ2_apply, map_nsmul,
    nsmul_mod_of_two_pow_nsmul (katoSpT_torsion M hA m (katoSpTm M t m y)),
    ← PadicInt.cast_toZModPow m (m + 1) (Nat.le_succ m) r, ZMod.cast_eq_val, ZMod.val_natCast]

/-- **`ℤ₂` acting on `lim_m H¹(U, F̃_m)`**, levelwise through `ℤ₂ → ℤ/2^m`. -/
def spLimZ2 : ℤ_[2] →+* AddMonoid.End (katoSpLim M t) where
  toFun r :=
    { toFun := fun y => ⟨fun m => spLevelZ2 M hA m r (y.1 m), fun m => by
        change katoSpTm M t m (spLevelZ2 M hA (m + 1) r (y.1 (m + 1))) = spLevelZ2 M hA m r (y.1 m)
        rw [spLevelZ2_tm, y.2 m]⟩
      map_zero' := Subtype.ext (funext fun m => map_zero (spLevelZ2 M hA m r))
      map_add' := fun y z =>
        Subtype.ext (funext fun m => map_add (spLevelZ2 M hA m r) (y.1 m) (z.1 m)) }
  map_one' := AddMonoidHom.ext fun y => Subtype.ext (funext fun m => by
    change spLevelZ2 M hA m 1 (y.1 m) = y.1 m
    rw [map_one]
    rfl)
  map_mul' r s := AddMonoidHom.ext fun y => Subtype.ext (funext fun m => by
    change spLevelZ2 M hA m (r * s) (y.1 m) = spLevelZ2 M hA m r (spLevelZ2 M hA m s (y.1 m))
    rw [map_mul]
    rfl)
  map_zero' := AddMonoidHom.ext fun y => Subtype.ext (funext fun m => by
    change spLevelZ2 M hA m 0 (y.1 m) = 0
    rw [map_zero]
    rfl)
  map_add' r s := AddMonoidHom.ext fun y => Subtype.ext (funext fun m => by
    change spLevelZ2 M hA m (r + s) (y.1 m) =
      spLevelZ2 M hA m r (y.1 m) + spLevelZ2 M hA m s (y.1 m)
    rw [map_add]
    rfl)

/-- The action of `r` on the `m`-th component is `(r mod 2^m) •`. -/
theorem spLimZ2_apply (r : ℤ_[2]) (y : katoSpLim M t) (m : ℕ) :
    (spLimZ2 M t hA r y).1 m = (PadicInt.toZModPow m r).val • y.1 m :=
  spLevelZ2_apply M hA m r (y.1 m)

/-- The `ℤ₂`-module structure on `lim_m H¹(U, F̃_m)` given by `spLimZ2` (a definition, not an
instance: it depends on the torsion hypothesis `hA`). -/
@[instance_reducible]
def spLimModule : Module ℤ_[2] (katoSpLim M t) :=
  Module.compHom (katoSpLim M t) (spLimZ2 M t hA)

/-- The scalar multiplication of `spLimModule` is `spLimZ2`. -/
theorem spLimModule_smul (r : ℤ_[2]) (y : katoSpLim M t) :
    (spLimModule M t hA).toSMul.smul r y = spLimZ2 M t hA r y :=
  rfl

/-- **The specialization is `ε`-semilinear**: `katoSpecialize (l • x) = ε(l) • katoSpecialize x`. -/
theorem katoSpecialize_smul (l : fullIwasawaRing) (x : katoNAHMod M 1 t hA) :
    katoSpecialize M t hA (l • x) = spLimZ2 M t hA (trivAug l) (katoSpecialize M t hA x) := by
  refine Subtype.ext (funext fun m => ?_)
  change ((katoSpHom M t hA).hom (l • x) : katoKODbl (katoSpTn' M (A := A)) (katoSpTm' M t)).1 0 m =
    spLevelZ2 M hA m (trivAug l)
      (((katoSpHom M t hA).hom x : katoKODbl (katoSpTn' M (A := A)) (katoSpTm' M t)).1 0 m)
  rw [map_smul]
  change katoSpPsi M hA 0 m l
      (((katoSpHom M t hA).hom x : katoKODbl (katoSpTn' M (A := A)) (katoSpTm' M t)).1 0 m) = _
  rw [katoSpPsi_apply, spLevelZ2, RingHom.comp_apply, trivAug_toZModPow]

/-- **Transfer of an identity `x = l • y`** along the specialization. -/
theorem katoSpecialize_eq_of_eq_smul {x y : katoNAHMod M 1 t hA} {l : fullIwasawaRing}
    (hxy : x = l • y) :
    katoSpecialize M t hA x = spLimZ2 M t hA (trivAug l) (katoSpecialize M t hA y) := by
  rw [hxy, katoSpecialize_smul]

end Module

end ZInQ.Manuscript.RC.Even.ExpStar

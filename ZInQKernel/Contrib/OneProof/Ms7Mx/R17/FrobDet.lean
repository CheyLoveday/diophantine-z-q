import ZInQKernel.Contrib.OneProof.Ms7HK.Frobenius
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Galois
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.RootsOfUnity
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear

/-!
# The determinant of Frobenius on `T₂Ẽ` is `q`

Let `Ẽ` be an elliptic curve over a finite field `k` of odd characteristic, `q = #k`, and let `π`
be the `q`-power Frobenius acting on the `2`-adic Tate module `T₂Ẽ` of `Ẽ(k̄)`. Given that
`Ẽ(k̄)[2ⁿ]` has `4ⁿ` points for every `n`, we prove `det(π | T₂Ẽ) = q`.

The argument is the Weil pairing's. The `q`-power Frobenius of `k̄` is a `k`-automorphism `σ`,
and `π` is the action of `σ` on points. The Weil pairing `e_{2ⁿ}` is alternating, Galois
equivariant and takes a primitive `2ⁿ`-th root of unity as a value; since `σ` raises roots of
unity to the `q`-th power, `e(π P, π Q) = e(P, Q) ^ q`. Reading `e_{2ⁿ}` on `T₂Ẽ` through the
projection to level `n` gives an alternating `ℤ₂`-bilinear form `ω` with `ω(π ·, π ·) = q • ω`,
while for any alternating form on a free module of rank two `ω(π ·, π ·) = det π • ω`. Evaluating
on a basis and comparing with a primitive value of `e` gives `det π ≡ q` modulo `2ⁿ` for every
`n`, hence `det π = q` in `ℤ₂`.

Together with Hasse's quadratic relation for `π`, the determinant excludes a scalar Frobenius on
`T₂Ẽ` when `q` is prime: a scalar `c` would satisfy `c² = q` and `c² - t c + q = 0`, so
`t² = 4 q` in `ℤ`.

## Main results

* `frobDetPrime_of_katzMazur`: `det(π | T₂Ẽ) = q` for every elliptic `Ẽ` over a prime field of
  odd characteristic, given the `2`-power torsion count.
* `hFNS_of_katzMazur`: the Frobenius is not a scalar on `T₂Ẽ` over such a field, given in
  addition Hasse's quadratic relation.
* `katzMazurEtale_proved`: the `2`-power torsion count, from the torsion count over a separably
  closed field; hence `frobDetPrime` and `hFNS_of_hasse` without the count as a hypothesis.
-/

noncomputable section

namespace ZInQ.Contrib.Ms7Mx.R17

open ZInQ.Contrib.OneProof.Ms7HK TauCeti TauCeti.Isogeny

attribute [local instance] Classical.propDecidable

variable {k : Type} [Field k] [Fintype k]

/-- The `q`-power Frobenius as an automorphism of `k̄`. -/
abbrev frobAut (k : Type) [Field k] [Fintype k] : Gal(AlgebraicClosure k/k) :=
  FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)

/-- (b): the Frobenius on points agrees with the Galois action of `frobAut`. -/
theorem frobPts_eq_pointGaloisAction (Er : WeierstrassCurve k) (P : RedPts k Er) :
    frobPts k Er P = Multiplicative.toAdd (Er.pointGaloisAction (frobAut k)) P := by
  rw [WeierstrassCurve.pointGaloisAction_apply]
  unfold frobPts
  congr 1

/-- (c): on the level `n`, the Frobenius agrees with the torsion Galois action. -/
theorem levelMap_frobPts_eq (Er : WeierstrassCurve k) (n : ℕ)
    (P : TateModuleLevel 2 (RedPts k Er) n) :
    TateModule.levelMap (frobPts k Er) n P =
      Multiplicative.toAdd (Er.torsionGaloisAction ((2 ^ n : ℕ) : ℤ) (frobAut k)) P := by
  apply Subtype.ext
  rw [TateModule.levelMap_apply, WeierstrassCurve.torsionGaloisAction_apply_coe,
    frobPts_eq_pointGaloisAction]

variable (Er : WeierstrassCurve k) [Er.IsElliptic]

omit [Fintype k] in
/-- `2 ^ n` is invertible in `k̄` when `k` has odd characteristic. -/
theorem two_pow_ne_zero (hk : ringChar k ≠ 2) (n : ℕ) :
    ((2 ^ n : ℕ) : (AlgebraicClosure k)) ≠ 0 := by
  have h2 : (2 : k) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff k (ringChar k) 2).mp (by exact_mod_cast h)
    rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
    · exact (CharP.ringChar_ne_one) h1
    · exact hk h1
  have h2' : (2 : (AlgebraicClosure k)) ≠ 0 := by
    rw [← map_ofNat (algebraMap k (AlgebraicClosure k)) 2]
    exact (map_ne_zero _).mpr h2
  push_cast
  exact pow_ne_zero _ h2'

/-- The Weil pairing on the level `n`, as a `ZMod (2 ^ n)`-bilinear map. -/
abbrev wp (hk : ringChar k ≠ 2) (n : ℕ) :=
  weilPairingBilin (Er.baseChange (AlgebraicClosure k)) (2 ^ n) (two_pow_ne_zero hk n)

/-- The Weil pairing is Frobenius-equivariant: `e(π P, π Q) = e(P, Q) ^ q` on level `n`. -/
theorem wp_frob (hk : ringChar k ≠ 2) (n : ℕ) (P Q : TateModuleLevel 2 (RedPts k Er) n) :
    wp Er hk n (TateModule.levelMap (frobPts k Er) n P) (TateModule.levelMap (frobPts k Er) n Q) =
      Fintype.card k • wp Er hk n P Q := by
  rw [levelMap_frobPts_eq, levelMap_frobPts_eq, weilPairingBilin_apply, weilPairingBilin_apply,
    WeierstrassCurve.weilPairing_torsionGaloisAction]
  apply Additive.toMul.injective
  rw [toMul_ofMul, toMul_nsmul]
  apply Subtype.ext
  apply Units.ext
  rw [restrictRootsOfUnity_coe_apply, FiniteField.frobeniusAlgEquivOfAlgebraic_apply]
  simp

/-- The `2 ^ n`-th roots of unity of `k̄`, written additively, as a `ℤ₂`-module through
`ℤ₂ → ℤ / 2 ^ n`. -/
def Mu (k : Type) [Field k] (n : ℕ) : Type :=
  Additive (rootsOfUnity (2 ^ n) (AlgebraicClosure k))

local instance (n : ℕ) : AddCommGroup (Mu k n) :=
  inferInstanceAs (AddCommGroup (Additive (rootsOfUnity (2 ^ n) (AlgebraicClosure k))))

local instance (n : ℕ) : Module (ZMod (2 ^ n)) (Mu k n) :=
  inferInstanceAs
    (Module (ZMod (2 ^ n)) (Additive (rootsOfUnity (2 ^ n) (AlgebraicClosure k))))

local instance (n : ℕ) : Module ℤ_[2] (Mu k n) :=
  Module.compHom (Mu k n) (PadicInt.toZModPow n : ℤ_[2] →+* ZMod (2 ^ n))

omit [Fintype k] in
/-- The `ℤ₂`-action on `Mu k n` is through `ℤ₂ → ℤ / 2 ^ n`. -/
theorem padic_smul_def (n : ℕ) (a : ℤ_[2]) (x : Mu k n) :
    a • x = (PadicInt.toZModPow n a) • x := rfl

/-- The Weil pairing read on `T₂Ẽ` through the projection to level `n`. -/
def omega (hk : ringChar k ≠ 2) (n : ℕ) : T2Red k Er →ₗ[ℤ_[2]] T2Red k Er →ₗ[ℤ_[2]] Mu k n :=
  LinearMap.mk₂ ℤ_[2] (fun x y => (wp Er hk n (TateModule.proj n x) (TateModule.proj n y) : Mu k n))
    (fun x x' y => by
      show wp Er hk n (TateModule.proj n (x + x')) (TateModule.proj n y) = _
      rw [map_add, map_add, LinearMap.add_apply]; rfl)
    (fun c x y => by
      show wp Er hk n (TateModule.proj n (c • x)) (TateModule.proj n y) = _
      rw [TateModule.proj_smul, map_smul, LinearMap.smul_apply]; rfl)
    (fun x y y' => by
      show wp Er hk n (TateModule.proj n x) (TateModule.proj n (y + y')) = _
      rw [map_add, map_add]; rfl)
    (fun c x y => by
      show wp Er hk n (TateModule.proj n x) (TateModule.proj n (c • y)) = _
      rw [TateModule.proj_smul, map_smul]; rfl)

omit [Fintype k] in
/-- Unfolding `omega`. -/
theorem omega_apply (hk : ringChar k ≠ 2) (n : ℕ) (x y : T2Red k Er) :
    omega Er hk n x y = (wp Er hk n (TateModule.proj n x) (TateModule.proj n y) : Mu k n) := rfl

omit [Fintype k] in
/-- `omega` is alternating. -/
theorem omega_isAlt (hk : ringChar k ≠ 2) (n : ℕ) : (omega Er hk n).IsAlt := by
  intro x
  rw [omega_apply]
  exact (isAlt_weilPairingBilin _ _ _).self_eq_zero _

omit [Er.IsElliptic] in
/-- `π` on `T₂Ẽ` projects to `π` on level `n`. -/
theorem proj_frobT (n : ℕ) (x : T2Red k Er) :
    TateModule.proj n (frobT k Er x) =
      TateModule.levelMap (frobPts k Er) n (TateModule.proj n x) := by
  rw [frobT, TateModule.mapLinearMap_apply, TateModule.proj_map]

/-- `omega(π x, π y) = q • omega(x, y)`. -/
theorem omega_frobT (hk : ringChar k ≠ 2) (n : ℕ) :
    (omega Er hk n).compl₁₂ (frobT k Er) (frobT k Er) =
      (Fintype.card k : ℤ_[2]) • omega Er hk n := by
  ext x y
  rw [LinearMap.compl₁₂_apply, omega_apply, proj_frobT, proj_frobT, wp_frob, LinearMap.smul_apply,
    LinearMap.smul_apply, omega_apply]
  change (Fintype.card k • (wp Er hk n (TateModule.proj n x) (TateModule.proj n y)) : Mu k n) =
    (PadicInt.toZModPow n (Fintype.card k : ℤ_[2])) •
      (wp Er hk n (TateModule.proj n x) (TateModule.proj n y) : Mu k n)
  rw [map_natCast]
  exact (Nat.cast_smul_eq_nsmul (ZMod (2 ^ n)) _ _).symm

omit [Fintype k] in
/-- A `ZMod (2 ^ n)`-multiple of a primitive `2 ^ n`-th root of unity vanishes only for `0`. -/
theorem eq_zero_of_smul_primitive (n : ℕ) (z : ZMod (2 ^ n)) (η : Mu k n)
    (hη : IsPrimitiveRoot (((Additive.toMul η : rootsOfUnity (2 ^ n) (AlgebraicClosure k)) :
      (AlgebraicClosure k)ˣ) : AlgebraicClosure k) (2 ^ n))
    (h : z • η = 0) : z = 0 := by
  rw [← ZMod.natCast_zmod_val z, Nat.cast_smul_eq_nsmul] at h
  have h2 : (Additive.toMul η : rootsOfUnity (2 ^ n) (AlgebraicClosure k)) ^ z.val = 1 :=
    congrArg Additive.toMul h
  have h1 : (((Additive.toMul η : rootsOfUnity (2 ^ n) (AlgebraicClosure k)) :
      (AlgebraicClosure k)ˣ) : AlgebraicClosure k) ^ z.val = 1 := by
    have h3 := congrArg (fun u : rootsOfUnity (2 ^ n) (AlgebraicClosure k) =>
      ((u : (AlgebraicClosure k)ˣ) : AlgebraicClosure k)) h2
    rw [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val] at h3
    rw [h3]
    rfl
  have hd := (hη.pow_eq_one_iff_dvd z.val).mp h1
  rw [← ZMod.natCast_zmod_val z]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

/-- On every level `n`, `det(π | T₂Ẽ) ≡ q` modulo `2 ^ n`. -/
theorem toZModPow_det_frobT (hK : KatzMazurEtale) (hk : ringChar k ≠ 2) (n : ℕ) :
    PadicInt.toZModPow n (LinearMap.det (frobT k Er)) =
      PadicInt.toZModPow n (Fintype.card k : ℤ_[2]) := by
  set b := t2RedBasis hK hk Er
  have hAlt := omega_isAlt Er hk n
  have hdet := hAlt.compl₁₂_self_eq_det_smul b (frobT k Er)
  rw [omega_frobT] at hdet
  have hsurj := TateModule.proj_surjective
    (TateModule.tateModuleTransition_surjective_of_natCard (r := 2) two_ne_zero (hK k hk Er)) n
  obtain ⟨S, T, hST⟩ := exists_isPrimitiveRoot_weilPairing (Er.baseChange (AlgebraicClosure k))
    (2 ^ n) (two_pow_ne_zero hk n)
  obtain ⟨x, hx⟩ := hsurj S
  obtain ⟨y, hy⟩ := hsurj T
  set φ := b.constr ℤ_[2] ![x, y] with hφdef
  have hφ := hAlt.compl₁₂_self_eq_det_smul b φ
  have e1 : omega Er hk n x y = LinearMap.det φ • omega Er hk n (b 0) (b 1) := by
    have h := congrArg (fun f => f (b 0) (b 1)) hφ
    simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply] at h
    rw [hφdef, Module.Basis.constr_basis, Module.Basis.constr_basis] at h
    exact h
  have e2 : (LinearMap.det (frobT k Er) - (Fintype.card k : ℤ_[2])) •
      omega Er hk n (b 0) (b 1) = 0 := by
    have h := congrArg (fun f => f (b 0) (b 1)) hdet
    simp only [LinearMap.smul_apply] at h
    rw [sub_smul, h, sub_self]
  have e3 : (LinearMap.det (frobT k Er) - (Fintype.card k : ℤ_[2])) • omega Er hk n x y = 0 := by
    rw [e1, smul_comm, e2, smul_zero]
  have e4 : IsPrimitiveRoot (((Additive.toMul (omega Er hk n x y) :
      rootsOfUnity (2 ^ n) (AlgebraicClosure k)) : (AlgebraicClosure k)ˣ) :
        AlgebraicClosure k) (2 ^ n) := by
    rw [omega_apply, hx, hy, weilPairingBilin_apply]
    exact hST
  rw [padic_smul_def] at e3
  have h0 := eq_zero_of_smul_primitive n _ _ e4 e3
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- **`det(π | T₂Ẽ) = q`**, from the Weil pairing, given the `2`-power torsion count. -/
theorem det_frobT (hK : KatzMazurEtale) (hk : ringChar k ≠ 2) :
    LinearMap.det (frobT k Er) = (Fintype.card k : ℤ_[2]) :=
  PadicInt.ext_of_toZModPow.mp (toZModPow_det_frobT Er hK hk)

/-- **`det(π | T₂Ẽ) = q`** over every prime field of odd characteristic, given the `2`-power
torsion count. -/
theorem frobDetPrime_of_katzMazur (hK : KatzMazurEtale) :
    ∀ (k : Type) [Field k] [Fintype k], (Fintype.card k).Prime → ringChar k ≠ 2 →
      ∀ (Er : WeierstrassCurve k) [Er.IsElliptic],
        LinearMap.det (frobT k Er) = (Fintype.card k : ℤ_[2]) :=
  fun _ _ _ _ hk Er _ => det_frobT Er hK hk

/-! ### The Frobenius is not a scalar -/

omit [Fintype k] in
/-- A prime is not of the form `t² / 4`: `t ^ 2 ≠ 4 q` in `ℤ` for `q` prime. -/
theorem sq_ne_four_mul_prime {q : ℕ} (hq : q.Prime) (t : ℤ) : t ^ 2 ≠ 4 * (q : ℤ) := by
  intro h
  have ht : Even t := by
    have h2 : Even (t ^ 2) := ⟨2 * (q : ℤ), by rw [h]; ring⟩
    exact (Int.even_pow.mp h2).1
  obtain ⟨s, rfl⟩ := ht
  have hs : s * s = (q : ℤ) := by nlinarith
  have hn : ((s.natAbs * s.natAbs : ℕ) : ℤ) = (q : ℤ) := by
    rw [Int.natAbs_mul_self]; exact hs
  have hq' : (s.natAbs * s.natAbs).Prime := by
    rw [Nat.cast_inj.mp hn]; exact hq
  rcases Nat.prime_mul_iff.mp hq' with ⟨hp, h1⟩ | ⟨hp, h1⟩
  · rw [h1] at hp; exact Nat.not_prime_one hp
  · rw [h1] at hp; exact Nat.not_prime_one hp

omit [Fintype k] in
/-- On a free rank-two module, `a • 1 = 0` forces `a = 0`. -/
theorem smul_one_eq_zero {T : Type*} [AddCommGroup T] [Module ℤ_[2] T]
    (b : Module.Basis (Fin 2) ℤ_[2] T) {a : ℤ_[2]}
    (h : a • (1 : T →ₗ[ℤ_[2]] T) = 0) : a = 0 := by
  have h0 := congrArg (fun f : T →ₗ[ℤ_[2]] T => b.repr (f (b 0)) 0) h
  simpa using h0

/-- **A scalar Frobenius on `T₂Ẽ` with determinant `q` is impossible** (`q` prime, odd
characteristic), given Hasse's quadratic relation. -/
theorem frobT_ne_smul_of_det (hH : HasseFrobeniusQuadratic) (hK : KatzMazurEtale)
    (hq : (Fintype.card k).Prime) (hk : ringChar k ≠ 2)
    (hD : LinearMap.det (frobT k Er) = (Fintype.card k : ℤ_[2])) (c : ℤ_[2]) :
    frobT k Er ≠ c • (1 : T2Red k Er →ₗ[ℤ_[2]] T2Red k Er) := by
  intro hc
  have hroot : c ^ 2 - (traceTarget k Er : ℤ_[2]) * c + (Fintype.card k : ℤ_[2]) = 0 := by
    have hQ := frobT_quadratic hH Er
    rw [hc] at hQ
    apply smul_one_eq_zero (t2RedBasis hK hk Er)
    rw [← hQ]
    simp only [sub_smul, add_smul, pow_two, mul_smul, smul_mul_smul_comm, one_mul,
      mul_comm (traceTarget k Er : ℤ_[2]) c]
    rw [smul_comm c (traceTarget k Er : ℤ_[2])]
  have hrank : Module.finrank ℤ_[2] (T2Red k Er) = 2 := by
    rw [Module.finrank_eq_card_basis (t2RedBasis hK hk Er)]; simp
  have := Module.Free.of_basis (t2RedBasis hK hk Er)
  have := Module.Finite.of_basis (t2RedBasis hK hk Er)
  have hc2 : c ^ 2 = (Fintype.card k : ℤ_[2]) := by
    rw [← hD, hc, LinearMap.det_smul, hrank, map_one, mul_one]
  set t : ℤ_[2] := (traceTarget k Er : ℤ_[2]) with htdef
  set Q : ℤ_[2] := (Fintype.card k : ℤ_[2]) with hQdef
  have htc : t * c = 2 * Q := by linear_combination hc2 - hroot
  have hQ0 : Q ≠ 0 := by
    rw [hQdef]; exact_mod_cast hq.ne_zero
  have h4 : t ^ 2 = 4 * Q := by
    have : Q * (t ^ 2 - 4 * Q) = 0 := by
      linear_combination (t * c + 2 * Q) * htc - t ^ 2 * hc2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hQ0
    · linear_combination h
  have hZ : (traceTarget k Er) ^ 2 = 4 * ((Fintype.card k : ℕ) : ℤ) := by
    have : (((traceTarget k Er) ^ 2 : ℤ) : ℤ_[2]) =
        ((4 * ((Fintype.card k : ℕ) : ℤ) : ℤ) : ℤ_[2]) := by
      push_cast; rw [← htdef, ← hQdef]; exact h4
    exact_mod_cast this
  exact sq_ne_four_mul_prime hq _ hZ

/-- **The Frobenius is not a scalar on `T₂Ẽ`** over a prime field of odd characteristic, given
Hasse's quadratic relation and the `2`-power torsion count. -/
theorem hFNS_of_katzMazur (hH : HasseFrobeniusQuadratic) (hK : KatzMazurEtale) :
    FrobNonScalarPrime :=
  fun _ _ _ hq hk Er _ c => frobT_ne_smul_of_det Er hH hK hq hk (det_frobT Er hK hk) c

/-! ### The `2`-power torsion count -/

/-- **`Ẽ(k̄)[2ⁿ]` has `4ⁿ` points** for every elliptic `Ẽ` over a finite field of odd
characteristic: the torsion count `N²` over a separably closed field in which `N` is invertible. -/
theorem katzMazurEtale_proved : KatzMazurEtale := by
  intro k _ _ hk Er _ n
  have h := WeierstrassCurve.natCard_torsionBy (Er.baseChange (AlgebraicClosure k))
    (n := ((2 ^ n : ℕ) : ℤ)) (by rw [Int.cast_natCast]; exact two_pow_ne_zero hk n)
  rw [Int.natAbs_natCast] at h
  exact h

/-- **`det(π | T₂Ẽ) = q`** over every prime field of odd characteristic. -/
theorem frobDetPrime :
    ∀ (k : Type) [Field k] [Fintype k], (Fintype.card k).Prime → ringChar k ≠ 2 →
      ∀ (Er : WeierstrassCurve k) [Er.IsElliptic],
        LinearMap.det (frobT k Er) = (Fintype.card k : ℤ_[2]) :=
  frobDetPrime_of_katzMazur katzMazurEtale_proved

/-- **The Frobenius is not a scalar on `T₂Ẽ`** over a prime field of odd characteristic, given
Hasse's quadratic relation. -/
theorem hFNS_of_hasse (hH : HasseFrobeniusQuadratic) : FrobNonScalarPrime :=
  hFNS_of_katzMazur hH katzMazurEtale_proved

end ZInQ.Contrib.Ms7Mx.R17

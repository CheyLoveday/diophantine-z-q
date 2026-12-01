import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.FrobDet
import ZInQKernel.Contrib.CloudB3RC53.WeilIsogeny.HasseProof

/-!
# Hasse's quadratic relation for the Frobenius endomorphism

Let `Ẽ` be an elliptic curve over a finite field `k` with `q` elements, `t = q + 1 - #Ẽ(k)`, and
`π` the `q`-power Frobenius acting on `Ẽ(k̄)`. We prove `π(π P) - t • π P + q • P = 0` for every
point `P` of `Ẽ(k̄)`.

On the `N`-torsion, `N` invertible in `k̄`, the Weil pairing `e` satisfies
`e(π S, π T) = q • e(S, T)` and, since `π - 1` is a separable isogeny of degree `#Ẽ(k)`,
`e((π - 1) S, (π - 1) T) = #Ẽ(k) • e(S, T)`; expanding gives the trace identity
`e(π S, T) + e(S, π T) = t • e(S, T)`. Applied to `π S`, it gives
`e(π² S - t • π S + q • S, T) = 0` for all `T`, so `π² - t π + q` kills `Ẽ[N]` by
nondegeneracy. The endomorphism `π² - t π + q` of `Ẽ_{k̄}` therefore agrees with `0` on `Ẽ[ℓ]` for
every prime `ℓ` invertible in `k̄`, hence is `0`, and the relation holds on all points.

## Main results

* `hasseFrobeniusQuadratic_proved`: Hasse's quadratic relation on `Ẽ(k̄)`.
* `frobNonScalarPrime_proved`: the Frobenius is not a scalar on `T₂Ẽ` over a prime field of odd
  characteristic.
-/

noncomputable section

namespace ZInQ.Contrib.Ms7Mx.R17

open ZInQ.Contrib.OneProof.Ms7HK TauCeti TauCeti.Isogeny ZInQ.Contrib.CloudB3RC53.WeilIsogeny
open WeierstrassCurve WeierstrassCurve.Affine

attribute [local instance] Classical.propDecidable

variable {k : Type} [Field k] [Fintype k] (Er : WeierstrassCurve k) [Er.IsElliptic]

/-- The Frobenius on points is the point map of the Frobenius endomorphism. -/
theorem frobPts_eq_piK (P : RedPts k Er) :
    frobPts k Er P = (piK Er (K := AlgebraicClosure k)).pointMap P := by
  rw [frobPts_eq_pointGaloisAction, pointGaloisAction_frobenius]
  rfl

section Torsion

variable (N : ℕ) [NeZero N] (hN : (N : AlgebraicClosure k) ≠ 0)

/-- The Frobenius on the `N`-torsion. -/
abbrev sigT (U : Submodule.torsionBy ℤ (Er⁄(AlgebraicClosure k)).toAffine.Point (N : ℤ)) :
    Submodule.torsionBy ℤ (Er⁄(AlgebraicClosure k)).toAffine.Point (N : ℤ) :=
  Multiplicative.toAdd
    (Er.torsionGaloisAction N (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))) U

omit [NeZero N] in
/-- `π - 1` on the `N`-torsion. -/
theorem torsionMap_psi_one
    (U : Submodule.torsionBy ℤ (Er⁄(AlgebraicClosure k)).toAffine.Point (N : ℤ)) :
    torsionMap (psi Er (K := AlgebraicClosure k) (m := 1) 1 (by simp)) N U = sigT Er N U - U := by
  apply Subtype.ext
  change (Hom.ofIsogeny (psi Er (K := AlgebraicClosure k) (m := 1) 1 (by simp))).pointMap U = _
  rw [pointMap_psi]
  simp [torsionGaloisAction_apply_coe]

include hN in
/-- **Trace identity**: `e(π S, T) + e(S, π T) = t • e(S, T)` on `Ẽ[N]`. -/
theorem weilPairing_trace
    (S T : Submodule.torsionBy ℤ (Er⁄(AlgebraicClosure k)).toAffine.Point (N : ℤ)) :
    weilPairing (Er⁄(AlgebraicClosure k)) N hN (sigT Er N S) T +
        weilPairing (Er⁄(AlgebraicClosure k)) N hN S (sigT Er N T) =
      traceFrob Er • weilPairing (Er⁄(AlgebraicClosure k)) N hN S T := by
  have h := weilPairing_torsionMap (psi Er (K := AlgebraicClosure k) (m := 1) 1 (by simp)) N hN S T
  rw [torsionMap_psi_one, torsionMap_psi_one, degree_psi_one_one] at h
  have hAB := weilPairing_frobenius Er (K := AlgebraicClosure k) N hN S T
  simp only [map_sub, AddMonoidHom.sub_apply] at h
  rw [hAB] at h
  rw [traceFrob]
  linear_combination (norm := module) -h

omit [Fintype k] in
include hN in
/-- The Weil pairing is antisymmetric. -/
theorem weilPairing_antisymm
    (S T : Submodule.torsionBy ℤ (Er⁄(AlgebraicClosure k)).toAffine.Point (N : ℤ)) :
    weilPairing (Er⁄(AlgebraicClosure k)) N hN T S =
      -weilPairing (Er⁄(AlgebraicClosure k)) N hN S T := by
  have h := (isAlt_weilPairingBilin (Er⁄(AlgebraicClosure k)) N hN).neg S T
  rw [weilPairingBilin_apply, weilPairingBilin_apply] at h
  exact h.symm

include hN in
/-- **Hasse's relation on `Ẽ[N]`**: `π² S - t • π S + q • S = 0`. -/
theorem hasse_torsion (S : Submodule.torsionBy ℤ (Er⁄(AlgebraicClosure k)).toAffine.Point (N : ℤ)) :
    sigT Er N (sigT Er N S) - traceFrob Er • sigT Er N S + (Fintype.card k : ℤ) • S = 0 := by
  apply eq_zero_of_forall_weilPairing_eq_zero (Er⁄(AlgebraicClosure k)) N hN
  intro S'
  rw [weilPairing_antisymm Er N hN, neg_eq_zero, map_add, map_sub, map_zsmul, map_zsmul,
    AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
    AddMonoidHom.smul_apply]
  have h1 := weilPairing_trace Er N hN (sigT Er N S) S'
  have h2 := weilPairing_frobenius Er (K := AlgebraicClosure k) N hN S S'
  rw [h2] at h1
  linear_combination (norm := module) h1

end Torsion

/-- The endomorphism `π² - t π + q` of `Ẽ_{k̄}`. -/
def chi : Hom (Er⁄(AlgebraicClosure k)).toAffine (Er⁄(AlgebraicClosure k)).toAffine :=
  piK Er * piK Er - traceFrob Er • piK Er + (Fintype.card k : ℤ) • Hom.id _

/-- The point map of `π² - t π + q`. -/
theorem chi_pointMap (P : (Er⁄(AlgebraicClosure k)).toAffine.Point) :
    (chi Er).pointMap P = (piK Er).pointMap ((piK Er).pointMap P) -
      traceFrob Er • (piK Er).pointMap P + (Fintype.card k : ℤ) • P := by
  rw [chi, Hom.add_pointMap, Hom.sub_pointMap, Hom.mul_def, Hom.comp_pointMap, Hom.zsmul_pointMap,
    Hom.zsmul_pointMap, Hom.id_pointMap]

/-- The Frobenius endomorphism acts on points as the Galois action of the `q`-power map. -/
theorem piK_pointMap (Q : (Er⁄(AlgebraicClosure k)).toAffine.Point) :
    (piK Er).pointMap Q = Multiplicative.toAdd
      (Er.pointGaloisAction (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))) Q :=
  (pointGaloisAction_frobenius Er Q).symm

/-- **`π² - t π + q = 0`** as an endomorphism of `Ẽ_{k̄}`. -/
theorem chi_eq_zero : chi Er = 0 := by
  apply Hom.ext_pointMap_of_prime_zsmul_eq_zero
  intro p hp hp0 P hP
  rw [Hom.zero_pointMap, chi_pointMap, piK_pointMap, piK_pointMap]
  have : NeZero p := ⟨hp.ne_zero⟩
  have hS : P ∈ Submodule.torsionBy ℤ (Er⁄(AlgebraicClosure k)).toAffine.Point (p : ℤ) :=
    (Submodule.mem_torsionBy_iff _ _).mpr hP
  have h := congrArg Subtype.val (hasse_torsion Er p hp0 ⟨P, hS⟩)
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_zero,
    torsionGaloisAction_apply_coe] at h
  exact h

/-- **Hasse's quadratic relation for the Frobenius endomorphism**:
`π(π P) - t • π P + q • P = 0` on `Ẽ(k̄)`, `t = q + 1 - #Ẽ(k)`. -/
theorem hasseFrobeniusQuadratic_proved : HasseFrobeniusQuadratic := by
  intro k _ _ Er _ P
  have h : (chi Er).pointMap P = (0 : Hom (Er⁄(AlgebraicClosure k)).toAffine
      (Er⁄(AlgebraicClosure k)).toAffine).pointMap P := by
    rw [chi_eq_zero]
  rw [chi_pointMap, Hom.zero_pointMap] at h
  rw [frobPts_eq_piK, frobPts_eq_piK, ← natCast_zsmul]
  exact h

/-- **The Frobenius is not a scalar on `T₂Ẽ`** over a prime field of odd characteristic. -/
theorem frobNonScalarPrime_proved : FrobNonScalarPrime :=
  hFNS_of_hasse hasseFrobeniusQuadratic_proved

end ZInQ.Contrib.Ms7Mx.R17

import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.RootsOfUnity
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# The Weil pairing is perfect

Let `W` be an elliptic curve over a separably closed field `F` and let `N` be invertible in `F`.
Tau Ceti's Weil pairing `e_N : E[N] → E[N] → μ_N` is bilinear, alternating and nondegenerate, and
takes a primitive `N`-th root of unity as a value. This file proves that the curried pairing
`P ↦ e_N(P, ·) : E[N] → Hom(E[N], μ_N)` is a bijection, and records the skew-symmetry
`e_N(P, Q) = -e_N(Q, P)`.

The proof picks `S, T ∈ E[N]` with `e_N(S, T)` primitive. Pairing against `S` and `T` shows that
`(x, y) ↦ x • S + y • T` is injective on `ZMod N × ZMod N`, so by counting (`#E[N] = N²`) it is a
bijection. Likewise `x ↦ x • e_N(S, T)` is a bijection `ZMod N → μ_N`. A homomorphism
`E[N] → μ_N` is then matched by `e_N(P, ·)` for a suitable `P` on the generators `S, T`.
-/

open TauCeti TauCeti.Isogeny

namespace ZInQKernel.OneProof.R16.WeilPerfect

variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F] (W : WeierstrassCurve F) [W.IsElliptic]
  (N : ℕ) [NeZero N] (hN : (N : F) ≠ 0)

/-- Natural multiples of an element of exact additive order `N`, indexed by residues, are distinct. -/
theorem val_nsmul_injective {A : Type*} [AddCommGroup A] {a : A} (ha : addOrderOf a = N) :
    Function.Injective fun x : ZMod N => x.val • a := by
  intro x y hxy
  have h : x.val ≡ y.val [MOD N] := by
    have h0 := (nsmul_eq_nsmul_iff_modEq).1 hxy
    rwa [ha] at h0
  have h' : ((x.val : ℕ) : ZMod N) = ((y.val : ℕ) : ZMod N) := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  simpa only [ZMod.natCast_zmod_val] using h'

omit [DecidableEq F] [IsSepClosed F] [NeZero N] in
/-- A value of the pairing that is a primitive `N`-th root of unity has additive order `N`. -/
theorem addOrderOf_eq_of_isPrimitiveRoot {a : Additive (rootsOfUnity N F)}
    (ha : IsPrimitiveRoot (((Additive.toMul a : rootsOfUnity N F) : Fˣ) : F) N) :
    addOrderOf a = N := by
  have h1 : IsPrimitiveRoot (Additive.toMul a) N :=
    IsPrimitiveRoot.coe_submonoidClass_iff.1 (IsPrimitiveRoot.coe_units_iff.1 ha)
  change addOrderOf (Additive.ofMul (Additive.toMul a)) = N
  rw [addOrderOf_ofMul_eq_orderOf]
  exact h1.eq_orderOf.symm

/-- **Skew-symmetry** of the Weil pairing. -/
theorem weilPairing_skew (P Q : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :
    weilPairing W N hN P Q = -weilPairing W N hN Q P := by
  rw [← neg_weilPairing]

/-- Pairing a combination `x • S + y • T` against `T`. -/
theorem weilPairing_comb_right (S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) (x y : ℕ) :
    weilPairing W N hN (x • S + y • T) T = x • weilPairing W N hN S T := by
  rw [map_add, map_nsmul, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply,
    AddMonoidHom.nsmul_apply, weilPairing_self, nsmul_zero, add_zero]

/-- Pairing a combination `x • S + y • T` against `S`. -/
theorem weilPairing_comb_left (S T : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) (x y : ℕ) :
    weilPairing W N hN (x • S + y • T) S = -(y • weilPairing W N hN S T) := by
  rw [map_add, map_nsmul, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply,
    AddMonoidHom.nsmul_apply, weilPairing_self, nsmul_zero, zero_add, ← neg_weilPairing, smul_neg]

omit [NeZero N] in
include hN in
/-- `E[N]` has `N²` points. -/
theorem natCard_torsion :
    Nat.card (Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) = N * N := by
  have h : (((N : ℤ) : F)) ≠ 0 := by rw [Int.cast_natCast]; exact hN
  have := WeierstrassCurve.natCard_torsionBy W h
  rw [Int.natAbs_natCast, sq] at this
  change Nat.card (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) = N * N
  convert this

omit [DecidableEq F] [IsSepClosed F] in
/-- `μ_N` has `N` elements. -/
theorem natCard_roots {ζ : F} (hζ : IsPrimitiveRoot ζ N) :
    Nat.card (Additive (rootsOfUnity N F)) = N := by
  rw [Nat.card_congr Additive.toMul, hζ.card_rootsOfUnity]

/-- **The Weil pairing is perfect**: `P ↦ e_N(P, ·)` is a bijection `E[N] → Hom(E[N], μ_N)`. -/
theorem weilPairing_bijective : Function.Bijective (weilPairing W N hN) := by
  obtain ⟨S, T, hST⟩ := exists_isPrimitiveRoot_weilPairing W N hN
  set a := weilPairing W N hN S T with ha_def
  have hord : addOrderOf a = N := addOrderOf_eq_of_isPrimitiveRoot N hST
  -- residues parametrise `μ_N`
  have hχ : Function.Bijective fun x : ZMod N => x.val • a := by
    refine (val_nsmul_injective N hord).bijective_of_nat_card_le ?_
    rw [natCard_roots N hST, Nat.card_zmod]
  -- `S, T` is a basis of `E[N]`
  have : Finite (Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)) :=
    WeierstrassCurve.finite_torsionBy W (n := (N : ℤ)) (by exact_mod_cast NeZero.ne N)
  have hψ : Function.Bijective fun z : ZMod N × ZMod N => z.1.val • S + z.2.val • T := by
    refine Function.Injective.bijective_of_nat_card_le ?_ ?_
    · rintro ⟨x, y⟩ ⟨x', y'⟩ h
      have h1 := congrArg (fun P => weilPairing W N hN P T) h
      have h2 := congrArg (fun P => weilPairing W N hN P S) h
      simp only [weilPairing_comb_right, weilPairing_comb_left, neg_inj] at h1 h2
      exact Prod.ext (val_nsmul_injective N hord h1) (val_nsmul_injective N hord h2)
    · rw [natCard_torsion W N hN, Nat.card_prod, Nat.card_zmod]
  refine ⟨?_, ?_⟩
  · intro P Q hPQ
    have : P - Q = 0 := by
      refine weilPairing_nondegenerate W N hN fun R => ?_
      rw [map_sub, AddMonoidHom.sub_apply, hPQ, sub_self]
    exact sub_eq_zero.1 this
  · intro f
    obtain ⟨x, hx⟩ := hχ.2 (f T)
    obtain ⟨y, hy⟩ := hχ.2 (-f S)
    refine ⟨x.val • S + y.val • T, ?_⟩
    refine AddMonoidHom.ext fun Q => ?_
    obtain ⟨⟨u, v⟩, hQ⟩ := hψ.2 Q
    rw [← hQ]
    have hT : weilPairing W N hN (x.val • S + y.val • T) T = f T := by
      rw [weilPairing_comb_right]; exact hx
    have hS : weilPairing W N hN (x.val • S + y.val • T) S = f S := by
      rw [weilPairing_comb_left]
      simp only at hy
      rw [hy, neg_neg]
    show weilPairing W N hN (x.val • S + y.val • T) (u.val • S + v.val • T) =
      f (u.val • S + v.val • T)
    rw [map_add, map_nsmul, map_nsmul, hS, hT, map_add, map_nsmul, map_nsmul]

end ZInQKernel.OneProof.R16.WeilPerfect

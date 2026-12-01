import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoTwistShared

/-!
# App E: Kato's Theorem 9.7 for the combination `ξ` at the node's parameters

The two consumers of `KatoThm9_7` (`y ≠ 0` and (K3)) use it only through `expStarF_zlocXiZD`, for
the fixed `SL₂(ℤ)`-combination `ξ` at the node's smoothing integers `(c, d_s)` and `S = prime(2mN)`.
This is the only form the node with native local objects supplies (`AppEKatoThm97Loc`).

* `katoXiS W m = prime(2mN)`.
* `KatoThm9_7Xi Z` (PRINTED, `ξ`-summed instance): the binders of `expStarF_zlocXiZD`, with `c, d`
  fixed to the node's and the premise `S = prime(2mN)` added.
* `katoThm9_7Xi_of_thm9_7` (PROVED): the per-coordinate `KatoThm9_7 Z` gives `KatoThm9_7Xi Z`, so a
  consumer's field `h97 : KatoThm9_7Xi Z` is weaker than `h97 : KatoThm9_7 Z`.
* `katoXiS_mul_two_pow` (PROVED): `prime(2 · D 2^k · N) = prime(2DN)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar.ZD

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE
  TensorProduct

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- The place set `prime(2mN)` of the combination `ξ` at level `m`. -/
abbrev katoXiS (W : KatoNewformRep E') (m : ℕ) : Finset ℕ := (2 * m * W.N).primeFactors

/-- **Kato, Theorem 9.7, p. 189, for the combination `ξ`, on an old node** (PRINTED: the
`ξ`-summed instance at `(c, d_s)` and `S = prime(2mN)`). These are the binders of
`expStarF_zlocXiZD`, with `c, d` fixed to the node's and the premise `S = prime(2mN)` added.
`katoThm9_7Xi_of_thm9_7` derives it from the per-coordinate statement. -/
def KatoThm9_7Xi (Z : KatoZetaData W M) : Prop :=
  ∀ {m : ℕ} {S : Finset ℕ}, 1 ≤ m → S = katoXiS W m → SideS W m S → 2 ∈ S →
    Disjoint ((Z.c : ℤ) * (Z.ds : ℤ)).natAbs.primeFactors S →
    Int.gcd ((Z.c : ℤ) * (Z.ds : ℤ)) 6 = 1 → Int.gcd (Z.ds : ℤ) W.N = 1 →
      Z.expStarF m (zlocXiZD Z m Z.c Z.ds S) = (1 : ℚ_[2]) ⊗ₜ[ℚ] zdRXiZD Z m Z.c Z.ds S

/-- **The per-coordinate statement gives the combined one** (PROVED: `expStarF_zlocXiZD`). -/
theorem katoThm9_7Xi_of_thm9_7 {Z : KatoZetaData W M} (h97 : KatoThm9_7 Z) : KatoThm9_7Xi Z :=
  fun hm _ hS h2 hdisj h6 hdN => expStarF_zlocXiZD Z h97 hm hS h2 hdisj h6 hdN

omit [E'.IsElliptic] in
/-- `prime(2 · D 2^k · N) = prime(2DN)` (PROVED). -/
theorem katoXiS_mul_two_pow (W : KatoNewformRep E') (D : ℕ+) (k : ℕ) :
    katoXiS W ((D : ℕ) * 2 ^ k) = katoXiS W D := by
  unfold katoXiS
  rcases Nat.eq_zero_or_pos W.N with hN | hN
  · simp [hN]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · simp [hk]
  have h0 : 2 * (D : ℕ) * W.N ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero D.ne_zero) hN.ne'
  rw [show 2 * ((D : ℕ) * 2 ^ k) * W.N = 2 * (D : ℕ) * W.N * 2 ^ k by ring,
    Nat.primeFactors_mul h0 (pow_ne_zero _ two_ne_zero),
    Nat.primeFactors_prime_pow hk.ne' Nat.prime_two]
  exact Finset.union_eq_left.2 (Finset.singleton_subset_iff.2
    (Nat.mem_primeFactors.2 ⟨Nat.prime_two, ⟨(D : ℕ) * W.N, by ring⟩, h0⟩))

end ZInQ.Manuscript.RC.Even.ExpStar.ZD

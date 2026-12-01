import ZInQKernel.Contrib.OneProof.K16KatoZetaDataLocW
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoThm97Xi
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoCharsDy
import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroPrinted

/-!
# App E: Kato's Theorem 9.7 on the zeta node with native local objects

The node `KatoZetaDataLoc W M` carries the localization at `2` of its zeta element natively, only
for the fixed `SL₂(ℤ)`-combination `ξ`, at the node's smoothing integers `(c, d_s)` and
`S = prime(2DN)`. This is `Z.zlocAt D`, the image of `z_D` in local `H¹`.

`KatoThm9_7` is stated for one `ξ ∈ SL₂(ℤ)` on the per-coordinate field `zloc` of the old node
`KatoZetaData`, which the native node does not carry. Both of its consumers, `y ≠ 0` and (K3), use
it only for the combination at those parameters, through `expStarF_zlocXiZD`. This file states
Kato 9.7 at exactly that combination.

* `KatoThm9_7Loc Z` (PRINTED, `ξ`-summed instance): `exp*_f(zlocAt D) = 1 ⊗ Σ_g n_g z_{D,dR}(g)`
  natively. The left side is `Z.expStarF D (Z.zlocAt D)`. The old-node form `KatoThm9_7Xi` and
  `katoXiS W m = prime(2mN)` are in `AppEKatoThm97Xi`.
* `zlocXiZD_toZetaDataWith` (PROVED): under `KatoZlocXiCompat Z zl`, the combination of the supplied
  per-coordinate classes is `Z.zlocAt D`.
* `katoThm9_7Loc_iff_xi` (PROVED): `KatoThm9_7Loc Z ↔ KatoThm9_7Xi (Z.toZetaDataWith zl)` under
  `KatoZlocXiCompat Z zl`.
* `katoThm9_7Loc_of_thm9_7` (PROVED): the per-coordinate statement at `Z.toZetaDataWith zl` gives
  `KatoThm9_7Loc Z` under `KatoZlocXiCompat Z zl`. This shows that the native statement follows
  from the printed form by linearity.
* `katoTwistLinkOf_zlocAt_iff` (PROVED): the twist link at the combination class is the twist link
  at `Z.zlocAt D`, under `KatoZlocXiCompat Z zl`.
* `katoSpecS_eq_chrLevelDy`, `zlocXiZD_katoSpecS` (PROVED, from `katoXiS_mul_two_pow`): at the dyadic
  levels `m = D · 2^{n+3}`, the place set `katoSpecS W D = prime(2DN)` of the `y ≠ 0` consumer is
  `prime(2mN)`, and its combination class is `Z.zlocAt m`.

The native statement is Kato's 9.7 for each `g ∈ supp ξ`, summed with the coefficients `n_g` by
linearity of `exp*_f` and of the localization. `zlocAt D` is the image of `z_D` in local `H¹`
under the node's existing Shapiro reading. No new reading enters.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar.ZD

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE
  TensorProduct

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}

/-- **Kato, Theorem 9.7, p. 189, for the combination `ξ`, natively** (PRINTED: the `ξ`-summed
instance at `(c, d_s, prime(2DN))`). The verbatim statement is in `KatoThm9_7`'s docstring. Kato's
assumptions (8.1.2) are those of `KatoThm9_7` at these parameters; `1 ≤ D` holds for `D : ℕ+`.
`katoThm9_7Loc_of_thm9_7` derives it from the per-coordinate statement. -/
def KatoThm9_7Loc (Z : KatoZetaDataLoc W M Pd) : Prop :=
  ∀ D : ℕ+, SideS W D (katoXiS W D) → 2 ∈ katoXiS W D →
    Disjoint ((Z.c : ℤ) * (Z.ds : ℤ)).natAbs.primeFactors (katoXiS W D) →
    Int.gcd ((Z.c : ℤ) * (Z.ds : ℤ)) 6 = 1 → Int.gcd (Z.ds : ℤ) W.N = 1 →
      Z.expStarF D (Z.zlocAt D) =
        (1 : ℚ_[2]) ⊗ₜ[ℚ] Z.ξ.sum (fun g n => n • Z.zdR D Z.c Z.ds g (katoXiS W D))

/-- **Compatible per-coordinate classes combine to the native class** (PROVED: the compatibility
at `D`). -/
theorem zlocXiZD_toZetaDataWith (Z : KatoZetaDataLoc W M Pd) {zl : Z.ZlocCoord}
    (hc : KatoZlocXiCompat Z zl) (D : ℕ+) :
    zlocXiZD (Z.toZetaDataWith zl) D Z.c Z.ds (katoXiS W D) = Z.zlocAt D :=
  hc D

/-- **The native and the old combined statements agree** (PROVED, both ways, under
`KatoZlocXiCompat Z zl`). -/
theorem katoThm9_7Loc_iff_xi (Z : KatoZetaDataLoc W M Pd) {zl : Z.ZlocCoord}
    (hc : KatoZlocXiCompat Z zl) : KatoThm9_7Loc Z ↔ KatoThm9_7Xi (Z.toZetaDataWith zl) := by
  constructor
  · intro h m S hm hSm hS h2 hdisj h6 hdN
    obtain ⟨D, rfl⟩ : ∃ D : ℕ+, (D : ℕ) = m := ⟨⟨m, hm⟩, rfl⟩
    subst hSm
    exact (congrArg (Z.expStarF D) (zlocXiZD_toZetaDataWith Z hc D)).trans
      (h D hS h2 hdisj h6 hdN)
  · intro h D hS h2 hdisj h6 hdN
    exact (congrArg (Z.expStarF D) (zlocXiZD_toZetaDataWith Z hc D)).symm.trans
      (h D.pos rfl hS h2 hdisj h6 hdN)

/-- **The printed per-coordinate statement gives the native one** (PROVED, under
`KatoZlocXiCompat Z zl`). -/
theorem katoThm9_7Loc_of_thm9_7 (Z : KatoZetaDataLoc W M Pd) {zl : Z.ZlocCoord}
    (hc : KatoZlocXiCompat Z zl) (h97 : KatoThm9_7 (Z.toZetaDataWith zl)) : KatoThm9_7Loc Z :=
  (katoThm9_7Loc_iff_xi Z hc).2 (katoThm9_7Xi_of_thm9_7 h97)

/-- **The twist link at the combination class is the link at the native class** (PROVED, under
`KatoZlocXiCompat Z zl`). -/
theorem katoTwistLinkOf_zlocAt_iff (Z : KatoZetaDataLoc W M Pd) {zl : Z.ZlocCoord}
    (hc : KatoZlocXiCompat Z zl) (D : ℕ+) {K : Type} [Field K]
    (ιF : K →+* AlgebraicClosure ℚ_[2]) (χK : (ZMod D)ˣ →* Kˣ)
    (g : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) (CyclotomicField D ℚ))
    (v : AlgebraicClosure ℚ_[2]) :
    katoTwistLinkOf (Z.toZetaDataWith zl) D
        (zlocXiZD (Z.toZetaDataWith zl) D Z.c Z.ds (katoXiS W D)) ιF χK g v ↔
      katoTwistLinkOf (Z.toZetaDataWith zl) D (Z.zlocAt D) ιF χK g v := by
  rw [zlocXiZD_toZetaDataWith Z hc D]

omit [E'.IsElliptic] in
/-- **The `y ≠ 0` place set at the dyadic levels** (PROVED): at `m = katoChrLevelDy D ζ = D·2^{n+3}`,
`katoSpecS W D = prime(2mN)`. -/
theorem katoSpecS_eq_chrLevelDy (W : KatoNewformRep E') (D : ℕ+)
    (ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar) :
    katoSpecS W D = (2 * (katoChrLevelDy D ζ : ℕ) * W.N).primeFactors := by
  rw [katoChrLevelDy_coe]
  exact (katoXiS_mul_two_pow W D _).symm

/-- **The combination class of the `y ≠ 0` consumer at a dyadic level is the native class**
(PROVED, under `KatoZlocXiCompat Z zl`). -/
theorem zlocXiZD_katoSpecS (Z : KatoZetaDataLoc W M Pd) {zl : Z.ZlocCoord}
    (hc : KatoZlocXiCompat Z zl) (D : ℕ+) (ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar) :
    zlocXiZD (Z.toZetaDataWith zl) (katoChrLevelDy D ζ : ℕ) Z.c Z.ds (katoSpecS W D) =
      Z.zlocAt (katoChrLevelDy D ζ : ℕ) := by
  rw [katoSpecS_eq_chrLevelDy W D ζ]
  exact zlocXiZD_toZetaDataWith Z hc (katoChrLevelDy D ζ)

end ZInQ.Manuscript.RC.Even.ExpStar.ZD

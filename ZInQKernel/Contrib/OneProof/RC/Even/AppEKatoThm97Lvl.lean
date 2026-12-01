import ZInQKernel.Contrib.OneProof.K16KatoLvl0
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoThm97Xi

/-!
# App E: Kato's Theorem 9.7 at level `4D′` on the level-`0` component of the odd tower

For odd `D′`, Kato's `z_{4D′}` at `S = prime(2D′N)` is the level-`0` component of the odd tower
`Z.z D′` of the node with native local objects (the node's existing Shapiro reading). Its
localization at `2`, transported to `H¹(ℚ(ζ_{4D′}) ⊗ ℚ₂, V(f)(1)) = katoH1locNatL L (4D′)` by the
Chinese-remainder identification, is `Z.zlocLvlAt D′ hodd`. The data `Z.expStarF (4D′)` and
`Z.zdR (4D′) …` are the semilocal `exp*_f` and de Rham elements at that level; the global field
`Z.z (4D′)` is not used.

* `KatoThm9_7Lvl Z` (PRINTED, `ξ`-summed instance at `m = 4D′`): for odd `D′`,
  `exp*_f(zlocLvlAt D′) = 1 ⊗ Σ_g n_g z_{4D′,dR}(g)`, under Kato's (8.1.2) at `m = 4D′` with
  `S = prime(2D′N) = prime(4D′N)`. The left side is `Z.expStarF (4 * D′) (Z.zlocLvlAt D′ hodd)`.
* `KatoZlocLvlXiCompat Z zl`: the `ξ`-combination of per-coordinate localizations `zl` at
  `(4D′, c, d_s, prime(2D′N))` is `Z.zlocLvlAt D′ hodd`, for every odd `D′`.
* `katoXiS_four_mul` (PROVED): `prime(2 · 4D′ · N) = prime(2D′N)`.
* `zlocXiZD_toZetaDataWith_lvl` (PROVED): under the compatibility, the combination class of
  `Z.toZetaDataWith zl` at `(4D′, c, d_s, prime(2D′N))` is `Z.zlocLvlAt D′ hodd`.
* `katoThm9_7Lvl_iff` (PROVED): under the compatibility, `KatoThm9_7Lvl Z` is the combined statement
  on `Z.toZetaDataWith zl` at the levels `4D′`, `D′` odd.
* `katoThm9_7Lvl_of_xi`, `katoThm9_7Lvl_of_thm9_7` (PROVED): `KatoThm9_7Xi`, and hence the printed
  per-coordinate statement, on `Z.toZetaDataWith zl` gives `KatoThm9_7Lvl Z` under the compatibility.
  This shows that the native statement follows from the printed form by linearity.
* `katoTwistLinkOf_zlocLvlAt_iff` (PROVED): the twist link at the combination class is the link at
  `Z.zlocLvlAt D′ hodd`, under the compatibility.

The statement is Kato's 9.7 at `m = 4D′` for each `g ∈ supp ξ`, summed with the coefficients `n_g`
by linearity of `exp*_f` and of the localization. Kato's conditions impose no parity on `m`; the
oddness of `D′` is required by the identification of the level-`0` component.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar.ZD

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE
  TensorProduct

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}

omit [E'.IsElliptic] in
/-- `prime(2 · 4D′ · N) = prime(2D′N)` (PROVED). -/
theorem katoXiS_four_mul (W : KatoNewformRep E') (D' : ℕ+) :
    katoXiS W (4 * (D' : ℕ)) = katoXiS W D' := by
  rw [show 4 * (D' : ℕ) = (D' : ℕ) * 2 ^ 2 by ring]
  exact katoXiS_mul_two_pow W D' 2

/-- **Kato, Theorem 9.7, p. 189, at level `m = 4D′` for the combination `ξ`, natively** (PRINTED: the
`ξ`-summed instance at `(c, d_s, prime(2D′N))`, with `prime(2D′N) = prime(4D′N)`). The verbatim
statement is in `KatoThm9_7`'s docstring. Kato's assumptions (8.1.2) at `m = 4D′` are those of
`KatoThm9_7` at these parameters. `katoThm9_7Lvl_of_thm9_7` derives it from the per-coordinate
statement. -/
def KatoThm9_7Lvl (Z : KatoZetaDataLoc W M Pd) : Prop :=
  ∀ (D' : ℕ+) (hodd : Odd (D' : ℕ)), SideS W (4 * (D' : ℕ)) (katoXiS W D') → 2 ∈ katoXiS W D' →
    Disjoint ((Z.c : ℤ) * (Z.ds : ℤ)).natAbs.primeFactors (katoXiS W D') →
    Int.gcd ((Z.c : ℤ) * (Z.ds : ℤ)) 6 = 1 → Int.gcd (Z.ds : ℤ) W.N = 1 →
      Z.expStarF (4 * (D' : ℕ)) (Z.zlocLvlAt D' hodd) =
        (1 : ℚ_[2]) ⊗ₜ[ℚ] Z.ξ.sum (fun g n => n • Z.zdR (4 * (D' : ℕ)) Z.c Z.ds g (katoXiS W D'))

/-- **Compatibility of per-coordinate localizations with the level-`0` class**: for every odd `D′`,
`∑_g ξ(g) · zl_{4D′}(c, d_s, g, prime(2D′N)) = zlocLvlAt D′`. -/
def KatoZlocLvlXiCompat (Z : KatoZetaDataLoc W M Pd) (zl : Z.ZlocCoord) : Prop :=
  ∀ (D' : ℕ+) (hodd : Odd (D' : ℕ)),
    Z.ξ.sum (fun g n => n • zl (4 * (D' : ℕ)) Z.c Z.ds g (katoXiS W D')) = Z.zlocLvlAt D' hodd

/-- **Compatible per-coordinate classes combine to the level-`0` class** (PROVED). -/
theorem zlocXiZD_toZetaDataWith_lvl (Z : KatoZetaDataLoc W M Pd) {zl : Z.ZlocCoord}
    (hc : KatoZlocLvlXiCompat Z zl) (D' : ℕ+) (hodd : Odd (D' : ℕ)) :
    zlocXiZD (Z.toZetaDataWith zl) (4 * (D' : ℕ)) Z.c Z.ds (katoXiS W D') = Z.zlocLvlAt D' hodd :=
  hc D' hodd

/-- **The native statement at the levels `4D′` is the combined statement on `Z.toZetaDataWith zl`**
(PROVED, both ways, under `KatoZlocLvlXiCompat Z zl`). -/
theorem katoThm9_7Lvl_iff (Z : KatoZetaDataLoc W M Pd) {zl : Z.ZlocCoord}
    (hc : KatoZlocLvlXiCompat Z zl) :
    KatoThm9_7Lvl Z ↔ ∀ (D' : ℕ+), Odd (D' : ℕ) → SideS W (4 * (D' : ℕ)) (katoXiS W D') →
      2 ∈ katoXiS W D' → Disjoint ((Z.c : ℤ) * (Z.ds : ℤ)).natAbs.primeFactors (katoXiS W D') →
      Int.gcd ((Z.c : ℤ) * (Z.ds : ℤ)) 6 = 1 → Int.gcd (Z.ds : ℤ) W.N = 1 →
        (Z.toZetaDataWith zl).expStarF (4 * (D' : ℕ))
            (zlocXiZD (Z.toZetaDataWith zl) (4 * (D' : ℕ)) Z.c Z.ds (katoXiS W D')) =
          (1 : ℚ_[2]) ⊗ₜ[ℚ] zdRXiZD (Z.toZetaDataWith zl) (4 * (D' : ℕ)) Z.c Z.ds (katoXiS W D') := by
  constructor
  · intro h D' hodd hS h2 hdisj h6 hdN
    exact (congrArg (Z.expStarF (4 * (D' : ℕ))) (zlocXiZD_toZetaDataWith_lvl Z hc D' hodd)).trans
      (h D' hodd hS h2 hdisj h6 hdN)
  · intro h D' hodd hS h2 hdisj h6 hdN
    exact (congrArg (Z.expStarF (4 * (D' : ℕ))) (zlocXiZD_toZetaDataWith_lvl Z hc D' hodd)).symm.trans
      (h D' hodd hS h2 hdisj h6 hdN)

/-- **The combined statement on `Z.toZetaDataWith zl` gives the native one at the levels `4D′`**
(PROVED, under `KatoZlocLvlXiCompat Z zl`). -/
theorem katoThm9_7Lvl_of_xi (Z : KatoZetaDataLoc W M Pd) {zl : Z.ZlocCoord}
    (hc : KatoZlocLvlXiCompat Z zl) (h : KatoThm9_7Xi (Z.toZetaDataWith zl)) : KatoThm9_7Lvl Z :=
  (katoThm9_7Lvl_iff Z hc).2 fun D' _ hS h2 hdisj h6 hdN =>
    h (by have := D'.pos; omega) (katoXiS_four_mul W D').symm hS h2 hdisj h6 hdN

/-- **The printed per-coordinate statement gives the native one at the levels `4D′`** (PROVED,
under `KatoZlocLvlXiCompat Z zl`). -/
theorem katoThm9_7Lvl_of_thm9_7 (Z : KatoZetaDataLoc W M Pd) {zl : Z.ZlocCoord}
    (hc : KatoZlocLvlXiCompat Z zl) (h97 : KatoThm9_7 (Z.toZetaDataWith zl)) : KatoThm9_7Lvl Z :=
  katoThm9_7Lvl_of_xi Z hc (katoThm9_7Xi_of_thm9_7 h97)

/-- **The twist link at the combination class is the link at the level-`0` class** (PROVED, under
`KatoZlocLvlXiCompat Z zl`). -/
theorem katoTwistLinkOf_zlocLvlAt_iff (Z : KatoZetaDataLoc W M Pd) {zl : Z.ZlocCoord}
    (hc : KatoZlocLvlXiCompat Z zl) (D' : ℕ+) (hodd : Odd (D' : ℕ)) [NeZero (4 * (D' : ℕ))]
    {K : Type} [Field K] (ιF : K →+* AlgebraicClosure ℚ_[2]) (χK : (ZMod (4 * (D' : ℕ)))ˣ →* Kˣ)
    (g : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) (CyclotomicField (4 * (D' : ℕ)) ℚ))
    (v : AlgebraicClosure ℚ_[2]) :
    katoTwistLinkOf (Z.toZetaDataWith zl) (4 * (D' : ℕ))
        (zlocXiZD (Z.toZetaDataWith zl) (4 * (D' : ℕ)) Z.c Z.ds (katoXiS W D')) ιF χK g v ↔
      katoTwistLinkOf (Z.toZetaDataWith zl) (4 * (D' : ℕ)) (Z.zlocLvlAt D' hodd) ιF χK g v := by
  rw [zlocXiZD_toZetaDataWith_lvl Z hc D' hodd]

end ZInQ.Manuscript.RC.Even.ExpStar.ZD

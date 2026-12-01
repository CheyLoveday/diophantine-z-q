import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV26
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoThm97Lvl

/-!
# Kato Thm. 9.7 at the native level-`4D′` localisation, from the per-matrix statement

Kato, Thm. 9.7 (p. 189) is stated for one `ξ ∈ SL₂(ℤ)` and the image of the `p`-adic zeta element
`c,d z_m^{(p)}(f, r, r′, ξ, S)` in `H¹(ℚ(ζ_m) ⊗ ℚ_p, V_{F_λ}(f)(k − r))`. In the node, that image is the coordinate
`zl m c d ξ S` (the field `zloc` of `Zl.toZetaDataWith zl`), and `ZD.KatoThm9_7` is Thm. 9.7 for these coordinates.
The level statement `ZD.KatoThm9_7Lvl Zl` is about the native localisation `Zl.zlocLvlAt D′` of the tower at level `4D′`
and the combination `ξ = Σ n_g [g]`. It follows:

* the linking equation `KatoZlocNativeCompat Zl zl` at the layer `n = 0` identifies `Σ_g n_g zl(4D′, c, d, g, S)` with the
  layer-`0` limit `katoLvlNLim … 0`, which is `katoLvl0Lim` (`katoLvlNLim_zero`), i.e. `Zl.zlocLvlAt D′`;
* `exp*_f` is linear, so Thm. 9.7 for each `g` gives the `ξ`-combination.

* `katoThm97Lvl_of_thm97` (PROVED); `katoThm97Lvl_of_family` (PROVED): the same for a node identified with
  `Zl.withNativeSpTw ellFac` (the constituents' identification `_hZ`), from the family-level `KatoThm9_7 (ellNode Zl zl)`.
-/

noncomputable section

open scoped TensorProduct

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Manuscript.RC.Even.AppE

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]
  {Pd : KatoPeriodDatum W}

theorem toPNat'_coe_of_pos {m : ℕ} (hm : 0 < m) : ((m.toPNat' : ℕ+) : ℕ) = m := by
  simp only [Nat.toPNat'_coe, hm, ↓reduceIte]

/-- The layer-`0` linking equation at any index `m = D′ · 2²`. -/
theorem zlocXiZD_eq_lvlN_zero (Zl : KatoZetaDataLoc W M Pd) (zl : Zl.ZlocCoord) (hzl : KatoZlocNativeCompat Zl zl)
    (D' : ℕ+) (hodd : Odd (D' : ℕ)) (m : ℕ) (hm : m = (D' : ℕ) * 2 ^ (0 + 2))
    (hN : ((m.toPNat' : ℕ+) : ℕ) = 2 ^ (0 + 2) * (D' : ℕ)) :
    zlocXiZD (Zl.toZetaDataWith zl) m (Zl.c : ℤ) (Zl.ds : ℤ) (katoSpecS W D') =
      katoLvlNLim Zl.L D' m.toPNat' 0 hN hodd (Zl.z D') := by
  subst hm
  exact hzl.1 D' hodd 0

/-- At the index `4D′`, the linking equation identifies the `ξ`-combination of the coordinates with `zlocLvlAt`. -/
theorem zlocXiZD_four_eq (Zl : KatoZetaDataLoc W M Pd) (zl : Zl.ZlocCoord) (hzl : KatoZlocNativeCompat Zl zl)
    (D' : ℕ+) (hodd : Odd (D' : ℕ)) :
    zlocXiZD (Zl.toZetaDataWith zl) (4 * (D' : ℕ)) (Zl.c : ℤ) (Zl.ds : ℤ) (katoSpecS W D') = Zl.zlocLvlAt D' hodd := by
  have hpos : 0 < 4 * (D' : ℕ) := by positivity
  have hN : (((4 * (D' : ℕ)).toPNat' : ℕ+) : ℕ) = 2 ^ (0 + 2) * (D' : ℕ) := by
    rw [toPNat'_coe_of_pos hpos]
    ring
  have hN' : (((4 * (D' : ℕ)).toPNat' : ℕ+) : ℕ) = 4 * (D' : ℕ) := toPNat'_coe_of_pos hpos
  rw [zlocXiZD_eq_lvlN_zero Zl zl hzl D' hodd (4 * (D' : ℕ)) (by ring) hN,
    katoLvlNLim_zero Zl.L D' _ hN hN' hodd (Zl.z D')]
  rfl

/-- **Kato Thm. 9.7 at the native level `4D′`** (PROVED) from Thm. 9.7 for each matrix and the linking equation. -/
theorem katoThm97Lvl_of_thm97 (Zl : KatoZetaDataLoc W M Pd) (zl : Zl.ZlocCoord) (hzl : KatoZlocNativeCompat Zl zl)
    (h97 : ZD.KatoThm9_7 (Zl.toZetaDataWith zl)) : ZD.KatoThm9_7Lvl Zl := by
  intro D' hodd hS h2 hdisj h6 hdN
  have hm : 1 ≤ 4 * (D' : ℕ) := by
    have := D'.pos
    omega
  rw [← zlocXiZD_four_eq Zl zl hzl D' hodd]
  unfold zlocXiZD
  have e : ∀ g ∈ Zl.ξ.support,
      (Zl.toZetaDataWith zl).expStarF (4 * (D' : ℕ))
          (Zl.ξ g • (Zl.toZetaDataWith zl).zloc (4 * (D' : ℕ)) (Zl.c : ℤ) (Zl.ds : ℤ) g (katoSpecS W D')) =
        1 ⊗ₜ[ℚ] (Zl.ξ g • Zl.zdR (4 * (D' : ℕ)) (Zl.c : ℤ) (Zl.ds : ℤ) g (ZD.katoXiS W D')) := by
    intro g _
    rw [map_zsmul, h97 (4 * (D' : ℕ)) (Zl.c : ℤ) (Zl.ds : ℤ) g (katoSpecS W D') hm hS h2 hdisj h6 hdN,
      TensorProduct.tmul_smul]
    rfl
  simp only [Finsupp.sum, TensorProduct.tmul_sum]
  exact (map_sum ((Zl.toZetaDataWith zl).expStarF (4 * (D' : ℕ))) _ _).trans (Finset.sum_congr rfl e)

/-- **The constituents' form** (PROVED): for a node identified with `Zl.withNativeSpTw ellFac` (`_hZ`), Thm. 9.7 at the
native level follows from the family-level `KatoThm9_7 (ellNode Zl zl)` and the linking equation. -/
theorem katoThm97Lvl_of_family {Pr : KatoZetaDataLoc W M Pd} {prz : Pr.ZlocCoord} (Zl : KatoZetaDataLoc W M Pd)
    (zl : Zl.ZlocCoord)
    (hZ : (⟨Pr, prz⟩ : Σ Z' : KatoZetaDataLoc W M Pd, Z'.ZlocCoord) =
      ⟨Zl.withNativeSpTw ZInQ.Manuscript.RC.Even.AssembledV2.ellFac, zl⟩)
    (hzl : KatoZlocNativeCompat Zl zl) (h97 : ZD.KatoThm9_7 (ZInQ.Manuscript.RC.Even.AssembledV2.ellNode Zl zl)) :
    ZD.KatoThm9_7Lvl Pr := by
  cases hZ
  exact katoThm97Lvl_of_thm97 _ zl hzl h97

end ZInQ.Manuscript.RC.KatoSupport

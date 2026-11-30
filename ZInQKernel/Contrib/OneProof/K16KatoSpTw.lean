import ZInQKernel.Contrib.OneProof.K16KatoSpZD
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoTwScalar
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoCharsDy
import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroPrinted

/-!
# The native `spTw`, its constructor, and the shared link as a theorem

* **`KatoZlocNativeCompat Zl zl`** (agreed with lane (c)): the node's `ξ`-combination
  `zlocXiZD (Zl.toZetaDataWith zl) m c d_s S` is `zlocLvlN Zl D hodd n` at even `m = D · 2^{n+2}`
  (`S = katoSpecS W D`), and `Zl.zlocAt m` at odd `m`. Reading: the existing even-level node
  reading at level `n` plus linearity of localization; no new row.
* `katoChiKDy_spCrtOdd`: `χK(g_h) = ψ(h)`.
* **`katoTwScalar_spVec_zdDy`** (from `KatoExpStarEquivariant Zl`): the scalar of `katoSpVec` at
  the dyadic class is `φ(D) ·` the scalar of `exp*(zlocLvlN)`, with `φ(D) = #(ℤ/D)ˣ`.
* **`katoSpTw_link_native`**: `∃ u ≠ 0`, with the `zlocXiZD` term (through `KatoZlocNativeCompat`).
  With lane (c)'s `katoTwistLinkOf_of_unit` this gives `KatoYPrintedCharsDy.link` at the read
  sites (even `m = D·2^{n+2}`, `S = katoSpecS W D`).
* **`KatoZetaDataLoc.withNativeSpTw Zl fac`**: `Zl` with `spTw χ hχ ζ := katoTwScalar ∘ katoSpVec`
  at `fac χ hχ = some F`. The `none` branch is `0`; it is never read: every `spTw` read in the
  v2.3 headline's closure is at a character where the consumer supplies `fac χ hχ = some _`
  (by an audit of the read sites). `withNativeSpTw_spTw` gives the defining equation.

Relative to Kato's literal (13.7.1) map, the composite is exact up to the root of unity
`χ_ζ(τ′_n)` (C2's levelwise translation), which `∃ g` in the link absorbs, until C2's
compatible-roots refactor, and exactly after it.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoModular
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoTwist
  ZInQ.Manuscript.RC.Even.AppE ZInQ.Manuscript.RC.Even.ExpStar

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

section Compat

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}

/-- **The native compatibility of the per-coordinate classes `zl`** (agreed with lane (c)). -/
def KatoZlocNativeCompat (Zl : KatoZetaDataLoc W M Pd) (zl : Zl.ZlocCoord) : Prop :=
  (∀ (D : ℕ+) (hodd : Odd (D : ℕ)) (n : ℕ),
      zlocXiZD (Zl.toZetaDataWith zl) ((D : ℕ) * 2 ^ (n + 2)) (Zl.c : ℤ) (Zl.ds : ℤ) (katoSpecS W D) =
        Zl.zlocLvlN D hodd n) ∧
  (∀ (m : ℕ+), Odd (m : ℕ) →
      zlocXiZD (Zl.toZetaDataWith zl) (m : ℕ) (Zl.c : ℤ) (Zl.ds : ℤ) (katoSpecS W m) = Zl.zlocAt m)

end Compat

section Units

theorem katoUnitsMap_trans {d e m : ℕ} (hde : d ∣ e) (hem : e ∣ m) (hdm : d ∣ m) (g : (ZMod m)ˣ) :
    ZMod.unitsMap hdm g = ZMod.unitsMap hde (ZMod.unitsMap hem g) := by
  apply Units.ext
  change ZMod.castHom hdm (ZMod d) (g : ZMod m) = ZMod.castHom hde (ZMod d) (ZMod.castHom hem (ZMod e) (g : ZMod m))
  rw [← RingHom.comp_apply]
  exact RingHom.congr_fun (RingHom.ext_zmod _ _) _

end Units

section Scalar

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}
  (Zl : KatoZetaDataLoc W M Pd) (zl : Zl.ZlocCoord)
  {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ} (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (F : KatoChiFac χ) (hψ : ∀ σ, χo σ = F.ψ (katoCycD F.D σ))
  (hfac : ∀ σ, χ σ = χo σ * katoDyChar F.ψ₂ σ) (ζ : AppE.katoOddChar)

/-- `σ_g(ζ_m) = ζ_m^g` for `katoCycSigma` (autToPow's spec, through lane (c)'s `katoCycSigma_zeta`). -/
theorem katoCycSigma_cycZeta (m : ℕ) [NeZero m] (g : (ZMod m)ˣ) :
    katoCycSigma m g (cycZeta m) = cycZeta m ^ ((g : ZMod m).val) :=
  AppE.katoCycSigma_zeta m g

/-- `χK` at the level `katoSpM F n`, `n = katoOddCharLevel ζ + 1` (definitionally `katoChrLevelDy F.D ζ`). -/
abbrev katoSpChiK : (ZMod (katoSpM F (katoOddCharLevel ζ + 1)))ˣ →* (AlgebraicClosure ℚ)ˣ :=
  katoChiKDy F.D F.ψ F.ψ₂ ζ

/-- **`χK(g_h) = ψ(h)`.** -/
theorem katoSpChiK_crtOdd (h : (ZMod (F.D : ℕ))ˣ) :
    katoSpChiK F ζ (katoSpCrtOdd F (katoOddCharLevel ζ + 1) h) =
      Units.map (Int.castRingHom (AlgebraicClosure ℚ)).toMonoidHom (F.ψ h) := by
  set n := katoOddCharLevel ζ + 1 with hn
  set g := katoSpCrtOdd F n h
  have d8 : 2 ^ (1 + 2) ∣ katoSpM F n := (pow_dvd_pow 2 (by omega : 1 + 2 ≤ n + 2)).trans (Dvd.intro_left _ rfl)
  have dw : 2 ^ (katoOddCharLevel ζ + 2) ∣ katoSpM F n :=
    (pow_dvd_pow 2 (by omega : katoOddCharLevel ζ + 2 ≤ n + 2)).trans (Dvd.intro_left _ rfl)
  have h2 := katoSpCrtOdd_two F n h
  have h8 : ZMod.unitsMap d8 g = 1 := by
    rw [katoUnitsMap_trans (pow_dvd_pow 2 (by omega : 1 + 2 ≤ n + 2)) (Dvd.intro_left _ rfl) d8, h2, map_one]
  have hw : ZMod.unitsMap dw g = 1 := by
    rw [katoUnitsMap_trans (pow_dvd_pow 2 (by omega : katoOddCharLevel ζ + 2 ≤ n + 2))
      (Dvd.intro_left _ rfl) dw, h2, map_one]
  change Units.map (Int.castRingHom (AlgebraicClosure ℚ)).toMonoidHom
        (F.ψ (ZMod.unitsMap (Dvd.intro _ rfl : (F.D : ℕ) ∣ katoSpM F n) g)) *
      Units.map (Int.castRingHom (AlgebraicClosure ℚ)).toMonoidHom (F.ψ₂ (ZMod.unitsMap d8 g)) *
      rhoUnit (katoOddCharLevel ζ) (katoOddCharUnit ζ) (katoOddCharUnit_pow ζ) (ZMod.unitsMap dw g) = _
  rw [katoSpCrtOdd_odd, h8, hw, map_one, map_one, map_one, mul_one, mul_one]

/-- **The scalar of the native specialization of the dyadic class**, at `katoSpM` (from `KatoExpStarEquivariant`). -/
theorem katoTwScalar_spVec_zdDy' (hE : KatoExpStarEquivariant Zl) :
    katoTwScalar Zl.Sf Zl.f₀ (katoSpM F (katoOddCharLevel ζ + 1)) katoQbarToF (katoSpChiK F ζ)
        (katoSpVec Zl hχ F (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _) (katoSpY Zl zl hχ χo hχo F hψ hfac)) =
      (Fintype.card (ZMod (F.D : ℕ))ˣ : AlgebraicClosure ℚ_[2]) *
        katoTwScalar Zl.Sf Zl.f₀ (katoSpM F (katoOddCharLevel ζ + 1)) katoQbarToF (katoSpChiK F ζ)
          (Zl.expStarF (katoSpM F (katoOddCharLevel ζ + 1)) (Zl.zlocLvlN F.D F.hodd (katoOddCharLevel ζ + 1))) := by
  rw [katoSpVec_zdDy_equiv Zl zl hχ χo hχo F hψ hfac _ _ hE, map_sum]
  have hterm : ∀ h : (ZMod (F.D : ℕ))ˣ,
      katoTwScalar Zl.Sf Zl.f₀ (katoSpM F (katoOddCharLevel ζ + 1)) katoQbarToF (katoSpChiK F ζ)
        (((F.ψ h : ℤˣ) : ℤ) • katoCycAct Zl.Sf (katoSpM F (katoOddCharLevel ζ + 1))
          (katoSpCrtOdd F (katoOddCharLevel ζ + 1) h)
          (Zl.expStarF (katoSpM F (katoOddCharLevel ζ + 1)) (Zl.zlocLvlN F.D F.hodd (katoOddCharLevel ζ + 1)))) =
      katoTwScalar Zl.Sf Zl.f₀ (katoSpM F (katoOddCharLevel ζ + 1)) katoQbarToF (katoSpChiK F ζ)
          (Zl.expStarF (katoSpM F (katoOddCharLevel ζ + 1)) (Zl.zlocLvlN F.D F.hodd (katoOddCharLevel ζ + 1))) := by
    intro h
    rw [map_zsmul, show katoCycAct Zl.Sf (katoSpM F (katoOddCharLevel ζ + 1)) (katoSpCrtOdd F (katoOddCharLevel ζ + 1) h) =
        LinearMap.lTensor ℚ_[2] (LinearMap.lTensor Zl.Sf
          (cycSigma (katoSpM F (katoOddCharLevel ζ + 1)) (katoSpCrtOdd F (katoOddCharLevel ζ + 1) h)).toLinearMap)
        from rfl, katoTwScalar_cycSigma, katoSpChiK_crtOdd, ← map_inv, Units.coe_map, Int.units_inv_eq_self]
    have hq : katoQbarToF ((Int.castRingHom (AlgebraicClosure ℚ)).toMonoidHom ((F.ψ h : ℤˣ) : ℤ)) =
        (((F.ψ h : ℤˣ) : ℤ) : AlgebraicClosure ℚ_[2]) := map_intCast katoQbarToF _
    erw [hq]
    rw [← Int.cast_smul_eq_zsmul (AlgebraicClosure ℚ_[2]), smul_smul, ← Int.cast_mul, katoUnits_sq,
      Int.cast_one, one_smul]
  rw [Finset.sum_congr rfl fun h _ => hterm h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The scalar of the native specialization of the dyadic class**, at lane (c)'s level `katoChrLevelDy`. -/
theorem katoTwScalar_spVec_zdDy (hE : KatoExpStarEquivariant Zl) :
    katoTwScalar Zl.Sf Zl.f₀ (katoChrLevelDy F.D ζ : ℕ) katoQbarToF (katoChiKDy F.D F.ψ F.ψ₂ ζ)
        (katoSpVec Zl hχ F (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _) (katoSpY Zl zl hχ χo hχo F hψ hfac)) =
      (Fintype.card (ZMod (F.D : ℕ))ˣ : AlgebraicClosure ℚ_[2]) *
        katoTwScalar Zl.Sf Zl.f₀ (katoChrLevelDy F.D ζ : ℕ) katoQbarToF (katoChiKDy F.D F.ψ F.ψ₂ ζ)
          (Zl.expStarF (katoChrLevelDy F.D ζ : ℕ) (Zl.zlocLvlN F.D F.hodd (katoOddCharLevel ζ + 1))) :=
  katoTwScalar_spVec_zdDy' Zl zl hχ χo hχo F hψ hfac ζ hE

/-- **The shared link for the native `spTw`, as a theorem** (`u = φ(D) ≠ 0`). -/
theorem katoSpTw_link_native (hE : KatoExpStarEquivariant Zl) (hzl : KatoZlocNativeCompat Zl zl) :
    ∃ u : AlgebraicClosure ℚ_[2], u ≠ 0 ∧
      katoTwScalar Zl.Sf Zl.f₀ (katoChrLevelDy F.D ζ : ℕ) katoQbarToF (katoChiKDy F.D F.ψ F.ψ₂ ζ)
          (katoSpVec Zl hχ F (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _) (katoSpY Zl zl hχ χo hχo F hψ hfac)) =
        u * katoTwScalar Zl.Sf Zl.f₀ (katoChrLevelDy F.D ζ : ℕ) katoQbarToF (katoChiKDy F.D F.ψ F.ψ₂ ζ)
          (Zl.expStarF (katoChrLevelDy F.D ζ : ℕ)
            (zlocXiZD (Zl.toZetaDataWith zl) (katoChrLevelDy F.D ζ : ℕ) (Zl.c : ℤ) (Zl.ds : ℤ)
              (katoSpecS W F.D))) := by
  refine ⟨(Fintype.card (ZMod (F.D : ℕ))ˣ : AlgebraicClosure ℚ_[2]),
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero, ?_⟩
  have hc : zlocXiZD (Zl.toZetaDataWith zl) (katoChrLevelDy F.D ζ : ℕ) (Zl.c : ℤ) (Zl.ds : ℤ) (katoSpecS W F.D) =
      Zl.zlocLvlN F.D F.hodd (katoOddCharLevel ζ + 1) :=
    hzl.1 F.D F.hodd (katoOddCharLevel ζ + 1)
  rw [hc]
  exact katoTwScalar_spVec_zdDy Zl zl hχ χo hχo F hψ hfac ζ hE

end Scalar

section Ctor

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}

/-- The native specialization at a factorization `F`. -/
def katoSpTwNative (Zl : KatoZetaDataLoc W M Pd) {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (F : KatoChiFac χ) (ζ : AppE.katoOddChar) :
    katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2] :=
  (katoTwScalar Zl.Sf Zl.f₀ (katoChrLevelDy F.D ζ : ℕ) katoQbarToF
    (katoChiKDy F.D F.ψ F.ψ₂ ζ)).toAddMonoidHom.comp (katoSpVec Zl hχ F (katoOddCharLevel ζ + 1) (Nat.le_add_left 1 _))

/-- **The node with the native `spTw`.** At `fac χ hχ = none` the value `0` is a default that is never
read (by an audit of the read sites). -/
def KatoZetaDataLoc.withNativeSpTw (Zl : KatoZetaDataLoc W M Pd)
    (fac : ∀ (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ),
      IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) → Option (KatoChiFac χ)) : KatoZetaDataLoc W M Pd :=
  { Zl with
    spTw := fun χ hχ ζ =>
      match fac χ hχ with
      | some F => katoSpTwNative Zl hχ F ζ
      | none => 0 }

theorem KatoZetaDataLoc.withNativeSpTw_spTw (Zl : KatoZetaDataLoc W M Pd)
    (fac : ∀ (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ),
      IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) → Option (KatoChiFac χ))
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ} (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    {F : KatoChiFac χ} (hF : fac χ hχ = some F) (ζ : katoOddChar) :
    (Zl.withNativeSpTw fac).spTw χ hχ ζ = katoSpTwNative Zl hχ F ζ := by
  simp only [KatoZetaDataLoc.withNativeSpTw, hF]

theorem KatoZetaDataLoc.withNativeSpTw_expStar (Zl : KatoZetaDataLoc W M Pd)
    (fac : ∀ (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ),
      IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) → Option (KatoChiFac χ))
    (hE : KatoExpStarEquivariant Zl) : KatoExpStarEquivariant (Zl.withNativeSpTw fac) :=
  hE

end Ctor

end ZInQ.Manuscript.RC.KatoSupport

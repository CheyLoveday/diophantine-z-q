import ZInQKernel.Contrib.OneProof.K16KatoZetaDataLoc

/-!
# Forgetful map from `KatoZetaDataLoc` that invents no data

`KatoZetaDataLoc.toZetaData` (`K16KatoZetaDataLoc`) fills the per-`ξ`-coordinate field `zloc` of
`KatoZetaData` with `0`. It is SUPERSEDED and must not be used: a placeholder can make statements
about that field false at the real witness (e.g. Kato 9.7). No forgetful map in this file invents
data.

* `KatoZetaDataLoc.toZetaDataWith Z zl`: the forgetful map with the per-coordinate localizations
  `zl` supplied explicitly (`H1loc m := katoH1locNatL Z.L m.toPNat'`, every other field from `Z`).
* `toZetaDataWith_zlocFree`: changing `zl` changes only the `zloc` field (by `rfl`), so every result
  stated on `KatoZetaData` that does not mention `zloc` (cp4–cp9) holds for `Z.toZetaDataWith zl`
  for every `zl`; the fields agree with `Z`'s by `rfl` (`toZetaDataWith_z`, …).
* `KatoZetaDataLoc.zlocAt Z m := Z.zloc m.toPNat'`: the native localization indexed like the old
  `zloc`/`expStarF` (so `Z.expStarF m (Z.zlocAt m)` is well typed), and
  `katoZlocNat_toZetaDataWith`: the native `zloc` does not depend on `zl`.
* `KatoZlocXiCompat Z zl`: the `ξ`-combination of the supplied per-coordinate localizations at
  `(c, d_s, prime(2DN))` is the native `zlocAt D`. Consumers either restate with `zlocAt` (no
  per-coordinate data at all) or keep per-coordinate statements on `Z.toZetaDataWith zl` together
  with `KatoZlocXiCompat Z zl`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}

namespace KatoZetaDataLoc

variable (Z : KatoZetaDataLoc W M Pd)

/-- The type of per-`ξ`-coordinate localizations `(m, c, d, g, S) ↦ _{c,d}z_m^{(2)}(f,1,1,g,S)` in
the native local objects. -/
abbrev ZlocCoord : Type :=
  (m : ℕ) → ℤ → ℤ → Matrix.SpecialLinearGroup (Fin 2) ℤ → Finset ℕ → katoH1locNatL Z.L (Nat.toPNat' m)

/-- **The forgetful map, with the per-coordinate localizations supplied** (nothing invented). -/
def toZetaDataWith (zl : Z.ZlocCoord) : KatoZetaData W M where
  L := Z.L
  c := Z.c
  ds := Z.ds
  ξ := Z.ξ
  z := Z.z
  Sf := Z.Sf
  f₀ := Z.f₀
  VB := Z.VB
  ιB := Z.ιB
  perf := Z.perf
  δ := Z.δ
  LS := Z.LS
  zdR := Z.zdR
  H1loc m := katoH1locNatL Z.L (Nat.toPNat' m)
  zloc := zl
  expStarF := Z.expStarF
  eB := Z.eB
  Ωper := Z.Ωper
  sp := Z.sp
  spTw := Z.spTw

/-- **Only the `zloc` field depends on the supplied localizations.** -/
theorem toZetaDataWith_zlocFree (zl zl' : Z.ZlocCoord) :
    { Z.toZetaDataWith zl with zloc := zl' } = Z.toZetaDataWith zl' :=
  rfl

theorem toZetaDataWith_L (zl : Z.ZlocCoord) : (Z.toZetaDataWith zl).L = Z.L := rfl
theorem toZetaDataWith_c (zl : Z.ZlocCoord) : (Z.toZetaDataWith zl).c = Z.c := rfl
theorem toZetaDataWith_ds (zl : Z.ZlocCoord) : (Z.toZetaDataWith zl).ds = Z.ds := rfl
theorem toZetaDataWith_ξ (zl : Z.ZlocCoord) : (Z.toZetaDataWith zl).ξ = Z.ξ := rfl
theorem toZetaDataWith_z (zl : Z.ZlocCoord) (D : ℕ+) : (Z.toZetaDataWith zl).z D = Z.z D := rfl
theorem toZetaDataWith_sp (zl : Z.ZlocCoord) : (Z.toZetaDataWith zl).sp = Z.sp := rfl
theorem toZetaDataWith_spTw (zl : Z.ZlocCoord) : (Z.toZetaDataWith zl).spTw = Z.spTw := rfl
theorem toZetaDataWith_zloc (zl : Z.ZlocCoord) : (Z.toZetaDataWith zl).zloc = zl := rfl

/-- **The native localization, indexed like the old `zloc`**: `Z.zlocAt m = Z.zloc m.toPNat'`, so
`Z.expStarF m (Z.zlocAt m)` is well typed. -/
def zlocAt (m : ℕ) : katoH1locNatL Z.L (Nat.toPNat' m) := Z.zloc (Nat.toPNat' m)

theorem zlocAt_eq (m : ℕ) : Z.zlocAt m = Z.zloc (Nat.toPNat' m) := rfl

/-- The native `zloc` does not depend on the supplied per-coordinate localizations. -/
theorem katoZlocNat_toZetaDataWith (zl : Z.ZlocCoord) (D : ℕ+) :
    katoZlocNat (Z.toZetaDataWith zl) D = Z.zloc D :=
  rfl

end KatoZetaDataLoc

/-- **Compatibility of supplied per-coordinate localizations with the native `zloc`**: for every
`D`, `∑_g ξ(g) · zl_D(c, d_s, g, prime(2DN)) = zlocAt D`. -/
def KatoZlocXiCompat (Z : KatoZetaDataLoc W M Pd) (zl : Z.ZlocCoord) : Prop :=
  ∀ D : ℕ+, Z.ξ.sum (fun g n => n • zl D Z.c Z.ds g (2 * (D : ℕ) * W.N).primeFactors) =
    Z.zlocAt D

end ZInQ.Manuscript.RC.KatoSupport

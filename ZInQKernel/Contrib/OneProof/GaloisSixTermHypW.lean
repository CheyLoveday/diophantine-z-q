import ZInQKernel.Contrib.OneProof.GaloisRealNormTwo

/-!
# The six-term hypotheses without a real-place leaf

`EllSixTermHypW` has exactly the parameters and fields of `EllSixTermHyp`, except the real-place
field `hLR`, which it omits: the consumed real form `MilneADT_I_3_7_real` (a `2`-divisible
subgroup of finite index in `W(ℝ)`, Milne, *Arithmetic Duality Theorems*, I Remark 3.7) is proved
natively (`milneADT_I_3_7_real_proved`, the image of the norm `Q ↦ Q + σQ`).

* `EllSixTermHypW.toHyp` (PROVED): the full hypotheses, with `hLR` filled in by
  `milneADT_I_3_7_real_proved` and every other field copied.
* `EllSixTermHypW.toHyp_*` (PROVED, `rfl`): the copied fields are the given ones.
-/

universe w

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois Abelian
  ZInQ.Contrib.TopDegreeDescent ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.SelmerTwoPower WeierstrassCurve

variable {ℓ N : ℕ} (hNp : EllPinnedN ℓ N) {h : ℤ} (U : Finset ℕ) [(ellE ℓ h).IsElliptic]
  [HasDerivedCategory.{w} AddCommGrpCat.{0}]

/-- **The hypotheses of the six-term construction, without a real-place leaf** (those of
`EllSixTermHyp` except `hLR`, which `toHyp` proves). -/
structure EllSixTermHypW where
  hℓ : ℓ ≠ 0
  hh : h ≠ 0
  hU : ∀ p ∈ U, p.Prime
  hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U)
  ep : ∀ n, WeilPairingData (ellS N h U) (ellE ℓ h) n
  hLvl : WeilLevelCompat _ _ ep
  h1 : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohGS
  hloc : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohLocal
  hH3 : ∀ invv invR, (gsDataS (ellS N h U) invv invR).H3RealInjective
  hcz : CorankZero (Ecurve ℓ) h
  hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ)
  hTop : ∀ v : placesS (ellS N h U), TopDegreeVanishing (GvS _ v)
  hN : ∃ invv invR, EllJoint hNp U ep invv invR

namespace EllSixTermHypW

variable {hNp U} (H : EllSixTermHypW.{w} (h := h) hNp U)

/-- **The full six-term hypotheses** (PROVED): `hLR` from `milneADT_I_3_7_real_proved`, every other
field copied. -/
def toHyp : EllSixTermHyp.{w} (h := h) hNp U where
  hℓ := H.hℓ
  hh := H.hh
  hU := H.hU
  hM := H.hM
  ep := H.ep
  hLvl := H.hLvl
  h1 := H.h1
  hloc := H.hloc
  hH3 := H.hH3
  hcz := H.hcz
  hpr := H.hpr
  hTop := H.hTop
  hLR := milneADT_I_3_7_real_proved
  hN := H.hN

theorem toHyp_ep : H.toHyp.ep = H.ep := rfl

theorem toHyp_hM : H.toHyp.hM = H.hM := rfl

theorem toHyp_hcz : H.toHyp.hcz = H.hcz := rfl

end EllSixTermHypW

end ZInQ.Contrib.GaloisPT

end

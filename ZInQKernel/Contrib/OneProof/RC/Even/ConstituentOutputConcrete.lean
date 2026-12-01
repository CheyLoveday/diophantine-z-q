import ZInQKernel.Contrib.OneProof.RC.Even.EvenSource
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneLiterature

/-!
# Theorem 5.3, Lane RC11-even: the local terms of (E.8) as concrete lengths

In `ConstituentOutput` (`EvenSource.lean`, the central calibration of tex 7613–7789), the local
terms `g_v` and `v₂ |E^h(𝔽_q)|` are abstract integer fields `gv`, `nq`. The facts `unusedEq`
(`g_q = v₂ |E^h(𝔽_q)|` at unused good primes), `actEq` (`g_q = 2` at active good primes) and
`fixBd` are then constraints on abstract numbers. This file fixes those terms as the concrete
quantities the manuscript means, for the twists `E^h` of `E_ℓ`:

* `ellLocalTorsLen W q`: `ℓ_{ℤ₂} W(ℚ_q)[2^∞]`, i.e. `log₂` of the order of the `2`-primary part of
  `W(ℚ_q)`;
* `ecurveTwistZ ℓ h`: the integral model `y² = x³ + 2ℓh x² − 3ℓ²h² x` of `E_ℓ^{(h)}`, with
  `ecurveTwistZ_map` (PROVED: it is `qtwist (Ecurve ℓ) h`);
* `ellLocalPrimaryFinite W q`: `W(ℚ_q)[2^∞]` is finite. Then `ellLocalTorsLen W q` is its genuine
  length, not a junk value of `Nat.card` (`ellLocalTorsLen_card`, `ConstituentOutputEll`);
* `ConstituentOutputConcrete ℓ h …`: `ConstituentOutput` with `gv v := ellLocalTorsLen (E^h) v`
  and `nq q := v₂ (ellReductionCount (ecurveTwistZ ℓ h) q)`, and the field `fin` (every local
  `2`-primary part is finite). `unusedEq`, `actEq` and `fixBd` are not fields: they become the three
  theorems `toAbstract` asks for;
* `ConstituentOutputConcrete.toAbstract` (PROVED): the abstract `ConstituentOutput` from the
  concrete one and those three theorems.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open ZInQ.Contrib.CloudB3RC53

open Classical in
/-- `ℓ_{ℤ₂} W(ℚ_q)[2^∞]`: `log₂` of the order of the `2`-primary part of `W(ℚ_q)` (`0` if `q` is not
prime). -/
def ellLocalTorsLen (W : WeierstrassCurve ℚ) (q : ℕ) : ℕ :=
  if hq : q.Prime then
    haveI : Fact q.Prime := ⟨hq⟩
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange W ℚ_[q]).Point 2))
  else 0

/-- The integral model of `E_ℓ^{(h)}`: `y² = x³ + 2ℓh x² − 3ℓ²h² x`. -/
def ecurveTwistZ (ℓ : ℕ) (h : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, 2 * ℓ * h, 0, -3 * (ℓ : ℤ) ^ 2 * h ^ 2, 0⟩

/-- **The integral model is the twist** (PROVED). -/
theorem ecurveTwistZ_map (ℓ : ℕ) (h : ℤ) :
    (ecurveTwistZ ℓ h).map (Int.castRingHom ℚ) = qtwist (Ecurve ℓ) h := by
  ext <;> simp [ecurveTwistZ, qtwist, Ecurve, ZInQ.Manuscript.curve, WeierstrassCurve.map,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> ring

open Classical in
/-- `W(ℚ_q)[2^∞]` is finite (`True` if `q` is not prime). -/
def ellLocalPrimaryFinite (W : WeierstrassCurve ℚ) (q : ℕ) : Prop :=
  if hq : q.Prime then
    haveI : Fact q.Prime := ⟨hq⟩
    Finite (AddCommGroup.primaryComponent (WeierstrassCurve.Affine.baseChange W ℚ_[q]).Point 2)
  else True

/-- **The central calibration at one constituent, with concrete local terms.** -/
structure ConstituentOutputConcrete (ℓ : ℕ) (h : ℤ) (act unused fix : Finset ℕ)
    (CE Cg Cr Ce : ℤ) where
  /-- the exact sequences of the central calibration -/
  len : CentralLengthInput
  /-- `v₂ L_*(h)` -/
  v2L : ℤ
  /-- the bounded error of (K3) -/
  εrec : ℤ
  sumG : (len.G : ℤ) = ∑ v ∈ act ∪ unused ∪ fix, (ellLocalTorsLen (qtwist (Ecurve ℓ) h) v : ℤ)
  /-- every local `2`-primary part is finite, so every `g_v` is a genuine length -/
  fin : ∀ v ∈ act ∪ unused ∪ fix, ellLocalPrimaryFinite (qtwist (Ecurve ℓ) h) v
  K3 : len.v2exp = v2L +
    ∑ q ∈ unused, (padicValNat 2 (ellReductionCount (ecurveTwistZ ℓ h) q) : ℤ) + εrec
  recBd : |εrec| ≤ CE
  gBd : (len.g : ℤ) ≤ Cg
  r₁Bd : (len.r₁ : ℤ) ≤ Cr
  e₂Bd : |len.e₂| ≤ Ce

/-- **The abstract output from the concrete one** (PROVED: assembly). The three hypotheses are the
local theorems: `hU` at unused good primes (reduction is an isomorphism on `2`-primary torsion),
`hA` at active good primes (the invariants are `E[2]`), and `hF` at the fixed places (fixed local
types). -/
def ConstituentOutputConcrete.toAbstract {ℓ : ℕ} {h : ℤ} {act unused fix : Finset ℕ}
    {CE Cfix Cg Cr Ce : ℤ} (O : ConstituentOutputConcrete ℓ h act unused fix CE Cg Cr Ce)
    (hU : ∀ q ∈ unused, ellLocalTorsLen (qtwist (Ecurve ℓ) h) q =
      padicValNat 2 (ellReductionCount (ecurveTwistZ ℓ h) q))
    (hA : ∀ q ∈ act, ellLocalTorsLen (qtwist (Ecurve ℓ) h) q = 2)
    (hF : ∀ v ∈ fix, (ellLocalTorsLen (qtwist (Ecurve ℓ) h) v : ℤ) ≤ Cfix) :
    ConstituentOutput act unused fix CE Cfix Cg Cr Ce where
  len := O.len
  gv v := ellLocalTorsLen (qtwist (Ecurve ℓ) h) v
  nq q := padicValNat 2 (ellReductionCount (ecurveTwistZ ℓ h) q)
  v2L := O.v2L
  εrec := O.εrec
  sumG := O.sumG
  K3 := O.K3
  recBd := O.recBd
  unusedEq q hq := by rw [hU q hq]
  actEq q hq := by rw [hA q hq]; rfl
  fixBd v hv := ⟨Nat.cast_nonneg _, hF v hv⟩
  gBd := O.gBd
  r₁Bd := O.r₁Bd
  e₂Bd := O.e₂Bd

end ZInQ.Manuscript.RC.Even

import ZInQKernel.Contrib.OneProof.RC.Skeleton.Steps

/-!
# Lane E5: the uniform two-primary torsion bound of the quadratic twists, from Mazur

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:arith-central-calibration`
(tex 4110–4111): "The remaining rational torsion is uniformly bounded by the fixed local types at
two." The tree isolates this as `Ms3Calibration.TwistTorsionUniform ℓ c`: the two-primary
rational torsion of every quadratic twist `E_ℓ^{(d)}`, `d ≠ 0`, is finite of length at most `c`.

The manuscript's own route (the local types at two) needs the finiteness of the torsion of
`E^{(d)}(ℚ₂)` over the eight square classes (Silverman, AEC VII.6.3, UNREAD). Here the bound is
taken instead from Mazur's torsion theorem, which gives a bound uniform over all elliptic curves
over `ℚ`, hence over all nonzero twists:

* `MazurTorsionPrint` (PRINT, UNREAD): Mazur's theorem, in its printed form (the fifteen groups);
* `qtwist_Δ` (PROVED): the discriminant of the tree's quadratic twist is `d⁶ Δ`;
* `qtwist_isElliptic` (PROVED): a nonzero twist of an elliptic curve is elliptic;
* `card_primaryComponent_two_le_of_mazur` (PROVED): for an elliptic `E/ℚ`, the two-primary part
  of `E(ℚ)` is finite and its order has two-adic valuation at most four;
* `twistTorsion_of_mazur` (PROVED): the same for every nonzero twist `E_ℓ^{(d)}` of an elliptic
  `E_ℓ`, with the constant `4`, independent of `ℓ` and `d`.

The adapter to the tree's `TwistTorsionUniform` is in `Ms7E5.Torsion.Adapter`.

Kinds: one printed leaf (UNREAD), definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E5.Torsion

open ZInQ.Manuscript.RC

/-- **PRINT, UNREAD: Mazur's torsion theorem.** B. Mazur, *Modular curves and the Eisenstein
ideal*, Publ. Math. IHÉS 47 (1977), Theorem (8) of the introduction; also B. Mazur, *Rational
isogenies of prime degree*, Invent. Math. 44 (1978). Printed form (as commonly reproduced; the
wording and page have not been checked against the print): the torsion subgroup of the
Mordell–Weil group of an elliptic curve over `ℚ` is isomorphic to one of the fifteen groups
`ℤ/mℤ` with `1 ≤ m ≤ 10` or `m = 12`, or `ℤ/2ℤ × ℤ/2νℤ` with `1 ≤ ν ≤ 4`. Here the Mordell–Weil
group is the group of rational points `E.toAffine.Point` (the point at infinity included) of the
Weierstrass curve `E` with unit discriminant. Kind: definition (a printed proposition). -/
def MazurTorsionPrint : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∃ m : ℕ, (1 ≤ m ∧ m ≤ 10 ∨ m = 12) ∧
        Nonempty (AddCommGroup.torsion E.toAffine.Point ≃+ ZMod m)) ∨
      ∃ ν : ℕ, 1 ≤ ν ∧ ν ≤ 4 ∧
        Nonempty (AddCommGroup.torsion E.toAffine.Point ≃+ ZMod 2 × ZMod (2 * ν))

/-- **The discriminant of the quadratic twist** `qtwist E d` (the tree's twist
`y² = x³ + (d b₂/4) x² + (d² b₄/2) x + d³ b₆/4`) is `d⁶ Δ(E)`. Kind: PROVED. -/
theorem qtwist_Δ (E : WeierstrassCurve ℚ) (d : ℚ) :
    (ZInQ.Contrib.CloudB3RC53.qtwist E d).Δ = d ^ 6 * E.Δ := by
  simp only [ZInQ.Contrib.CloudB3RC53.qtwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- **A nonzero quadratic twist of an elliptic curve is elliptic.** Kind: PROVED. -/
theorem qtwist_isElliptic (E : WeierstrassCurve ℚ) [hE : E.IsElliptic] {d : ℚ} (hd : d ≠ 0) :
    (ZInQ.Contrib.CloudB3RC53.qtwist E d).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, qtwist_Δ]
  have h := (WeierstrassCurve.isElliptic_iff E).mp hE
  exact (IsUnit.mk0 _ (pow_ne_zero 6 hd)).mul h

/-- The two-primary component lies in the torsion subgroup. Kind: PROVED. -/
theorem primaryComponent_le_torsion (G : Type*) [AddCommGroup G] (p : ℕ) [hp : Fact p.Prime] :
    AddCommGroup.primaryComponent G p ≤ AddCommGroup.torsion G := by
  intro g hg
  obtain ⟨n, hn⟩ := hg
  rw [AddCommGroup.mem_torsion]
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ n, pow_pos hp.out.pos n, hn⟩

/-- **The torsion subgroup is finite of order between one and sixteen**, from Mazur's
theorem. Kind: PROVED. -/
theorem torsion_card_of_mazur (hM : MazurTorsionPrint) (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Finite (AddCommGroup.torsion E.toAffine.Point) ∧
      0 < Nat.card (AddCommGroup.torsion E.toAffine.Point) ∧
        Nat.card (AddCommGroup.torsion E.toAffine.Point) ≤ 16 := by
  rcases hM E with ⟨m, hm, ⟨e⟩⟩ | ⟨ν, hν1, hν4, ⟨e⟩⟩
  · have hm0 : m ≠ 0 := by omega
    have : NeZero m := ⟨hm0⟩
    have hcard : Nat.card (AddCommGroup.torsion E.toAffine.Point) = m := by
      rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
    refine ⟨Finite.of_equiv _ e.symm.toEquiv, ?_, ?_⟩ <;> omega
  · have h0 : 2 * ν ≠ 0 := by omega
    have : NeZero (2 * ν) := ⟨h0⟩
    have hcard : Nat.card (AddCommGroup.torsion E.toAffine.Point) = 2 * (2 * ν) := by
      rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    refine ⟨Finite.of_equiv _ e.symm.toEquiv, ?_, ?_⟩ <;> omega

/-- **The two-primary rational torsion of an elliptic curve over `ℚ` is finite of length at most
four**, from Mazur's theorem. Kind: PROVED. -/
theorem card_primaryComponent_two_le_of_mazur (hM : MazurTorsionPrint) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] :
    Finite (AddCommGroup.primaryComponent E.toAffine.Point 2) ∧
      padicValNat 2 (Nat.card (AddCommGroup.primaryComponent E.toAffine.Point 2)) ≤ 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hfin, hpos, h16⟩ := torsion_card_of_mazur hM E
  have hle := primaryComponent_le_torsion E.toAffine.Point 2
  refine ⟨Finite.of_injective (AddSubgroup.inclusion hle) (AddSubgroup.inclusion_injective hle),
    ?_⟩
  have hdvd := AddSubgroup.card_dvd_of_le hle
  have h1 : 2 ^ padicValNat 2 (Nat.card (AddCommGroup.primaryComponent E.toAffine.Point 2)) ≤
      16 :=
    le_trans (Nat.le_of_dvd hpos (dvd_trans pow_padicValNat_dvd hdvd)) h16
  by_contra hc
  replace hc := not_le.mp hc
  have h2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hc
  have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
  omega

/-- **The uniform bound over the twists of `E_ℓ`** (tex 4110–4111): for elliptic `E_ℓ` and every
`d ≠ 0`, the two-primary part of `E_ℓ^{(d)}(ℚ)` is finite with length at most four. Kind:
PROVED (from Mazur's theorem). -/
theorem twistTorsion_of_mazur (hM : MazurTorsionPrint) (ℓ : ℕ)
    [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {d : ℤ} (hd : d ≠ 0) :
    Finite (AddCommGroup.primaryComponent (Etw ℓ d).toAffine.Point 2) ∧
      padicValNat 2 (Nat.card (AddCommGroup.primaryComponent (Etw ℓ d).toAffine.Point 2)) ≤ 4 := by
  have : (Etw ℓ d).IsElliptic :=
    qtwist_isElliptic (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (Int.cast_ne_zero.mpr hd)
  exact card_primaryComponent_two_le_of_mazur hM (Etw ℓ d)

end ZInQ.Contrib.OneProof.Ms7E5.Torsion

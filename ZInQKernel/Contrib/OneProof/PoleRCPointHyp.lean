import ZInQKernel.Contrib.PoleRC.MordellWeilM

set_option autoImplicit false

/-!
# A point of infinite order in place of the rank-one input of `CR_M`

`crm_of_restrictedConverse_M` (`MordellWeilM.lean`) reads its rank-one input `KolyvaginRankOne`
only at the curves `E_ℓ` of Theorem 5.3, and only through `exists_not_isOfFinAddOrder_of_rank`:
what it needs is a point of infinite order on `E_ℓ(ℚ)`. This file states that weaker input and
copies the proof of `CR_M` with it:

* `PoleRCPointHyp`: for positive squarefree `ℓ ≡ 11 (mod 12)` with `#SelM ℓ = 8`, analytic rank
  one of `E_ℓ` gives a point of infinite order on `E_ℓ(ℚ)`;
* `poleRCPointHyp_of_kolyvaginRankOne`: `KolyvaginRankOne → PoleRCPointHyp`;
* `poleRCPointHyp_of_hRankV1Target`: the same statement without the Selmer count implies
  `PoleRCPointHyp`;
* `crm_of_restrictedConverse_M_pt`, `crm_of_restrictedConverse_proved_pt`: copies of
  `crm_of_restrictedConverse_M` and `crm_of_restrictedConverse_proved` with `PoleRCPointHyp` in
  place of `KolyvaginRankOne`.
-/

namespace ZInQ.Manuscript.PoleRC

/-- **A point of infinite order on `E_ℓ` from analytic rank one, at the curves of Theorem 5.3.**
For positive squarefree `ℓ ≡ 11 (mod 12)` with `#SelM ℓ = 8`, `ord_{s=1} L(E_ℓ, s) = 1` gives a
point of infinite order on `E_ℓ(ℚ)`. This is all that `crm_of_restrictedConverse_M` uses of
`KolyvaginRankOne`. -/
def PoleRCPointHyp : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → Squarefree ℓ → ℓ % 12 = 11 → (SelM ℓ).ncard = 8 →
    AnalyticRankOne (curve (ℓ : ℚ)) →
      ∃ P : (curve (ℓ : ℚ)).toAffine.Point, ¬ IsOfFinAddOrder P

/-- `KolyvaginRankOne` implies `PoleRCPointHyp`: `E_ℓ` is elliptic, and rank one gives a point
of infinite order (`exists_not_isOfFinAddOrder_of_rank`). -/
theorem poleRCPointHyp_of_kolyvaginRankOne (hK : KolyvaginRankOne) : PoleRCPointHyp := by
  intro ℓ hℓ _ _ _ hA
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne'
  exact exists_not_isOfFinAddOrder_of_rank (hK _ (curve_isElliptic hℓ0) hA)

/-- The point statement without the Selmer count `#SelM ℓ = 8` implies `PoleRCPointHyp`. -/
theorem poleRCPointHyp_of_hRankV1Target
    (h : ∀ l : ℕ, 0 < l → Squarefree l → l % 12 = 11 → AnalyticRankOne (curve l) →
      ∃ P : (curve l).toAffine.Point, ¬ IsOfFinAddOrder P) : PoleRCPointHyp :=
  fun ℓ hℓ hsf h12 _ hA => h ℓ hℓ hsf h12 hA

-- copied from ZInQKernel/Contrib/PoleRC/MordellWeilM.lean:324
/-- **`CR_M` from Theorem 5.3, Lemma 5.4 and a point of infinite order on `E_ℓ`.** The proof of
`crm_of_restrictedConverse_M`, with `PoleRCPointHyp` in place of `KolyvaginRankOne`. -/
theorem crm_of_restrictedConverse_M_pt (SelmerCorankOne : WeierstrassCurve ℚ → Prop)
    (hRC : RestrictedConverse SelmerCorankOne) (h54 : Lemma54At SelmerCorankOne)
    (hK : PoleRCPointHyp) (hMW : MordellWeilM) (hD : DescentGlueM) : CRM := by
  intro ℓ hℓ hsf h12 h8 β hβ
  have hP := h54 ℓ hℓ hsf h12 h8
  have hA := hRC ℓ hℓ hsf h12 hP
  have hr := hK ℓ hℓ hsf h12 h8 hA
  exact hD ℓ hℓ hsf h12 (hMW ℓ hℓ hsf h12) hr h8 (β, 1) hβ

-- copied from ZInQKernel/Contrib/PoleRC/MordellWeilM.lean:337
/-- **`CR_M` from Theorem 5.3, Lemma 5.4 and a point of infinite order on `E_ℓ`**: Mordell's
theorem at `E_ℓ` (`mordellWeilM`) and the complete 2-descent (`descentGlueM`) are proved. -/
theorem crm_of_restrictedConverse_proved_pt (SelmerCorankOne : WeierstrassCurve ℚ → Prop)
    (hRC : RestrictedConverse SelmerCorankOne) (h54 : Lemma54At SelmerCorankOne)
    (hK : PoleRCPointHyp) : CRM :=
  crm_of_restrictedConverse_M_pt SelmerCorankOne hRC h54 hK mordellWeilM descentGlueM

/-- `crm_of_restrictedConverse_proved` from the copy and the weakening. -/
theorem crm_of_restrictedConverse_proved_of_pt (SelmerCorankOne : WeierstrassCurve ℚ → Prop)
    (hRC : RestrictedConverse SelmerCorankOne) (h54 : Lemma54At SelmerCorankOne)
    (hK : KolyvaginRankOne) : CRM :=
  crm_of_restrictedConverse_proved_pt SelmerCorankOne hRC h54
    (poleRCPointHyp_of_kolyvaginRankOne hK)

end ZInQ.Manuscript.PoleRC

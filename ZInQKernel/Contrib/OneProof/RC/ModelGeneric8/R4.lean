import ZInQKernel.Contrib.OneProof.RC.ModelGeneric7.ReductionTwo
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Theorems.Thm_WeierstrassCurve_exists_map_eq_veluQuotient_and_map_residue_eq_veluQuotient_reduceHom
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Theorems.Thm_WeierstrassCurve_stepCurve_stepSubgroup_eq_of_prime_ne_two
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Theorems.Thm_WeierstrassCurve_stepCurve_stepSubgroup_two_eq
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Theorems.Thm_WeierstrassCurve_exists_veluPointHom_oddOrderSummingSet_of_isAlgClosed
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Theorems.Thm_WeierstrassCurve_exists_addMonoidHom_coe_eq_veluPointMap2

/-! **R4: formula-carrying composite seams commute with reduction** (rc-model-generic8, item 2
(e3)).

Setting of generic7's R1′/R2: `A` a valuation subring of an algebraically closed field `L`, with
algebraically closed residue field. For a Weierstrass curve `W` over `A` with good reduction, a
formula-carrying composite seam `g` (generic7's `FormulaSeam`) at a generator `c` of order `n`
(`n` invertible in the residue field) of `W_L`, and a formula-carrying composite seam `G` over the
residue field at the reduction of `c`:

* `step_reduce` (one prime step `p = n.minFac`): the vendored step curve of `W_L` has a model `V`
  over `A` with good reduction whose special fibre is the residue step curve, and the residue step
  map at the reduced generator agrees with the reduction of the step map, on prime-to-residue
  torsion. The model is the curve of the vendored odd reduction theorem (odd `p`) or the vendored
  order-two quotient over `A` (generic7's R2 on curves, `p = 2`); the step curves are identified
  with the Vélu quotients by the vendored bridges `stepCurve_stepSubgroup_eq_of_prime_ne_two` and
  `stepCurve_stepSubgroup_two_eq` (first components); the point agreement is generic7's R1′
  (`oddVelu_reduceHom`) or R2 (`veluPointMap2_reduceHom`). Good reduction of the model is read off
  the residue side (its step curve is elliptic).
* `formulaSeam_reduce` (R4): by induction along `FormulaSeam`, the composite curve `W_L`'s Vélu
  composite has a model `V` over `A` with good reduction and special fibre the residue composite,
  and `G (reduce P) ~ reduce (g P)` for every `P` killed by an integer invertible in the residue
  field (`PtRel`: same point up to the equality of curves). R3 of generic7 is not used: the model of
  each step curve, the last included, comes out of the induction.

Provenance: on the spot (c); background Vélu, C. R. Acad. Sci. Paris 273 (1971) and Silverman, AEC
VII.3.1 (UNVERIFIED). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false

noncomputable section

namespace ZInQ.Manuscript.RC.ModelGeneric8

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open ZInQ.Manuscript.RC.ModelGeneric7
open ZInQ.Contrib.CloudB3RC53.ModularWeil (reduceHom_injOn_torsion eq_zero_of_reduceHom_eq_zero)

variable {L : Type} [Field L] [DecidableEq L] {A : ValuationSubring L}
  [DecidableEq (ResidueField A)]

theorem pointCast_rfl {K : Type*} [Field K] [DecidableEq K] {V : WeierstrassCurve K}
    (P : V.toAffine.Point) : pointCast (rfl : V = V) P = P := rfl

/-- Reductions of related points on equal integral models are related. -/
theorem ptRel_reduceHom {V V' : WeierstrassCurve A} (h : V = V') (hΔ : (V.map (residue A)).Δ ≠ 0)
    (hΔ' : (V'.map (residue A)).Δ ≠ 0) {P : (V.map A.subtype).toAffine.Point}
    {P' : (V'.map A.subtype).toAffine.Point} (hP : PtRel P P') :
    PtRel (reduceHom hΔ P) (reduceHom hΔ' P') := by
  subst h
  rw [hP.eq]
  exact PtRel.refl _

/-- A good-reduction curve is elliptic over `L`. -/
theorem isElliptic_map_subtype (W : WeierstrassCurve A) (hΔ : (W.map (residue A)).Δ ≠ 0) :
    (W.map A.subtype).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [map_Δ]
  intro h0
  apply hΔ
  rw [map_Δ, show W.Δ = 0 from Subtype.ext h0, map_zero]

theorem isElliptic_map_residue (W : WeierstrassCurve A) (hΔ : (W.map (residue A)).Δ ≠ 0) :
    (W.map (residue A)).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr hΔ⟩

/-- An integer nonzero in the residue field is nonzero in `L`. -/
theorem natCast_ne_zero_of_residue {p : ℕ} (hp : (p : ResidueField A) ≠ 0) : (p : L) ≠ 0 := by
  intro h
  apply hp
  have h1 := Red.natCast (A := A) p
  rw [h] at h1
  exact (Red.unique h1 Red.zero)

theorem finite_zmultiples_of_addOrderOf {G : Type*} [AddCommGroup G] {c : G} {n : ℕ}
    (hc : addOrderOf c = n) (hn : n ≠ 0) : Finite (AddSubgroup.zmultiples c) :=
  (addOrderOf_pos_iff.mp (by omega)).finite_zmultiples

variable [IsAlgClosed L] [IsAlgClosed (ResidueField A)]

/-- **One prime step commutes with reduction.** -/
theorem step_reduce (W : WeierstrassCurve A) (hΔ : (W.map (residue A)).Δ ≠ 0)
    (c : (W.map A.subtype).toAffine.Point) (n : ℕ) (hc : addOrderOf c = n) (hn : 2 ≤ n)
    (hnres : (n : ResidueField A) ≠ 0)
    (f : (W.map A.subtype).toAffine.Point →+
      ((W.map A.subtype).stepCurve (AddSubgroup.zmultiples c) n.minFac).toAffine.Point)
    (hker : f.ker = AddSubgroup.zmultiples ((n / n.minFac) • c))
    (hform : StepFormula (W.map A.subtype) ((n / n.minFac) • c) n.minFac f)
    (hE₂ : ((W.map (residue A)).stepCurve (AddSubgroup.zmultiples (reduceHom hΔ c))
      n.minFac).IsElliptic)
    (F : (W.map (residue A)).toAffine.Point →+
      ((W.map (residue A)).stepCurve (AddSubgroup.zmultiples (reduceHom hΔ c))
        n.minFac).toAffine.Point)
    (hkerF : F.ker = AddSubgroup.zmultiples ((n / n.minFac) • reduceHom hΔ c))
    (hformF : StepFormula (W.map (residue A)) ((n / n.minFac) • reduceHom hΔ c) n.minFac F) :
    ∃ (V : WeierstrassCurve A) (hΔV : (V.map (residue A)).Δ ≠ 0)
      (hV₁ : V.map A.subtype = (W.map A.subtype).stepCurve (AddSubgroup.zmultiples c) n.minFac)
      (_hV₂ : V.map (residue A) =
        (W.map (residue A)).stepCurve (AddSubgroup.zmultiples (reduceHom hΔ c)) n.minFac),
      ∀ m : ℕ, (m : ResidueField A) ≠ 0 → ∀ P : (W.map A.subtype).toAffine.Point, m • P = 0 →
        PtRel (F (reduceHom hΔ P)) (reduceHom hΔV (pointCast hV₁.symm (f P))) := by
  haveI := isElliptic_map_subtype W hΔ
  haveI := isElliptic_map_residue W hΔ
  have hn0 : n ≠ 0 := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm : n / n.minFac ≠ 0 := by
    intro h
    have := Nat.mul_div_cancel' hd
    rw [h, mul_zero] at this
    exact hn0 this.symm
  have hpres : (n.minFac : ResidueField A) ≠ 0 := by
    intro h
    apply hnres
    rw [← Nat.mul_div_cancel' hd, Nat.cast_mul, h, zero_mul]
  -- the step generator and its reduction
  set Q₀ := (n / n.minFac) • c with hQ₀def
  have hQ₀ : addOrderOf Q₀ = n.minFac := by
    rw [hQ₀def, addOrderOf_nsmul' (x := c) hm, hc, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
      Nat.div_div_self hd hn0]
  have hpQ : n.minFac • Q₀ = 0 := hQ₀ ▸ addOrderOf_nsmul_eq_zero Q₀
  have hQ₀H : Q₀ ∈ AddSubgroup.zmultiples c :=
    AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples c) _
  have hredQ : (n / n.minFac) • reduceHom hΔ c = reduceHom hΔ Q₀ := (map_nsmul _ _ _).symm
  rw [hredQ] at hkerF hformF
  have hQ₀ne : Q₀ ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at hQ₀; exact hp.one_lt.ne hQ₀
  have hrQ₀ : addOrderOf (reduceHom hΔ Q₀) = n.minFac := by
    apply addOrderOf_eq_prime (hp := ⟨hp⟩)
    · rw [← map_nsmul, hpQ, map_zero]
    · exact fun h => hQ₀ne (eq_zero_of_reduceHom_eq_zero hΔ hpres hpQ h)
  have hrc : addOrderOf (reduceHom hΔ c) = n := by
    have hnc : n • c = 0 := hc ▸ addOrderOf_nsmul_eq_zero c
    apply le_antisymm
    · exact Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero (by rw [← map_nsmul, hnc,
        map_zero]))
    · apply Nat.le_of_dvd (addOrderOf_pos_iff.mpr ?_)
      · rw [← hc]
        apply addOrderOf_dvd_of_nsmul_eq_zero
        apply reduceHom_injOn_torsion hΔ hnres
        · show n • (addOrderOf (reduceHom hΔ c) • c) = 0
          rw [smul_comm, hnc, smul_zero]
        · show n • (0 : (W.map A.subtype).toAffine.Point) = 0
          exact smul_zero n
        · rw [map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
      · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, by omega, by rw [← map_nsmul,
          show n • c = 0 from hc ▸ addOrderOf_nsmul_eq_zero c, map_zero]⟩
  haveI := finite_zmultiples_of_addOrderOf hc hn0
  haveI := finite_zmultiples_of_addOrderOf hrc hn0
  have hrQH : reduceHom hΔ Q₀ ∈ AddSubgroup.zmultiples (reduceHom hΔ c) := by
    rw [← hredQ]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _
  by_cases hp2 : n.minFac = 2
  · -- the order-two step
    obtain ⟨x₀, y₀, hns, h2, hgy, hΔ2, hc', hf2⟩ := hform.2 hp2
    obtain ⟨x₁, y₁, hns', h2', hgy', hΔ2', hc'', hF2⟩ := hformF.2 hp2
    have h2res : ((2 : ℕ) : ResidueField A) ≠ 0 := by rw [← hp2]; exact hpres
    have h2Q : (2 : ℕ) • Q₀ = 0 := by rw [← hp2]; exact hpQ
    rw [hc'] at h2Q
    obtain ⟨hx₀, hy₀⟩ := mem_of_torsion hΔ h2res hns h2Q
    -- the reduced point of order two
    have hns₀ : (W.map (residue A)).toAffine.Nonsingular (resL (A := A) x₀) (resL (A := A) y₀) := by
      rw [resL_of_mem hx₀, resL_of_mem hy₀]
      exact Affine.nonsingular_residue W hΔ (x := ⟨x₀, hx₀⟩) (y := ⟨y₀, hy₀⟩) hns.1
    have hredc : reduceHom hΔ Q₀ = Point.some (resL (A := A) x₀) (resL (A := A) y₀) hns₀ := by
      rw [hc']
      exact (reducePoint_some_of_mem hΔ hns hx₀).trans (by congr 1 <;> rw [resL_of_mem])
    rw [hredc] at hc''
    obtain ⟨rfl, rfl⟩ := (Point.some.inj hc'').imp Eq.symm Eq.symm
    -- the two step curves are the order-two quotients
    obtain ⟨φ₀, hφ₀⟩ := (W.map A.subtype).exists_addMonoidHom_coe_eq_veluPointMap2 h2 hns.1 hgy hΔ2
    obtain ⟨φ₁, hφ₁⟩ :=
      (W.map (residue A)).exists_addMonoidHom_coe_eq_veluPointMap2 h2' hns₀.1 hgy' hΔ2'
    have hb₁ := (W.map A.subtype).stepCurve_stepSubgroup_two_eq h2 (AddSubgroup.zmultiples c) hns
      (hc' ▸ hQ₀H) hgy hΔ2 φ₀ hφ₀
    have hb₂ := (W.map (residue A)).stepCurve_stepSubgroup_two_eq h2'
      (AddSubgroup.zmultiples (reduceHom hΔ c)) hns₀ (hredc ▸ hrQH) hgy' hΔ2' φ₁ hφ₁
    have hcurve₁ := congrArg Sigma.fst hb₁
    have hcurve₂ := congrArg Sigma.fst hb₂
    simp only at hcurve₁ hcurve₂
    rw [hp2] at hE₂
    -- the model over `A`
    let V := W.veluQuotient2 ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
    have hV₁' : V.map A.subtype = (W.map A.subtype).veluQuotient2 x₀ y₀ :=
      veluQuotient2_map_subtype W _ _
    have hV₂' : V.map (residue A) =
        (W.map (residue A)).veluQuotient2 (resL (A := A) x₀) (resL (A := A) y₀) := by
      rw [veluQuotient2_map_residue, resL_of_mem hx₀, resL_of_mem hy₀]
    have hV₁ : V.map A.subtype =
        (W.map A.subtype).stepCurve (AddSubgroup.zmultiples c) n.minFac := by
      rw [hp2, hV₁', hcurve₁]
    have hV₂ : V.map (residue A) =
        (W.map (residue A)).stepCurve (AddSubgroup.zmultiples (reduceHom hΔ c)) n.minFac := by
      rw [hp2, hV₂', hcurve₂]
    have hΔV : (V.map (residue A)).Δ ≠ 0 := by
      rw [hV₂', ← hcurve₂]; exact hE₂.isUnit.ne_zero
    refine ⟨V, hΔV, hV₁, hV₂, fun m hm P hP => ?_⟩
    have hR2 := veluPointMap2_reduceHom hΔ hx₀ hy₀ h2 hns.1 hgy hΔ2 h2' hns₀.1 hgy' hΔ2' V hΔV
      hV₁' hV₂' hm P hP
    -- compare `f` with `veluPointMap2` and `F` with the residue `veluPointMap2`
    have e1 : PtRel (F (reduceHom hΔ P))
        (veluPointMap2 h2' hns₀.1 hgy' hΔ2' (reduceHom hΔ P)) := (show PtRel _ _ from hF2 _)
    have e2 : PtRel (veluPointMap2 h2' hns₀.1 hgy' hΔ2' (reduceHom hΔ P))
        (pointCast hV₂'.symm (veluPointMap2 h2' hns₀.1 hgy' hΔ2' (reduceHom hΔ P))) :=
      (ptRel_pointCast _ _).symm
    have e3 : pointCast hV₁.symm (f P) = pointCast hV₁'.symm (veluPointMap2 h2 hns.1 hgy hΔ2 P) :=
      ((ptRel_pointCast _ _).trans ((show PtRel (f P) _ from hf2 P).trans
        (ptRel_pointCast _ _).symm)).eq
    rw [e3, hR2]
    exact e1.trans e2
  · -- the odd step
    have hpL : (n.minFac : L) ≠ 0 := natCast_ne_zero_of_residue hpres
    obtain ⟨φ₀, hφ₀ker, hφ₀⟩ :=
      (W.map A.subtype).exists_veluPointHom_oddOrderSummingSet_of_isAlgClosed hp hp2 hpL Q₀ hQ₀
    obtain ⟨φ₁, hφ₁ker, hφ₁⟩ :=
      (W.map (residue A)).exists_veluPointHom_oddOrderSummingSet_of_isAlgClosed hp hp2 hpres
        (reduceHom hΔ Q₀) hrQ₀
    have hb₁ := (W.map A.subtype).stepCurve_stepSubgroup_eq_of_prime_ne_two hp hp2
      (AddSubgroup.zmultiples c) Q₀ hQ₀H hQ₀ φ₀ hφ₀ker hφ₀
    have hb₂ := (W.map (residue A)).stepCurve_stepSubgroup_eq_of_prime_ne_two hp hp2
      (AddSubgroup.zmultiples (reduceHom hΔ c)) (reduceHom hΔ Q₀) hrQH hrQ₀ φ₁ hφ₁ker hφ₁
    have hcurve₁ := congrArg Sigma.fst hb₁
    have hcurve₂ := congrArg Sigma.fst hb₂
    simp only at hcurve₁ hcurve₂
    obtain ⟨V, hV₁', hV₂'⟩ :=
      exists_map_eq_veluQuotient_and_map_residue_eq_veluQuotient_reduceHom A W hΔ hpres Q₀ hQ₀
        (n := n.minFac / 2) (Nat.div_lt_self hp.pos (by norm_num))
    have hV₁ := hV₁'.trans hcurve₁.symm
    have hV₂ := hV₂'.trans hcurve₂.symm
    have hΔV : (V.map (residue A)).Δ ≠ 0 := by
      rw [hV₂]; exact hE₂.isUnit.ne_zero
    refine ⟨V, hΔV, hV₁, hV₂, fun m hm P hP => ?_⟩
    have hR1 := oddVelu_reduceHom hΔ hp hpres Q₀ hQ₀ f F hker (hform.1 hp2) hkerF (hformF.1 hp2)
      V hΔV hV₁ hV₂ hm P hP
    rw [hR1]
    exact (ptRel_pointCast _ _).symm

/-- **R4: formula-carrying composite seams commute with reduction.** -/
theorem formulaSeam_reduce {E : WeierstrassCurve L} {H : AddSubgroup E.toAffine.Point}
    {c : E.toAffine.Point} {n : ℕ}
    {g : E.toAffine.Point →+ (E.cyclicQuotientCurve H n).toAffine.Point}
    (hg : FormulaSeam E H c n g) :
    ∀ (W : WeierstrassCurve A) (hΔ : (W.map (residue A)).Δ ≠ 0) (hW : W.map A.subtype = E)
      {Et : WeierstrassCurve (ResidueField A)} {Ht : AddSubgroup Et.toAffine.Point}
      {ct : Et.toAffine.Point}
      {G : Et.toAffine.Point →+ (Et.cyclicQuotientCurve Ht n).toAffine.Point},
      FormulaSeam Et Ht ct n G → (hEt : W.map (residue A) = Et) →
      PtRel ct (reduceHom hΔ (pointCast hW.symm c)) → (n : ResidueField A) ≠ 0 →
      ∃ (V : WeierstrassCurve A) (hΔV : (V.map (residue A)).Δ ≠ 0)
        (hV₁ : V.map A.subtype = E.cyclicQuotientCurve H n)
        (_hV₂ : V.map (residue A) = Et.cyclicQuotientCurve Ht n),
        ∀ m : ℕ, (m : ResidueField A) ≠ 0 → ∀ P : E.toAffine.Point, m • P = 0 →
          ∀ Pt : Et.toAffine.Point, PtRel Pt (reduceHom hΔ (pointCast hW.symm P)) →
            PtRel (G Pt) (reduceHom hΔV (pointCast hV₁.symm (g P))) := by
  induction hg with
  | one E H c hcH hc =>
    intro W hΔ hW Et Ht ct G hG hEt hcc hn
    cases hG with
    | one _ _ _ _ _ =>
      subst hW hEt
      refine ⟨W, hΔ, ((W.map A.subtype).cyclicQuotientCurve_one H).symm,
        ((W.map (residue A)).cyclicQuotientCurve_one Ht).symm, fun m hm P hP Pt hPP => ?_⟩
      have h1 : pointCast ((W.map A.subtype).cyclicQuotientCurve_one H).symm.symm
          (pointCast ((W.map A.subtype).cyclicQuotientCurve_one H).symm P) = P := by
        apply PtRel.eq
        exact (ptRel_pointCast _ _).trans (ptRel_pointCast _ _)
      change PtRel (pointCast _ Pt) (reduceHom hΔ (pointCast _ (pointCast _ P)))
      rw [h1]
      exact (ptRel_pointCast _ _).trans hPP
    | step _ _ _ _ _ _ hn₂ => omega
  | step E H c n hcH hc hn hE f hker hform hmap g' hg' ih =>
    intro W hΔ hW Et Ht ct G hG hEt hcc hnres
    cases hG with
    | one _ _ _ _ _ => omega
    | step _ _ _ _ hcH₂ hc₂ hn₂ hE₂ F hker₂ hform₂ hmap₂ G' hG' =>
      subst hW hEt
      rw [pointCast_rfl] at hcc
      have hcc' := hcc.eq
      subst hcc' hcH hcH₂
      obtain ⟨V, hΔV, hV₁, hV₂, hstep⟩ :=
        step_reduce W hΔ c n hc hn hnres f hker hform hE₂ F hker₂ hform₂
      have hd : n.minFac ∣ n := Nat.minFac_dvd n
      have hnres' : ((n / n.minFac : ℕ) : ResidueField A) ≠ 0 := by
        intro h; apply hnres
        rw [← Nat.div_mul_cancel hd, Nat.cast_mul, h, zero_mul]
      have hnc : n • c = 0 := hc ▸ addOrderOf_nsmul_eq_zero c
      have hgen := hstep n hnres c hnc
      obtain ⟨V', hΔV', hV₁', hV₂', hrest⟩ :=
        ih V hΔV hV₁ hG' hV₂ hgen hnres'
      have hcq₁ := stepEq (W.map A.subtype) (AddSubgroup.zmultiples c) hn f hmap
      have hcq₂ := stepEq (W.map (residue A)) (AddSubgroup.zmultiples (reduceHom hΔ c)) hn₂ F hmap₂
      refine ⟨V', hΔV', hV₁'.trans hcq₁, hV₂'.trans hcq₂, fun m hm P hP Pt hPP => ?_⟩
      rw [pointCast_rfl] at hPP
      have hPP' := hPP.eq
      subst hPP'
      have hfP : m • f P = 0 := by rw [← map_nsmul, hP, map_zero]
      have key := hrest m hm (f P) hfP (F (reduceHom hΔ P)) (hstep m hm P hP)
      change PtRel (pointCast _ (G' (F (reduceHom hΔ P))))
        (reduceHom hΔV' (pointCast _ (pointCast _ (g' (f P)))))
      have hcast : pointCast (hV₁'.trans hcq₁).symm (pointCast hcq₁ (g' (f P))) =
          pointCast hV₁'.symm (g' (f P)) :=
        ((ptRel_pointCast _ _).trans ((ptRel_pointCast _ _).trans
          (ptRel_pointCast _ _).symm)).eq
      rw [hcast]
      exact (ptRel_pointCast _ _).trans key

end ZInQ.Manuscript.RC.ModelGeneric8

#print axioms ZInQ.Manuscript.RC.ModelGeneric8.ptRel_reduceHom
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.step_reduce
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.formulaSeam_reduce
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.pointCast_rfl
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.isElliptic_map_subtype
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.isElliptic_map_residue
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.natCast_ne_zero_of_residue
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.finite_zmultiples_of_addOrderOf

import ZInQKernel.Contrib.OneProof.Ms2AppE.WedgeGenuine

/-!
# The central determinant valuation is intrinsic

Manuscript App. E, (E.4) at the centre (tex 7519–7531, 7653–7658, 7776–7779).

The valuation `vuCentral M (a t) w` of the coordinate of `a t ∧ w` on the inverse determinant line
of a finite free Smith model `M` of the central positive complex `C_h⁺` is read in the tree for
one model `M`, one generator `t` of the real invariant lattice and one lift `w` of `2z` along the
positive cone. The manuscript treats it as one number: "the wedge does not depend on the choice of
the positive lift" (tex 7527–7531), the generator is fixed up to a unit, and the inverse
determinant line is a property of the complex. This file proves these three independences on the
genuine objects, and the degeneracy criterion of the frame.

## Results (all PROVED)

* `snd_liftCoc` — the free part of any cocycle lift is `piM`;
* `vuCentral_eq_det` — `vuCentral M a w` is the valuation of `det(π a, π w) · ∏ e / ∏ d`;
* `det2_eq_zero_iff` — **the frame is degenerate exactly when `z` is torsion** (for `t` a nonzero
  generator and `w` a lift of `2z`), the central form of tex 7777–7779;
* `vuCentral_indep` — **independence of the model, the generator and the lift**: for any two
  Smith models `M, M'`, generators `t, t'` and lifts `w, w'` of `2z`,
  `vuCentral M (a t) w = vuCentral M' (a t') w'`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AppE

open ZInQ.Manuscript.Ms2AppE
open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.MsAppELengths

/-- The `2 × 2` determinant `det(u, w)` on `ℤ₂²`. -/
abbrev det2 (u w : V2) : ℤ_[2] := u 0 * w 1 - w 0 * u 1

section Central

variable {E : WeierstrassCurve ℚ} {N : ℕ} {fam : BinaryFamily N} {hN : N ≠ 0}
  {x : Fin fam.b → ZMod 2} {σ ρ : Type} [Fintype σ] [Fintype ρ] [DecidableEq σ] [DecidableEq ρ]

omit [DecidableEq σ] [DecidableEq ρ] in
/-- The free part of a cocycle lift is the free part of the class. PROVED. -/
theorem snd_liftCoc (M : CentralPosModel E fam hN x σ ρ) (p : PosH E fam hN x 1) :
    (liftCoc M.e (M.iso1.symm p)).2 = piM M p := by
  rw [← snd_cls M.e, cls_liftCoc]; rfl

/-- **`vuCentral` through the free parts.** PROVED. -/
theorem vuCentral_eq_det (M : CentralPosModel E fam hN x σ ρ) (a w : PosH E fam hN x 1) :
    vuCentral M a w =
      ((((det2 (piM M a) (piM M w) * ∏ s, M.e s : ℤ_[2]) : ℚ_[2]) *
        ((∏ i, M.d i : ℤ_[2]) : ℚ_[2])⁻¹)).valuation := by
  rw [vuCentral, frameTorsion_eq _ _ M.hd, frameDet, snd_liftCoc, snd_liftCoc]

/-- With a nonzero free determinant, `vuCentral` is `v₂ det + p₀ − ℓ H²`. PROVED. -/
theorem vuCentral_eq_of_det_ne_zero (M : CentralPosModel E fam hN x σ ρ) (a w : PosH E fam hN x 1)
    (h : det2 (piM M a) (piM M w) ≠ 0) :
    vuCentral M a w = ((det2 (piM M a) (piM M w)).valuation : ℤ) +
      ((∑ s, (M.e s).valuation : ℕ) : ℤ) - ((∑ i, (M.d i).valuation : ℕ) : ℤ) := by
  have h' : frameDet (liftCoc M.e (M.iso1.symm a)) (liftCoc M.e (M.iso1.symm w)) ≠ 0 := by
    rwa [frameDet, snd_liftCoc, snd_liftCoc]
  rw [vuCentral, valuation_frameTorsion _ _ M.he M.hd _ _ h', frameDet, snd_liftCoc, snd_liftCoc]

/-- With a vanishing free determinant, `vuCentral` is `0`. PROVED. -/
theorem vuCentral_eq_zero_of_det (M : CentralPosModel E fam hN x σ ρ) (a w : PosH E fam hN x 1)
    (h : det2 (piM M a) (piM M w) = 0) : vuCentral M a w = 0 := by
  rw [vuCentral_eq_det, h, zero_mul, PadicInt.coe_zero, zero_mul, Padic.valuation_zero]

variable (P : PosConeOne E fam hN x)

omit [DecidableEq σ] [DecidableEq ρ] in
/-- **The frame is degenerate exactly when `z` is torsion** (tex 7777–7779, at the centre). For a
nonzero generator `t` of `H⁰(ℝ, T)` and a lift `w` of `2z`, `det(π(a t), π w) = 0` iff `z` is
torsion. PROVED. -/
theorem det2_eq_zero_iff (M : CentralPosModel E fam hN x σ ρ) {t : HReal E fam hN x 0}
    (ht : Submodule.span ℤ_[2] {t} = ⊤) (ht0 : t ≠ 0) {z : HGlob E fam hN x 1}
    {w : PosH E fam hN x 1} (hw : P.b w = 2 • z) :
    det2 (piM M (P.a t)) (piM M w) = 0 ↔ z ∈ Submodule.torsion ℤ (HGlob E fam hN x 1) := by
  constructor
  · intro h0
    by_contra hz
    exact det_ne_zero_of_indep (frame_indep (P := P) (M := M) ht0 hz hw) h0
  · intro hz
    obtain ⟨⟨n, hn⟩, hnz⟩ := (Submodule.mem_torsion_iff _).1 hz
    have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    change n • z = 0 at hnz
    have hker : P.b (n • w) = 0 := by
      rw [map_zsmul, hw, smul_comm, hnz, nsmul_zero]
    obtain ⟨s, hs⟩ := (P.ab (n • w)).1 hker
    have hsm : s ∈ Submodule.span ℤ_[2] {t} := ht ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hsm
    have hpi : (n : ℤ_[2]) • piM M w = c • piM M (P.a t) := by
      rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← hs, piM_a_smul]
    have h0 := congrFun hpi 0
    have h1 := congrFun hpi 1
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
    have : (n : ℤ_[2]) * det2 (piM M (P.a t)) (piM M w) = 0 := by
      simp only [det2]
      linear_combination (piM M (P.a t) 0) * h1 - (piM M (P.a t) 1) * h0
    exact (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 hn0)

omit [DecidableEq σ] [DecidableEq ρ] in
/-- For one model, the free determinant changes by a unit when the generator and the lift
change. PROVED. -/
theorem det2_change (M : CentralPosModel E fam hN x σ ρ) {t t' : HReal E fam hN x 0}
    (ht : Submodule.span ℤ_[2] {t} = ⊤) (ht' : Submodule.span ℤ_[2] {t'} = ⊤)
    {z : HGlob E fam hN x 1} {w w' : PosH E fam hN x 1} (hw : P.b w = 2 • z)
    (hw' : P.b w' = 2 • z) :
    ∃ c : ℤ_[2], IsUnit c ∧
      det2 (piM M (P.a t')) (piM M w') = c * det2 (piM M (P.a t)) (piM M w) := by
  have h1 : t' ∈ Submodule.span ℤ_[2] {t} := ht ▸ Submodule.mem_top
  have h2 : t ∈ Submodule.span ℤ_[2] {t'} := ht' ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 h2
  -- the lift changes by an element of the real line
  have hker : P.b (w' - w) = 0 := by rw [map_sub, hw, hw', sub_self]
  obtain ⟨s, hs⟩ := (P.ab (w' - w)).1 hker
  have hsm : s ∈ Submodule.span ℤ_[2] {t} := ht ▸ Submodule.mem_top
  obtain ⟨c'', rfl⟩ := Submodule.mem_span_singleton.1 hsm
  have hw'eq : piM M w' = piM M w + c'' • piM M (P.a t) := by
    rw [← piM_a_smul, hs, map_sub]; abel
  have ht'eq : piM M (P.a t') = c • piM M (P.a t) := by rw [← hc, piM_a_smul]
  by_cases hunit : IsUnit c
  · refine ⟨c, hunit, ?_⟩
    rw [hw'eq, ht'eq]
    simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · -- if `c` is not a unit then `π(a t) = 0`, and both determinants vanish
    have htt : t = (c' * c) • t := by rw [mul_smul, hc, hc']
    have hpt : piM M (P.a t) = 0 := by
      have hz : (1 - c' * c) • piM M (P.a t) = 0 := by
        rw [sub_smul, one_smul, ← piM_a_smul, ← htt, sub_self]
      have hu : IsUnit (1 - c' * c) :=
        IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (mul_mem_nonunits_right hunit)
      have := congrArg (fun v => (↑hu.unit⁻¹ : ℤ_[2]) • v) hz
      simpa [smul_smul] using this
    refine ⟨1, isUnit_one, ?_⟩
    rw [ht'eq, hpt]
    simp [det2]

/-- A unit of `ℤ₂` has valuation `0`. PROVED. -/
theorem valuation_of_isUnit {u : ℤ_[2]} (hu : IsUnit u) : u.valuation = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h1 : (u * v).valuation = 0 := by rw [hv, PadicInt.valuation_one]
  rw [PadicInt.valuation_mul (hu.ne_zero) (right_ne_zero_of_mul_eq_one hv)] at h1
  omega

/-- An additive map of `ℤ₂²` scales `det` by `det g`. PROVED. -/
theorem det2_map (g : V2 →+ V2) (u w : V2) :
    det2 (g u) (g w) = det2 (g (Pi.single 0 1)) (g (Pi.single 1 1)) * det2 u w := by
  have hlin : ∀ v : V2, g v = v 0 • g (Pi.single 0 1) + v 1 • g (Pi.single 1 1) := by
    intro v
    have hv : v = v 0 • (Pi.single 0 1 : V2) + v 1 • (Pi.single 1 1 : V2) := by
      funext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul_of_separated twoSeparated_V2, map_smul_of_separated twoSeparated_V2]
  rw [hlin u, hlin w]
  simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The comparison `V2 → V2` from the free part of one model to that of another. -/
def piComp (M : CentralPosModel E fam hN x σ ρ) {σ' ρ' : Type} [Fintype σ'] [Fintype ρ']
    (M' : CentralPosModel E fam hN x σ' ρ') : V2 →+ V2 :=
  (piM M').comp (M.iso1.toAddMonoidHom.comp (AddMonoidHom.inr _ _))

omit [DecidableEq σ] [DecidableEq ρ] in
theorem piComp_piM (M : CentralPosModel E fam hN x σ ρ) {σ' ρ' : Type} [Fintype σ'] [Fintype ρ']
    (M' : CentralPosModel E fam hN x σ' ρ') (p : PosH E fam hN x 1) :
    piComp M M' (piM M p) = piM M' p := by
  have hq : piM M (p - M.iso1 (0, piM M p)) = 0 := by
    rw [map_sub]; simp [piM]
  rw [piM_eq_zero_iff] at hq
  have h0 : piM M' (p - M.iso1 (0, piM M p)) = 0 := (piM_eq_zero_iff M' _).2 hq
  rw [map_sub, sub_eq_zero] at h0
  simp only [piComp, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.inr_apply]
  exact h0.symm

/-- **Independence of the model, the generator and the lift.** For any two Smith models
`M, M'` of `C_h⁺`, generators `t, t'` of `H⁰(ℝ, T)` and lifts `w, w'` of `2z` along the positive
cone, `vuCentral M (a t) w = vuCentral M' (a t') w'`. PROVED. -/
theorem vuCentral_indep (M : CentralPosModel E fam hN x σ ρ) {σ' ρ' : Type} [Fintype σ']
    [Fintype ρ'] [DecidableEq σ'] [DecidableEq ρ'] (M' : CentralPosModel E fam hN x σ' ρ')
    {t t' : HReal E fam hN x 0} (ht : Submodule.span ℤ_[2] {t} = ⊤)
    (ht' : Submodule.span ℤ_[2] {t'} = ⊤) {z : HGlob E fam hN x 1} {w w' : PosH E fam hN x 1}
    (hw : P.b w = 2 • z) (hw' : P.b w' = 2 • z) :
    vuCentral M (P.a t) w = vuCentral M' (P.a t') w' := by
  set g := piComp M M'
  set g' := piComp M' M
  have hgg : ∀ v, g' (g v) = v := by
    intro v
    obtain ⟨p, rfl⟩ := piM_surjective M v
    rw [piComp_piM, piComp_piM]
  have hdetg : IsUnit (det2 (g (Pi.single 0 1)) (g (Pi.single 1 1))) := by
    have := det2_map g' (g (Pi.single 0 1)) (g (Pi.single 1 1))
    rw [hgg, hgg] at this
    have h1 : det2 (Pi.single 0 1 : V2) (Pi.single 1 1) = 1 := by simp [det2]
    rw [h1] at this
    exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact this.symm)
  have hmodel : det2 (piM M' (P.a t)) (piM M' w) =
      det2 (g (Pi.single 0 1)) (g (Pi.single 1 1)) * det2 (piM M (P.a t)) (piM M w) := by
    rw [← piComp_piM M M' (P.a t), ← piComp_piM M M' w, det2_map]
  obtain ⟨c, hc, hchg⟩ := det2_change P M' ht ht' hw hw'
  set D := det2 (piM M (P.a t)) (piM M w)
  set D' := det2 (piM M' (P.a t')) (piM M' w')
  have hD' : D' = c * (det2 (g (Pi.single 0 1)) (g (Pi.single 1 1)) * D) := by
    rw [hchg, hmodel]
  have hu : IsUnit (c * det2 (g (Pi.single 0 1)) (g (Pi.single 1 1))) := hc.mul hdetg
  by_cases hD : D = 0
  · have hD'0 : D' = 0 := by rw [hD', hD, mul_zero, mul_zero]
    rw [vuCentral_eq_zero_of_det M _ _ hD, vuCentral_eq_zero_of_det M' _ _ hD'0]
  · have hD'0 : D' ≠ 0 := by
      rw [hD', ← mul_assoc]; exact mul_ne_zero hu.ne_zero hD
    rw [vuCentral_eq_of_det_ne_zero M _ _ hD, vuCentral_eq_of_det_ne_zero M' _ _ hD'0]
    have hv : D'.valuation = D.valuation := by
      rw [hD', ← mul_assoc, PadicInt.valuation_mul hu.ne_zero hD,
        valuation_of_isUnit hu, zero_add]
    have he := p₀_eq M
    have he' := p₀_eq M'
    have hd := lenH2pos_eq M
    have hd' := lenH2pos_eq M'
    have hE : (∑ s, (M.e s).valuation : ℕ) = ∑ s, (M'.e s).valuation := by
      exact_mod_cast he.symm.trans he'
    have hDd : (∑ i, (M.d i).valuation : ℕ) = ∑ i, (M'.d i).valuation := by
      exact_mod_cast hd.symm.trans hd'
    rw [hv, hE, hDd]

end Central

end ZInQ.Contrib.OneProof.Ms3AppE

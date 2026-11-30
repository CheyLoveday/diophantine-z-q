import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9HaReal

/-!
# `ha` for `hcen`, part (B): the real family `t₀` generates `H⁰(H_ℝ, E^{(h_x)}[2^∞])` (PROVED)

Continues `AppEE9HaReal` (same setting: the `σ₀` comparison at a root `s` of `h_x`, `hR :
RealSplit`).

* `haExistsPadic`: a compatible sequence `aₖ ∈ ℤ/2^{k+1}` is the reduction of a `2`-adic integer
  (through `PadicInt.lift` on the subring `haCompatSubring` of compatible sequences);
* `haRed_two_torsion`: a `2`-torsion element of `ℤ/2^{k+2}` reduces to `0` in `ℤ/2^{k+1}`;
* `haRealVec_repr_one`: the `e⁻`-coordinate of an `H_ℝ`-fixed vector of the `χ_x`-twisted level is
  `2`-torsion (conjugation negates `e⁻`); `haRepr_tau`: the transitions reduce the coordinates;
* for a real family `z`: `haW z k` (the twist-inverse of its level-`k + 1` value), `haW_inv`,
  `haW_trans`, `haW_coeff_one` (the `e⁻`-coordinate vanishes in the limit), `haW_coeff_compat`;
* **(B) `haT₀_span`**: `Submodule.span ℤ_[2] {t₀} = ⊤` in `sysHR 0`.
-/

noncomputable section

open CategoryTheory ZInQ.Manuscript.RC.Even ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.TopDegreeDescent

namespace ZInQ.Manuscript.RC.Even.AppE

section Padic

/-- The compatible sequences in `∏ₙ ℤ/2ⁿ` (a subring). -/
def haCompatSubring : Subring (∀ n : ℕ, ZMod (2 ^ n)) where
  carrier := {c | ∀ n, ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n)) (c (n + 1)) =
      c n}
  mul_mem' {a b} ha hb n := by simp only [Pi.mul_apply, map_mul, ha n, hb n]
  one_mem' n := map_one _
  add_mem' {a b} ha hb n := by simp only [Pi.add_apply, map_add, ha n, hb n]
  zero_mem' n := map_zero _
  neg_mem' {a} ha n := by simp only [Pi.neg_apply, map_neg, ha n]

theorem haCompat_le (c : haCompatSubring) (k1 k2 : ℕ) (hk : k1 ≤ k2) :
    ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2 ^ k1)) ((c : ∀ n, ZMod (2 ^ n)) k2) =
      (c : ∀ n, ZMod (2 ^ n)) k1 := by
  induction k2, hk using Nat.le_induction with
  | base => exact RingHom.congr_fun ZMod.castHom_self _
  | succ n hn ih =>
    rw [← ih, ← c.2 n]
    exact (RingHom.congr_fun (ZMod.castHom_comp (pow_dvd_pow 2 hn) (pow_dvd_pow 2 (Nat.le_succ
        n))) _).symm

/-- **A compatible sequence `aₖ ∈ ℤ/2^{k+1}` is the reduction of a `2`-adic integer** (PROVED). -/
theorem haExistsPadic (a : ∀ k : ℕ, ZMod (2 ^ (k + 1)))
    (ha : ∀ k, IwasawaLimit.cycCoeffReduction (k + 1) (a (k + 1)) = a k) :
    ∃ α : ℤ_[2], ∀ k, PadicInt.toZModPow (k + 1) α = a k := by
  let b : ∀ n : ℕ, ZMod (2 ^ n) := fun n => Nat.casesOn n 0 a
  have hb : b ∈ haCompatSubring := by
    intro n
    cases n with
    | zero =>
      have : Subsingleton (ZMod (2 ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    | succ k => exact ha k
  let f : ∀ k : ℕ, haCompatSubring →+* ZMod (2 ^ k) := fun k =>
    (Pi.evalRingHom (fun n : ℕ => ZMod (2 ^ n)) k).comp haCompatSubring.subtype
  have hf : ∀ (k1 k2 : ℕ) (hk : k1 ≤ k2),
      (ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2 ^ k1))).comp (f k2) = f k1 := fun k1 k2 hk =>
    RingHom.ext fun c => haCompat_le c k1 k2 hk
  refine ⟨PadicInt.lift hf ⟨b, hb⟩, fun k => ?_⟩
  exact RingHom.congr_fun (PadicInt.lift_spec hf (k + 1)) ⟨b, hb⟩

/-- PROVED: if `2 b = 0` in `ℤ/2^{k+2}`, then `b` reduces to `0` in `ℤ/2^{k+1}`. -/
theorem haRed_two_torsion (k : ℕ) (b : ZMod (2 ^ (k + 1 + 1))) (hb : 2 • b = 0) :
    IwasawaLimit.cycCoeffReduction (k + 1) b = 0 := by
  have h1 : (2 ^ (k + 1 + 1) : ℕ) ∣ 2 * b.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ← hb, two_smul, two_mul]
  have h2 : (2 ^ (k + 1) : ℕ) ∣ b.val := by
    have h3 : 2 * 2 ^ (k + 1) ∣ 2 * b.val := by rw [← pow_succ']; exact h1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h3
  rw [IwasawaLimit.cycCoeffReduction, ZMod.castHom_apply, ← ZMod.natCast_zmod_val b,
      ZMod.cast_natCast
    (pow_dvd_pow 2 (Nat.le_succ (k + 1))), ZMod.natCast_eq_zero_iff]
  exact h2

end Padic

section RealVec

attribute [local instance] PosTowerData.instAddCommGroup PosTowerData.instModule
  PosTowerData.instTopologicalSpace PosTowerData.instDiscreteTopology
  PosTowerData.instDistribMulAction PosTowerData.instSMulCommClass PosTowerData.instContinuousSMul
  TowTw.instAddCommGroup TowTw.instModule TowTw.instTopologicalSpace TowTw.instDistribMulAction

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (hR : RealX2.RealSplit D)
  (x : Fin nb → ZMod 2)

/-- PROVED: **the `e⁻`-coefficient of an `H_ℝ`-fixed vector of the twisted level is `2`-torsion**
(complex conjugation negates `e⁻` in the `χ_x`-twisted action). -/
theorem haRealVec_repr_one (k : ℕ) (t : TowTw D (towChiX D x) k)
    (hinv : ∀ g : HrealS S, (g : GS S) • t = t) :
    2 • (hR.basis k).repr (TowTw.pt D (towChiX D x) k t) 1 = 0 := by
  have hc : E7.conjE7 S ∈ HrealS S := by
    rw [hrealS_eq_zpowers]
    exact Subgroup.mem_zpowers _
  have h1 := congrArg (TowTw.pt D (towChiX D x) k) (hinv ⟨_, hc⟩)
  rw [TowTw.smul_def] at h1
  change ((towChiX D x (E7.conjE7 S) : ℤˣ) : ℤ) • (E7.conjE7 S) • TowTw.pt D (towChiX D x) k t =
    TowTw.pt D (towChiX D x) k t at h1
  generalize TowTw.pt D (towChiX D x) k t = u at h1 ⊢
  have hχ : towChiX D x (E7.conjE7 S) = D.χ₀ (E7.conjE7 S) := by
    rw [towChiX, MonoidHom.mul_apply, MonoidHom.comp_apply, hR.hψ, map_one, mul_one]
  have hdec : u = (hR.basis k).repr u 0 • hR.basis k 0 + (hR.basis k).repr u 1 • hR.basis k 1 := by
    conv_lhs => rw [← (hR.basis k).sum_repr u]
    rw [Fin.sum_univ_two]
  rw [hχ] at h1
  have h2 := h1
  rw [hdec, smul_add, smul_comm (E7.conjE7 S) ((hR.basis k).repr u 0),
    smul_comm (E7.conjE7 S) ((hR.basis k).repr u 1), hR.eig_pos, hR.eig_neg] at h2
  have h3 := congrArg (fun v => (hR.basis k).repr v 1) h2
  rcases Int.units_eq_one_or (D.χ₀ (E7.conjE7 S)) with h | h
  all_goals
    simp [h, Module.Basis.repr_self] at h3
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp h3

/-- PROVED: the transition reduces the `e^±`-coordinates. -/
theorem haRepr_tau (k : ℕ) (t : D.T (k + 1)) (i : Fin 2) :
    (hR.basis k).repr (D.τ k t) i =
      IwasawaLimit.cycCoeffReduction (k + 1) ((hR.basis (k + 1)).repr t i) := by
  conv_lhs => rw [← (hR.basis (k + 1)).sum_repr t, Fin.sum_univ_two, map_add, D.τ_smul, D.τ_smul,
    hR.compat_pos, hR.compat_neg]
  fin_cases i <;> simp [Module.Basis.repr_self]

end RealVec

section Real

attribute [local instance] PosTowerData.instAddCommGroup PosTowerData.instModule
  PosTowerData.instTopologicalSpace PosTowerData.instDiscreteTopology
  PosTowerData.instDistribMulAction PosTowerData.instSMulCommClass PosTowerData.instContinuousSMul
  TowTw.instModule
attribute [local instance] gsDataS_compact gsDataS_t2 gsDataS_td
attribute [local instance 2000] ksDecEq
attribute [local instance] TowTw.instAddCommGroup TowTw.instTopologicalSpace
  TowTw.instDistribMulAction instAddCommGroupDiscModCarrier instTopologicalSpaceDiscModCarrier
  instDiscreteTopologyDiscModCarrier instDistribMulActionDiscModCarrier ellT.instAddCommGroup
  ellT.instDistribMulAction TowTw.instDiscreteTopology

variable (ℓ : ℕ) {N : ℕ} (fam : BinaryFamily N) (hℓ : ℓ ≠ 0)
  [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)
  (x : Fin fam.b → ZMod 2) (s : Qbar) (hs : s ^ 2 = (((fam.h x : ℤ) : ℚ) : Qbar)) (hs0 : s ≠ 0)
  (hR : RealX2.RealSplit (ellTowerData ℓ fam hℓ hM W hW hgood))
  (invv : ∀ v : placesS (k16S (ellFamilyM ℓ fam)),
    CategoryTheory.Abelian.Ext.{0} (trivialZDisc (GvS (k16S (ellFamilyM ℓ fam)) v))
      ((pullbackDisc (φvS (k16S (ellFamilyM ℓ fam)) v)).obj (μS (k16S (ellFamilyM ℓ fam)))) 2 →+ Λ₂)
  (invR : CategoryTheory.Abelian.Ext.{0} (trivialZDisc (HrealS (k16S (ellFamilyM ℓ fam))))
    ((pullbackDisc (subgroupIncl (HrealS (k16S (ellFamilyM ℓ fam))))).obj
      (μS (k16S (ellFamilyM ℓ fam)))) 2 →+ Λ₂)
  [(ellE ℓ (fam.h x)).IsElliptic]
  (h3 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohReal)

/-- The invariant value of level `k + 1` of a real family. -/
def haZVal (z : ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysHR 0 h3).L)
    (k : ℕ) : DiscModCarrier (GS (k16S (ellFamilyM ℓ fam)))
      (towerA (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (k + 1)) :=
  (extZeroAddEquivInvariants _ _ (z.1 (k + 1) : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).HR 0
    ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).A (k + 1)))).1

/-- The untwisted vector at level `k` of a real family: the twist-inverse of the value of level
`k + 1`. -/
def haW (z : ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysHR 0 h3).L)
    (k : ℕ) : TowTw (ellTowerData ℓ fam hℓ hM W hW hgood)
      (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k :=
  (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k).symm
    (haZVal ℓ fam x invv invR h3 z k)

theorem haW_inv (z : ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysHR 0
h3).L)
    (k : ℕ) (g : HrealS (k16S (ellFamilyM ℓ fam))) :
    (g : GS (k16S (ellFamilyM ℓ fam))) • haW ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z k =
      haW ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z k := by
  apply (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k).injective
  rw [towTwTwistEquiv_smul, haW, LinearEquiv.apply_symm_apply]
  exact (extZeroAddEquivInvariants _ _ (z.1 (k + 1) : (gsDataS (k16S (ellFamilyM ℓ fam)) invv
      invR).HR 0
    ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).A (k + 1)))).2 g
      (Subgroup.mem_top _)

theorem haW_trans (z : ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysHR
0 h3).L)
    (k : ℕ) :
    ellTau _ ℓ k (haW ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z (k + 1)) =
      haW ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z k := by
  apply (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k).injective
  rw [towTwTwistEquiv_tau, haW, haW, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have h1 := haExtZero_extMap ((pullbackDisc (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).φR).map
    ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).u (k + 1)))
    (z.1 (k + 1 + 1) : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).HR 0
      ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).A (k + 1 + 1)))
  have h2 : extMap (trivialZDisc (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).GR) 0
      ((pullbackDisc (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).φR).map
        ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).u (k + 1)))
      (z.1 (k + 1 + 1)) = z.1 (k + 1) := z.2 (k + 1)
  rw [h2] at h1
  exact h1.symm

/-- PROVED: the `e⁻`-coordinate of every level of a real family vanishes. -/
theorem haW_coeff_one (z : ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv
invR).sysHR 0
    h3).L) (k : ℕ) :
    (hR.basis k).repr (TowTw.pt (ellTowerData ℓ fam hℓ hM W hW hgood)
      (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k
        (haW ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z k)) 1 = 0 := by
  have h := haRepr_tau (ellTowerData ℓ fam hℓ hM W hW hgood) hR k (TowTw.pt _ _ (k + 1)
    (haW ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z (k + 1))) 1
  have ht : (ellTowerData ℓ fam hℓ hM W hW hgood).τ k (TowTw.pt (ellTowerData ℓ fam hℓ hM W hW
      hgood)
      (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) (k + 1)
        (haW ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z (k + 1))) =
      TowTw.pt (ellTowerData ℓ fam hℓ hM W hW hgood) (towChiX (ellTowerData ℓ fam hℓ hM W hW
          hgood) x) k
        (haW ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z k) :=
    haW_trans ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z k
  rw [ht] at h
  rw [h]
  exact haRed_two_torsion k _ (haRealVec_repr_one _ hR x (k + 1) _
    (haW_inv ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z (k + 1)))


/-- PROVED: the `e⁺`-coordinates of a real family are compatible. -/
theorem haW_coeff_compat (z : ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv
invR).sysHR 0
    h3).L) (k : ℕ) :
    IwasawaLimit.cycCoeffReduction (k + 1) ((hR.basis (k + 1)).repr (TowTw.pt
      (ellTowerData ℓ fam hℓ hM W hW hgood) (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) (k
          + 1)
        (haW ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z (k + 1))) 0) =
      (hR.basis k).repr (TowTw.pt (ellTowerData ℓ fam hℓ hM W hW hgood)
        (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k
          (haW ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z k)) 0 := by
  rw [← haRepr_tau]
  exact congrArg (fun v => (hR.basis k).repr v 0)
    (haW_trans ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z k)

omit [(ellE ℓ (fam.h x)).IsElliptic] in
/-- PROVED: the value of `t₀` at level `k + 1` is killed by `2^{k+1}`. -/
theorem haVal_two_pow (k : ℕ) :
    2 ^ (k + 1) • haVal ℓ fam hℓ hM W hW hgood x s hs hs0 hR k = 0 := by
  rw [haVal, ← map_nsmul]
  have h : 2 ^ (k + 1) • TowTw.mk (ellTowerData ℓ fam hℓ hM W hW hgood)
      (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k (hR.basis k 0) = 0 := by
    have h0 : 2 ^ (k + 1) • (hR.basis k 0 : (ellTowerData ℓ fam hℓ hM W hW hgood).T k) = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (k + 1))), ZMod.natCast_self, zero_smul]
    exact h0
  rw [h, map_zero]

/-- **(B) Generation** (PROVED): every compatible real family is a `ℤ₂`-multiple of `t₀`:
`ℤ_[2] ∙ t₀ = ⊤` in `sysHR 0 = H⁰(H_ℝ, E^{(h_x)}[2^∞])`. -/
theorem haT₀_span :
    Submodule.span ℤ_[2] {haT₀ ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR h3} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => Submodule.mem_span_singleton.2 ?_
  obtain ⟨α, hα⟩ := haExistsPadic (fun k => (hR.basis k).repr (TowTw.pt
    (ellTowerData ℓ fam hℓ hM W hW hgood) (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k
      (haW ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z k)) 0)
    (haW_coeff_compat ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR h3 z)
  refine ⟨α, ?_⟩
  have hsucc : ∀ k, (α • haT₀ ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR h3).1 (k + 1) =
      z.1 (k + 1) := by
    intro k
    have hsm := e9FinSysMdSmul ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv
        invR).sysHR 0
      h3) (k + 1) α (haLevel ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR k)
    have hK : 2 ^ (((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysHR 0 h3).k
        (k + 1)) • haVal ℓ fam hℓ hM W hW hgood x s hs hs0 hR k = 0 := by
      have h1 := ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysHR 0
          h3).hk (k + 1)
        (haLevel ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR k)
      have h2 := map_nsmul (extZeroAddEquivInvariants (gsDataS (k16S (ellFamilyM ℓ fam)) invv
          invR).GR
        ((pullbackDisc (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).φR).obj
          ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).A (k + 1))))
        (2 ^ (((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysHR 0 h3).k
            (k + 1)))
        (haLevel ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR k)
      have h3' := congrArg Subtype.val h2
      rw [haLevel, AddEquiv.apply_symm_apply] at h3'
      refine h3'.symm.trans ?_
      rw [← haLevel]
      exact (congrArg (fun t => (extZeroAddEquivInvariants _ _ t).1) h1).trans
        (congrArg Subtype.val (map_zero _))
    refine hsm.trans ?_
    apply (extZeroAddEquivInvariants _ _).injective
    apply Subtype.ext
    have h2 := map_nsmul (extZeroAddEquivInvariants (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).GR
      ((pullbackDisc (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).φR).obj
        ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).A (k + 1))))
      (PadicInt.toZModPow (((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv
          invR).sysHR 0
        h3).k (k + 1)) α).val (haLevel ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR k)
    refine (congrArg Subtype.val h2).trans ?_
    rw [haLevel, AddEquiv.apply_symm_apply]
    change _ • haVal ℓ fam hℓ hM W hW hgood x s hs hs0 hR k = haZVal ℓ fam x invv invR h3 z k
    refine (e9ToZModPowValNsmulCongr hK (haVal_two_pow ℓ fam hℓ hM W hW hgood x s hs hs0 hR k)
        α).trans ?_
    rw [show haZVal ℓ fam x invv invR h3 z k = towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k
      (haW ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z k) from
        (LinearEquiv.apply_symm_apply _ _).symm, haVal, ← map_nsmul]
    congr 1
    have hdec := (hR.basis k).sum_repr (TowTw.pt (ellTowerData ℓ fam hℓ hM W hW hgood)
      (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k
        (haW ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z k))
    rw [Fin.sum_univ_two, haW_coeff_one ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR h3 z k,
      zero_smul, add_zero, ← hα k] at hdec
    have e3 : (PadicInt.toZModPow (k + 1) α).val • (hR.basis k 0 :
        (ellTowerData ℓ fam hℓ hM W hW hgood).T k) = TowTw.pt (ellTowerData ℓ fam hℓ hM W hW hgood)
          (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k
            (haW ℓ fam hℓ hM W hW hgood x s hs hs0 invv invR h3 z k) := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (k + 1))), ZMod.natCast_zmod_val]
      exact hdec
    exact e3
  apply Subtype.ext
  funext n
  cases n with
  | zero =>
    rw [← (α • haT₀ ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR h3).2 0, ← z.2 0, hsucc 0]
  | succ k => exact hsucc k

end Real

end ZInQ.Manuscript.RC.Even.AppE

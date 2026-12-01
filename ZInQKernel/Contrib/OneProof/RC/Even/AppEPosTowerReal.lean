import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowerEllT
import ZInQKernel.Contrib.OneProof.RC.Even.AppEResFields
import ZInQKernel.Contrib.OneProof.GaloisKummerLocal

/-!
# Appendix E: the real splitting of the levels `T_k = E_ℓ[2^{k+1}](K_S)`

For complex conjugation `c = E7.conjE7 S`, every level `T_k = ellT S ℓ k` has a basis `e⁺_k, e⁻_k`
over `ℤ/2^{k+1}` with `c e⁺_k = e⁺_k`, `c e⁻_k = -e⁻_k`, compatible with the transitions `ellTau`
(`ellRealSplit_basis`; the same data as two families in `ellRealSplit`).

Proof. Let `C = ρ(c̃)` on `T₂E` for a lift `c̃` of `c` (`surjective_resKS`). From the levels
(`ellTatePhi`): `T₂E` is separated and has no `2`-torsion, `C² = 1`, and `t - Ct ∈ 2T₂E` since `c` acts
trivially on `T_0 = E[2](K_S)` (E7.4, `E7.ksGalTors_eq_self`). So `u` with `2u = t - Ct` satisfies
`Cu = -u`, and `s - u` (for `2u = s - Cs`) satisfies `C(s - u) = s - u`. Since `c` inverts the roots of
unity, a Weil pairing on `E[4](K_S)` shows that `c ≠ ±1` on `T_1`. This gives `ε₊`, `ε₋` whose images in
`T_0 ≅ (ℤ/2)²` are distinct and nonzero. Hence `T₂E = ℕε₊ + ℕε₋ + 2^j T₂E` for every `j`, and
`e^±_k := φ_k(ε±)` span `T_k`. Linear independence follows by counting: `#T_k = 4^{k+1}`.

The single input `hWP` (Weil pairings on `E[2ⁿ](K_S)`, `n ≥ 2`, used at `n = 2`) is an instance of the
existing L3 reading (Milne AV 16.1 + bijectivity via JV 6.6, as for the six-term `ep`); no new
citation.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53

attribute [local instance high] ksDecEq

attribute [local instance] ellT.instAddCommGroup ellT.instModule ellT.instTopologicalSpace
  ellT.instDiscreteTopology ellT.instDistribMulAction ellT.instSMulCommClass
  ellT.instContinuousSMul ellT.instFinite

/-! ### Complex conjugation on the roots of unity -/

section Mu

variable (S : Finset ℕ)

/-- `c ζ = ζ⁻¹` for a `2`-power root of unity `ζ ∈ K_S`. -/
theorem ellReal_conj_inv (x : KS S) (n : ℕ) (hx : x ^ 2 ^ n = 1) : E7.conjE7 S x = x⁻¹ := by
  have hι : ‖E7.iotaE7 S x‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hx, map_one]) (pow_ne_zero n two_ne_zero)
  apply (E7.iotaE7 S : KS S →+* ℂ).injective
  change E7.iotaE7 S (E7.conjE7 S x) = E7.iotaE7 S x⁻¹
  rw [E7.iotaE7_conjE7, map_inv₀, Complex.inv_eq_conj hι]

/-- **`c` acts on `μS S` by negation** (inversion of the roots of unity). -/
theorem ellReal_conj_muS (z : (μS S).obj.V) :
    ((μS S).obj.ρ (E7.conjE7 S)).asHom.hom z = -z := by
  refine (μS_ρ_apply S (E7.conjE7 S) z).trans ?_
  let ζ : twoPowUnits (KS S) := Additive.toMul z
  obtain ⟨n, hn⟩ := ζ.2
  change Additive.ofMul (muSMul S (E7.conjE7 S) ζ) = Additive.ofMul ζ⁻¹
  congr 1
  apply muSMul_ext
  rw [coe_muSMul, Subgroup.coe_inv, Units.val_inv_eq_inv_val]
  exact ellReal_conj_inv S _ n (by rw [← Units.val_pow_eq_pow_val, hn, Units.val_one])

end Mu

section Split

variable (S : Finset ℕ) (ℓ : ℕ) [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) S)
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (Ecurve ℓ).Δ = 0)

include hM hW h2 hgood

/-! ### `c` is not a scalar on `T_1 = E[4](K_S)` -/

/-- A Weil pairing on `E[4](K_S)` is not `c`-invariant: invariance would give
`e(x, y) = c·e(x, y) = -e(x, y)`, so `e(2x, ·) = 0` for all `x`, against injectivity. -/
theorem ellReal_weil_not_inv (hWP : WeilPairingData S (Ecurve ℓ) 2) :
    ¬ ∀ x y : (towerA S (Ecurve ℓ) 2).obj.V,
      hWP.1 (((towerA S (Ecurve ℓ) 2).obj.ρ (E7.conjE7 S)).asHom.hom x)
        (((towerA S (Ecurve ℓ) 2).obj.ρ (E7.conjE7 S)).asHom.hom y) = hWP.1 x y := by
  intro H
  have h2e : ∀ x y, hWP.1 x y + hWP.1 x y = 0 := fun x y => by
    have h := hWP.2.2 (E7.conjE7 S) x y
    rw [H, ellReal_conj_muS] at h
    exact add_eq_zero_iff_eq_neg.2 h
  obtain ⟨x₀, hx₀⟩ : ∃ x : ellT S ℓ 1, x + x ≠ 0 :=
    ⟨(ellTLinearEquiv S ℓ hM W hW h2 hgood 1).symm (1, 0), fun h => by
      have h' := congrArg (ellTLinearEquiv S ℓ hM W hW h2 hgood 1) h
      rw [map_add, LinearEquiv.apply_symm_apply, map_zero] at h'
      exact absurd h' (by decide)⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x : (towerA S (Ecurve ℓ) 2).obj.V, x + x ≠ 0 := ⟨x₀, hx₀⟩
  refine hx₁ (hWP.2.1.1 ?_)
  refine AddMonoidHom.ext fun y => ?_
  rw [map_add, AddMonoidHom.add_apply, h2e, map_zero, AddMonoidHom.zero_apply]

/-! ### The Tate module and the involution `C = ρ(c̃)` -/

/-- `φ_k t = 0` iff `t ∈ 2^{k+1} T₂E`, with `ℕ`-multiples. -/
theorem ellReal_phi_eq_zero_iff (k : ℕ) (t : ellTate (Ecurve ℓ) Qbar) :
    ellTatePhi S ℓ hM W hW h2 hgood k t = 0 ↔ ∃ u, t = (2 ^ (k + 1) : ℕ) • u := by
  rw [ellTatePhi_ker]
  simp only [ell_two_pow_smul_eq_nsmul]

/-- `T₂E` is separated by the `φ_k`. -/
theorem ellReal_sep (t : ellTate (Ecurve ℓ) Qbar)
    (ht : ∀ k, ellTatePhi S ℓ hM W hW h2 hgood k t = 0) : t = 0 := by
  have hproj : ∀ n, ellTateProj (Ecurve ℓ) Qbar n t = 0 := by
    intro n
    cases n with
    | zero => exact (ellTateProj_eq_zero_iff _ _ 0 t).2 ⟨t, by rw [pow_zero, one_smul]⟩
    | succ k =>
      rw [← ksTorsMap_ellTatePhi S ℓ hM W hW h2 hgood k t, ht k]
      exact map_zero _
  refine TauCeti.TateModule.ext fun n => ?_
  rw [map_zero]
  exact (ellLevelEquiv (Ecurve ℓ) Qbar n).map_eq_zero_iff.1 (hproj n)

/-- `T₂E` has no `2`-torsion. -/
theorem ellReal_tf (t : ellTate (Ecurve ℓ) Qbar) (ht : t + t = 0) : t = 0 := by
  refine ellReal_sep S ℓ hM W hW h2 hgood t fun k => ?_
  rw [← ellTau_ellTatePhi S ℓ hM W hW h2 hgood k t]
  apply ellT.ext
  rw [ellTau_pt, two_zsmul]
  have h : ellTatePhi S ℓ hM W hW h2 hgood (k + 1) t + ellTatePhi S ℓ hM W hW h2 hgood (k + 1) t =
      0 := by rw [← map_add, ht, map_zero]
  exact congrArg ellT.pt h

variable (ct : Gal(Qbar/ℚ)) (hct : resKS S ct = E7.conjE7 S)
include hct

/-- `φ_k (C t) = c • φ_k t`. -/
theorem ellReal_phi_C (k : ℕ) (t : ellTate (Ecurve ℓ) Qbar) :
    ellTatePhi S ℓ hM W hW h2 hgood k (ellTateRep (Ecurve ℓ) Qbar ct t) =
      E7.conjE7 S • ellTatePhi S ℓ hM W hW h2 hgood k t := by
  rw [ellTatePhi_equivariant, hct]

/-- `C² = 1` on `T₂E` (`c² = 1` in `G_S`). -/
theorem ellReal_CC (t : ellTate (Ecurve ℓ) Qbar) :
    ellTateRep (Ecurve ℓ) Qbar ct (ellTateRep (Ecurve ℓ) Qbar ct t) = t := by
  rw [← sub_eq_zero]
  refine ellReal_sep S ℓ hM W hW h2 hgood _ fun k => ?_
  rw [map_sub, ellReal_phi_C S ℓ hM W hW h2 hgood ct hct, ellReal_phi_C S ℓ hM W hW h2 hgood ct hct,
    smul_smul, E7.conjE7_mul_self, one_smul, sub_self]

/-- `t - C t ∈ 2 T₂E`: `c` is trivial on `T_0 = E[2](K_S)` (E7.4). -/
theorem ellReal_half (t : ellTate (Ecurve ℓ) Qbar) :
    ∃ u, t - ellTateRep (Ecurve ℓ) Qbar ct t = u + u := by
  have h0 : ellTatePhi S ℓ hM W hW h2 hgood 0 (t - ellTateRep (Ecurve ℓ) Qbar ct t) = 0 := by
    have hc : E7.conjE7 S • ellTatePhi S ℓ hM W hW h2 hgood 0 t =
        ellTatePhi S ℓ hM W hW h2 hgood 0 t :=
      E7.ksGalTors_eq_self S (Ecurve_eq_E7 ℓ) _ _
    rw [map_sub, ellReal_phi_C S ℓ hM W hW h2 hgood ct hct, hc, sub_self]
  obtain ⟨u, hu⟩ := (ellReal_phi_eq_zero_iff S ℓ hM W hW h2 hgood 0 _).1 h0
  exact ⟨u, by rw [hu, zero_add, pow_one, two_nsmul]⟩

/-- If `t - C t = 2u`, then `C u = -u`. -/
theorem ellReal_half_neg (t u : ellTate (Ecurve ℓ) Qbar)
    (h : t - ellTateRep (Ecurve ℓ) Qbar ct t = u + u) :
    ellTateRep (Ecurve ℓ) Qbar ct u = -u := by
  have h1 := congrArg (ellTateRep (Ecurve ℓ) Qbar ct) h
  rw [map_sub, ellReal_CC S ℓ hM W hW h2 hgood ct hct, map_add] at h1
  rw [← add_eq_zero_iff_eq_neg]
  refine ellReal_tf S ℓ hM W hW h2 hgood _ ?_
  calc ellTateRep (Ecurve ℓ) Qbar ct u + u + (ellTateRep (Ecurve ℓ) Qbar ct u + u)
      = (ellTateRep (Ecurve ℓ) Qbar ct u + ellTateRep (Ecurve ℓ) Qbar ct u) + (u + u) := by abel
    _ = 0 := by rw [← h1, ← h]; abel

/-- **The splitting vectors** `ε₊`, `ε₋`: `C ε± = ±ε±`, with distinct nonzero images in `T_0`. -/
theorem ellReal_eps (hWP : WeilPairingData S (Ecurve ℓ) 2) :
    ∃ ep em : ellTate (Ecurve ℓ) Qbar, ellTateRep (Ecurve ℓ) Qbar ct ep = ep ∧
      ellTateRep (Ecurve ℓ) Qbar ct em = -em ∧
      ellTatePhi S ℓ hM W hW h2 hgood 0 ep ≠ 0 ∧ ellTatePhi S ℓ hM W hW h2 hgood 0 em ≠ 0 ∧
      ellTatePhi S ℓ hM W hW h2 hgood 0 ep ≠ ellTatePhi S ℓ hM W hW h2 hgood 0 em := by
  obtain ⟨x, hx⟩ : ∃ x : ellT S ℓ 1, ¬ E7.conjE7 S • x = x := not_forall.1 fun hne =>
    ellReal_weil_not_inv S ℓ hM W hW h2 hgood hWP fun a b => by
      rw [show ((towerA S (Ecurve ℓ) 2).obj.ρ (E7.conjE7 S)).asHom.hom a = a from hne a,
        show ((towerA S (Ecurve ℓ) 2).obj.ρ (E7.conjE7 S)).asHom.hom b = b from hne b]
  obtain ⟨y, hy⟩ : ∃ y : ellT S ℓ 1, ¬ E7.conjE7 S • y = -y := not_forall.1 fun hne =>
    ellReal_weil_not_inv S ℓ hM W hW h2 hgood hWP fun a b => by
      rw [show ((towerA S (Ecurve ℓ) 2).obj.ρ (E7.conjE7 S)).asHom.hom a = -a from hne a,
        show ((towerA S (Ecurve ℓ) 2).obj.ρ (E7.conjE7 S)).asHom.hom b = -b from hne b]
      simp only [map_neg, AddMonoidHom.neg_apply, neg_neg]
  obtain ⟨t₀, rfl⟩ := ellTatePhi_surjective S ℓ hM W hW h2 hgood 1 x
  obtain ⟨s₀, rfl⟩ := ellTatePhi_surjective S ℓ hM W hW h2 hgood 1 y
  obtain ⟨u₀, hu₀⟩ := ellReal_half S ℓ hM W hW h2 hgood ct hct t₀
  obtain ⟨w₀, hw₀⟩ := ellReal_half S ℓ hM W hW h2 hgood ct hct s₀
  have hCu := ellReal_half_neg S ℓ hM W hW h2 hgood ct hct t₀ u₀ hu₀
  have hCw := ellReal_half_neg S ℓ hM W hW h2 hgood ct hct s₀ w₀ hw₀
  have h4 : ∀ v, ellTatePhi S ℓ hM W hW h2 hgood 1 (v + v + (v + v)) = 0 := fun v =>
    (ellReal_phi_eq_zero_iff S ℓ hM W hW h2 hgood 1 _).2 ⟨v, by
      rw [show (2 ^ (1 + 1) : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul]⟩
  have h0 : ∀ z, ellTatePhi S ℓ hM W hW h2 hgood 0 z = 0 → ∃ v, z = v + v := fun z hz => by
    obtain ⟨v, hv⟩ := (ellReal_phi_eq_zero_iff S ℓ hM W hW h2 hgood 0 z).1 hz
    exact ⟨v, by rw [hv, zero_add, pow_one, two_nsmul]⟩
  have e1 : ellTateRep (Ecurve ℓ) Qbar ct s₀ = s₀ - (w₀ + w₀) := by rw [← hw₀]; abel
  have hCep : ellTateRep (Ecurve ℓ) Qbar ct (s₀ - w₀) = s₀ - w₀ := by
    rw [map_sub, e1, hCw]; abel
  have hem : ellTatePhi S ℓ hM W hW h2 hgood 0 u₀ ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := h0 u₀ hz
    apply hx
    have e2 : ellTateRep (Ecurve ℓ) Qbar ct t₀ = t₀ - (v + v + (v + v)) := by
      rw [← hv, ← hu₀]; abel
    rw [← ellReal_phi_C S ℓ hM W hW h2 hgood ct hct, e2, map_sub, h4, sub_zero]
  have hep : ellTatePhi S ℓ hM W hW h2 hgood 0 (s₀ - w₀) ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := h0 _ hz
    apply hy
    have e2 : ellTateRep (Ecurve ℓ) Qbar ct s₀ = v + v + (v + v) - s₀ := by
      rw [e1, ← hv]; abel
    rw [← ellReal_phi_C S ℓ hM W hW h2 hgood ct hct, e2, map_sub, h4, zero_sub]
  refine ⟨s₀ - w₀, u₀, hCep, hCu, hep, hem, fun he => hem ?_⟩
  rw [← sub_eq_zero, ← map_sub] at he
  obtain ⟨v, hv⟩ := h0 _ he
  obtain ⟨z, hz⟩ := ellReal_half S ℓ hM W hW h2 hgood ct hct v
  have e3 : s₀ - w₀ - u₀ - ellTateRep (Ecurve ℓ) Qbar ct (s₀ - w₀ - u₀) =
      (v - ellTateRep (Ecurve ℓ) Qbar ct v) + (v - ellTateRep (Ecurve ℓ) Qbar ct v) := by
    rw [hv, map_add]; abel
  rw [map_sub, hCep, hCu, hz] at e3
  have key : u₀ + (z + z) = 0 := ellReal_tf S ℓ hM W hW h2 hgood _ (by
    calc u₀ + (z + z) + (u₀ + (z + z))
        = z + z + (z + z) - (s₀ - w₀ - u₀ - (s₀ - w₀ - -u₀)) := by abel
      _ = 0 := by rw [e3, sub_self])
  rw [eq_neg_of_add_eq_zero_left key, map_neg, neg_eq_zero]
  exact (ellReal_phi_eq_zero_iff S ℓ hM W hW h2 hgood 0 _).2 ⟨z, by rw [zero_add, pow_one, two_nsmul]⟩

omit hct in
/-- `T_0` is `{0, a, b, a + b}` for distinct nonzero `a, b`. -/
theorem ellReal_level0 (a b x : ellT S ℓ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    x = 0 ∨ x = a ∨ x = b ∨ x = a + b := by
  have hF : ∀ a b x : Fin 2 × Fin 2, a ≠ 0 → b ≠ 0 → a ≠ b →
      x = 0 ∨ x = a ∨ x = b ∨ x = a + b := by decide
  set e := ellTAddEquiv S ℓ hM W hW h2 hgood 0
  rcases hF (e a) (e b) (e x) ((map_ne_zero_iff e e.injective).2 ha)
      ((map_ne_zero_iff e e.injective).2 hb) (e.injective.ne hab) with h | h | h | h
  · exact Or.inl (e.injective (h.trans (map_zero e).symm))
  · exact Or.inr (Or.inl (e.injective h))
  · exact Or.inr (Or.inr (Or.inl (e.injective h)))
  · exact Or.inr (Or.inr (Or.inr (e.injective (h.trans (map_add e a b).symm))))

/-- **Spanning in `T₂E`**: `t ∈ ℕε₊ + ℕε₋ + 2^j T₂E` for every `j`. -/
theorem ellReal_iter (hWP : WeilPairingData S (Ecurve ℓ) 2) :
    ∃ ep em : ellTate (Ecurve ℓ) Qbar, ellTateRep (Ecurve ℓ) Qbar ct ep = ep ∧
      ellTateRep (Ecurve ℓ) Qbar ct em = -em ∧
      ∀ j t, ∃ m n : ℕ, ∃ u, t = m • ep + n • em + (2 ^ j : ℕ) • u := by
  obtain ⟨ep, em, hep, hem, h1, h2', h3⟩ := ellReal_eps S ℓ hM W hW h2 hgood ct hct hWP
  have hmod : ∀ t, ∃ m n : ℕ, ∃ u, t = m • ep + n • em + (u + u) := by
    intro t
    have hc := ellReal_level0 S ℓ hM W hW h2 hgood _ _
      (ellTatePhi S ℓ hM W hW h2 hgood 0 t) h1 h2' h3
    obtain ⟨m, n, hmn⟩ : ∃ m n : ℕ, ellTatePhi S ℓ hM W hW h2 hgood 0 (t - (m • ep + n • em)) = 0 := by
      rcases hc with h | h | h | h
      · exact ⟨0, 0, by rw [zero_smul, zero_smul, add_zero, sub_zero, h]⟩
      · exact ⟨1, 0, by rw [one_smul, zero_smul, add_zero, map_sub, h, sub_self]⟩
      · exact ⟨0, 1, by rw [one_smul, zero_smul, zero_add, map_sub, h, sub_self]⟩
      · exact ⟨1, 1, by rw [one_smul, one_smul, map_sub, map_add, h, sub_self]⟩
    obtain ⟨u, hu⟩ := (ellReal_phi_eq_zero_iff S ℓ hM W hW h2 hgood 0 _).1 hmn
    exact ⟨m, n, u, by rw [zero_add, pow_one, two_nsmul] at hu; rw [← hu]; abel⟩
  refine ⟨ep, em, hep, hem, fun j => ?_⟩
  induction j with
  | zero => exact fun t => ⟨0, 0, t, by rw [zero_smul, zero_smul, pow_zero, one_smul, zero_add,
      zero_add]⟩
  | succ j ih =>
    intro t
    obtain ⟨m, n, u, hu⟩ := ih t
    obtain ⟨m', n', u', hu'⟩ := hmod u
    refine ⟨m + 2 ^ j * m', n + 2 ^ j * n', u', ?_⟩
    rw [hu, hu', add_smul, add_smul, ← smul_smul, ← smul_smul, pow_succ, ← smul_smul, two_smul,
      smul_add, smul_add, smul_add]
    abel

omit hct in
/-- **The level `k`**: images `a, b` of `ε±` spanning `T_k` by `ℕ`-combinations form a basis. -/
theorem ellReal_level_basis (k : ℕ) (a b : ellT S ℓ k) (hspan : ∀ x, ∃ m n : ℕ, x = m • a + n • b) :
    LinearIndependent (ZMod (2 ^ (k + 1))) ![a, b] ∧
      Submodule.span (ZMod (2 ^ (k + 1))) (Set.range ![a, b]) = ⊤ := by
  let f : (Fin 2 → ZMod (2 ^ (k + 1))) → ellT S ℓ k := fun g => g 0 • a + g 1 • b
  have hsurj : Function.Surjective f := fun x => by
    obtain ⟨m, n, rfl⟩ := hspan x
    exact ⟨![(m : ZMod (2 ^ (k + 1))), (n : ZMod (2 ^ (k + 1)))], by
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_smul_eq_nsmul]⟩
  have hT : Nat.card (ellT S ℓ k) = 4 ^ (k + 1) := natCard_towerA S (Ecurve ℓ) hM W hW h2 hgood (k + 1)
  have hcard : Nat.card (Fin 2 → ZMod (2 ^ (k + 1))) ≤ Nat.card (ellT S ℓ k) := by
    rw [hT, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hinj := (hsurj.bijective_of_nat_card_le hcard).1
  refine ⟨Fintype.linearIndependent_iff.2 fun g hg i => ?_, eq_top_iff.2 fun x _ => ?_⟩
  · have hfg : f g = f 0 := by
      simp only [f, Pi.zero_apply, zero_smul, add_zero]
      simpa [Fin.sum_univ_two] using hg
    exact congrFun (hinj hfg) i
  · obtain ⟨m, n, rfl⟩ := hspan x
    have ha : a ∈ Submodule.span (ZMod (2 ^ (k + 1))) (Set.range ![a, b]) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hb : b ∈ Submodule.span (ZMod (2 ^ (k + 1))) (Set.range ![a, b]) :=
      Submodule.subset_span ⟨1, rfl⟩
    exact Submodule.add_mem _ (nsmul_mem ha m) (nsmul_mem hb n)

omit hct

/-- **Real splitting of the tower levels** (basis form): for `c = E7.conjE7 S`, bases
`b k : Basis (Fin 2) (ℤ/2^{k+1}) T_k` with `c • b k 0 = b k 0`, `c • b k 1 = -b k 1`, and
`ellTau S ℓ k (b (k+1) i) = b k i`. Input: `hWP` (see the module docstring). -/
theorem ellRealSplit_basis (hWP : ∀ n, 2 ≤ n → WeilPairingData S (Ecurve ℓ) n) :
    ∃ b : ∀ k, Module.Basis (Fin 2) (ZMod (2 ^ (k + 1))) (ellT S ℓ k),
      (∀ k, E7.conjE7 S • b k 0 = b k 0 ∧ E7.conjE7 S • b k 1 = -b k 1) ∧
      ∀ k (i : Fin 2), ellTau S ℓ k (b (k + 1) i) = b k i := by
  obtain ⟨ct, hct⟩ := surjective_resKS S (E7.conjE7 S)
  obtain ⟨ep, em, hep, hem, hit⟩ := ellReal_iter S ℓ hM W hW h2 hgood ct hct (hWP 2 le_rfl)
  have hspan : ∀ k (x : ellT S ℓ k), ∃ m n : ℕ, x = m • ellTatePhi S ℓ hM W hW h2 hgood k ep +
      n • ellTatePhi S ℓ hM W hW h2 hgood k em := fun k x => by
    obtain ⟨t, rfl⟩ := ellTatePhi_surjective S ℓ hM W hW h2 hgood k x
    obtain ⟨m, n, u, hu⟩ := hit (k + 1) t
    refine ⟨m, n, ?_⟩
    rw [hu, map_add, map_add, map_nsmul, map_nsmul,
      (ellReal_phi_eq_zero_iff S ℓ hM W hW h2 hgood k _).2 ⟨u, rfl⟩, add_zero]
  have hB := fun k => ellReal_level_basis S ℓ hM W hW h2 hgood k _ _ (hspan k)
  refine ⟨fun k => Module.Basis.mk (hB k).1 (hB k).2.ge, fun k => ?_, fun k i => ?_⟩
  · simp only [Module.Basis.mk_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ellReal_phi_C S ℓ hM W hW h2 hgood ct hct, ← ellReal_phi_C S ℓ hM W hW h2 hgood ct hct,
      hep, hem, map_neg]
    exact ⟨rfl, rfl⟩
  · simp only [Module.Basis.mk_apply]
    fin_cases i <;> exact ellTau_ellTatePhi S ℓ hM W hW h2 hgood k _

/-- **Real splitting of the tower levels** (two families): `ep k, em k` form a basis of `T_k` over
`ℤ/2^{k+1}`, `c • ep k = ep k`, `c • em k = -em k`, compatibly with `ellTau`. -/
theorem ellRealSplit (hWP : ∀ n, 2 ≤ n → WeilPairingData S (Ecurve ℓ) n) :
    ∃ ep em : ∀ k, ellT S ℓ k,
      (∀ k, LinearIndependent (ZMod (2 ^ (k + 1))) ![ep k, em k] ∧
        Submodule.span (ZMod (2 ^ (k + 1))) (Set.range ![ep k, em k]) = ⊤) ∧
      (∀ k, E7.conjE7 S • ep k = ep k ∧ E7.conjE7 S • em k = -em k) ∧
      ∀ k, ellTau S ℓ k (ep (k + 1)) = ep k ∧ ellTau S ℓ k (em (k + 1)) = em k := by
  obtain ⟨b, hc, ht⟩ := ellRealSplit_basis S ℓ hM W hW h2 hgood hWP
  have hv : ∀ k, ![b k 0, b k 1] = ⇑(b k) := fun k => by
    ext i
    fin_cases i <;> rfl
  refine ⟨fun k => b k 0, fun k => b k 1, fun k => ?_, hc, fun k => ⟨ht k 0, ht k 1⟩⟩
  rw [hv k]
  exact ⟨(b k).linearIndependent, (b k).span_eq⟩

end Split

end ZInQ.Manuscript.RC.Even.AppE

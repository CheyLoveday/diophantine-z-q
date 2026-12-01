import ZInQKernel.Contrib.OneProof.Ms2Final.W6HPackage

/-!
# The address data constrain the base data: an obstruction

Manuscript `diophantine_zq.tex`, Definition `ex:arith-coordinate` (tex 3877–3892: the coordinate
`u` is *defined* as the coordinate of `[z] ⊗ [λ]` in the retained integral determinant basis),
Lemma `ex:arith-common-coordinate` (tex 4142–4194, in particular 4153: `u_{prim,x}` is the
`t`-expansion of the primitive coordinate).

In the formal data, `RCData.uPrim` and `RCData.uTilde` are free fields of the base data, carried
unchanged through `pinLstar`, `canonDataK` and `withChoices`. An `AddressPackage` at an address
pins `D.uPrim F x` to be the `t`-expansion of an element of `Frac Λ` (field `hprim`). This file
shows that this is a genuine condition on the base data, so the address data cannot be produced from
the staged constructions alone for arbitrary base data:

* `coeff_bound_of_mul_eq` (PROVED): if `U · c = a` in `ℚ₂[[t]]` with `a, c ∈ ℤ₂[[t]]` and
  `c(0) ≠ 0`, then `‖U_n‖ ≤ ‖c(0)‖^{-(n+1)}`;
* `norm_coeff_le_of_isTExpansion` (PROVED): every `t`-expansion has coefficients of at most
  geometric growth;
* `uWild` (definition): the series `∑ 2^{-n²} tⁿ`; **`not_isTExpansion_uWild`** (PROVED): it is the
  `t`-expansion of no element of `Frac Λ`;
* `addressPackage_uPrim_isTExpansion` (PROVED): an address package makes `D.uPrim F x` a
  `t`-expansion;
* **`isEmpty_w6hAddrData_of_uWild`** (PROVED): if one address of one final family carries
  `uPrim = uWild`, there is no `W6hAddrData` at all.

So `addr` is the manuscript's definition of `u_{prim,x}` (and of `ũ_x`) as the genuine coordinate,
read as a condition on the base data. Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AddrEven

open PowerSeries
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.GenuineSelmer

/-- **Coefficient growth of a quotient of integral series** (an ultrametric induction on the
coefficient equations). PROVED. -/
theorem coeff_bound_of_mul_eq {U : PowerSeries ℚ_[2]} {a c : PowerSeries ℤ_[2]}
    (hc : constantCoeff c ≠ 0) (h : U * lamIncl c = lamIncl a) (n : ℕ) :
    ‖coeff n U‖ ≤ ‖((constantCoeff c : ℤ_[2]) : ℚ_[2])‖⁻¹ ^ (n + 1) := by
  set c0 : ℚ_[2] := ((constantCoeff c : ℤ_[2]) : ℚ_[2])
  have hc0 : c0 ≠ 0 := by
    intro h0
    exact hc (PadicInt.ext (by simpa [c0] using h0))
  have hc0pos : 0 < ‖c0‖ := norm_pos_iff.mpr hc0
  have hc0le : ‖c0‖ ≤ 1 := PadicInt.norm_le_one _
  set R : ℝ := ‖c0‖⁻¹
  have hR1 : 1 ≤ R := one_le_inv₀ hc0pos |>.mpr hc0le
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hcoef := congrArg (coeff n) h
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Nat.sub_self] at hcoef
    have hlam : ∀ (f : PowerSeries ℤ_[2]) (j : ℕ),
        coeff j (lamIncl f) = ((coeff j f : ℤ_[2]) : ℚ_[2]) := fun f j => by
      simp [lamIncl]
    have hconst : coeff 0 (lamIncl c) = c0 := by
      rw [hlam, coeff_zero_eq_constantCoeff_apply]
    rw [hconst] at hcoef
    -- `U_n c₀ = a_n - ∑_{k<n} U_k c_{n-k}`
    have heq : coeff n U * c0 = coeff n (lamIncl a) -
        ∑ k ∈ Finset.range n, coeff k U * coeff (n - k) (lamIncl c) := by
      rw [← hcoef]; ring
    have hsum : ‖∑ k ∈ Finset.range n, coeff k U * coeff (n - k) (lamIncl c)‖ ≤ R ^ n := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hR0 _) ?_
      intro k hk
      have hkn := Finset.mem_range.mp hk
      rw [norm_mul, hlam]
      calc ‖coeff k U‖ * ‖((coeff (n - k) c : ℤ_[2]) : ℚ_[2])‖ ≤ R ^ (k + 1) * 1 :=
            mul_le_mul (ih k hkn) (PadicInt.norm_le_one _) (norm_nonneg _) (pow_nonneg hR0 _)
        _ ≤ R ^ n := by rw [mul_one]; exact pow_le_pow_right₀ hR1 hkn
    have ha : ‖coeff n (lamIncl a)‖ ≤ R ^ n := by
      rw [hlam]; exact (PadicInt.norm_le_one _).trans (one_le_pow₀ hR1)
    have hmain : ‖coeff n U‖ * ‖c0‖ ≤ R ^ n := by
      rw [← norm_mul, heq]
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha ?_)
      rwa [norm_neg]
    calc ‖coeff n U‖ = ‖coeff n U‖ * ‖c0‖ * R := by
          rw [mul_assoc, mul_inv_cancel₀ hc0pos.ne', mul_one]
      _ ≤ R ^ n * R := mul_le_mul_of_nonneg_right hmain hR0
      _ = R ^ (n + 1) := (pow_succ R n).symm

/-- **Every `t`-expansion has coefficients of at most geometric growth.** PROVED. -/
theorem norm_coeff_le_of_isTExpansion {u : FractionRing Lambda} {U : PowerSeries ℚ_[2]}
    (h : IsTExpansion u U) : ∃ (R : ℝ) (m : ℕ), 1 ≤ R ∧ ∀ n, ‖coeff n U‖ ≤ R ^ (n + m + 1) := by
  obtain ⟨a, b, hb, -, hU⟩ := h
  set m := b.order.toNat
  set c := b.divXPowOrder
  have hc : constantCoeff c ≠ 0 := by
    rw [Ne, constantCoeff_divXPowOrder_eq_zero_iff]; exact hb
  have hbc : b = X ^ m * c := X_pow_order_mul_divXPowOrder.symm
  have hV : (U * X ^ m) * lamIncl c = lamIncl a := by
    rw [← hU, hbc, map_mul, map_pow]
    simp only [lamIncl, map_X]
    ring
  set c0 : ℚ_[2] := ((constantCoeff c : ℤ_[2]) : ℚ_[2])
  have hc0 : c0 ≠ 0 := by
    intro h0
    exact hc (PadicInt.ext (by simpa [c0] using h0))
  refine ⟨‖c0‖⁻¹, m, one_le_inv₀ (norm_pos_iff.mpr hc0) |>.mpr (PadicInt.norm_le_one _),
    fun n => ?_⟩
  have := coeff_bound_of_mul_eq hc hV (n + m)
  rwa [coeff_mul_X_pow] at this

/-- The series `∑ 2^{-n²} tⁿ`. Definition. -/
def uWild : PowerSeries ℚ_[2] := PowerSeries.mk fun n => (((2 : ℕ) : ℚ_[2]) ^ (n * n))⁻¹

theorem norm_coeff_uWild (n : ℕ) : ‖coeff n uWild‖ = 2 ^ (n * n) := by
  rw [uWild, coeff_mk, norm_inv, norm_pow, Padic.norm_p]
  push_cast
  rw [inv_pow, inv_inv]

/-- **`∑ 2^{-n²} tⁿ` is the `t`-expansion of no element of `Frac Λ`.** PROVED. -/
theorem not_isTExpansion_uWild (u : FractionRing Lambda) : ¬ IsTExpansion u uWild := by
  intro h
  obtain ⟨R, m, hR1, hbound⟩ := norm_coeff_le_of_isTExpansion h
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (R ^ 2) (by norm_num : (1 : ℝ) < 2)
  set n := max n₀ (m + 1)
  have hn : R ^ 2 < 2 ^ n :=
    hn₀.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  have h1 := hbound n
  rw [norm_coeff_uWild] at h1
  have h2 : R ^ (n + m + 1) ≤ (R ^ 2) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hR1 (by have := le_max_right n₀ (m + 1); omega)
  have h3 : (R ^ 2) ^ n < (2 ^ n) ^ n := by
    have hnpos : n ≠ 0 := by have := le_max_right n₀ (m + 1); omega
    exact pow_lt_pow_left₀ hn (pow_nonneg hR0 2) hnpos
  have h4 : ((2 : ℝ) ^ n) ^ n = 2 ^ (n * n) := (pow_mul 2 n n).symm
  linarith

/-- **An address package makes `D.uPrim F x` a `t`-expansion** (field `hprim`, tex 4153).
PROVED. -/
theorem addressPackage_uPrim_isTExpansion {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
    {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
    {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators} (A : AddressPackage C D F x Ψ U hU h28 hI) :
    ∃ u : FractionRing Lambda, IsTExpansion u (D.uPrim F x) :=
  ⟨A.uPrimG, A.uPrimG_isTExpansion⟩

open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger Qbar)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.TateWiring
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration

/-- **No address data when one final address carries `uPrim = ∑ 2^{-n²} tⁿ`**: the input `addr`
of the final theorem is a condition on the base data, not a consequence of the staged
constructions. PROVED. -/
theorem isEmpty_w6hAddrData_of_uWild {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (W : WData ℓ)
    (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (hx : W.toRCData.uPrim F x = uWild) :
    IsEmpty (Ms2Final.W6hAddrData W hcomp hS2N hS hcm hℓ hT h28 hI S) := by
  refine ⟨fun addr => ?_⟩
  obtain ⟨u, hu⟩ := addressPackage_uPrim_isTExpansion (addr Co Ce F hF x)
  rw [hx] at hu
  exact not_isTExpansion_uWild u hu

end ZInQ.Contrib.OneProof.Ms3AddrEven

import ZInQKernel.Contrib.OneProof.MsO6.LocalSupport

/-!
# The local support at the division prime

Manuscript: `diophantine_zq.tex`, Appendix F, tex 8551–8561. At `ℓ₀` the local function is
supported on `x` in the maximal order with nonzero reduction `tβ` in the trace-zero line of
`𝔽_{ℓ₀²}`. Since `β^{ℓ₀} = -β`, `β ∉ 𝔽_{ℓ₀}`, so `β²` is a nonsquare of `𝔽_{ℓ₀}`; `-1` is a
nonsquare (`ℓ₀ ≡ 3 mod 4`); hence `Q_B(x) = -t²β²` is a nonzero square.

`divisionSupport` (PROVED) is `MsO6.DivisionSupport` for every `ℓ₀ ≡ 3 (mod 4)`.
-/

noncomputable section

open ZInQ.Manuscript ZInQ.Manuscript.RC

namespace ZInQ.Manuscript.RC.MsO6

/-- An element of `𝔽_{p²}` with `β^p = -β` is not in the image of `𝔽_p` unless it is zero; hence
`(tβ)²` is not the square of an element of `𝔽_p` for `t ≠ 0` (PROVED). -/
theorem not_sq_of_frobenius_neg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (β : GaloisField p 2)
    (hβ : β ≠ 0) (hfrob : β ^ p = -β) (t s : ZMod p) (ht : t ≠ 0)
    (hsq : (algebraMap (ZMod p) (GaloisField p 2) t * β) ^ 2 =
      (algebraMap (ZMod p) (GaloisField p 2) s) ^ 2) : False := by
  set f := algebraMap (ZMod p) (GaloisField p 2)
  have hT : f t ≠ 0 := by
    intro h0
    exact ht ((map_eq_zero_iff f (f.injective)).mp h0)
  have hfix : ∀ z : ZMod p, (f z) ^ p = f z := by
    intro z
    rw [← map_pow, ZMod.pow_card]
  have h2 : (2 : GaloisField p 2) ≠ 0 := by
    have : (2 : GaloisField p 2) = f 2 := (map_ofNat f 2).symm
    rw [this]
    intro h0
    have h2' : (2 : ZMod p) = 0 := (map_eq_zero_iff f f.injective).mp h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2'
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)
  have himage : ∃ z : ZMod p, β = f z := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsq with h | h
    · refine ⟨s / t, ?_⟩
      rw [map_div₀, eq_div_iff hT, mul_comm, h]
    · refine ⟨-s / t, ?_⟩
      rw [map_div₀, eq_div_iff hT, mul_comm, h, map_neg]
  obtain ⟨z, hz⟩ := himage
  have hb : β ^ p = β := by rw [hz]; exact hfix z
  rw [hfrob] at hb
  have h2b : 2 * β = 0 := by linear_combination -hb
  rcases mul_eq_zero.mp h2b with h | h
  · exact h2 h
  · exact hβ h

/-- For `p ≡ 3 (mod 4)`, the negative of a nonzero nonsquare of `𝔽_p` is a square (PROVED). -/
theorem isSquare_neg_of_not_isSquare {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (c : ZMod p)
    (hc : c ≠ 0) (hns : ¬ IsSquare c) : IsSquare (-c) := by
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp
    norm_num at hp
  set a : ℤ := (c.val : ℤ)
  have ha : ((a : ℤ) : ZMod p) = c := by simp [a]
  have hna : ((-a : ℤ) : ZMod p) = -c := by push_cast; rw [ha]
  have h1 : legendreSym p a = -1 := by
    rw [legendreSym.eq_neg_one_iff, ha]
    exact hns
  have h2 : legendreSym p (-a) = 1 := by
    have : -a = -1 * a := by ring
    rw [this, legendreSym.mul, h1, legendreSym.at_neg_one hp2,
      ZMod.χ₄_nat_three_mod_four hp]
    norm_num
  rw [legendreSym.eq_one_iff p (by rw [hna]; exact neg_ne_zero.mpr hc), hna] at h2
  exact h2

/-- **The local support at the division prime** (PROVED): `DivisionSupport` holds at every
prime `ℓ₀ ≡ 3 (mod 4)`. -/
theorem divisionSupport {O : Type} [CommRing O] [Nontrivial O] {ell : ℕ} [Fact ell.Prime]
    (h : ell % 4 = 3) : DivisionSupport O ell h := by
  intro y hy hne
  have : Fact (ell % 4 = 3) := ⟨h⟩
  have hp2 : ell ≠ 2 := by
    intro h2
    rw [h2] at h
    norm_num at h
  unfold ThetaJoin.divisionFactor at hne
  rw [dite_eq_left_of_eq_true (eq_true hy)] at hne
  unfold LocalWeights.DivisionCoordinates.divisionSchwartz LocalWeights.extendWeight at hne
  classical
  rw [Function.extend_def] at hne
  split_ifs at hne with hex
  swap
  · exact absurd rfl hne
  have ha := Classical.choose_spec hex
  generalize Classical.choose hex = a at hne ha
  have hred : (LocalDivision.coordinates ell).red a.1 ≠ 0 :=
    ((LocalDivision.coordinates ell).divisionWeight_nonzero_iff (O := O) a.1 a.2).mp hne
  have hval : ((a.1 : LocalDivision.order ell) : LocalDivision.D ell) =
      DivisionJoin.ambientEquiv ell y := congrArg Subtype.val ha
  obtain ⟨w, hw⟩ := (a.1).2
  have hx : LocalDivision.includeIntegral w = DivisionJoin.ambientEquiv ell y := hw.trans hval
  have c0 : (w.re : ℚ_[ell]) = y.re := congrArg QuaternionAlgebra.re hx
  have c1 : (w.imI : ℚ_[ell]) = y.imI := congrArg QuaternionAlgebra.imI hx
  have c2 : (w.imJ : ℚ_[ell]) = y.imJ := congrArg QuaternionAlgebra.imJ hx
  have c3 : (w.imK : ℚ_[ell]) = y.imK := congrArg QuaternionAlgebra.imK hx
  have hwre : (w.re : ℚ_[ell]) = 0 := c0.trans hy
  set u : ℤ_[ell] := w.imI ^ 2 + ell * w.imJ ^ 2 + ell * w.imK ^ 2 with hu_def
  have hu1 : (u : ℚ_[ell]) = ThetaJoin.reducedNorm _ _ y := by
    simp only [ThetaJoin.reducedNorm, MonoidHom.coe_mk, OneHom.coe_mk, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
      QuaternionAlgebra.imK_star, hy, hu_def]
    push_cast
    rw [← c1, ← c2, ← c3]
    ring
  have hu2 : algebraMap ℤ_[ell] (LocalDivision.D ell) u =
      -((a.1 : LocalDivision.order ell) : LocalDivision.D ell) ^ 2 := by
    have d0 : (((a.1 : LocalDivision.order ell) : LocalDivision.D ell)).re = (w.re : ℚ_[ell]) := by
      rw [← hw]; rfl
    have d1 : (((a.1 : LocalDivision.order ell) : LocalDivision.D ell)).imI = (w.imI : ℚ_[ell]) := by
      rw [← hw]; rfl
    have d2 : (((a.1 : LocalDivision.order ell) : LocalDivision.D ell)).imJ = (w.imJ : ℚ_[ell]) := by
      rw [← hw]; rfl
    have d3 : (((a.1 : LocalDivision.order ell) : LocalDivision.D ell)).imK = (w.imK : ℚ_[ell]) := by
      rw [← hw]; rfl
    generalize (((a.1 : LocalDivision.order ell) : LocalDivision.D ell)) = X at d0 d1 d2 d3
    ext <;> simp [Algebra.algebraMap_eq_smul_one, pow_two, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      d0, d1, d2, d3, hwre, hu_def]
    · rw [Algebra.smul_def, mul_one]
      simp only [PadicInt.algebraMap_apply]
      push_cast
      ring
    all_goals ring
  obtain ⟨t, ht1, ht2⟩ :=
    (LocalDivision.coordinates ell).norm_residue_of_trace_zero a.1 a.2 u hu2
  set f := algebraMap (ZMod ell) (GaloisField ell 2)
  have hβ := (LocalDivision.coordinates ell).beta_ne_zero
  have hred' : f t * (LocalDivision.coordinates ell).beta ≠ 0 := ht1 ▸ hred
  have ht : t ≠ 0 := by
    rintro rfl
    exact hred' (by simp [f])
  have hc : PadicInt.toZMod u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ht2
    have : (f t * (LocalDivision.coordinates ell).beta) ^ 2 = 0 := by linear_combination ht2
    exact hred' ((pow_eq_zero_iff two_ne_zero).mp this)
  refine ⟨u, hu1, ?_, ?_⟩
  · by_contra hnu
    have hmem : u ∈ IsLocalRing.maximalIdeal ℤ_[ell] := hnu
    rw [← PadicInt.ker_toZMod] at hmem
    exact hc (RingHom.mem_ker.mp hmem)
  · by_contra hns
    obtain ⟨s', hs⟩ := isSquare_neg_of_not_isSquare h _ hc hns
    apply not_sq_of_frobenius_neg hp2 _ hβ (LocalDivision.coordinates ell).beta_frobenius t s' ht
    have : f (-(PadicInt.toZMod u)) = f (s' * s') := by rw [hs]
    rw [map_neg, map_mul, ht2] at this
    linear_combination this

end ZInQ.Manuscript.RC.MsO6

import ZInQKernel.Contrib.OneProof.HRankTwist.UnramifiedSign

/-!
# The residue action of `Gal(ℚ̄_p/ℚ_p)` and unramified characters of finite order

Let `G = Gal(ℚ̄_p/ℚ_p)` (Mathlib's `PadicAlgCl p`, spectral norm, Krull topology).

* `unitBall p` is the valuation ring `𝒪 = {‖x‖ ≤ 1}` of `ℚ̄_p`, with maximal ideal `{‖x‖ < 1}`;
  `ResField p` is its residue field `𝒪/𝔪`, of characteristic `p`.
* Every `σ ∈ G` preserves the norm, hence `𝒪` and `𝔪`, and induces the **residue action**
  `resAction σ` on `𝒪/𝔪`. Its kernel is the set of residually trivial `σ`
  (`resAction_eq_one_iff`; this is the inertia set `{σ | ∀ x, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1}`); `σ` is a
  residual Frobenius (`∀ x, ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1`) exactly when `resAction σ` is the
  Frobenius `x ↦ x ^ p` (`resAction_eq_frobenius_iff`); the stabilizer in `G` of every element of
  `𝒪/𝔪` is open (`isOpen_stabilizer_resAction`).
* For `m > 0` and a primitive `(p ^ m - 1)`-th root of unity `ζ`, every `σ ∈ G` satisfies
  `σ ζ = ζ ^ (p ^ n)` for some `n` (`exists_apply_eq_pow_pow`). The proof restricts the residue
  action to the finite field `𝔽_p(ζ̄)` and uses that its automorphisms are the powers of
  Frobenius (Mathlib's `FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow`); reduction is
  injective on roots of unity of order prime to `p` (`eq_of_norm_pow_sub_pow_lt_one`). The class
  of `n` modulo `m` is `expo`, a homomorphism `G → ℤ/m` with `expo = 0` on residually trivial
  elements and `expo = 1` on residual Frobenius elements.
* Main result, `exists_unramifiedChar_of_pow_eq_one`: for `u` of finite order in `Mˣ` there is a
  continuous homomorphism `χ : G → Mˣ`, trivial on residually trivial elements, with `χ(σ) = u` at
  every residual Frobenius `σ`, namely `χ(σ) = u ^ expo(σ)`.
-/

set_option autoImplicit false

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankTwist.UnramChar

open UnramSign

variable {p : ℕ} [Fact p.Prime]

/-! ### The norm is Galois invariant -/

/-- Every `σ ∈ Gal(ℚ̄_p/ℚ_p)` preserves the norm (the spectral norm is Galois invariant). -/
theorem norm_galois_apply (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PadicAlgCl p) :
    ‖σ x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq, ← spectralNorm_eq_of_equiv]

/-- `‖p‖ < 1` in `ℚ̄_p`. -/
theorem norm_natCast_p_lt_one : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast, Padic.norm_p] at h
  rw [h]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-! ### The valuation ring and the residue field -/

variable (p) in
/-- The valuation ring `𝒪 = {x | ‖x‖ ≤ 1}` of `ℚ̄_p`. -/
def unitBall : ValuationSubring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {x y} hx hy => by
    change ‖x * y‖ ≤ 1
    have hx' : ‖x‖ ≤ 1 := hx
    have hy' : ‖y‖ ≤ 1 := hy
    rw [norm_mul]
    nlinarith [norm_nonneg x, norm_nonneg y]
  one_mem' := by
    change ‖(1 : PadicAlgCl p)‖ ≤ 1
    rw [norm_one]
  add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by
    change ‖(0 : PadicAlgCl p)‖ ≤ 1
    rw [norm_zero]
    exact zero_le_one
  neg_mem' := fun {x} hx => by
    change ‖-x‖ ≤ 1
    rw [norm_neg]
    exact hx
  mem_or_inv_mem' := fun x => by
    rcases le_total ‖x‖ 1 with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      change ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ h

theorem mem_unitBall {x : PadicAlgCl p} : x ∈ unitBall p ↔ ‖x‖ ≤ 1 := Iff.rfl

/-- The units of `𝒪` are the elements of norm `1`. -/
theorem isUnit_unitBall_iff (x : unitBall p) : IsUnit x ↔ ‖(x : PadicAlgCl p)‖ = 1 := by
  constructor
  · intro hx
    obtain ⟨y, hxy⟩ := hx.exists_right_inv
    have h1 : (x : PadicAlgCl p) * y = 1 := by
      have := congrArg Subtype.val hxy
      simpa using this
    have h2 : ‖(x : PadicAlgCl p)‖ * ‖(y : PadicAlgCl p)‖ = 1 := by
      rw [← norm_mul, h1, norm_one]
    have hx1 : ‖(x : PadicAlgCl p)‖ ≤ 1 := x.2
    have hy1 : ‖(y : PadicAlgCl p)‖ ≤ 1 := y.2
    nlinarith [norm_nonneg (x : PadicAlgCl p), norm_nonneg (y : PadicAlgCl p)]
  · intro hx
    have hx0 : (x : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hx
      exact zero_ne_one hx
    have hinv : (x : PadicAlgCl p)⁻¹ ∈ unitBall p := by
      change ‖(x : PadicAlgCl p)⁻¹‖ ≤ 1
      rw [norm_inv, hx, inv_one]
    exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by simp [hx0]))

/-- The maximal ideal of `𝒪` is `{‖x‖ < 1}`. -/
theorem mem_maximalIdeal_iff (x : unitBall p) :
    x ∈ IsLocalRing.maximalIdeal (unitBall p) ↔ ‖(x : PadicAlgCl p)‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_unitBall_iff]
  exact ⟨fun h => lt_of_le_of_ne x.2 h, fun h => h.ne⟩

/-- Two elements of `𝒪` have the same residue iff they are congruent modulo `{‖x‖ < 1}`. -/
theorem residue_eq_residue_iff (x y : unitBall p) :
    IsLocalRing.residue (unitBall p) x = IsLocalRing.residue (unitBall p) y ↔
      ‖(x : PadicAlgCl p) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff]
  rfl

variable (p) in
/-- The residue field `𝒪/𝔪` of `ℚ̄_p`. -/
abbrev ResField : Type := IsLocalRing.ResidueField (unitBall p)

/-- The residue field has characteristic `p`. -/
theorem charP_resField : CharP (ResField p) p := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  rw [← map_natCast (IsLocalRing.residue (unitBall p)), IsLocalRing.residue_eq_zero_iff,
    mem_maximalIdeal_iff]
  exact_mod_cast norm_natCast_p_lt_one

attribute [local instance] charP_resField

/-- The residue field is an `𝔽_p`-algebra. -/
abbrev algebra_resField : Algebra (ZMod p) (ResField p) := ZMod.algebra _ p

attribute [local instance] algebra_resField

/-! ### The residue action -/

/-- `σ ∈ Gal(ℚ̄_p/ℚ_p)` restricted to `𝒪`. -/
def ballHom (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : unitBall p →+* unitBall p where
  toFun x := ⟨σ x, by
    change ‖σ x‖ ≤ 1
    rw [norm_galois_apply]
    exact x.2⟩
  map_one' := Subtype.ext (map_one σ)
  map_mul' x y := Subtype.ext (map_mul σ (x : PadicAlgCl p) (y : PadicAlgCl p))
  map_zero' := Subtype.ext (map_zero σ)
  map_add' x y := Subtype.ext (map_add σ (x : PadicAlgCl p) (y : PadicAlgCl p))

theorem coe_ballHom (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : unitBall p) :
    (ballHom σ x : PadicAlgCl p) = σ x := rfl

/-- `σ` restricted to `𝒪` is a local homomorphism (it preserves the norm). -/
theorem isLocalHom_ballHom (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    IsLocalHom (ballHom σ) where
  map_nonunit x hx := by
    rw [isUnit_unitBall_iff] at hx ⊢
    rwa [coe_ballHom, norm_galois_apply] at hx

attribute [local instance] isLocalHom_ballHom

/-- The map induced by `σ` on the residue field. -/
def resMap (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : ResField p →+* ResField p :=
  IsLocalRing.ResidueField.map (ballHom σ)

theorem resMap_residue (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : unitBall p) :
    resMap σ (IsLocalRing.residue (unitBall p) x) =
      IsLocalRing.residue (unitBall p) (ballHom σ x) :=
  IsLocalRing.ResidueField.map_residue _ _

theorem resMap_mul (σ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (y : ResField p) :
    resMap (σ * τ) y = resMap σ (resMap τ y) := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  rw [resMap_residue, resMap_residue, resMap_residue]
  rfl

theorem resMap_one (y : ResField p) : resMap (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) y = y := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  rw [resMap_residue]
  rfl

/-- The residue action as an automorphism of the residue field over `𝔽_p`. -/
def resAlgEquiv (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ResField p ≃ₐ[ZMod p] ResField p where
  toFun := resMap σ
  invFun := resMap σ⁻¹
  left_inv y := by rw [← resMap_mul, inv_mul_cancel, resMap_one]
  right_inv y := by rw [← resMap_mul, mul_inv_cancel, resMap_one]
  map_mul' := map_mul (resMap σ)
  map_add' := map_add (resMap σ)
  commutes' r := by
    have h := RingHom.ext_zmod ((resMap σ).comp (algebraMap (ZMod p) (ResField p)))
      (algebraMap (ZMod p) (ResField p))
    exact congrArg (fun f : ZMod p →+* ResField p => f r) h

variable (p) in
/-- **The residue action** `Gal(ℚ̄_p/ℚ_p) → Aut(𝒪/𝔪)` (Darmon–Diamond–Taylor p. 50: "`G_{ℚ_p}` acts
on `O_{ℚ̄_p}/m_{ℚ̄_p}`"). -/
def resAction : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* (ResField p ≃ₐ[ZMod p] ResField p) where
  toFun := resAlgEquiv
  map_one' := AlgEquiv.ext fun y => resMap_one y
  map_mul' σ τ := AlgEquiv.ext fun y => resMap_mul σ τ y

theorem resAction_residue (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : unitBall p) :
    resAction p σ (IsLocalRing.residue (unitBall p) x) =
      IsLocalRing.residue (unitBall p) (ballHom σ x) :=
  resMap_residue σ x

/-- **The kernel of the residue action** is the set of residually trivial `σ`: those with
`‖σ x - x‖ < 1` for every `‖x‖ ≤ 1` (the inertia group). -/
theorem resAction_eq_one_iff (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    resAction p σ = 1 ↔ ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1 := by
  constructor
  · intro h x hx
    have h1 : resAction p σ (IsLocalRing.residue (unitBall p) ⟨x, hx⟩) =
        IsLocalRing.residue (unitBall p) ⟨x, hx⟩ := by
      rw [h, AlgEquiv.one_apply]
    rw [resAction_residue, residue_eq_residue_iff, coe_ballHom] at h1
    exact h1
  · intro h
    refine AlgEquiv.ext fun y => ?_
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    rw [resAction_residue, AlgEquiv.one_apply, residue_eq_residue_iff]
    exact h x x.2

/-- `σ` is a residual Frobenius (`‖σ x - x ^ p‖ < 1` for every `‖x‖ ≤ 1`) iff its residue action
is the Frobenius `y ↦ y ^ p` (Darmon–Diamond–Taylor p. 50: "`Frob_p`, the automorphism of `𝔽̄_p`
which raises elements of `𝔽̄_p` to their `p`th power"). -/
theorem resAction_eq_frobenius_iff (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    (∀ y : ResField p, resAction p σ y = y ^ p) ↔
      ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1 := by
  constructor
  · intro h x hx
    have h1 := h (IsLocalRing.residue (unitBall p) ⟨x, hx⟩)
    rw [resAction_residue, ← map_pow, residue_eq_residue_iff] at h1
    exact h1
  · intro h y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    rw [resAction_residue, ← map_pow, residue_eq_residue_iff]
    exact h x x.2

/-- **Continuity of the residue action**: the stabilizer in `Gal(ℚ̄_p/ℚ_p)` of every element of
the residue field is open (it contains the stabilizer of a lift, an open subgroup). -/
theorem isOpen_stabilizer_resAction (y : ResField p) :
    IsOpen {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p | resAction p σ y = y} := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  let H : Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    { carrier := {σ | resAction p σ (IsLocalRing.residue (unitBall p) x) =
        IsLocalRing.residue (unitBall p) x}
      mul_mem' := fun {σ τ} hσ hτ => by
        change resAction p (σ * τ) _ = _
        rw [map_mul, AlgEquiv.mul_apply]
        rw [hτ]
        exact hσ
      one_mem' := by
        change resAction p 1 _ = _
        rw [map_one, AlgEquiv.one_apply]
      inv_mem' := fun {σ} hσ => by
        change resAction p σ⁻¹ _ = _
        have h := congrArg (resAction p σ⁻¹) hσ
        rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply] at h
        exact h.symm }
  have hint : IsIntegral ℚ_[p] (x : PadicAlgCl p) :=
    (Algebra.IsAlgebraic.isAlgebraic (x : PadicAlgCl p)).isIntegral
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {(x : PadicAlgCl p)}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hU := IntermediateField.fixingSubgroup_isOpen
    (IntermediateField.adjoin ℚ_[p] {(x : PadicAlgCl p)})
  change IsOpen (H : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
  refine Subgroup.isOpen_mono (fun σ hσ => ?_) hU
  have hσx : σ x = x := (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ x
    (IntermediateField.mem_adjoin_simple_self _ _)
  change resAction p σ _ = _
  rw [resAction_residue]
  congr 1
  exact Subtype.ext hσx

/-! ### Roots of unity of order prime to `p` -/

/-- A root of unity has norm `1`. -/
theorem norm_eq_one_of_pow_eq_one {ζ : PadicAlgCl p} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    ‖ζ‖ = 1 := by
  have h1 := congrArg norm h
  rw [norm_pow, norm_one] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hn).1 h1

/-- For a primitive `N`-th root of unity `ζ` with `p ∤ N` and `N ∤ k`, `‖1 - ζ ^ k‖ = 1`: the
product `∏_{0 < i < N} (1 - ζ ^ i) = N` is a unit, and every factor has norm at most `1`. -/
theorem norm_one_sub_pow_eq_one {N : ℕ} (hN : ¬ p ∣ N) {ζ : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ N) {k : ℕ} (hk : ¬ N ∣ k) : ‖1 - ζ ^ k‖ = 1 := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hN (dvd_zero p)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hN0 hζ.pow_eq_one
  have hle : ∀ i ∈ Finset.range n, ‖1 - ζ ^ (i + 1)‖ ≤ 1 := by
    intro i _
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_one]
    · rw [norm_neg, norm_pow, hζ1, one_pow]
  have hprod : ∏ i ∈ Finset.range n, ‖1 - ζ ^ (i + 1)‖ = 1 := by
    rw [← norm_prod, hζ.prod_one_sub_pow_eq_order]
    have h1 := norm_intCast_eq_one (p := p) (n := ((n + 1 : ℕ) : ℤ)) (by exact_mod_cast hN)
    simpa using h1
  have hkN : k % (n + 1) ≠ 0 := fun h => hk (Nat.dvd_of_mod_eq_zero h)
  have hklt : k % (n + 1) < n + 1 := Nat.mod_lt k (by omega)
  obtain ⟨i, hi⟩ : ∃ i, k % (n + 1) = i + 1 := ⟨k % (n + 1) - 1, by omega⟩
  have hi' : i ∈ Finset.range n := by
    simp only [Finset.mem_range]
    omega
  have hpow : ζ ^ k = ζ ^ (i + 1) := by
    rw [← hi, hζ.eq_orderOf, pow_mod_orderOf]
  rw [hpow]
  have hrest : ∏ j ∈ (Finset.range n).erase i, ‖1 - ζ ^ (j + 1)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j hj => hle j (Finset.mem_of_mem_erase hj))
  have hmul := Finset.mul_prod_erase (Finset.range n) (fun j => ‖1 - ζ ^ (j + 1)‖) hi'
  rw [hprod] at hmul
  have h0 : 0 ≤ ∏ j ∈ (Finset.range n).erase i, ‖1 - ζ ^ (j + 1)‖ :=
    Finset.prod_nonneg fun j _ => norm_nonneg _
  have hfi := hle i hi'
  nlinarith [norm_nonneg (1 - ζ ^ (i + 1))]

/-- **Reduction is injective on roots of unity of order prime to `p`**: if `ζ` is a primitive
`N`-th root of unity, `p ∤ N`, and `‖ζ ^ a - ζ ^ b‖ < 1`, then `ζ ^ a = ζ ^ b`. -/
theorem eq_of_norm_pow_sub_pow_lt_one {N : ℕ} (hN : ¬ p ∣ N) {ζ : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ N) {a b : ℕ} (h : ‖ζ ^ a - ζ ^ b‖ < 1) : ζ ^ a = ζ ^ b := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hN (dvd_zero p)
  have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hN0 hζ.pow_eq_one
  by_contra hne
  have key : ∀ c d : ℕ, d ≤ c → ζ ^ c ≠ ζ ^ d → ‖ζ ^ c - ζ ^ d‖ = 1 := by
    intro c d hdc hcd
    have hk : ¬ N ∣ c - d := by
      intro hdvd
      apply hcd
      rw [← Nat.sub_add_cancel hdc, pow_add, (hζ.pow_eq_one_iff_dvd _).2 hdvd, one_mul]
    have e : ζ ^ c - ζ ^ d = -(ζ ^ d * (1 - ζ ^ (c - d))) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hdc]
      ring
    rw [e, norm_neg, norm_mul, norm_pow, hζ1, one_pow, one_mul, norm_one_sub_pow_eq_one hN hζ hk]
  rcases le_total b a with hba | hab
  · rw [key a b hba hne] at h
    exact lt_irrefl 1 h
  · rw [norm_sub_rev, key b a hab (Ne.symm hne)] at h
    exact lt_irrefl 1 h

/-! ### Galois conjugates of roots of unity of order `p ^ m - 1` -/

theorem one_lt_pow_prime {m : ℕ} (hm : 0 < m) : 1 < p ^ m :=
  Nat.one_lt_pow hm.ne' (Fact.out : p.Prime).one_lt

theorem not_dvd_pow_sub_one {m : ℕ} (hm : 0 < m) : ¬ p ∣ p ^ m - 1 := by
  intro h
  have h1 : p ∣ p ^ m := dvd_pow_self p hm.ne'
  have h2 := Nat.dvd_sub h1 h
  rw [Nat.sub_sub_self (one_lt_pow_prime (p := p) hm).le] at h2
  exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h2)

/-- A primitive `(p ^ m - 1)`-th root of unity in `ℚ̄_p`. -/
theorem exists_primitiveRoot {m : ℕ} (hm : 0 < m) :
    ∃ ζ : PadicAlgCl p, IsPrimitiveRoot ζ (p ^ m - 1) := by
  have h0 : ((p ^ m - 1 : ℕ) : PadicAlgCl p) ≠ 0 := by
    have : p ^ m - 1 ≠ 0 := by
      have := one_lt_pow_prime (p := p) hm
      omega
    exact_mod_cast this
  have : NeZero ((p ^ m - 1 : ℕ) : PadicAlgCl p) := ⟨h0⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (p ^ m - 1)

/-- `(frob ^ n) x = x ^ (q ^ n)` for the Frobenius of a finite field extension. -/
theorem frobenius_pow_apply (F : Type*) [Field F] [Algebra (ZMod p) F] [Finite F]
    (n : ℕ) (x : F) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F ^ n) x = x ^ (p ^ n) := by
  rw [AlgEquiv.coe_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, FiniteField.frobeniusAlgEquivOfAlgebraic_apply,
      ZMod.card, ← pow_mul, pow_succ]

/-- **Galois conjugates of `ζ` are Frobenius powers.** For `m > 0`, a primitive `(p ^ m - 1)`-th
root of unity `ζ` and any `σ ∈ Gal(ℚ̄_p/ℚ_p)`, `σ ζ = ζ ^ (p ^ n)` for some `n`. The residue action
of `σ` restricts to an automorphism of the finite field `𝔽_p(ζ̄)`, which is a power of the
Frobenius; reduction is injective on the `(p ^ m - 1)`-th roots of unity. -/
theorem exists_apply_eq_pow_pow (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {m : ℕ} (hm : 0 < m)
    {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ m - 1)) : ∃ n : ℕ, σ ζ = ζ ^ (p ^ n) := by
  set N := p ^ m - 1 with hNdef
  have hN0 : N ≠ 0 := by
    have := one_lt_pow_prime (p := p) hm
    omega
  have : NeZero N := ⟨hN0⟩
  have hNp := not_dvd_pow_sub_one (p := p) hm
  have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hN0 hζ.pow_eq_one
  -- `σ ζ` is a power of `ζ`
  have hσN : (σ ζ) ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hσN
  -- the reduction `z` of `ζ`
  let ζA : unitBall p := ⟨ζ, (mem_unitBall).2 hζ1.le⟩
  set z : ResField p := IsLocalRing.residue (unitBall p) ζA with hz
  have hzN : z ^ N = 1 := by
    rw [hz, ← map_pow, ← map_one (IsLocalRing.residue (unitBall p))]
    congr 1
    exact Subtype.ext hζ.pow_eq_one
  have hσz : resAction p σ z = z ^ j := by
    rw [hz, resAction_residue, ← map_pow]
    congr 1
    exact Subtype.ext hj.symm
  -- the finite field `𝔽_p(z)`
  have hint : IsIntegral (ZMod p) z :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hN0) (by rw [hzN]; exact isIntegral_one)
  set F := IntermediateField.adjoin (ZMod p) {z} with hF
  have : FiniteDimensional (ZMod p) F := IntermediateField.adjoin.finiteDimensional hint
  have : Finite F := Module.finite_of_finite (ZMod p)
  have hzF : z ∈ F := IntermediateField.mem_adjoin_simple_self _ z
  have hmapF : ∀ x ∈ F, resAction p σ x ∈ F := by
    have hle : IntermediateField.map (resAction p σ : ResField p →ₐ[ZMod p] ResField p) F ≤ F := by
      rw [hF, IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
        Set.singleton_subset_iff]
      change resAction p σ z ∈ F
      rw [hσz]
      exact pow_mem hzF j
    intro x hx
    exact hle ⟨x, hx, rfl⟩
  -- the restriction to `𝔽_p(z)`, an automorphism of a finite field
  let ψ : F →ₐ[ZMod p] F :=
    { toFun := fun x => ⟨resAction p σ x, hmapF x x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      commutes' := fun r => Subtype.ext ((resAction p σ).commutes r) }
  have hinj : Function.Injective ψ := ψ.toRingHom.injective
  have hbij : Function.Bijective ψ := ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  obtain ⟨n, hn⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) F).2
      (AlgEquiv.ofBijective ψ hbij)
  have h1 := congrArg (fun e : F ≃ₐ[ZMod p] F => (e ⟨z, hzF⟩ : ResField p)) hn
  simp only [frobenius_pow_apply, AlgEquiv.ofBijective_apply] at h1
  -- `h1 : z ^ (p ^ n) = resAction p σ z`
  refine ⟨n, ?_⟩
  have h2 : IsLocalRing.residue (unitBall p) (ballHom σ ζA) =
      IsLocalRing.residue (unitBall p) (ζA ^ (p ^ (n : ℕ))) := by
    rw [← resAction_residue, ← hz, map_pow, ← hz]
    exact h1.symm
  rw [residue_eq_residue_iff] at h2
  change ‖σ ζ - ζ ^ (p ^ (n : ℕ))‖ < 1 at h2
  rw [← hj] at h2 ⊢
  exact eq_of_norm_pow_sub_pow_lt_one hNp hζ h2

/-! ### The exponent `expo : Gal(ℚ̄_p/ℚ_p) → ℤ/m` -/

/-- `p` has order `m` modulo `p ^ m - 1`. -/
theorem orderOf_unitOfCoprime {m : ℕ} (hm : 0 < m)
    (hcop : p.Coprime (p ^ m - 1)) : orderOf (ZMod.unitOfCoprime p hcop) = m := by
  have hp2 := (Fact.out : p.Prime).two_le
  have h1 := one_lt_pow_prime (p := p) hm
  rw [orderOf_eq_iff hm]
  refine ⟨Units.ext ?_, fun k hkm hk0 hpk => ?_⟩
  · rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow,
      ← Nat.sub_add_cancel h1.le, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  · have h2 := congrArg Units.val hpk
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_pow] at h2
    have h2' : ((p ^ k : ℕ) : ZMod (p ^ m - 1)) = ((1 : ℕ) : ZMod (p ^ m - 1)) := by
      rw [Nat.cast_one]
      exact h2
    rw [ZMod.natCast_eq_natCast_iff'] at h2'
    have h3 : p ^ k * p ≤ p ^ m := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) hkm
    have h4 : 2 ≤ p ^ k := le_trans hp2 (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk0)
    have h7 : p ^ k + p ^ k ≤ p ^ m :=
      calc p ^ k + p ^ k = p ^ k * 2 := by ring
        _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hp2
        _ ≤ p ^ m := h3
    have h5 : p ^ k < p ^ m - 1 := by omega
    have h6 : 1 < p ^ m - 1 := by omega
    rw [Nat.mod_eq_of_lt h5, Nat.mod_eq_of_lt h6] at h2'
    omega

/-- `ζ ^ (p ^ a) = ζ ^ (p ^ b)` iff `a ≡ b (mod m)`, for a primitive `(p ^ m - 1)`-th root of
unity `ζ`. -/
theorem pow_pow_eq_pow_pow_iff {m : ℕ} (hm : 0 < m) {ζ : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ (p ^ m - 1)) (a b : ℕ) :
    ζ ^ (p ^ a) = ζ ^ (p ^ b) ↔ a % m = b % m := by
  set N := p ^ m - 1 with hNdef
  have hN0 : 0 < N := by
    have := one_lt_pow_prime (p := p) hm
    omega
  have hcop : p.Coprime N :=
    (Nat.Prime.coprime_iff_not_dvd Fact.out).2 (not_dvd_pow_sub_one (p := p) hm)
  have hord := orderOf_unitOfCoprime (p := p) hm hcop
  have e1 : ζ ^ (p ^ a) = ζ ^ (p ^ b) ↔ p ^ a % N = p ^ b % N := by
    rw [pow_eq_pow_mod (p ^ a) hζ.pow_eq_one, pow_eq_pow_mod (p ^ b) hζ.pow_eq_one]
    exact ⟨fun h => hζ.pow_inj (Nat.mod_lt _ hN0) (Nat.mod_lt _ hN0) h, fun h => by rw [h]⟩
  have e2 : p ^ a % N = p ^ b % N ↔
      ZMod.unitOfCoprime p hcop ^ a = ZMod.unitOfCoprime p hcop ^ b := by
    rw [← ZMod.natCast_eq_natCast_iff', Units.ext_iff, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_pow, Nat.cast_pow]
  rw [e1, e2, pow_eq_pow_iff_modEq, hord]
  rfl

/-- **The exponent of `σ` at level `m`**: the class modulo `m` of any `n` with
`σ ζ = ζ ^ (p ^ n)` (`exists_apply_eq_pow_pow`), for a primitive `(p ^ m - 1)`-th root of unity
`ζ`. It is the exponent of the Frobenius power by which `σ` acts on `𝔽_{p^m}`. -/
def expo {m : ℕ} (hm : 0 < m) {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ m - 1))
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : ZMod m :=
  ((exists_apply_eq_pow_pow σ hm hζ).choose : ZMod m)

theorem expo_eq_iff {m : ℕ} (hm : 0 < m) {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ m - 1))
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (n : ℕ) :
    expo hm hζ σ = n ↔ σ ζ = ζ ^ (p ^ n) := by
  have hspec := (exists_apply_eq_pow_pow σ hm hζ).choose_spec
  rw [expo, ZMod.natCast_eq_natCast_iff', ← pow_pow_eq_pow_pow_iff hm hζ, ← hspec]

theorem apply_eq_pow_pow_expo {m : ℕ} (hm : 0 < m) {ζ : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ (p ^ m - 1)) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    σ ζ = ζ ^ (p ^ (expo hm hζ σ).val) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [← expo_eq_iff hm hζ σ, ZMod.natCast_zmod_val]

theorem expo_mul {m : ℕ} (hm : 0 < m) {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ m - 1))
    (σ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    expo hm hζ (σ * τ) = expo hm hζ σ + expo hm hζ τ := by
  have : NeZero m := ⟨hm.ne'⟩
  have e : expo hm hζ σ + expo hm hζ τ =
      (((expo hm hζ σ).val + (expo hm hζ τ).val : ℕ) : ZMod m) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [e, expo_eq_iff, AlgEquiv.mul_apply, apply_eq_pow_pow_expo hm hζ τ, map_pow,
    apply_eq_pow_pow_expo hm hζ σ, ← pow_mul, ← pow_add]

theorem expo_eq_zero_of_fix {m : ℕ} (hm : 0 < m) {ζ : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ (p ^ m - 1)) {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : σ ζ = ζ) : expo hm hζ σ = 0 := by
  rw [← Nat.cast_zero, expo_eq_iff, pow_zero, pow_one]
  exact hσ

/-- A residually trivial `σ` has exponent `0`. -/
theorem expo_eq_zero_of_residually_trivial {m : ℕ} (hm : 0 < m) {ζ : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ (p ^ m - 1)) {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) : expo hm hζ σ = 0 := by
  have hN0 : p ^ m - 1 ≠ 0 := by
    have := one_lt_pow_prime (p := p) hm
    omega
  have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hN0 hζ.pow_eq_one
  have h1 := hσ ζ hζ1.le
  rw [apply_eq_pow_pow_expo hm hζ σ] at h1
  have h2 : ‖ζ ^ (p ^ (expo hm hζ σ).val) - ζ ^ 1‖ < 1 := by rwa [pow_one]
  have h3 := eq_of_norm_pow_sub_pow_lt_one (not_dvd_pow_sub_one (p := p) hm) hζ h2
  refine expo_eq_zero_of_fix hm hζ ?_
  rw [apply_eq_pow_pow_expo hm hζ σ, h3, pow_one]

/-- A residual Frobenius has exponent `1`. -/
theorem expo_eq_one_of_residual_frobenius {m : ℕ} (hm : 0 < m) {ζ : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ (p ^ m - 1)) {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1) : expo hm hζ σ = 1 := by
  have hN0 : p ^ m - 1 ≠ 0 := by
    have := one_lt_pow_prime (p := p) hm
    omega
  have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hN0 hζ.pow_eq_one
  have h1 := hσ ζ hζ1.le
  rw [apply_eq_pow_pow_expo hm hζ σ] at h1
  have h3 := eq_of_norm_pow_sub_pow_lt_one (not_dvd_pow_sub_one (p := p) hm) hζ h1
  rw [← Nat.cast_one, expo_eq_iff, pow_one, apply_eq_pow_pow_expo hm hζ σ, h3]

/-! ### Unramified characters of finite order -/

/-- **Unramified characters of finite order.** For `u` of finite order in `Mˣ` (`u ^ m = 1`,
`m > 0`), where `M` is a monoid with a topology making multiplication continuous, there is a
continuous homomorphism `χ : Gal(ℚ̄_p/ℚ_p) → Mˣ` that is `1` at every residually trivial `σ` and
equals `u` at every residual Frobenius `σ`: `χ(σ) = u ^ expo(σ)` at level `m`. -/
theorem exists_unramifiedChar_of_pow_eq_one {M : Type*} [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] (u : Mˣ) {m : ℕ} (hm : 0 < m) (hu : u ^ m = 1) :
    ∃ χ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* Mˣ, Continuous χ ∧
      (∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
        (∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) → χ σ = 1) ∧
      ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
        (∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1) → χ σ = u := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot (p := p) hm
  have : NeZero m := ⟨hm.ne'⟩
  let χ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* Mˣ :=
    MonoidHom.mk' (fun σ => u ^ (expo hm hζ σ).val) fun σ τ => by
      rw [expo_mul, ZMod.val_add, ← pow_eq_pow_mod _ hu, pow_add]
  have hχ : ∀ σ, χ σ = u ^ (expo hm hζ σ).val := fun σ => rfl
  refine ⟨χ, continuous_of_forall_fix χ ζ fun σ hσ => ?_, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · rw [hχ, expo_eq_zero_of_fix hm hζ hσ, ZMod.val_zero, pow_zero]
  · rw [hχ, expo_eq_zero_of_residually_trivial hm hζ hσ, ZMod.val_zero, pow_zero]
  · rw [hχ, expo_eq_one_of_residual_frobenius hm hζ hσ, ZMod.val_one_eq_one_mod,
      ← pow_eq_pow_mod _ hu, pow_one]

end ZInQ.Manuscript.PoleS12.HRankTwist.UnramChar

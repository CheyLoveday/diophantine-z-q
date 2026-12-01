import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StartShapeCounts

/-!
# The local Kummer count from the structure of `E(K)` over a `p`-adic field

Manuscript `diophantine_zq.tex`, the local count of Lemma `ex:limits-residual-bound`
(tex 4551–4556): `#E(K_w)/2E(K_w) = 2^{2+d_w}` with `d_w = [K_w : ℚ₂]` for `w ∣ 2` and `d_w = 0`
otherwise (Mattuck).

* `SilvermanVII_6_3` (a proposition, the printed leaf; UNREAD): for a finite extension `K/ℚ_p` and an
  elliptic curve `E/K`, `E(K)` has a subgroup of finite index isomorphic to `(𝒪_K, +)`, where `𝒪_K` is
  the integral closure of `ℤ_p` in `K`.
* `index_dbl_of_finiteIndex` (PROVED): for a subgroup `H` of finite index of an abelian group `A`
  with no `2`-torsion, `#A/2A = #A[2] · #H/2H` (index bookkeeping for multiplication by `2`).
* `index_dbl_pi`, `index_dbl_padicInt_two`, `index_dbl_padicInt_odd` (PROVED): `#(ℤ_p^d)/2 = 2^d` for
  `p = 2` and `= 1` for `p` odd (`2` is a unit of `ℤ_p`: the subgroup is uniquely `2`-divisible).
* `index_dbl_integralClosure` (PROVED): `𝒪_K` is free of rank `[K : ℚ_p]` over `ℤ_p`, so
  `#𝒪_K/2𝒪_K = #(ℤ_p/2)^{[K : ℚ_p]}`.
* **`index_dbl_of_silverman`** (PROVED from the leaf): `#E(K)/2E(K) = #E(K)[2] · #(ℤ_p/2)^{[K : ℚ_p]}`;
  **`index_dbl_of_silverman_two`** and **`index_dbl_of_silverman_odd`** give `#E[2] · 2^{[K : ℚ₂]}` and
  `#E[2]`.

Kinds: one named printed proposition (UNREAD), definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount

/-- `2A`, the doubles of an abelian group (the same subgroup as the package's `dbl`).
Kind: definition. -/
abbrev dblA (A : Type*) [AddCommGroup A] : AddSubgroup A := (nsmulAddMonoidHom (α := A) 2).range

/-- `A[2]`, the `2`-torsion of an abelian group. Kind: definition. -/
abbrev torsTwo (A : Type*) [AddCommGroup A] : AddSubgroup A := (nsmulAddMonoidHom (α := A) 2).ker

/-! ### The printed leaf -/

/-- **Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Proposition VII.6.3** (printed form):
let `K/ℚ_p` be a finite extension and `E/K` an elliptic curve; then `E(K)` contains a subgroup of
finite index isomorphic to `(𝒪_K, +)`. Here `𝒪_K` is the integral closure of `ℤ_p` in `K`, with `ℤ_p`
acting through `ℚ_p`.
Status: UNREAD (stated from the standard citation; no copy of the text was read for this file).
Kind: definition (a proposition; a named hypothesis, not an axiom). -/
def SilvermanVII_6_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [DecidableEq K] [Algebra ℚ_[p] K]
    [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ H : AddSubgroup E.toAffine.Point, H.FiniteIndex ∧ Nonempty (H ≃+ integralClosure ℤ_[p] K)

/-! ### Multiplication by two on a group with a subgroup of finite index -/

section Index

variable {A : Type*} [AddCommGroup A]

/-- **`#A/2A = #A[2] · #H/2H`** for a subgroup `H` of finite index without `2`-torsion. Kind: PROVED. -/
theorem index_dbl_of_finiteIndex (H : AddSubgroup A) (hH : H.index ≠ 0)
    (h2 : ∀ h ∈ H, 2 • h = 0 → h = 0) :
    (dblA A).index = Nat.card (torsTwo A) * (dblA H).index := by
  set φ := nsmulAddMonoidHom (α := A) 2 with hφ
  have h1 : (H.map φ).relIndex φ.range * φ.range.index = (H.map φ).index :=
    AddSubgroup.relIndex_mul_index (AddSubgroup.map_le_range φ H)
  have h2' : (H.map φ).relIndex φ.range = (H ⊔ φ.ker).index := by
    rw [← AddSubgroup.comap_map_eq, AddSubgroup.index_comap]
  have h3 : H.relIndex (H ⊔ φ.ker) * (H ⊔ φ.ker).index = H.index :=
    AddSubgroup.relIndex_mul_index le_sup_left
  have h4 : H.relIndex (H ⊔ φ.ker) = Nat.card φ.ker := by
    rw [sup_comm, AddSubgroup.relIndex_sup_right]
    unfold AddSubgroup.relIndex
    rw [AddSubgroup.addSubgroupOf_eq_bot.2, AddSubgroup.index_bot]
    rw [AddSubgroup.disjoint_def]
    intro x hx hk
    exact h2 x hx hk
  have hle : H.map φ ≤ H := by
    rintro _ ⟨y, hy, rfl⟩
    exact H.nsmul_mem hy 2
  have h5 : (H.map φ).relIndex H * H.index = (H.map φ).index :=
    AddSubgroup.relIndex_mul_index hle
  have h6 : (H.map φ).relIndex H = (dblA H).index := by
    unfold AddSubgroup.relIndex
    congr 1
    ext x
    rw [AddSubgroup.mem_addSubgroupOf]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.2, rfl⟩
  rw [h2'] at h1
  rw [h4] at h3
  rw [h6] at h5
  have hr : (H ⊔ φ.ker).index ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h3
    exact hH h3.symm
  change φ.range.index = _
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr)
  calc (H ⊔ φ.ker).index * φ.range.index = (H.map φ).index := h1
    _ = (dblA H).index * H.index := h5.symm
    _ = (H ⊔ φ.ker).index * (Nat.card φ.ker * (dblA H).index) := by rw [← h3]; ring

/-- `#A/2A` is invariant under isomorphism. Kind: PROVED. -/
theorem index_dblA_congr {B : Type*} [AddCommGroup B] (e : A ≃+ B) :
    (dblA A).index = (dblA B).index := by
  unfold AddSubgroup.index
  refine Nat.card_congr (QuotientAddGroup.congr (dblA A) (dblA B) e ?_).toEquiv
  ext y
  constructor
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    exact ⟨e z, by simp⟩
  · rintro ⟨w, rfl⟩
    exact ⟨2 • e.symm w, ⟨e.symm w, rfl⟩, by simp⟩

/-- **`#(R^ι)/2 = (#R/2R)^{#ι}`**. Kind: PROVED. -/
theorem index_dbl_pi (ι : Type*) [Finite ι] (R : Type*) [AddCommGroup R] :
    (dblA (ι → R)).index = (dblA R).index ^ Nat.card ι := by
  let f : (ι → R) →+ (ι → R ⧸ dblA R) := AddMonoidHom.compLeft (QuotientAddGroup.mk' (dblA R)) ι
  have hs : Function.Surjective f := by
    intro g
    refine ⟨fun i => (QuotientAddGroup.mk_surjective (g i)).choose, ?_⟩
    funext i
    exact (QuotientAddGroup.mk_surjective (g i)).choose_spec
  have hk : f.ker = dblA (ι → R) := by
    ext x
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro hx
      have hx' : ∀ i, x i ∈ dblA R := fun i => by
        have := congrFun hx i
        exact (QuotientAddGroup.eq_zero_iff (x i)).1 this
      choose y hy using hx'
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩
      funext i
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨y i, rfl⟩
  unfold AddSubgroup.index
  rw [← hk, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hs).toEquiv,
    Nat.card_fun]

end Index

/-! ### `ℤ_p / 2ℤ_p` -/

section Padic

/-- **`#ℤ₂/2ℤ₂ = 2`**: the doubles are the kernel of `ℤ₂ → ℤ/2`. Kind: PROVED. -/
theorem index_dbl_padicInt_two : (dblA ℤ_[2]).index = 2 := by
  have hk : (RingHom.ker (PadicInt.toZMod (p := 2))).toAddSubgroup = dblA ℤ_[2] := by
    ext x
    change x ∈ RingHom.ker PadicInt.toZMod ↔ _
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, by rw [nsmulAddMonoidHom_apply, two_nsmul, mul_comm, Nat.cast_ofNat, two_mul]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, by rw [nsmulAddMonoidHom_apply, two_nsmul, mul_comm, Nat.cast_ofNat, two_mul]⟩
  have hs : Function.Surjective (PadicInt.toZMod (p := 2)).toAddMonoidHom := by
    intro z
    refine ⟨(z.val : ℤ_[2]), ?_⟩
    change PadicInt.toZMod (z.val : ℤ_[2]) = z
    rw [map_natCast, ZMod.natCast_zmod_val]
  unfold AddSubgroup.index
  rw [← hk]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hs).toEquiv).trans
    (Nat.card_zmod 2)

/-- **`2ℤ_p = ℤ_p` for `p` odd**: `2` is a unit of `ℤ_p`. Kind: PROVED. -/
theorem isUnit_two_padicInt {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => ?_)
  have h : ‖((2 : ℤ) : ℤ_[p])‖ < 1 := by rw [Int.cast_ofNat]; exact hlt
  rw [PadicInt.norm_int_lt_one_iff_dvd] at h
  have h' : p ∣ 2 := by exact_mod_cast h
  rcases (Nat.dvd_prime Nat.prime_two).1 h' with h1 | h1
  · exact (Fact.out : p.Prime).one_lt.ne' h1
  · exact hp h1

/-- **`#ℤ_p/2ℤ_p = 1` for `p` odd** (`ℤ_p` is uniquely `2`-divisible). Kind: PROVED. -/
theorem index_dbl_padicInt_odd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (dblA ℤ_[p]).index = 1 := by
  rw [AddSubgroup.index_eq_one, eq_top_iff]
  intro x _
  obtain ⟨u, hu⟩ := isUnit_two_padicInt hp
  refine ⟨(↑u⁻¹ : ℤ_[p]) * x, ?_⟩
  rw [nsmulAddMonoidHom_apply, two_nsmul, ← two_mul, ← mul_assoc, ← hu, Units.mul_inv, one_mul]

end Padic

/-! ### The ring of integers of a `p`-adic field -/

section Integers

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] ℚ_[p] K]

/-- `ℤ_p → K` is injective. Kind: PROVED. -/
theorem algebraMap_padicInt_injective : Function.Injective (algebraMap ℤ_[p] K) := by
  rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] K]
  exact (algebraMap ℚ_[p] K).injective.comp (IsFractionRing.injective ℤ_[p] ℚ_[p])

/-- `K` is torsion-free over `ℤ_p`. Kind: PROVED. -/
theorem isTorsionFree_padicInt : Module.IsTorsionFree ℤ_[p] K := by
  refine ⟨fun r hr x y hxy => ?_⟩
  have hr0 : algebraMap ℤ_[p] K r ≠ 0 := by
    intro h0
    rw [← map_zero (algebraMap ℤ_[p] K)] at h0
    have := algebraMap_padicInt_injective p K h0
    subst this
    exact not_isRegular_zero hr
  simp only [Algebra.smul_def] at hxy
  exact mul_left_cancel₀ hr0 hxy

/-- **`𝒪_K` is free of rank `[K : ℚ_p]` over `ℤ_p`** (`ℤ_p` is a PID, `K/ℚ_p` separable): a basis.
Kind: PROVED. -/
theorem exists_basis_integralClosure [FiniteDimensional ℚ_[p] K] :
    Nonempty (Module.Basis (Fin (Module.finrank ℚ_[p] K)) ℤ_[p] (integralClosure ℤ_[p] K)) := by
  have := isTorsionFree_padicInt p K
  have : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  have : Algebra.IsSeparable ℚ_[p] K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Module.Free ℤ_[p] (integralClosure ℤ_[p] K) :=
    IsIntegralClosure.module_free ℤ_[p] ℚ_[p] K (integralClosure ℤ_[p] K)
  have : Module.Finite ℤ_[p] (integralClosure ℤ_[p] K) :=
    IsIntegralClosure.finite ℤ_[p] ℚ_[p] K (integralClosure ℤ_[p] K)
  have hr : Module.finrank ℤ_[p] (integralClosure ℤ_[p] K) = Module.finrank ℚ_[p] K :=
    IsIntegralClosure.rank ℤ_[p] ℚ_[p] K (integralClosure ℤ_[p] K)
  exact ⟨(Module.finBasis ℤ_[p] (integralClosure ℤ_[p] K)).reindex (finCongr hr)⟩

/-- **`#𝒪_K/2𝒪_K = #(ℤ_p/2)^{[K : ℚ_p]}`**. Kind: PROVED. -/
theorem index_dbl_integralClosure [FiniteDimensional ℚ_[p] K] :
    (dblA (integralClosure ℤ_[p] K)).index = (dblA ℤ_[p]).index ^ Module.finrank ℚ_[p] K := by
  obtain ⟨b⟩ := exists_basis_integralClosure p K
  rw [index_dblA_congr b.equivFun.toAddEquiv, index_dbl_pi, Nat.card_eq_fintype_card,
    Fintype.card_fin]

omit [IsScalarTower ℤ_[p] ℚ_[p] K] in
/-- `𝒪_K` has no `2`-torsion. Kind: PROVED. -/
theorem integralClosure_two_nsmul_eq_zero (x : integralClosure ℤ_[p] K) (hx : 2 • x = 0) :
    x = 0 := by
  have : CharZero K := RingHom.charZero_iff (algebraMap ℚ_[p] K).injective |>.1 inferInstance
  have h : (2 : K) * (x : K) = 0 := by
    have h' := congrArg Subtype.val hx
    simpa [two_nsmul, two_mul] using h'
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h two_ne_zero
  · exact Subtype.ext h

end Integers

/-! ### The local count -/

section Count

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [DecidableEq K] [Algebra ℚ_[p] K]
  [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

/-- **`#E(K)/2E(K) = #E(K)[2] · #(ℤ_p/2)^{[K : ℚ_p]}`** from the printed leaf: the subgroup of finite
index `H ≅ 𝒪_K` has no `2`-torsion and `#H/2H = #𝒪_K/2𝒪_K`. Kind: PROVED from `SilvermanVII_6_3`. -/
theorem index_dbl_of_silverman (hS : SilvermanVII_6_3) (E : WeierstrassCurve K) [E.IsElliptic] :
    (dblA E.toAffine.Point).index =
      Nat.card (torsTwo E.toAffine.Point) * (dblA ℤ_[p]).index ^ Module.finrank ℚ_[p] K := by
  obtain ⟨H, hH, ⟨e⟩⟩ := hS p K E
  rw [index_dbl_of_finiteIndex H hH.index_ne_zero, index_dblA_congr e,
    index_dbl_integralClosure]
  intro h hh h2
  have : e ⟨h, hh⟩ = 0 := integralClosure_two_nsmul_eq_zero p K _ (by
    rw [← map_nsmul]
    have : (2 • (⟨h, hh⟩ : H)) = 0 := Subtype.ext h2
    rw [this, map_zero])
  have := congrArg Subtype.val (e.injective (this.trans (map_zero e).symm))
  exact this

/-- **At `p = 2`: `#E(K)/2E(K) = #E(K)[2] · 2^{[K : ℚ₂]}`**. Kind: PROVED from `SilvermanVII_6_3`. -/
theorem index_dbl_of_silverman_two {K : Type} [Field K] [DecidableEq K] [Algebra ℚ_[2] K]
    [Algebra ℤ_[2] K] [IsScalarTower ℤ_[2] ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
    (hS : SilvermanVII_6_3) (E : WeierstrassCurve K) [E.IsElliptic] :
    (dblA E.toAffine.Point).index =
      Nat.card (torsTwo E.toAffine.Point) * 2 ^ Module.finrank ℚ_[2] K := by
  rw [index_dbl_of_silverman (p := 2) hS E, index_dbl_padicInt_two]

/-- **At odd `p`: `#E(K)/2E(K) = #E(K)[2]`** (the subgroup `≅ 𝒪_K` is uniquely `2`-divisible).
Kind: PROVED from `SilvermanVII_6_3`. -/
theorem index_dbl_of_silverman_odd (hp : p ≠ 2) (hS : SilvermanVII_6_3) (E : WeierstrassCurve K)
    [E.IsElliptic] :
    (dblA E.toAffine.Point).index = Nat.card (torsTwo E.toAffine.Point) := by
  rw [index_dbl_of_silverman (p := p) hS E, index_dbl_padicInt_odd hp, one_pow, mul_one]

end Count

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount

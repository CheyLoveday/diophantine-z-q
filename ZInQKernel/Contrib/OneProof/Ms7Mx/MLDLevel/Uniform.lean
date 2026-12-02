import ZInQKernel.Contrib.OneProof.Ms7E5.LocalDualitySign
import ZInQKernel.Contrib.OneProof.Ms7Mx.MLDLevel.Level

/-!
# Local duality: the sign of Milne's Remark I.3.5 is uniform in the level

Milne, *Arithmetic Duality Theorems*, 2nd ed., I.3.4 with Remark I.3.5 (p. 44): the local
pairings agree with the cup-product pairings "up to sign". A level-wise statement gives, at each
level `n`, an integer `k_n` prime to `n` (for instance a sign `ε_n = ±1`) with
`⟨κ_n p, y⟩_n = k_n • D(p, π_n y)`. The cup-product pairings are compatible across levels
(`localTatePairing_incl`, `Level.lean`), so the `k_n` agree on the `n`-torsion of
`C = H¹(F, B)`; they define one automorphism `τ` of `C` (`τ c = k_N • c` for any `N` killing
`c`), and `D(·, τ ·)` is again perfect duality data. So the level-wise units are absorbed: the
compatibility holds with one pairing and the sign `1` at every level.

* `dualityData_torsion` (PROVED): `C` is torsion.
* `twistData` (definition, PROVED fields): `D(·, τ ·)` for an automorphism `τ` of `C`.
* `levelAut` (definition), `levelAut_apply_of_nsmul` (PROVED): the automorphism `τ` of a torsion
  group from compatible level-wise units.
* `levelwise_compat` (PROVED): the level-wise units are compatible.
* **`upToSign_of_levelwise`** (PROVED): `MilneCompatiblePairingsUpToSign B` from a level-wise
  form.
* `MilneLocalDualityPrintLevelwise`, `MilneLocalDualityPrintLevelwiseSign` (definitions, the
  printed statement with a unit, resp. a sign, at each level) and
  **`milneLocalDualityPrintUpToSign_of_levelwiseSign`**,
  `milneLocalDualityPrintUpToSign_of_levelwise`, `milneLocalDualityPrint_of_levelwise` (PROVED):
  the uniform up-to-sign form and the tree's exact form follow.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel

open ZInQ.Contrib.RC53Assist.DerivedKummer

section Twist

variable {P C : Type*} [AddCommGroup P] [AddCommGroup C]

/-- **`C` is torsion** when it carries perfect duality data: the character `D(·, c)` has finite
order, and the pairing is nondegenerate on `C`. PROVED. -/
theorem dualityData_torsion (D : TateDualityData P C) (c : C) :
    ∃ n : ℕ, 0 < n ∧ n • c = 0 := by
  obtain ⟨n, hn, h⟩ := D.finite_right c
  refine ⟨n, hn, D.nondegenerate_right _ fun p => ?_⟩
  rw [map_nsmul]
  exact h p

/-- Precomposition with an automorphism of `C`, on characters of `C`. -/
def precompEquiv (τ : C ≃+ C) : (C →+ RationalCircle) ≃ (C →+ RationalCircle) where
  toFun χ := χ.comp τ.toAddMonoidHom
  invFun χ := χ.comp τ.symm.toAddMonoidHom
  left_inv χ := by ext c; simp
  right_inv χ := by ext c; simp

/-- **Twisting perfect duality data by an automorphism `τ` of `C`**: `(p, c) ↦ D(p, τ c)`.
Kind: definition (PROVED fields). -/
def twistData (D : TateDualityData P C) (τ : C ≃+ C) : TateDualityData P C where
  pairing := (D.pairing.flip.comp τ.toAddMonoidHom).flip
  perfect_left := by
    have h : ⇑(D.pairing.flip.comp τ.toAddMonoidHom).flip = precompEquiv τ ∘ ⇑D.pairing := by
      funext p
      ext c
      rfl
    rw [h]
    exact (precompEquiv τ).bijective.comp D.perfect_left
  finite_right c := D.finite_right (τ c)
  perfect_right := by
    have h : ⇑((D.pairing.flip.comp τ.toAddMonoidHom).flip.flip.codRestrict (finiteCharacters P)
        fun c => D.finite_right (τ c)) =
        ⇑(D.pairing.flip.codRestrict (finiteCharacters P) D.finite_right) ∘ ⇑τ := by
      funext c
      rfl
    rw [h]
    exact D.perfect_right.comp τ.bijective

theorem twistData_pairing (D : TateDualityData P C) (τ : C ≃+ C) (p : P) (c : C) :
    (twistData D τ).pairing p c = D.pairing p (τ c) :=
  rfl

end Twist

section LevelAut

variable {C : Type*} [AddCommGroup C] (k : ℕ → ℤ)

/-- The level-wise unit at the order of `c`, applied to `c`. Definition. -/
def levelFun (c : C) : C :=
  k (addOrderOf c) • c

variable {k}
variable (hcompat : ∀ n N : ℕ, 0 < n → 0 < N → n ∣ N → ∀ c : C, n • c = 0 → k N • c = k n • c)
  (htors : ∀ c : C, ∃ n : ℕ, 0 < n ∧ n • c = 0)

include hcompat htors in
/-- **`τ c = k_N • c` for every `N > 0` killing `c`.** PROVED. -/
theorem levelFun_eq_of_nsmul (c : C) {N : ℕ} (hN : 0 < N) (hc : N • c = 0) :
    levelFun k c = k N • c := by
  have hfin : IsOfFinAddOrder c := by
    obtain ⟨n, hn, h⟩ := htors c
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, h⟩
  have ho : 0 < addOrderOf c := hfin.addOrderOf_pos
  have hdvd : addOrderOf c ∣ N := addOrderOf_dvd_of_nsmul_eq_zero hc
  exact (hcompat _ _ ho hN hdvd c (addOrderOf_nsmul_eq_zero c)).symm

include hcompat htors in
/-- The level-wise map is additive. PROVED. -/
theorem levelFun_add (c c' : C) : levelFun k (c + c') = levelFun k c + levelFun k c' := by
  obtain ⟨n, hn, hc⟩ := htors c
  obtain ⟨n', hn', hc'⟩ := htors c'
  have hN : 0 < n * n' := Nat.mul_pos hn hn'
  have h1 : (n * n') • c = 0 := by rw [mul_comm, mul_nsmul', hc, smul_zero]
  have h2 : (n * n') • c' = 0 := by rw [mul_nsmul', hc', smul_zero]
  have h3 : (n * n') • (c + c') = 0 := by rw [smul_add, h1, h2, add_zero]
  rw [levelFun_eq_of_nsmul hcompat htors _ hN h3, levelFun_eq_of_nsmul hcompat htors _ hN h1,
    levelFun_eq_of_nsmul hcompat htors _ hN h2, smul_add]

variable (hk : ∀ n : ℕ, 0 < n → IsCoprime (k n) (n : ℤ))

include hcompat htors hk in
/-- The level-wise map is bijective (each `k_n` is a unit modulo `n`). PROVED. -/
theorem levelFun_bijective : Function.Bijective (levelFun k : C → C) := by
  constructor
  · intro c c' h
    obtain ⟨n, hn, hc⟩ := htors c
    obtain ⟨n', hn', hc'⟩ := htors c'
    have hN : 0 < n * n' := Nat.mul_pos hn hn'
    have h1 : (n * n') • c = 0 := by rw [mul_comm, mul_nsmul', hc, smul_zero]
    have h2 : (n * n') • c' = 0 := by rw [mul_nsmul', hc', smul_zero]
    rw [levelFun_eq_of_nsmul hcompat htors _ hN h1,
      levelFun_eq_of_nsmul hcompat htors _ hN h2] at h
    obtain ⟨a, b, hab⟩ := hk _ hN
    have h3 : ((n * n' : ℕ) : ℤ) • (c - c') = 0 := by
      rw [natCast_zsmul, smul_sub, h1, h2, sub_zero]
    have h4 : k (n * n') • (c - c') = 0 := by rw [smul_sub, h, sub_self]
    have h5 : c - c' = (a * k (n * n') + b * ((n * n' : ℕ) : ℤ)) • (c - c') := by
      rw [hab, one_smul]
    rw [add_smul, mul_smul, mul_smul, h4, h3, smul_zero, smul_zero, add_zero] at h5
    exact sub_eq_zero.mp h5
  · intro c
    obtain ⟨n, hn, hc⟩ := htors c
    obtain ⟨a, b, hab⟩ := hk n hn
    have hac : n • (a • c) = 0 := by rw [smul_comm, hc, smul_zero]
    refine ⟨a • c, ?_⟩
    rw [levelFun_eq_of_nsmul hcompat htors _ hn hac, smul_smul, mul_comm,
      show a * k n = 1 - b * (n : ℤ) by rw [← hab]; ring, sub_smul, one_smul, mul_smul,
      natCast_zsmul, hc, smul_zero, sub_zero]

/-- **The automorphism `τ` of `C` from compatible level-wise units**: `τ c = k_N • c` for any
`N > 0` killing `c`. Kind: definition. -/
def levelAut : C ≃+ C :=
  AddEquiv.ofBijective
    ({ toFun := levelFun k
       map_zero' := smul_zero _
       map_add' := levelFun_add hcompat htors } : C →+ C)
    (levelFun_bijective hcompat htors hk)

include hcompat htors hk in
theorem levelAut_apply_of_nsmul (c : C) {N : ℕ} (hN : 0 < N) (hc : N • c = 0) :
    levelAut hcompat htors hk c = k N • c :=
  levelFun_eq_of_nsmul hcompat htors c hN hc

end LevelAut

/-! ### Elliptic curves over local fields -/

section Elliptic

open TauCeti TauCeti.ContCohomology ZInQ.Contrib.CloudB3RC53.Duality
  ZInQ.Contrib.OneProof.Ms7E5.Duality

variable {F : Type} [Field F] [DecidableEq F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (B : WeierstrassCurve F) [B.IsElliptic]

omit [DecidableEq F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every positive level is invertible in characteristic zero. PROVED. -/
theorem isUnit_natCast_of_pos {n : ℕ} (hn : 0 < n) : IsUnit (n : F) :=
  (Nat.cast_ne_zero.mpr hn.ne').isUnit

/-- **Compatible level-wise units**: if `⟨κ_n p, y⟩_n = k_n • D(p, π_n y)` at every level, then
`k_N • c = k_n • c` on the `n`-torsion of `C` for `n ∣ N` (from `localTatePairing_incl` and the
nondegeneracy of `D`). PROVED. -/
theorem levelwise_compat
    (D : TateDualityData B.toAffine.Point (H1 (AbsoluteGaloisGroup F) B.PointCoeff)) (k : ℕ → ℤ)
    (hD : ∀ (n : ℕ) (hn : IsUnit (n : F)) (p : B.toAffine.Point)
      (y : H1 (AbsoluteGaloisGroup F) (B.TorsionCoeff n)),
      localTatePairing B n hn (B.kummerMap n hn p) y = k n • D.pairing p (kummerProj B n y))
    (n N : ℕ) (hn0 : 0 < n) (hN0 : 0 < N) (hdvd : n ∣ N)
    (c : H1 (AbsoluteGaloisGroup F) B.PointCoeff) (hc : n • c = 0) : k N • c = k n • c := by
  obtain ⟨m, rfl⟩ := hdvd
  have hn : IsUnit (n : F) := isUnit_natCast_of_pos hn0
  have hnm : IsUnit ((n * m : ℕ) : F) := isUnit_natCast_of_pos hN0
  obtain ⟨y, hy⟩ := B.torsionCoeffInclH1_surjective n hn
    ⟨c, AddSubgroup.torsionBy.nsmul_iff.mpr hc⟩
  have hyc : kummerProj B n y = c := congrArg Subtype.val hy
  rw [← sub_eq_zero, ← sub_smul]
  refine D.nondegenerate_right _ fun p => ?_
  have h1 := localTatePairing_incl B n m hn hnm p y
  rw [hD (n * m) hnm, hD n hn, kummerProj_incl, hyc] at h1
  rw [map_zsmul, sub_smul, h1, sub_self]

/-- **Milne's compatible pairings, up to a uniform sign, from a level-wise form**: a perfect pairing
`D` and, at each level `n`, an integer `k_n` prime to `n` with `⟨κ_n p, y⟩_n = k_n • D(p, π_n y)`
give one perfect pairing (`D` twisted by `levelAut`) with the sign `1` at every level. PROVED. -/
theorem upToSign_of_levelwise
    (D : TateDualityData B.toAffine.Point (H1 (AbsoluteGaloisGroup F) B.PointCoeff))
    (h : ∀ (n : ℕ) (hn : IsUnit (n : F)), ∃ k : ℤ, IsCoprime k (n : ℤ) ∧
      ∀ (p : B.toAffine.Point) (y : H1 (AbsoluteGaloisGroup F) (B.TorsionCoeff n)),
        localTatePairing B n hn (B.kummerMap n hn p) y = k • D.pairing p (kummerProj B n y)) :
    MilneCompatiblePairingsUpToSign B := by
  classical
  let k : ℕ → ℤ := fun n => if hn : IsUnit (n : F) then (h n hn).choose else 1
  have hkD : ∀ (n : ℕ) (hn : IsUnit (n : F)) (p : B.toAffine.Point)
      (y : H1 (AbsoluteGaloisGroup F) (B.TorsionCoeff n)),
      localTatePairing B n hn (B.kummerMap n hn p) y = k n • D.pairing p (kummerProj B n y) := by
    intro n hn p y
    simp only [k, hn, ↓reduceDIte]
    exact (h n hn).choose_spec.2 p y
  have hk : ∀ n : ℕ, 0 < n → IsCoprime (k n) (n : ℤ) := by
    intro n hn0
    have hn : IsUnit (n : F) := isUnit_natCast_of_pos hn0
    simp only [k, hn, ↓reduceDIte]
    exact (h n hn).choose_spec.1
  have hcompat := levelwise_compat B D k hkD
  have htors := dualityData_torsion D
  refine ⟨twistData D (levelAut hcompat htors hk), 1, Or.inl rfl, fun n hn p y => ?_⟩
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · simp at hn
    · exact h0
  have hc : n • kummerProj B n y = 0 :=
    AddSubgroup.torsionBy.nsmul_iff.mp (B.torsionCoeffInclH1 n y).2
  rw [one_smul, twistData_pairing, hkD n hn p y,
    levelAut_apply_of_nsmul hcompat htors hk _ hn0 hc, map_zsmul]

end Elliptic

/-! ### The printed statements -/

section Print

open TauCeti TauCeti.ContCohomology ZInQ.Contrib.CloudB3RC53.Duality
  ZInQ.Contrib.OneProof.Ms7E5.Duality

/-- **Milne's local duality in a level-wise form** (Milne, ADT, 2nd ed., I.3.4 with Remark I.3.5,
p. 44): a perfect pairing `D : B(F) × H¹(F, B) → ℚ/ℤ` and, at each level `n`, an integer `k_n`
prime to `n` with `⟨κ_n p, y⟩_n = k_n • D(p, π_n y)`. Kind: definition (a proposition). -/
def MilneLocalDualityPrintLevelwise : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (B : WeierstrassCurve F) [B.IsElliptic],
    ∃ D : TateDualityData B.toAffine.Point (H1 (AbsoluteGaloisGroup F) B.PointCoeff),
      ∀ (n : ℕ) (hn : IsUnit (n : F)), ∃ k : ℤ, IsCoprime k (n : ℤ) ∧
        ∀ (p : B.toAffine.Point) (y : H1 (AbsoluteGaloisGroup F) (B.TorsionCoeff n)),
          localTatePairing B n hn (B.kummerMap n hn p) y = k • D.pairing p (kummerProj B n y)

/-- **Milne's local duality with a sign at each level** (Remark I.3.5, "up to sign", the sign
`ε_n = ±1` allowed to depend on `n`). Kind: definition (a proposition). -/
def MilneLocalDualityPrintLevelwiseSign : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (B : WeierstrassCurve F) [B.IsElliptic],
    ∃ D : TateDualityData B.toAffine.Point (H1 (AbsoluteGaloisGroup F) B.PointCoeff),
      ∀ (n : ℕ) (hn : IsUnit (n : F)), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ (p : B.toAffine.Point) (y : H1 (AbsoluteGaloisGroup F) (B.TorsionCoeff n)),
          localTatePairing B n hn (B.kummerMap n hn p) y = ε • D.pairing p (kummerProj B n y)

/-- **The uniform up-to-sign form from the level-wise form.** PROVED. -/
theorem milneLocalDualityPrintUpToSign_of_levelwise (h : MilneLocalDualityPrintLevelwise) :
    MilneLocalDualityPrintUpToSign := fun F _ _ _ _ _ _ B _ =>
  (h F B).elim fun D hD => upToSign_of_levelwise B D hD

/-- **The level-wise form from signs at each level.** PROVED. -/
theorem milneLocalDualityPrintLevelwise_of_sign (h : MilneLocalDualityPrintLevelwiseSign) :
    MilneLocalDualityPrintLevelwise := fun F _ _ _ _ _ _ B _ =>
  (h F B).elim fun D hD => ⟨D, fun n hn => by
    obtain ⟨ε, hε, hD'⟩ := hD n hn
    refine ⟨ε, ?_, hD'⟩
    rcases hε with rfl | rfl
    · exact isCoprime_one_left
    · exact isCoprime_one_left.neg_left⟩

/-- **The uniform up-to-sign form from signs at each level** (the sign of Remark I.3.5 is uniform
in `n`). PROVED. -/
theorem milneLocalDualityPrintUpToSign_of_levelwiseSign (h : MilneLocalDualityPrintLevelwiseSign) :
    MilneLocalDualityPrintUpToSign :=
  milneLocalDualityPrintUpToSign_of_levelwise (milneLocalDualityPrintLevelwise_of_sign h)

/-- **The tree's exact form from the level-wise form.** PROVED. -/
theorem milneLocalDualityPrint_of_levelwise (h : MilneLocalDualityPrintLevelwise) :
    MilneLocalDualityPrint :=
  milneLocalDualityPrint_of_upToSign (milneLocalDualityPrintUpToSign_of_levelwise h)

end Print

end ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel

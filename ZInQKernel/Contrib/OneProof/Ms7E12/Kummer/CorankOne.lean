import ZInQKernel.Contrib.OneProof.RC.Wiring.SignedCalibrationLeaf
import ZInQKernel.Contrib.RC53Assist.DiskOrders.DegreeZero
import ZInQKernel.Contrib.OneProof.Ms7E12.Kummer.Prufer
import ZInQKernel.Contrib.OneProof.Ms7E12.Kummer.FGRankOne

/-!
# The Kummer sequence in rank one: `corank_{ℤ₂} Sel_{2^∞}(A/ℚ) = 1`

Manuscript `lem:forward-rank` (tex 1098–1104: "the ordinary Kummer sequence
`0 → A(ℚ) ⊗ ℚ₂/ℤ₂ → Sel_{2^∞}(A/ℚ) → Ш(A/ℚ)[2^∞] → 0` gives the corank assertion") and the shape
of the compact Kummer complex (tex 4007–4021). The rank-one statement `KummerCorankOneGlue` is
PROVED here from the Mordell–Weil theorem over `ℚ` (the print `MordellWeilNumberFieldPrint`,
already a field of the leaves of Theorem 5.3), for every elliptic curve over `ℚ`.

**Proof.** Let `A(ℚ)` be finitely generated of rank one, with a generator `P` modulo torsion
(`exists_generator_of_fg_rank_one`). Call a point `Q ∈ A(ℚˢ)` *divisible-rational* if some `2^n Q`
is rational (`divSub`). For such `Q` the map `σ ↦ σQ − Q` is a continuous cocycle with values in
`A[2^∞]`, whose image in `H¹(G_ℚ, A(ℚˢ))` is a coboundary; so its class `kum Q` lies in
`Sel_{2^∞}` and in the kernel `K` of `Sel_{2^∞} → Ш`.

* Every class of `K` is some `kum Q` (`exists_kum_eq_of_mem_ker`): this is the argument of the
  rank-zero case, `exists_uniform_two_pow` and the fixed-point theorem.
* With compatible halvings `Q₀ = P`, `2 Q_{n+1} = Q_n` (`divPt`), the classes `c_n = kum Q_n`
  form a Prüfer sequence in `K`: `2 c_{n+1} = c_n`; every class is `b c_n`
  (write `2^n Q = R = b P + t`, `t` torsion, and absorb the odd part of `t`, `kum_eq_zero_of_torsion`);
  and `a c_n = 0` iff `2^n ∣ a` (as `P` has infinite order modulo torsion). So `K ≅ ℚ₂/ℤ₂`.
* `Sel_{2^∞}/K` embeds in the finite group `Ш`, and `K ≅ ℚ₂/ℤ₂` is an injective `ℤ`-module, so
  `Sel_{2^∞} ≅ ℚ₂/ℤ₂ × Sel_{2^∞}/K`.

Kinds: definitions and PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E12

open ZInQ.Manuscript.SelmerTwoPower TauCeti TauCeti.ContCohomology
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)

variable (A : WeierstrassCurve ℚ)

/-! ### Divisible-rational points and their Kummer classes -/

/-- **The points of `A(ℚˢ)` some `2`-power multiple of which is fixed by `G_ℚ`.** Kind:
definition. -/
def divSub : AddSubgroup A.PointCoeff where
  carrier := {Q | ∃ n : ℕ, ∀ σ : AbsoluteGaloisGroup ℚ, σ • (2 ^ n • Q) = 2 ^ n • Q}
  zero_mem' := ⟨0, fun σ => by rw [smul_zero, smul_zero]⟩
  add_mem' := by
    rintro Q₁ Q₂ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
    refine ⟨n₁ + n₂, fun σ => ?_⟩
    have e₁ : 2 ^ (n₁ + n₂) • Q₁ = 2 ^ n₂ • (2 ^ n₁ • Q₁) := by
      rw [← mul_smul, ← pow_add, Nat.add_comm n₂ n₁]
    have e₂ : 2 ^ (n₁ + n₂) • Q₂ = 2 ^ n₁ • (2 ^ n₂ • Q₂) := by
      rw [← mul_smul, ← pow_add]
    rw [smul_add, e₁, e₂, smul_add, smul_comm σ (2 ^ n₂) (2 ^ n₁ • Q₁),
      smul_comm σ (2 ^ n₁) (2 ^ n₂ • Q₂), h₁, h₂]
  neg_mem' := by
    rintro Q ⟨n, h⟩
    exact ⟨n, fun σ => by rw [smul_neg, smul_neg, h]⟩

variable {A} in
/-- For a divisible-rational `Q`, `σ Q − Q` is `2`-primary torsion. PROVED. -/
theorem sub_mem_primary {Q : A.PointCoeff} (hQ : Q ∈ divSub A) (σ : AbsoluteGaloisGroup ℚ) :
    σ • Q - Q ∈ AddCommGroup.primaryComponent A.PointCoeff 2 := by
  obtain ⟨n, hn⟩ := hQ
  exact AddCommGroup.mem_primaryComponent.mpr ⟨n, by rw [smul_sub, smul_comm, hn σ, sub_self]⟩

/-- The cochain `σ ↦ σQ − Q` with values in `A[2^∞]`. Kind: definition. -/
def kumFun (Q : divSub A) : AbsoluteGaloisGroup ℚ → TwoPowerCoeff A :=
  fun σ => ⟨σ • (Q : A.PointCoeff) - Q, sub_mem_primary Q.2 σ⟩

/-- It is a continuous cocycle (it lies over the coboundary of `Q`). PROVED. -/
theorem kumFun_mem (Q : divSub A) :
    kumFun A Q ∈ Z1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A) :=
  mem_Z1_of_injective_comp_eq_d0 (φ := (twoPowerCoeffIncl A : TwoPowerCoeff A →+ A.PointCoeff))
    (fun _ _ h => Subtype.ext h) (fun σ a => coe_smul_twoPowerCoeff A σ a)
    (b := (Q : A.PointCoeff)) (fun _ => rfl)

/-- **The Kummer cocycle map** `Q ↦ (σ ↦ σQ − Q)`. Kind: definition. -/
def kumZ : divSub A →+ Z1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A) where
  toFun Q := ⟨kumFun A Q, kumFun_mem A Q⟩
  map_zero' := Subtype.ext (funext fun σ => Subtype.ext (by
    simp only [kumFun, AddSubgroup.coe_zero, smul_zero, sub_self, Pi.zero_apply]))
  map_add' Q₁ Q₂ := Subtype.ext (funext fun σ => Subtype.ext (by
    simp only [kumFun, smul_add, Pi.add_apply, AddMemClass.coe_add]
    abel))

/-- **The Kummer class map** `divSub A → H¹(G_ℚ, A[2^∞])`. Kind: definition. -/
def kum : divSub A →+ H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A) :=
  (H1pi (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A)).comp (kumZ A)

/-- The image of a Kummer class in `H¹(G_ℚ, A(ℚˢ))` vanishes. PROVED. -/
theorem explicitCoeff1_kum (Q : divSub A) :
    explicitCoeff1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A) (twoPowerCoeffIncl A)
      continuous_of_discreteTopology (kum A Q) = 0 := by
  show explicitCoeff1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A) (twoPowerCoeffIncl A)
      continuous_of_discreteTopology ((kumZ A Q : Z1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A)) :
        H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A)) = 0
  rw [explicitCoeff1_mk, H1pi_eq_zero_iff, mem_B1_iff]
  exact ⟨(Q : A.PointCoeff), fun _ => rfl⟩

/-- A Kummer class lies in the `2`-primary Selmer group. PROVED. -/
theorem kum_mem (Q : divSub A) : kum A Q ∈ selmerTwoPower A := by
  rw [selmerTwoPower, AddSubgroup.mem_comap, explicitCoeff1_kum]
  exact zero_mem _

/-- **A Kummer class vanishes iff `σQ − Q` is a coboundary in `A[2^∞]`.** PROVED. -/
theorem kum_eq_zero_iff (Q : divSub A) :
    kum A Q = 0 ↔ ∃ T : TwoPowerCoeff A, ∀ σ : AbsoluteGaloisGroup ℚ,
      σ • (Q : A.PointCoeff) - Q = σ • (T : A.PointCoeff) - T := by
  show ((kumZ A Q : Z1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A)) :
    H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A)) = 0 ↔ _
  rw [H1pi_eq_zero_iff, mem_B1_iff]
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T, fun σ => ?_⟩
    have := congrArg Subtype.val (hT σ)
    rw [AddSubgroup.coe_sub, coe_smul_twoPowerCoeff] at this
    exact this.symm
  · rintro ⟨T, hT⟩
    refine ⟨T, fun σ => Subtype.ext ?_⟩
    rw [AddSubgroup.coe_sub, coe_smul_twoPowerCoeff]
    exact (hT σ).symm

/-- The Kummer class of a rational point vanishes. PROVED. -/
theorem kum_base (Q : divSub A) (R : A.toAffine.Point) (hR : (Q : A.PointCoeff) = A.basePointCoeff R) :
    kum A Q = 0 := by
  rw [kum_eq_zero_iff]
  refine ⟨0, fun σ => ?_⟩
  rw [hR, A.smul_basePointCoeff, ZeroMemClass.coe_zero, smul_zero, sub_self, sub_self]

/-- **A torsion rational multiple gives a trivial class** (the odd part is absorbed by a
rational point, as in the rank-zero case): if `2^n Q = R ∈ A(ℚ)` and `k R = 0` with `k > 0`,
then `kum Q = 0`. PROVED. -/
theorem kum_eq_zero_of_torsion (Q : divSub A) {n : ℕ} {R : A.toAffine.Point}
    (hQ : 2 ^ n • (Q : A.PointCoeff) = A.basePointCoeff R) {k : ℕ} (hk : 0 < k)
    (hkR : k • R = 0) : kum A Q = 0 := by
  rw [kum_eq_zero_iff]
  obtain ⟨a, u, hu, hm⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  have hcop : IsCoprime ((2 ^ n : ℕ) : ℤ) (u : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_left n (Nat.coprime_two_left.mpr hu))
  obtain ⟨x, y, hxy⟩ := hcop
  set S : A.toAffine.Point := x • R with hS
  have hkey : 2 ^ a • (R - 2 ^ n • S) = 0 := by
    have e : ((2 ^ a : ℕ) : ℤ) * (1 - ((2 ^ n : ℕ) : ℤ) * x) = y * (k : ℤ) := by
      rw [hm]; push_cast at hxy ⊢; linear_combination (-(2 : ℤ) ^ a) * hxy
    calc 2 ^ a • (R - 2 ^ n • S)
        = (((2 ^ a : ℕ) : ℤ) * (1 - ((2 ^ n : ℕ) : ℤ) * x)) • R := by
          rw [hS]; module
      _ = y • (k • R) := by rw [e, mul_smul, natCast_zsmul]
      _ = 0 := by rw [hkR]; exact zsmul_zero y
  set T : A.PointCoeff := (Q : A.PointCoeff) - A.basePointCoeff S with hT
  have h1 : 2 ^ n • T = A.basePointCoeff (R - 2 ^ n • S) := by
    rw [hT, smul_sub, hQ, map_sub, map_nsmul]
  have h2 : 2 ^ (n + a) • T = 0 := by
    rw [pow_add, mul_comm (2 ^ n) (2 ^ a), mul_smul, h1, ← map_nsmul, hkey, map_zero]
  refine ⟨⟨T, AddCommGroup.mem_primaryComponent.mpr ⟨n + a, h2⟩⟩, fun σ => ?_⟩
  show σ • (Q : A.PointCoeff) - Q = σ • T - T
  rw [hT, smul_sub, A.smul_basePointCoeff]
  abel

/-- **The Kummer map into the Selmer group.** Kind: definition. -/
def kumSel : divSub A →+ selmerTwoPower A :=
  (kum A).codRestrict _ (kum_mem A)

/-- **The map `Sel_{2^∞}(A/ℚ) → Ш(A/ℚ)`** (as in the rank-zero case). Kind: definition. -/
def selToSha : selmerTwoPower A →+ sha A where
  toFun c := ⟨explicitCoeff1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A)
      (twoPowerCoeffIncl A) continuous_of_discreteTopology c, c.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The Kummer classes lie in the kernel of `Sel_{2^∞} → Ш`. PROVED. -/
theorem kumSel_mem_ker (Q : divSub A) : kumSel A Q ∈ (selToSha A).ker := by
  rw [AddMonoidHom.mem_ker]
  exact Subtype.ext (explicitCoeff1_kum A Q)

/-- **Every class of the kernel of `Sel_{2^∞} → Ш` is a Kummer class.** PROVED. -/
theorem exists_kum_eq_of_mem_ker {c : selmerTwoPower A} (hc : c ∈ (selToSha A).ker) :
    ∃ Q : divSub A, kumSel A Q = c := by
  obtain ⟨c, hcS⟩ := c
  rw [AddMonoidHom.mem_ker] at hc
  have hc0 : explicitCoeff1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A) (twoPowerCoeffIncl A)
      continuous_of_discreteTopology c = 0 := congrArg Subtype.val hc
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    have hc' := hc0
    rw [explicitCoeff1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hc'
    obtain ⟨P, hP⟩ := hc'
    have hP' : ∀ σ : AbsoluteGaloisGroup ℚ, σ • P - P =
        (((z : AbsoluteGaloisGroup ℚ → TwoPowerCoeff A) σ : TwoPowerCoeff A) : A.PointCoeff) :=
      fun σ => hP σ
    obtain ⟨n, hn⟩ := ZInQ.Contrib.CloudB3RC53.KummerCorankZero.exists_uniform_two_pow z
    have hmem : P ∈ divSub A := ⟨n, fun σ => by
      have hσ : σ • P = P + (((z : AbsoluteGaloisGroup ℚ → TwoPowerCoeff A) σ :
          TwoPowerCoeff A) : A.PointCoeff) := by rw [← hP' σ]; abel
      rw [smul_comm, hσ, smul_add, hn σ, add_zero]⟩
    refine ⟨⟨P, hmem⟩, Subtype.ext ?_⟩
    show ((kumZ A ⟨P, hmem⟩ : Z1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A)) :
      H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A)) = (z : H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A))
    congr 1
    exact Subtype.ext (funext fun σ => Subtype.ext (hP' σ))

/-! ### Compatible halvings of a rational point -/

variable [A.IsElliptic]

/-- A chosen half of a point of `A(ℚˢ)` (`A(ℚˢ)` is `2`-divisible, Kummer sequence). Kind:
definition. -/
def halfPt (Q : A.PointCoeff) : A.PointCoeff :=
  Classical.choose ((A.kummerShortExact 2 (by norm_num)).proj_surjective Q)

theorem two_nsmul_halfPt (Q : A.PointCoeff) : 2 • halfPt A Q = Q := by
  have := Classical.choose_spec ((A.kummerShortExact 2 (by norm_num)).proj_surjective Q)
  exact this

/-- **Compatible `2^n`-division points of a rational point** `P`: `Q₀ = P`, `2 Q_{n+1} = Q_n`.
Kind: definition. -/
def divPt (P : A.toAffine.Point) : ℕ → A.PointCoeff
  | 0 => A.basePointCoeff P
  | n + 1 => halfPt A (divPt P n)

theorem pow_nsmul_divPt (P : A.toAffine.Point) (n : ℕ) :
    2 ^ n • divPt A P n = A.basePointCoeff P := by
  induction n with
  | zero => simp [divPt]
  | succ n ih =>
    rw [pow_succ, mul_smul, divPt, two_nsmul_halfPt, ih]

theorem divPt_mem (P : A.toAffine.Point) (n : ℕ) : divPt A P n ∈ divSub A :=
  ⟨n, fun σ => by rw [pow_nsmul_divPt, A.smul_basePointCoeff]⟩

/-- `divPt` as an element of `divSub`. -/
def divPtS (P : A.toAffine.Point) (n : ℕ) : divSub A := ⟨divPt A P n, divPt_mem A P n⟩

theorem two_zsmul_divPtS (P : A.toAffine.Point) (n : ℕ) :
    (2 : ℤ) • divPtS A P (n + 1) = divPtS A P n := by
  apply Subtype.ext
  show (2 : ℤ) • halfPt A (divPt A P n) = divPt A P n
  rw [two_zsmul, ← two_nsmul, two_nsmul_halfPt]

/-! ### The Prüfer sequence of the kernel -/

/-- **The kernel of `Sel_{2^∞} → Ш` has a Prüfer sequence**, the Kummer classes of compatible
halvings of a generator `P` modulo torsion. PROVED. -/
def kerPrufer (P : A.toAffine.Point)
    (hP : ∀ (z : ℤ) (k : ℕ), 0 < k → k • (z • P) = 0 → z = 0)
    (hgen : ∀ R : A.toAffine.Point, ∃ (b : ℤ) (k : ℕ), 0 < k ∧ k • (R - b • P) = 0) :
    PruferSeq (selToSha A).ker where
  c n := ⟨kumSel A (divPtS A P n), kumSel_mem_ker A _⟩
  step n := by
    apply Subtype.ext
    rw [AddSubgroup.coe_zsmul, ← map_zsmul, two_zsmul_divPtS]
  span d := by
    obtain ⟨Q, hQ⟩ := exists_kum_eq_of_mem_ker A d.2
    obtain ⟨n, hn⟩ := Q.2
    obtain ⟨R, hR⟩ := (A.mem_H0_pointCoeff_iff).1 ((FixedPoints.mem_addSubgroup _ _ _).2 hn)
    obtain ⟨b, k, hk, hkb⟩ := hgen R
    refine ⟨b, n, Subtype.ext ?_⟩
    rw [AddSubgroup.coe_zsmul, ← hQ, ← map_zsmul, ← sub_eq_zero, ← map_sub]
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero]
    refine kum_eq_zero_of_torsion A (Q - b • divPtS A P n) (n := n) (R := R - b • P) ?_ hk hkb
    have hd : ((divPtS A P n : divSub A) : A.PointCoeff) = divPt A P n := rfl
    rw [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, hd, smul_sub, ← hR, smul_comm (2 ^ n) b,
      pow_nsmul_divPt, map_sub, map_zsmul]
  ker a n := by
    have e : a • (⟨kumSel A (divPtS A P n), kumSel_mem_ker A _⟩ : (selToSha A).ker) = 0 ↔
        kum A (a • divPtS A P n) = 0 := by
      rw [map_zsmul]
      constructor
      · intro h
        have := congrArg (fun x : (selToSha A).ker => ((x : selmerTwoPower A) :
          H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff A))) h
        simpa [kumSel] using this
      · intro h
        apply Subtype.ext
        apply Subtype.ext
        simpa [kumSel] using h
    rw [e]
    constructor
    · intro h
      obtain ⟨T, hT⟩ := (kum_eq_zero_iff A _).1 h
      obtain ⟨m, hm⟩ := AddCommGroup.mem_primaryComponent.1 T.2
      -- `a Q_n − T` is rational
      have hfix : ∀ σ : AbsoluteGaloisGroup ℚ,
          σ • (a • divPt A P n - (T : A.PointCoeff)) = a • divPt A P n - (T : A.PointCoeff) := by
        intro σ
        have := hT σ
        simp only [AddSubgroup.coe_zsmul] at this
        rw [smul_sub]
        rw [sub_eq_sub_iff_sub_eq_sub] at this
        exact this
      obtain ⟨R, hR⟩ := (A.mem_H0_pointCoeff_iff).1 ((FixedPoints.mem_addSubgroup _ _ _).2 hfix)
      -- `2^{m+n} a Q_n = a 2^m P` and `= 2^{m+n} R`
      have h1 : A.basePointCoeff ((a * 2 ^ m) • P) = A.basePointCoeff ((2 : ℤ) ^ (m + n) • R) := by
        rw [map_zsmul, map_zsmul, hR, smul_sub]
        have h2m : ((2 : ℤ) ^ m) • (T : A.PointCoeff) = 0 := by
          rw [show ((2 : ℤ) ^ m) = ((2 ^ m : ℕ) : ℤ) by push_cast; ring, natCast_zsmul, hm]
        have hT0 : (2 : ℤ) ^ (m + n) • (T : A.PointCoeff) = 0 := by
          rw [pow_add, mul_comm, mul_smul, h2m, smul_zero]
        rw [hT0, sub_zero, ← pow_nsmul_divPt A P n, ← natCast_zsmul, smul_smul, smul_smul]
        congr 1
        push_cast
        ring
      have h2 := A.basePointCoeff_injective h1
      obtain ⟨b, k, hk, hkb⟩ := hgen R
      have h3 : (k : ℤ) • (((a * 2 ^ m) - 2 ^ (m + n) * b) • P) = 0 := by
        have h3' : ((a * 2 ^ m) - 2 ^ (m + n) * b) • P = (2 : ℤ) ^ (m + n) • (R - b • P) := by
          rw [sub_smul, h2, smul_sub, mul_smul]
        rw [h3', smul_comm, natCast_zsmul, hkb]
        exact zsmul_zero _
      have h4 := hP _ k hk (by rw [← natCast_zsmul]; exact h3)
      refine ⟨b, ?_⟩
      have h5 : (2 : ℤ) ^ m * (a - 2 ^ n * b) = 0 := by rw [← h4]; ring
      have h6 : a - 2 ^ n * b = 0 :=
        (mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ two_ne_zero)
      linarith
    · rintro ⟨b, rfl⟩
      refine kum_base A _ (b • P) ?_
      rw [AddSubgroup.coe_zsmul, map_zsmul, mul_comm, mul_smul]
      show b • ((2 : ℤ) ^ n • divPt A P n) = _
      rw [show ((2 : ℤ) ^ n) = ((2 ^ n : ℕ) : ℤ) by push_cast; rfl, natCast_zsmul,
        pow_nsmul_divPt]

/-! ### The corank -/

/-- **The Kummer sequence in rank one**, given finite generation of `A(ℚ)`: rank one and finite
`Ш` give `corank_{ℤ₂} Sel_{2^∞}(A/ℚ) = 1`. PROVED. -/
theorem z2Corank_one_of_fg [AddGroup.FG A.toAffine.Point]
    (hr : Module.rank ℤ A.toAffine.Point = 1) (hS : Finite (sha A)) :
    Z2Corank (selmerTwoPower A) 1 := by
  obtain ⟨P, hP, hgen⟩ := exists_generator_of_fg_rank_one hr
  set K := (selToSha A).ker
  let e : K ≃+ Q2Z2' := (kerPrufer A P hP hgen).equiv pruferSeqQ2Z2
  -- `Sel/K` is finite
  have hfin : Finite (selmerTwoPower A ⧸ K) :=
    Finite.of_injective _ (QuotientAddGroup.kerLift_injective (selToSha A))
  -- a retraction onto `K ≅ ℚ₂/ℤ₂`
  let f : Q2Z2' →+ selmerTwoPower A := K.subtype.comp e.symm.toAddMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hinj := injective_Q2Z2'
  obtain ⟨h, hh⟩ := Module.Injective.out (R := ℤ) (Q := Q2Z2') f.toIntLinearMap hf
    LinearMap.id
  have hfK : ∀ x, f x ∈ K := fun x => (e.symm x).2
  let Ψ : selmerTwoPower A →+ Q2Z2' × (selmerTwoPower A ⧸ K) :=
    h.toAddMonoidHom.prod (QuotientAddGroup.mk' K)
  have hΨ : Function.Bijective Ψ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro s hs
      have h1 : h s = 0 := congrArg Prod.fst hs
      have h2 : (QuotientAddGroup.mk' K s) = 0 := congrArg Prod.snd hs
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h2
      have h3 : f (e ⟨s, h2⟩) = s := by
        show ((e.symm (e ⟨s, h2⟩) : K) : selmerTwoPower A) = s
        rw [AddEquiv.symm_apply_apply]
      have h4 : e ⟨s, h2⟩ = 0 := by
        have := hh (e ⟨s, h2⟩)
        simp only [AddMonoidHom.coe_toIntLinearMap, LinearMap.id_coe, id_eq] at this
        rw [← this, h3]
        exact h1
      rw [← h3, h4, map_zero]
    · rintro ⟨x, q⟩
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk'_surjective K q
      refine ⟨s - f (h s) + f x, Prod.ext ?_ ?_⟩
      · show h (s - f (h s) + f x) = x
        have hx := hh x
        have hs := hh (h s)
        simp only [AddMonoidHom.coe_toIntLinearMap, LinearMap.id_coe, id_eq] at hx hs
        rw [map_add, map_sub, hs, hx, sub_self, zero_add]
      · show QuotientAddGroup.mk' K (s - f (h s) + f x) = QuotientAddGroup.mk' K s
        have z1 : QuotientAddGroup.mk' K (f (h s)) = 0 := (QuotientAddGroup.eq_zero_iff _).2 (hfK _)
        have z2 : QuotientAddGroup.mk' K (f x) = 0 := (QuotientAddGroup.eq_zero_iff _).2 (hfK _)
        rw [map_add, map_sub, z1, z2, sub_zero, add_zero]
  refine ⟨selmerTwoPower A ⧸ K, inferInstance, hfin, ⟨?_⟩⟩
  exact (AddEquiv.ofBijective Ψ hΨ).trans
    (AddEquiv.prodCongr (AddEquiv.piUnique (fun _ : Fin 1 => Q2Z2)).symm (AddEquiv.refl _))

/-- **`KummerCorankOneGlue` is PROVED from the Mordell–Weil theorem over number fields** (the
print `MordellWeilNumberFieldPrint`, read at `K = ℚ`). PROVED. -/
theorem kummerCorankOneGlue_of_mordellWeil (hMW : MordellWeilNumberFieldPrint) :
    ZInQ.Manuscript.RC.KummerCorankOneGlue := by
  intro A hA hr hS
  have : AddGroup.FG A.toAffine.Point := hMW ℚ A hA
  exact z2Corank_one_of_fg A hr hS

end ZInQ.Contrib.OneProof.Ms7E12

import ZInQKernel.Contrib.OneProof.Ms2AppE.WedgeGenuine
import ZInQKernel.Contrib.OneProof.MsAppELengths.RealFiniteness

/-!
# The real place: `T⁺ = H⁰(ℝ, T)` and `2 H¹(ℝ, T) = 0`

Manuscript App. E, tex 7511–7518 ("the real action is the fixed action on `T₂E ⊗ χ₀` … Its
invariant module is the fixed free rank-one `ℤ₂`-lattice … Real `H¹` is killed by two") and
tex 7664–7682 (the real local convention: `E^h[2]` rational, `J ≡ 1 mod 2`, `T = T⁺ ⊕ T⁻`, and
"modulo `2^n` its degree-zero cohomology is `T⁺/2^n ⊕ (T⁻/2^n)[2] = E^h(ℝ)[2^n]`").

## Results

* `realH1KilledByTwo_proof` — **`RealH1KilledByTwo`**, with no hypotheses: at every precision
  `i`, a `1`-cocycle `f` of `G_ℝ = {1, c}` satisfies `c f(c) = −f(c)`, so `2f` is the coboundary
  of `−f(c)` (`two_nsmul_H1_GR_eq_zero`). PROVED.
* `realInvariantGenerator_of_card` — **`RealInvariantGenerator`** from the cardinalities
  `|E^h(ℝ)[2^n]| = 2^(n+1)` (`n ≥ 1`) of the twisted-real-fixed `2^n`-torsion of `E(ℚ_S)`
  (`realFixed`). PROVED from that input.
* `realInvariantGenerator_proof` — **`RealInvariantGenerator`** from the isolated gap
  `RealTwistedTorsionStructure` (`E^h(ℝ)[2^n] ≅ ℤ/2^n × ℤ/2` for `n ≥ 1`, tex 7676–7677).

## The argument for `T⁺`

`H⁰(G_ℝ, M_{2,i})` is the group of `c`-invariants of `M_{2,i}` (`ev0` is injective,
`exists_ev0_eq` gives surjectivity onto invariants), and `centralCollapse` identifies these
invariants with `Φ_i = E^h(ℝ)[2^i]`, the points `P ∈ E(ℚ_S)[2^i]` with `χ_h(c) · cP = P`
(`realFixed`); the precision maps become multiplication by `2`. So `T⁺` is the Tate module
`lim (Φ_i, ·2)`. With `|Φ_n| = 2^(n+1)` for `n ≥ 1` (`Φ_n ≅ ℤ/2^n × ℤ/2`), the subgroups
`D_n = 2Φ_{n+1}` have order `2^n`, `2D_{n+1} = D_n`, and a compatible family of generators
`t_n` of `D_n` (`exists_gen`) has order `2^n`; every compatible family `(Q_n)` has
`Q_n = k_n t_n` with `k_{n+1} ≡ k_n mod 2^n`, and the `k_n` define `a ∈ ℤ₂`
(`exists_padicInt_of_compat_real`, via `PadicInt.lift`) with `Q = a · t`.

## Isolated gap (a named `Prop`, not asserted)

* `RealTwistedTorsionStructure` — for `n ≥ 1`, `Φ_n ≅ ℤ/2^n × ℤ/2`. Printed sources:
  J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, Springer 1994,
  Cor. V.2.3.1 (`E(ℝ) ≅ ℝ/ℤ × ℤ/2ℤ` as groups when `Δ > 0`, i.e. when `E[2] ⊂ E(ℝ)`), applied to
  the quadratic twist `E^h` (whose `2`-torsion is rational because that of `E` is,
  tex 7369, 7498, 7666–7667), together with the identification of the points of `E(ℚ_S)[2^n]`
  fixed by the twisted action of `realLocMap c` with `E^h(ℝ)[2^n]` (all `2`-power torsion of `E`
  is defined over `ℚ_S`; `realLocMap c` is complex conjugation for the chosen real embedding).
  UNREAD.

Kinds: definitions, PROVED, and one isolated gap.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open CategoryTheory Limits HomologicalComplex NumberField IsDedekindDomain WeierstrassCurve Module
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Even ZInQ.Manuscript.AppEK1
  ZInQ.Manuscript.MsAppELengths

/-! ### Real `H¹` is killed by two -/

section RealH1

open groupCohomology

/-- **`2 H¹(G_ℝ, A) = 0`** for every `G_ℝ`-module `A`: `2f = d(−f(c))`. PROVED. -/
theorem two_nsmul_H1_GR_eq_zero (A : Rep.{0} ℤ GR) (h : H1 A) : 2 • h = 0 := by
  obtain ⟨f, rfl⟩ := H1π_surjective A h
  rw [← map_nsmul, H1π_eq_zero_iff]
  refine ⟨-(f complexConjR), funext fun g => ?_⟩
  have hc : A.ρ complexConjR (f complexConjR) + f complexConjR = 0 := cocycle₁_c_mem A f
  rw [d₀₁_hom_apply]
  rcases eq_one_or_complexConjR g with rfl | rfl
  · simp [cocycles₁_map_one]
  · change A.ρ complexConjR (-(f complexConjR)) - -(f complexConjR) = 2 • f complexConjR
    rw [map_neg, eq_neg_of_add_eq_zero_left hc]
    abel

end RealH1

/-! ### Degree-zero classes from invariants -/

section Eval

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Type) [AddCommGroup N] [DistribMulAction G N] [TopologicalSpace N] [DiscreteTopology N]
  [ContinuousAdd N] [ContinuousSMul G N]

/-- The constant `0`-cochain with value `m`. -/
def constX0 (m : N) : (contCochains ℤ G N).X 0 :=
  (⟨fun _ => m, continuous_const⟩ : contCochain ℤ G N 0)

theorem constX0_d (m : N) (hm : ∀ g : G, g • m = m) :
    ((contCochains ℤ G N).d 0 1).hom (constX0 N m) = 0 := by
  apply Subtype.ext
  funext y
  change (inhomogeneousCochains.d (rep ℤ G N) 0).hom
    (show contCochain ℤ G N 0 from constX0 N m).1 y = 0
  rw [inhomogeneousCochains.d_hom_apply]
  have hρ : ((rep ℤ G N).ρ (y 0)) m = y 0 • m := rfl
  have key : ∀ z : Fin 0 → G, (show contCochain ℤ G N 0 from constX0 N m).1 z = m := fun _ => rfl
  rw [Fin.sum_univ_one, key, key, hρ, hm]
  simp only [Fin.val_zero, zero_add, pow_one]
  exact (show m + (-1 : ℤ) • m = 0 by rw [neg_one_smul ℤ, add_neg_cancel])

theorem exists_ev0_eq (m : N) (hm : ∀ g : G, g • m = m) :
    ∃ c : (contCochains ℤ G N).homology 0, ev0 N c = m := by
  have hx : (ConcreteCategory.hom ((forget₂ (ModuleCat ℤ) Ab).map ((contCochains ℤ G N).d 0 1)))
      (constX0 N m) = 0 := constX0_d N m hm
  let z := (contCochains ℤ G N).cyclesMk (i := 0) (constX0 N m) 1 (by simp) hx
  refine ⟨((contCochains ℤ G N).homologyπ 0).hom z, ?_⟩
  rw [ev0_π]
  have := (contCochains ℤ G N).i_cyclesMk (i := 0) (constX0 N m) 1 (by simp) hx
  change evX0 N (ConcreteCategory.hom ((forget₂ (ModuleCat ℤ) Ab).map
    ((contCochains ℤ G N).iCycles 0)) z) = m
  rw [this]
  rfl

end Eval

/-! ### `ℤ₂` from compatible residues -/

section Padic

/-- The compatible families of residues `(s_n)`, `s_n ∈ ℤ/2^n`, `s_{n+1} ≡ s_n mod 2^n`. -/
def compatResidues : Subring (∀ n : ℕ, ZMod (2 ^ n)) where
  carrier := {s | ∀ n, ZMod.castHom (pow_dvd_pow 2 n.le_succ) (ZMod (2 ^ n)) (s (n + 1)) = s n}
  mul_mem' {a b} ha hb n := by
    have ha' : _ = a n := ha n
    have hb' : _ = b n := hb n
    simp only [Pi.mul_apply, map_mul, ha', hb']
  one_mem' n := map_one _
  add_mem' {a b} ha hb n := by
    have ha' : _ = a n := ha n
    have hb' : _ = b n := hb n
    simp only [Pi.add_apply, map_add, ha', hb']
  zero_mem' n := map_zero _
  neg_mem' {a} ha n := by
    have ha' : _ = a n := ha n
    simp only [Pi.neg_apply, map_neg, ha']

/-- The projection to `ℤ/2^k`. -/
def resProj (k : ℕ) : compatResidues →+* ZMod (2 ^ k) :=
  (Pi.evalRingHom (fun n => ZMod (2 ^ n)) k).comp compatResidues.subtype

theorem resProj_compat (k1 k2 : ℕ) (hk : k1 ≤ k2) :
    (ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2 ^ k1))).comp (resProj k2) = resProj k1 := by
  induction k2, hk using Nat.le_induction with
  | base => rw [ZMod.castHom_self]; rfl
  | succ m hm ih =>
    ext s
    have hs : ZMod.castHom (pow_dvd_pow 2 m.le_succ) (ZMod (2 ^ m)) (s.1 (m + 1)) = s.1 m := s.2 m
    have hc := ZMod.castHom_comp (pow_dvd_pow 2 hm) (pow_dvd_pow 2 m.le_succ)
    have h1 := RingHom.congr_fun hc (s.1 (m + 1))
    have h2 := RingHom.congr_fun ih s
    simp only [RingHom.comp_apply] at h1 h2 ⊢
    change ZMod.castHom _ (ZMod (2 ^ k1)) (s.1 (m + 1)) = s.1 k1
    rw [← h1, hs]
    exact h2

/-- **A compatible family of integers `k_n` (`k_{n+1} ≡ k_n mod 2^n`) is the family of residues of
a `2`-adic integer.** PROVED. -/
theorem exists_padicInt_of_compat_real (k : ℕ → ℤ) (hk : ∀ n, ((2 ^ n : ℕ) : ℤ) ∣ k (n + 1) - k n) :
    ∃ a : ℤ_[2], ∀ n, PadicInt.toZModPow n a = (k n : ZMod (2 ^ n)) := by
  let r : compatResidues := ⟨fun n => (k n : ZMod (2 ^ n)), fun n => by
    rw [map_intCast]
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (dvd_sub_comm.1 (hk n)))⟩
  refine ⟨PadicInt.lift resProj_compat r, fun n => ?_⟩
  exact RingHom.congr_fun (PadicInt.lift_spec resProj_compat n) r

theorem padicRepTwo_nsmul_eq {A : Type*} [AddCommGroup A] {n : ℕ} {t : A}
    (ht : (2 ^ n : ℕ) • t = 0) (a : ℤ_[2]) (k : ℤ)
    (ha : PadicInt.toZModPow n a = (k : ZMod (2 ^ n))) : padicRepTwo n a • t = k • t := by
  have h1 : ((padicRepTwo n a : ℕ) : ℤ) = k % ((2 ^ n : ℕ) : ℤ) := by
    change (((PadicInt.toZModPow n a).val : ℕ) : ℤ) = _
    rw [ha, ZMod.val_intCast]
  have hz : ((2 ^ n : ℕ) : ℤ) • t = 0 := by rw [natCast_zsmul]; exact ht
  rw [← natCast_zsmul, h1]
  rw [Int.emod_def, sub_zsmul, mul_comm ((2 ^ n : ℕ) : ℤ), mul_zsmul, hz, zsmul_zero, neg_zero, add_zero]

end Padic

/-! ### Tate modules of `2`-power torsion of rank one -/

section TwoTower

variable {X : Type*} [AddCommGroup X] (F : AddSubgroup X)

/-- `F[2^n]`. -/
def fixTors (n : ℕ) : AddSubgroup X where
  carrier := {P | P ∈ F ∧ (2 ^ n : ℕ) • P = 0}
  zero_mem' := ⟨F.zero_mem, nsmul_zero _⟩
  add_mem' {P Q} hP hQ := ⟨F.add_mem hP.1 hQ.1, by rw [nsmul_add, hP.2, hQ.2, add_zero]⟩
  neg_mem' {P} hP := ⟨F.neg_mem hP.1, by rw [smul_neg, hP.2, neg_zero]⟩

theorem mem_fixTors {n : ℕ} {P : X} : P ∈ fixTors F n ↔ P ∈ F ∧ (2 ^ n : ℕ) • P = 0 := Iff.rfl

variable (X) in
/-- Multiplication by `2`. -/
def dbl : X →+ X where
  toFun P := (2 : ℕ) • P
  map_zero' := nsmul_zero 2
  map_add' P Q := nsmul_add P Q 2

theorem dbl_apply (P : X) : dbl X P = (2 : ℕ) • P := rfl

/-- `D_n = 2 · F[2^(n+1)]`. -/
def dblFix (n : ℕ) : AddSubgroup X := (fixTors F (n + 1)).map (dbl X)

theorem card_eq_card_map_dbl_mul (H K : AddSubgroup X)
    (hK : ∀ P, P ∈ K ↔ P ∈ H ∧ (2 : ℕ) • P = 0) :
    Nat.card H = Nat.card (H.map (dbl X)) * Nat.card K := by
  set φ := (dbl X).domRestrict H
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  have h2 : Nat.card (H ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  have h3 : φ.range = H.map (dbl X) := AddMonoidHom.domRestrict_range H (dbl X)
  have h4 : Nat.card φ.ker = Nat.card K := Nat.card_congr
    { toFun := fun k => ⟨k.1.1, (hK _).2 ⟨k.1.2, (AddMonoidHom.mem_ker).1 k.2⟩⟩
      invFun := fun k => ⟨⟨k.1, ((hK _).1 k.2).1⟩, (AddMonoidHom.mem_ker).2 ((hK _).1 k.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [h1, h2, h3, h4]

theorem fixTors_mono {m n : ℕ} (h : m ≤ n) : fixTors F m ≤ fixTors F n := fun P hP => by
  refine ⟨hP.1, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_nsmul, hP.2, nsmul_zero]

theorem dbl_mem_fixTors {n : ℕ} {P : X} (hP : P ∈ fixTors F (n + 1)) :
    dbl X P ∈ fixTors F n :=
  ⟨F.nsmul_mem hP.1 2, by rw [dbl_apply, smul_smul, ← pow_succ, hP.2]⟩

theorem dblFix_le_fixTors (n : ℕ) : dblFix F n ≤ fixTors F n := by
  rintro _ ⟨Q, hQ, rfl⟩
  exact dbl_mem_fixTors F hQ

theorem mem_fixTors_one_iff {m : ℕ} (hm : 1 ≤ m) {P : X} :
    P ∈ fixTors F 1 ↔ P ∈ fixTors F m ∧ (2 : ℕ) • P = 0 :=
  ⟨fun h => ⟨fixTors_mono F hm h, by simpa using h.2⟩, fun h => ⟨h.1.1, by simpa using h.2⟩⟩

theorem mem_dblFix_one_iff (n : ℕ) {P : X} :
    P ∈ dblFix F 1 ↔ P ∈ dblFix F (n + 1) ∧ (2 : ℕ) • P = 0 := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨⟨Q, fixTors_mono F (by omega) hQ, rfl⟩, ?_⟩
    rw [dbl_apply, smul_smul]
    exact hQ.2
  · rintro ⟨⟨Q, hQ, rfl⟩, h2⟩
    refine ⟨Q, ⟨hQ.1, ?_⟩, rfl⟩
    rw [dbl_apply, smul_smul] at h2
    exact h2

variable {F} (hcard : ∀ n : ℕ, 1 ≤ n → Nat.card (fixTors F n) = 2 ^ (n + 1))
include hcard

theorem card_dblFix (n : ℕ) : Nat.card (dblFix F n) = 2 ^ n := by
  have h := card_eq_card_map_dbl_mul (fixTors F (n + 1)) (fixTors F 1)
    (fun P => mem_fixTors_one_iff F (by omega))
  rw [hcard (n + 1) (by omega), hcard 1 le_rfl] at h
  have e : 2 ^ (n + 1 + 1) = 2 ^ n * 2 ^ (1 + 1) := by ring
  rw [e] at h
  exact (Nat.eq_of_mul_eq_mul_right (by positivity) h).symm

theorem finite_dblFix (n : ℕ) : Finite (dblFix F n) :=
  Nat.finite_of_card_ne_zero (by rw [card_dblFix hcard]; positivity)

theorem map_dblFix (n : ℕ) : (dblFix F (n + 1)).map (dbl X) = dblFix F n := by
  have hle : (dblFix F (n + 1)).map (dbl X) ≤ dblFix F n := by
    rintro _ ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
    exact ⟨dbl X Q, dbl_mem_fixTors F hQ, rfl⟩
  have h := card_eq_card_map_dbl_mul (dblFix F (n + 1)) (dblFix F 1) (fun P => mem_dblFix_one_iff F n)
  rw [card_dblFix hcard, card_dblFix hcard, pow_succ, pow_one] at h
  have hc : Nat.card ((dblFix F (n + 1)).map (dbl X)) = 2 ^ n :=
    (Nat.eq_of_mul_eq_mul_right (by norm_num) h).symm
  have := finite_dblFix hcard n
  exact AddSubgroup.eq_of_le_of_card_ge hle (by rw [hc, card_dblFix hcard])

/-- **A compatible family of generators** `t_n` of `D_n`, of order `2^n`. PROVED. -/
theorem exists_gen : ∃ t : ℕ → X, (∀ n, t n ∈ dblFix F n) ∧ (∀ n, t n = (2 : ℕ) • t (n + 1)) ∧
    ∀ n, addOrderOf (t n) = 2 ^ n := by
  have := finite_dblFix hcard 1
  have hnt : Nontrivial (dblFix F 1) :=
    Finite.one_lt_card_iff_nontrivial.1 (by rw [card_dblFix hcard]; norm_num)
  obtain ⟨s1, hs1⟩ := exists_ne (0 : dblFix F 1)
  have hs1ne : s1.1 ≠ 0 := fun h => hs1 (Subtype.ext h)
  have hs12 : (2 : ℕ) • s1.1 = 0 := by simpa using (dblFix_le_fixTors F 1 s1.2).2
  have ho1 : addOrderOf s1.1 = 2 ^ (0 + 1) := by
    rw [zero_add, pow_one]; exact addOrderOf_eq_prime hs12 hs1ne
  have step : ∀ (k : ℕ) (s : X), s ∈ dblFix F (k + 1) → addOrderOf s = 2 ^ (k + 1) →
      ∃ s' : X, (s' ∈ dblFix F (k + 1 + 1) ∧ addOrderOf s' = 2 ^ (k + 1 + 1)) ∧
        (2 : ℕ) • s' = s := by
    intro k s hs ho
    rw [← map_dblFix hcard (k + 1)] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    refine ⟨s', ⟨hs', ?_⟩, rfl⟩
    apply addOrderOf_eq_prime_pow
    · rw [pow_succ, mul_nsmul']
      exact nsmul_ne_zero_of_lt_addOrderOf (by positivity)
        (by show 2 ^ k < addOrderOf (dbl X s'); rw [ho]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
    · rw [pow_succ, mul_nsmul', ← ho]
      exact addOrderOf_nsmul_eq_zero _
  let u : ∀ k : ℕ, {s : X // s ∈ dblFix F (k + 1) ∧ addOrderOf s = 2 ^ (k + 1)} := fun k =>
    Nat.rec (motive := fun k => {s : X // s ∈ dblFix F (k + 1) ∧ addOrderOf s = 2 ^ (k + 1)})
      ⟨s1.1, s1.2, ho1⟩
      (fun k s => ⟨Classical.choose (step k s.1 s.2.1 s.2.2),
        (Classical.choose_spec (step k s.1 s.2.1 s.2.2)).1⟩) k
  have hu : ∀ k, (2 : ℕ) • (u (k + 1)).1 = (u k).1 := fun k =>
    (Classical.choose_spec (step k (u k).1 (u k).2.1 (u k).2.2)).2
  refine ⟨fun n => Nat.casesOn n 0 (fun k => (u k).1), fun n => ?_, fun n => ?_, fun n => ?_⟩
  · cases n with
    | zero => exact (dblFix F 0).zero_mem
    | succ k => exact (u k).2.1
  · cases n with
    | zero => exact hs12.symm
    | succ k => exact (hu k).symm
  · cases n with
    | zero => exact addOrderOf_zero
    | succ k => exact (u k).2.2

/-- **The Tate module `lim (F[2^n], ·2)` is free of rank one over `ℤ₂`**, in the form used
below. PROVED. -/
theorem tate_cyclic : ∃ t : ℕ → X, (∀ n, t n ∈ fixTors F n) ∧ (∀ n, t n = (2 : ℕ) • t (n + 1)) ∧
    t 1 ≠ 0 ∧ ∀ Q : ℕ → X, (∀ n, Q n ∈ fixTors F n) → (∀ n, Q n = (2 : ℕ) • Q (n + 1)) →
      ∃ a : ℤ_[2], ∀ n, Q n = padicRepTwo n a • t n := by
  obtain ⟨t, htD, htc, hto⟩ := exists_gen hcard
  have ht0 : ∀ n, (2 ^ n : ℕ) • t n = 0 := fun n => by
    rw [← hto n]; exact addOrderOf_nsmul_eq_zero _
  refine ⟨t, fun n => dblFix_le_fixTors F n (htD n), htc, fun h => ?_, fun Q hQ hQc => ?_⟩
  · have := hto 1
    rw [h, addOrderOf_zero] at this
    norm_num at this
  have hz : ∀ n, AddSubgroup.zmultiples (t n) = dblFix F n := fun n => by
    have := finite_dblFix hcard n
    refine AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem (htD n)) ?_
    rw [card_dblFix hcard, Nat.card_zmultiples, hto]
  have hmem : ∀ n, Q n ∈ AddSubgroup.zmultiples (t n) := fun n => by
    rw [hz n, hQc n]
    exact ⟨Q (n + 1), hQ (n + 1), rfl⟩
  choose k hk using fun n => AddSubgroup.mem_zmultiples_iff.1 (hmem n)
  have hkc : ∀ n, ((2 ^ n : ℕ) : ℤ) ∣ k (n + 1) - k n := fun n => by
    rw [← hto n]
    refine addOrderOf_dvd_iff_zsmul_eq_zero.2 ?_
    have e1 : k (n + 1) • t n = Q n := by
      rw [htc n, smul_comm (k (n + 1)) (2 : ℕ) (t (n + 1)), hk (n + 1), ← hQc n]
    rw [sub_zsmul, e1, hk n]
    abel
  obtain ⟨a, ha⟩ := exists_padicInt_of_compat_real k hkc
  exact ⟨a, fun n => by rw [padicRepTwo_nsmul_eq (ht0 n) a (k n) (ha n), hk n]⟩

end TwoTower

/-! ### The real invariants `T⁺ = H⁰(ℝ, T)` -/

section Central

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- Complex conjugation `realLocMap c ∈ G_{ℚ,S}`. -/
abbrev conjS : GKS ℚ (familyPlaces fam) := realLocMap (familyPlaces fam) complexConjR

/-- The real tower: `M_{k,i}` with `G_ℝ` acting through `realLocMap`. -/
abbrev realTower : IwTower GR := (primTower E fam hN x).restrict (realLocMap (familyPlaces fam))

/-- **`Φ_n = E^h(ℝ)[2^n]`**: the points of `E(ℚ_S)[2^n]` fixed by the twisted action
`P ↦ χ_h(c) · cP` of complex conjugation (tex 7676–7677). -/
def realFixed (n : ℕ) : AddSubgroup (Pts E fam) :=
  fixTors (AddMonoidHom.eqLocus (twAct E fam hN x (conjS fam)) (AddMonoidHom.id _)) n

/-- **Gap: `E^h(ℝ)[2^n] ≅ ℤ/2^n × ℤ/2` for `n ≥ 1`** (tex 7676–7677: "`T⁺/2^n ⊕ (T⁻/2^n)[2] =
E^h(ℝ)[2^n]`"). Printed source: Silverman, *Advanced Topics in the Arithmetic of Elliptic
Curves*, GTM 151, Cor. V.2.3.1 (`E(ℝ) ≅ ℝ/ℤ × ℤ/2ℤ` when `E[2] ⊂ E(ℝ)`), for the quadratic twist `E^h`, whose
`2`-torsion is rational for the present curve (tex 7369, 7498, 7666–7667); plus the identification
of the twisted-`realLocMap c`-fixed points of `E(ℚ_S)[2^n]` with `E^h(ℝ)[2^n]`. UNREAD. -/
def RealTwistedTorsionStructure : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nonempty (realFixed E fam hN x n ≃+ ZMod (2 ^ n) × ZMod 2)

theorem card_realFixed_of_structure (h : RealTwistedTorsionStructure E fam hN x) (n : ℕ)
    (hn : 1 ≤ n) : Nat.card (realFixed E fam hN x n) = 2 ^ (n + 1) := by
  obtain ⟨e⟩ := h n hn
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, pow_succ]

theorem cpt_conj (n : ℕ) (m : (realTower E fam hN x).M 0 n) :
    cpt E fam hN x n (complexConjR • m) =
      twAct E fam hN x (conjS fam) (cpt E fam hN x n m) := by
  have h := centralCollapse_smul E fam hN x n (conjS fam) (show PrimMod E fam hN x 0 n from m)
  exact congrArg Subtype.val h

theorem ev0_precH (n : ℕ) (c : (realTower E fam hN x).H 0 0 (n + 1)) :
    ev0 (G := GR) ((realTower E fam hN x).M 0 n) ((realTower E fam hN x).precH 0 0 n c) =
      (primTower E fam hN x).prec 0 n (ev0 (G := GR) ((realTower E fam hN x).M 0 (n + 1)) c) :=
  ev0_natural (G := GR) (H := GR) ((realTower E fam hN x).M 0 (n + 1))
    (N' := (realTower E fam hN x).M 0 n) (ContinuousMonoidHom.id GR)
    ((realTower E fam hN x).prec 0 n)
    (fun g a => (realTower E fam hN x).prec_smul 0 n g a) c

/-- The point of `Φ_n` underlying a class of `H⁰(ℝ, T)` at precision `n`. -/
def pt (y : HReal E fam hN x 0) (n : ℕ) : Pts E fam :=
  cpt E fam hN x n (ev0 (G := GR) ((realTower E fam hN x).M 0 n) (y.1 n))

theorem pt_mem (y : HReal E fam hN x 0) (n : ℕ) : pt E fam hN x y n ∈ realFixed E fam hN x n := by
  refine ⟨?_, cpt_two_pow E fam hN x n _⟩
  change twAct E fam hN x (conjS fam) (pt E fam hN x y n) = pt E fam hN x y n
  unfold pt
  rw [← cpt_conj, smul_ev0]

theorem pt_succ (y : HReal E fam hN x 0) (n : ℕ) :
    pt E fam hN x y n = (2 : ℕ) • pt E fam hN x y (n + 1) := by
  have h1 := ev0_precH E fam hN x n (y.1 (n + 1))
  rw [y.2 n] at h1
  exact (congrArg (cpt E fam hN x n) h1).trans
    (cpt_prec E fam hN x n (ev0 (G := GR) ((realTower E fam hN x).M 0 (n + 1)) (y.1 (n + 1))))

theorem pt_smul (a : ℤ_[2]) (y : HReal E fam hN x 0) (n : ℕ) :
    pt E fam hN x (a • y) n = padicRepTwo n a • pt E fam hN x y n := by
  unfold pt
  rw [padic_smul_precLim, map_nsmul]
  exact cpt_nsmul E fam hN x n _ _

theorem pt_zero (n : ℕ) : pt E fam hN x 0 n = 0 := by
  have h : ev0 (G := GR) ((realTower E fam hN x).M 0 n) ((0 : HReal E fam hN x 0).1 n) = 0 :=
    map_zero _
  exact (congrArg (cpt E fam hN x n) h).trans (cpt_zero E fam hN x n)

theorem pt_injective {y y' : HReal E fam hN x 0} (h : ∀ n, pt E fam hN x y n = pt E fam hN x y' n) :
    y = y' :=
  Subtype.ext (funext fun n => ev0_injective (G := GR) _ (cpt_injective E fam hN x n (h n)))

/-- **Every compatible family of points of `Φ_n` comes from `H⁰(ℝ, T)`.** PROVED. -/
theorem exists_pt_eq (Q : ℕ → Pts E fam) (hQ : ∀ n, Q n ∈ realFixed E fam hN x n)
    (hQc : ∀ n, Q n = (2 : ℕ) • Q (n + 1)) :
    ∃ y : HReal E fam hN x 0, ∀ n, pt E fam hN x y n = Q n := by
  have hlev : ∀ n, Q n ∈ AddSubgroup.torsionBy (Pts E fam) ((2 ^ n : ℕ) : ℤ) := fun n => by
    refine (Submodule.mem_torsionBy_iff (R := ℤ) _ _).2 ?_
    have := (hQ n).2
    exact_mod_cast this
  let m : ∀ n, (realTower E fam hN x).M 0 n := fun n =>
    (centralCollapse E fam hN x n).symm ⟨Q n, hlev n⟩
  have hcm : ∀ n, cpt E fam hN x n (m n) = Q n := fun n => by
    unfold cpt
    simp only [m, AddEquiv.apply_symm_apply]
  have hinv : ∀ n (g : GR), g • m n = m n := fun n g => by
    rcases eq_one_or_complexConjR g with rfl | rfl
    · exact one_smul _ _
    · apply cpt_injective E fam hN x n
      rw [cpt_conj, hcm]
      exact (hQ n).1
  choose c hc using fun n => exists_ev0_eq (G := GR) ((realTower E fam hN x).M 0 n) (m n) (hinv n)
  refine ⟨⟨c, fun n => ?_⟩, fun n => ?_⟩
  · apply ev0_injective (G := GR) ((realTower E fam hN x).M 0 n)
    apply cpt_injective E fam hN x n
    rw [ev0_precH]
    refine (cpt_prec E fam hN x n
      (ev0 (G := GR) ((realTower E fam hN x).M 0 (n + 1)) (c (n + 1)))).trans ?_
    rw [hc, hc, hcm, hcm]
    exact (hQc n).symm
  · exact (congrArg (cpt E fam hN x n) (hc n)).trans (hcm n)

/-- **`T⁺ = H⁰(ℝ, T)` is a nonzero cyclic `ℤ₂`-module, from `|E^h(ℝ)[2^n]| = 2^(n+1)`
(`n ≥ 1`).** PROVED from that input. -/
theorem realInvariantGenerator_of_card
    (hcard : ∀ n : ℕ, 1 ≤ n → Nat.card (realFixed E fam hN x n) = 2 ^ (n + 1)) :
    RealInvariantGenerator E fam hN x := by
  obtain ⟨t, htmem, htc, ht1, hall⟩ := tate_cyclic hcard
  obtain ⟨y0, hy0⟩ := exists_pt_eq E fam hN x t htmem htc
  refine ⟨y0, fun h => ht1 ?_, ?_⟩
  · rw [← hy0 1, h, pt_zero]
  · rw [Submodule.eq_top_iff']
    intro y
    rw [Submodule.mem_span_singleton]
    obtain ⟨a, ha⟩ := hall (pt E fam hN x y) (pt_mem E fam hN x y) (pt_succ E fam hN x y)
    exact ⟨a, pt_injective E fam hN x fun n => by rw [pt_smul, hy0, ha]⟩

/-- **`RealInvariantGenerator`** (tex 7511–7514) **from the isolated gap**
`RealTwistedTorsionStructure` (tex 7676–7677). PROVED from the gap. -/
theorem realInvariantGenerator_proof (h : RealTwistedTorsionStructure E fam hN x) :
    RealInvariantGenerator E fam hN x :=
  realInvariantGenerator_of_card E fam hN x (card_realFixed_of_structure E fam hN x h)

/-- **`RealH1KilledByTwo`** (tex 7514–7517). PROVED, with no hypotheses. -/
theorem realH1KilledByTwo_proof : RealH1KilledByTwo E fam hN x := by
  intro y
  refine Subtype.ext (funext fun i => ?_)
  change 2 • y.1 i = 0
  let e := (contCohomologyIsoOfDiscrete (k := ℤ) (G := GR)
    (M := ResMod (realLocMap (familyPlaces fam)) (posCM E fam hN x i)) 1).toLinearEquiv
  have h := two_nsmul_H1_GR_eq_zero (realRep E fam hN x i) (e (y.1 i))
  exact e.map_eq_zero_iff.1 ((map_nsmul e 2 (y.1 i)).trans h)

end Central

end ZInQ.Manuscript.Ms2AppE

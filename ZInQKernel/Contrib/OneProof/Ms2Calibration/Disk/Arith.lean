import ZInQKernel.Contrib.RC53Assist.Calibration.KummerIntegral

/-!
# The arithmetic disk orders `DiskArith` from duality, the Selmer sequence and Mordell–Weil

Proposition `ex:arith-central-calibration` (`diophantine_zq.tex`, tex 4005–4021, 4050–4060).

`DiskArith G tA shaA` asks, for the genuine finite-level Kummer Selmer complexes of the address
(`G.selH i n`, the cohomology of the Selmer complex of `M_i = (E[2^i] ⊗ A_i)(χ_h)` over `G_{K,S}`
with the actual Kummer condition at every place of `S`), that eventually
`|H⁰| = 2^{i g}`, `|H²| = 2^{i (i + s + g)}`, `|H³| = 2^{i g}` with `g = v₂ tA`, `s = v₂ shaA`.

The manuscript (tex 4005–4021): universal coefficients and the degree-zero identifications give
`H¹(C_K)_tors = 𝒜(ℚ)[2^∞]` and `0 → H¹(C_K) ⊗ ℚ₂/ℤ₂ → Sel_{2^∞} → H²(C_K)_tors → 0`;
self-duality identifies degree three with degree one; at a known simple zero the rank is one and
`Ш` is finite. Here `𝒜(ℚ) = E^{(h)}(K)`, the `K`-points of the twist (`twistPts`).

The inputs, each a separate `Prop`:

* `SelH0Invariants G` (GLUE): `|H⁰(C_i)| = |E^{(h)}(K)[2^i]|^i`. Content: `H⁰` of the Selmer
  complex is `H⁰(G_{K,S}, M_i)`, because `H⁰` of every Kummer condition is all of `H⁰(K_v, M_i)`
  (PROVED in the tree: `kummerCondition_isIso_H0`), and
  `H⁰(G_{K,S}, (E[2^i] ⊗ A_i)(χ_h)) = E^{(h)}(K)[2^i] ⊗ A_i` with `A_i ≅ (ℤ/2^i)^i`.
* `SelDualityPrint G` (PRINT, UNREAD; Nekovář, *Selmer complexes*, Astérisque 310 (2006), §6
  (duality for Selmer complexes); Milne, *Arithmetic Duality Theorems*, I.4.10 (Poitou–Tate);
  Milne ADT I.3.4 (self-orthogonality of Kummer conditions); Silverman, *AEC*, III.8 (Weil
  pairing, `M_i^∨(1) ≅ M_i` as `χ_h² = 1`)), for `K` totally imaginary: `|H³| = |H⁰|`,
  `|H²| = |H¹|`.
* `SelH1Selmer G shaA` (GLUE + PRINT, UNREAD; Silverman, *AEC*, X.4.2 (the Selmer sequence
  `0 → E(K)/2^i → Sel_{2^i} → Ш[2^i] → 0`), with `Ш(E^{(h)}/K)` finite of order `shaA`): for all
  large `i`, `|H¹(C_i)| = (|E^{(h)}(K)/2^i| · 2^{v₂ shaA})^i`. Content of the glue part:
  `H¹(C_i) = Sel_{2^i}(E^{(h)}/K) ⊗ A_i`.
* `MordellWeilRankOne G` (PRINT, UNREAD; Mordell–Weil, Silverman *AEC* VIII.6.7, with rank one at a
  known simple zero: Gross–Zagier, Invent. Math. 84 (1986); Kolyvagin, *Euler systems* (1990); the
  manuscript's `lem:forward-rank`): `E^{(h)}(K) ≅ ℤ × T` with `T` finite.
* `TorsionStable G tA`: `|E^{(h)}(K)[2^i]| = 2^{v₂ tA}` for large `i` (true for
  `tA = |E^{(h)}(K)_tors|`, finite by Mordell–Weil).

Results (PROVED): `card_mwQuot_of_rankOne` (from `E(K) ≅ ℤ × T`: `|E(K)/2^i| = 2^i |E(K)[2^i]|`)
and **`diskArith_of_inputs`**: the five inputs give `DiskArith G tA shaA`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Disk

open NumberField IsDedekindDomain
open ZInQ.Contrib.RC53Assist.Calibration
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ}

/-- The `K`-points of the twist `E^{(h)}_K` (`= 𝒜(ℚ)` for `𝒜 = Res_{K/ℚ} E^{(h)}_K`). -/
abbrev twistPts (G : GenuineKummerData K E₀ hZ) : Type :=
  (twistK G.W (hZ : K)).toAffine.Point

/-- `E^{(h)}(K)[2^n]`. -/
abbrev tors2 (G : GenuineKummerData K E₀ hZ) (n : ℕ) : AddSubgroup (twistPts G) :=
  AddSubgroup.torsionBy (twistPts G) ((2 : ℤ) ^ n)

/-- `E^{(h)}(K)/2^n`. -/
abbrev mwQuot (G : GenuineKummerData K E₀ hZ) (n : ℕ) : Type :=
  twistPts G ⧸ (zsmulAddGroupHom ((2 : ℤ) ^ n) : twistPts G →+ twistPts G).range

/-- **GLUE: `H⁰` of the genuine Selmer complex is the rational `2^i`-torsion of the twist,
tensored with `A_i`** (tex 4005–4008). -/
def SelH0Invariants (G : GenuineKummerData K E₀ hZ) : Prop :=
  ∀ i : ℕ, Nat.card (G.selH i 0) = Nat.card (tors2 G i) ^ i

/-- **PRINT (UNREAD): duality for the self-dual Kummer Selmer complexes** (Nekovář, *Selmer
complexes*, §6; Milne ADT I.4.10, I.3.4; the Weil pairing), over a totally imaginary `K`:
`|H³| = |H⁰|` and `|H²| = |H¹|`. -/
def SelDualityPrint (G : GenuineKummerData K E₀ hZ) : Prop :=
  (∀ w : InfinitePlace K, w.IsComplex) →
    ∀ i : ℕ, Nat.card (G.selH i 3) = Nat.card (G.selH i 0) ∧
      Nat.card (G.selH i 2) = Nat.card (G.selH i 1)

/-- **GLUE + PRINT (UNREAD): `H¹` is the `2^i`-Selmer group tensored with `A_i`, and the Selmer
sequence with finite `Ш` of order `shaA`** (Silverman *AEC* X.4.2; tex 4005–4012): for large
`i`, `|H¹(C_i)| = (|E^{(h)}(K)/2^i| · 2^{v₂ shaA})^i`. -/
def SelH1Selmer (G : GenuineKummerData K E₀ hZ) (shaA : ℕ) : Prop :=
  ∃ i₀ : ℕ, ∀ i ≥ i₀,
    Nat.card (G.selH i 1) = (Nat.card (mwQuot G i) * 2 ^ padicValNat 2 shaA) ^ i

/-- **PRINT (UNREAD): Mordell–Weil with rank one** (Silverman *AEC* VIII.6.7; rank one at a known
simple zero, Gross–Zagier and Kolyvagin; `lem:forward-rank`): `E^{(h)}(K) ≅ ℤ × T`, `T` finite. -/
def MordellWeilRankOne (G : GenuineKummerData K E₀ hZ) : Prop :=
  ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T), Nonempty (twistPts G ≃+ ℤ × T)

/-- The rational `2`-power torsion stabilizes at `2^{v₂ tA}`. -/
def TorsionStable (G : GenuineKummerData K E₀ hZ) (tA : ℕ) : Prop :=
  ∃ i₀ : ℕ, ∀ i ≥ i₀, Nat.card (tors2 G i) = 2 ^ padicValNat 2 tA

section Counting

variable {P : Type*} [AddCommGroup P]

theorem mem_torsionBy' {A : Type*} [AddCommGroup A] (n : ℤ) (x : A) :
    x ∈ AddSubgroup.torsionBy A n ↔ n • x = 0 := Iff.rfl

/-- For a finite abelian group, `|T/nT| = |T[n]|`. PROVED. -/
theorem card_quot_range_eq_card_torsionBy {T : Type*} [AddCommGroup T] [Finite T] (n : ℤ) :
    Nat.card (T ⧸ (zsmulAddGroupHom n : T →+ T).range) =
      Nat.card (AddSubgroup.torsionBy T n) := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (zsmulAddGroupHom n : T →+ T).range
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (zsmulAddGroupHom n : T →+ T).ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange
    (zsmulAddGroupHom n : T →+ T)).toEquiv] at h2
  have hker : (zsmulAddGroupHom n : T →+ T).ker = AddSubgroup.torsionBy T n := by
    ext x; simp
  rw [← hker]
  have hpos : 0 < Nat.card (zsmulAddGroupHom n : T →+ T).range := Nat.card_pos
  have h3 : Nat.card (T ⧸ (zsmulAddGroupHom n : T →+ T).range) *
        Nat.card (zsmulAddGroupHom n : T →+ T).range =
      Nat.card (zsmulAddGroupHom n : T →+ T).ker *
        Nat.card (zsmulAddGroupHom n : T →+ T).range := by
    rw [← h1, mul_comm, ← h2]
  exact Nat.eq_of_mul_eq_mul_right hpos h3

/-- `|(ℤ × T)/n| = |ℤ/n| · |T/n|` and `(ℤ × T)[n] ≅ T[n]` for `n ≠ 0`: the counting identity
`|P/2^i| = 2^i |P[2^i]|` for `P ≅ ℤ × T`, `T` finite. PROVED. -/
theorem card_quot_eq_of_equiv {T : Type} [AddCommGroup T] [Finite T] (e : P ≃+ ℤ × T) (i : ℕ) :
    Nat.card (P ⧸ (zsmulAddGroupHom ((2 : ℤ) ^ i) : P →+ P).range) =
      2 ^ i * Nat.card (AddSubgroup.torsionBy P ((2 : ℤ) ^ i)) := by
  set n : ℤ := (2 : ℤ) ^ i with hn
  have hn0 : n ≠ 0 := pow_ne_zero _ two_ne_zero
  -- the range in `P` corresponds to `nℤ × nT`
  have hmap : ((zsmulAddGroupHom n : P →+ P).range).map (e : P →+ ℤ × T) =
      (AddSubgroup.zmultiples n).prod (zsmulAddGroupHom n : T →+ T).range := by
    ext ⟨a, t⟩
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, zsmulAddGroupHom_apply,
      AddSubgroup.mem_prod, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩
      have : e (n • x) = n • e x := map_zsmul e n x
      have hx' : e (n • x) = (a, t) := hx
      rw [hx'] at this
      refine ⟨⟨(e x).1, ?_⟩, ⟨(e x).2, ?_⟩⟩
      · have := congrArg Prod.fst this; simp at this; rw [this, smul_eq_mul, mul_comm]
      · have := congrArg Prod.snd this; simp at this; exact this.symm
    · rintro ⟨⟨k, hk⟩, ⟨y, hy⟩⟩
      refine ⟨n • e.symm (k, y), ⟨e.symm (k, y), rfl⟩, ?_⟩
      show e (n • e.symm (k, y)) = (a, t)
      rw [map_zsmul, AddEquiv.apply_symm_apply]
      ext
      · simp [← hk, mul_comm]
      · simp [← hy]
  have hq := Nat.card_congr (QuotientAddGroup.congr _ _ e hmap).toEquiv
  rw [hq]
  have hidx : Nat.card ((ℤ × T) ⧸ (AddSubgroup.zmultiples n).prod
      (zsmulAddGroupHom n : T →+ T).range) =
      (AddSubgroup.zmultiples n).index * ((zsmulAddGroupHom n : T →+ T).range).index := by
    rw [← AddSubgroup.index_prod]; rfl
  rw [hidx, Int.index_zmultiples]
  -- torsion
  have htors : Nat.card (AddSubgroup.torsionBy P n) =
      Nat.card (AddSubgroup.torsionBy T n) := by
    refine Nat.card_congr ⟨fun x => ⟨(e x.1).2, ?_⟩, fun y => ⟨e.symm (0, y.1), ?_⟩, ?_, ?_⟩
    · have hx := x.2
      rw [mem_torsionBy'] at hx ⊢
      have := congrArg (fun z => (e z).2) hx
      simp only [map_zsmul, map_zero, Prod.smul_snd, Prod.snd_zero] at this
      exact this
    · have hy := y.2
      rw [mem_torsionBy'] at hy ⊢
      apply e.injective
      rw [map_zsmul, AddEquiv.apply_symm_apply, map_zero]
      ext <;> simp [hy]
    · intro x
      apply Subtype.ext
      apply e.injective
      rw [AddEquiv.apply_symm_apply]
      have hx := x.2
      rw [mem_torsionBy'] at hx
      have h1 := congrArg (fun z => (e z).1) hx
      simp only [map_zsmul, Prod.smul_fst, map_zero, Prod.fst_zero, smul_eq_mul] at h1
      have h0 : (e x.1).1 = 0 := by
        rcases mul_eq_zero.1 h1 with h | h
        · exact absurd h hn0
        · exact h
      ext
      · simp [h0]
      · rfl
    · intro y; apply Subtype.ext; simp
  rw [htors, ← card_quot_range_eq_card_torsionBy n, AddSubgroup.index]
  congr 1

end Counting

/-- **From Mordell–Weil with rank one: `|E^{(h)}(K)/2^i| = 2^i · |E^{(h)}(K)[2^i]|`.** PROVED. -/
theorem card_mwQuot_of_rankOne {G : GenuineKummerData K E₀ hZ} (hMW : MordellWeilRankOne G)
    (i : ℕ) : Nat.card (mwQuot G i) = 2 ^ i * Nat.card (tors2 G i) := by
  obtain ⟨T, _, _, ⟨e⟩⟩ := hMW
  exact card_quot_eq_of_equiv e i

/-- **`DiskArith` from duality, the Selmer sequence, Mordell–Weil with rank one and the
stable torsion** (tex 4005–4021). PROVED from the stated inputs. -/
theorem diskArith_of_inputs {G : GenuineKummerData K E₀ hZ} {tA shaA : ℕ}
    (hK : ∀ w : InfinitePlace K, w.IsComplex)
    (h0 : SelH0Invariants G) (hD : SelDualityPrint G) (hS : SelH1Selmer G shaA)
    (hMW : MordellWeilRankOne G) (hT : TorsionStable G tA) : DiskArith G tA shaA := by
  obtain ⟨a, ha⟩ := hT
  obtain ⟨b, hb⟩ := hS
  have hD' := hD hK
  have H0 : ∀ i ≥ a, Nat.card (G.selH i 0) = 2 ^ (padicValNat 2 tA * i) := by
    intro i hi
    rw [h0 i, ha i hi, ← pow_mul]
  refine ⟨⟨a, H0⟩, ⟨a + b, fun i hi => ?_⟩, ⟨a, fun i hi => ?_⟩⟩
  · rw [(hD' i).2, hb i (by omega), card_mwQuot_of_rankOne hMW i, ha i (by omega), ← pow_add,
      ← pow_add, ← pow_mul]
    congr 1
    ring
  · rw [(hD' i).1, H0 i hi]

end ZInQ.Contrib.OneProof.Ms2Calibration.Disk

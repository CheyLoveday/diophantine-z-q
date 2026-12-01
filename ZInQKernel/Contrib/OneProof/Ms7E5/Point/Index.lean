import ZInQKernel.Contrib.OneProof.Ms6Final.Final

/-!
# Lane E5: the index valuation of a point in a rank-one group

Manuscript `diophantine_zq.tex`, tex 2411–2416 (the index `j_rc(h, k)` of the ring-class point in
its native rank-one lattice: "write `P_D = m_D G + T` …, `j = v₂(m_D)`", tex 9422–9427) and
Lemma `ex:arith-central-specialization` (tex 3895–3986: "on a rank-one Mordell–Weil free lattice,
both free-line coefficients consequently have valuation `j_rc(h, k) + v₂(Lm)`").

The tree defines the index valuation as `GenusOdd.twoDivIndex M x`, the supremum of the `e` such
that `x − 2^e G` is torsion for some `G ∈ M`. Here:

* `twoDivIndex_top_eq` (PROVED): in a group with a free generator `g` (`G/G_tors = ℤ g`), for
  `x` with `x − n g` torsion and `n ≠ 0`, `twoDivIndex ⊤ x = v₂ n`;
* `twoDivIndex_top_of_torsion` (PROVED): a torsion `x` has index `⊤`;
* `twoDivIndex_hom`, `twoDivIndex_equiv` (PROVED): an injective homomorphism `A → B` with image a
  subgroup `M` (in particular an isomorphism `A ≃ M`) preserves the index:
  `twoDivIndex M (ψ a) = twoDivIndex ⊤ a`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E5.Point

open ZInQ.Contrib.CloudB3RC53.GenusOdd (twoDivIndex)
open ZInQ.Manuscript.RC.Height (IsFreeGenerator)

attribute [local instance] Nat.fact_prime_two

variable {A : Type*} [AddCommGroup A]

/-- A difference of torsion elements is torsion. Kind: PROVED. -/
theorem isOfFinAddOrder_sub {x y : A} (hx : IsOfFinAddOrder x) (hy : IsOfFinAddOrder y) :
    IsOfFinAddOrder (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

/-- **The divisibility predicate behind the index**: `x − 2^e G` is torsion for some `G` exactly
when `2^e ∣ n`, for `x − n g` torsion and `g` a free generator. Kind: PROVED. -/
theorem exists_torsion_iff {g x : A} (hg : IsFreeGenerator g) {n : ℤ}
    (hx : IsOfFinAddOrder (x - n • g)) (e : ℕ) :
    (∃ G ∈ (⊤ : AddSubgroup A), IsOfFinAddOrder (x - 2 ^ e • G)) ↔ (2 : ℤ) ^ e ∣ n := by
  constructor
  · rintro ⟨G, -, hG⟩
    obtain ⟨k, hk⟩ := hg.2 G
    have hsum : IsOfFinAddOrder ((n - 2 ^ e * k) • g) := by
      have h1 : (n - 2 ^ e * k) • g =
          (x - 2 ^ e • G) - (x - n • g) + ((2 : ℤ) ^ e) • (G - k • g) := by
        rw [smul_sub, sub_smul, mul_smul]
        have : (2 : ℤ) ^ e • G = 2 ^ e • G := by
          rw [show ((2 : ℤ) ^ e) = ((2 ^ e : ℕ) : ℤ) by push_cast; rfl, natCast_zsmul]
        rw [this]; abel
      rw [h1]
      exact (isOfFinAddOrder_sub hG hx).add hk.zsmul
    by_contra hdvd
    have hc : n - 2 ^ e * k ≠ 0 := by
      intro h0; apply hdvd; exact ⟨k, by linarith⟩
    apply hg.1
    obtain ⟨m, hm0, hm⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp hsum
    rw [← mul_smul] at hm
    exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨m * (n - 2 ^ e * k), mul_ne_zero hm0 hc, hm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m • g, AddSubgroup.mem_top _, ?_⟩
    have : x - 2 ^ e • (m • g) = x - (2 ^ e * m) • g := by
      rw [mul_smul, show ((2 : ℤ) ^ e) = ((2 ^ e : ℕ) : ℤ) by push_cast; rfl, natCast_zsmul]
    rw [this]; exact hx

/-- **The index of `x = n g + T` in a rank-one group is `v₂ n`** (tex 2416, 9422). Kind:
PROVED. -/
theorem twoDivIndex_top_eq {g x : A} (hg : IsFreeGenerator g) {n : ℤ} (hn : n ≠ 0)
    (hx : IsOfFinAddOrder (x - n • g)) :
    twoDivIndex (⊤ : AddSubgroup A) x = ((padicValInt 2 n : ℕ) : ℕ∞) := by
  unfold twoDivIndex
  apply le_antisymm
  · refine iSup_le fun e => iSup_le fun he => ?_
    have h2 := (exists_torsion_iff hg hx e).mp he
    rcases (padicValInt_dvd_iff (p := 2) e n).mp (by exact_mod_cast h2) with h | h
    · exact absurd h hn
    · exact_mod_cast h
  · refine le_iSup₂_of_le (padicValInt 2 n) ?_ le_rfl
    rw [exists_torsion_iff hg hx]
    have := (padicValInt_dvd_iff (p := 2) (padicValInt 2 n) n).mpr (Or.inr le_rfl)
    exact_mod_cast this

/-- **A torsion point has index `⊤`.** Kind: PROVED. -/
theorem twoDivIndex_top_of_torsion {x : A} (hx : IsOfFinAddOrder x) :
    twoDivIndex (⊤ : AddSubgroup A) x = ⊤ := by
  have key : ∀ m : ℕ, (m : ℕ∞) ≤ twoDivIndex (⊤ : AddSubgroup A) x := fun m => by
    unfold twoDivIndex
    exact le_iSup₂_of_le m ⟨0, AddSubgroup.mem_top _, by simpa using hx⟩ le_rfl
  by_contra hne
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
  have h1 := key (n + 1)
  rw [← hn] at h1
  exact absurd (Nat.cast_le.mp h1) (by omega)

/-- **An injective homomorphism with image a subgroup `M` preserves the index.** Kind:
PROVED. -/
theorem twoDivIndex_hom {B : Type*} [AddCommGroup B] (M : AddSubgroup B) (f : A →+ B)
    (hf : Function.Injective f) (hM : ∀ z : B, z ∈ M ↔ ∃ a, f a = z) (a : A) :
    twoDivIndex M (f a) = twoDivIndex (⊤ : AddSubgroup A) a := by
  have hfin : ∀ z : A, IsOfFinAddOrder (f z) ↔ IsOfFinAddOrder z := fun z => by
    rw [← addOrderOf_pos_iff, ← addOrderOf_pos_iff, addOrderOf_injective f hf]
  unfold twoDivIndex
  refine iSup_congr fun e => iSup_congr_Prop ?_ (fun _ => rfl)
  constructor
  · rintro ⟨G, hG, hT⟩
    obtain ⟨G', rfl⟩ := (hM G).mp hG
    refine ⟨G', AddSubgroup.mem_top _, ?_⟩
    rw [← hfin, map_sub, map_nsmul]; exact hT
  · rintro ⟨G, -, hT⟩
    refine ⟨f G, (hM _).mpr ⟨G, rfl⟩, ?_⟩
    rw [← map_nsmul, ← map_sub, hfin]; exact hT

/-- **An additive isomorphism onto a subgroup preserves the index.** Kind: PROVED. -/
theorem twoDivIndex_equiv {B : Type*} [AddCommGroup B] (M : AddSubgroup B) (ψ : A ≃+ M) (a : A) :
    twoDivIndex M ((ψ a : M) : B) = twoDivIndex (⊤ : AddSubgroup A) a := by
  let f : A →+ B := M.subtype.comp ψ.toAddMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp ψ.injective
  have hfin : ∀ z : A, IsOfFinAddOrder (f z) ↔ IsOfFinAddOrder z := fun z => by
    rw [← addOrderOf_pos_iff, ← addOrderOf_pos_iff, addOrderOf_injective f hf]
  unfold twoDivIndex
  refine iSup_congr fun e => iSup_congr_Prop ?_ (fun _ => rfl)
  constructor
  · rintro ⟨G, hG, hT⟩
    refine ⟨ψ.symm ⟨G, hG⟩, AddSubgroup.mem_top _, ?_⟩
    rw [← hfin]
    have : f (a - 2 ^ e • ψ.symm ⟨G, hG⟩) = ((ψ a : M) : B) - 2 ^ e • G := by
      simp [f]
    rw [this]; exact hT
  · rintro ⟨G, -, hT⟩
    refine ⟨f G, (ψ G).2, ?_⟩
    have : ((ψ a : M) : B) - 2 ^ e • f G = f (a - 2 ^ e • G) := by simp [f]
    rw [this, hfin]; exact hT

end ZInQ.Contrib.OneProof.Ms7E5.Point

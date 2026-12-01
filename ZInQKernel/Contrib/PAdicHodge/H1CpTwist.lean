import ZInQKernel.Contrib.PAdicHodge.FilZeroHT
import ZInQKernel.Contrib.PAdicHodge.LogChi
import ZInQKernel.Contrib.PAdicHodge.BdRQuotTensor

/-!
# `H¹(G_K, ℂ_p(i) ⊗ V)` for a de Rham representation, from Tate–Sen

Let `V` be a finite-dimensional de Rham representation of `G_K` (`K/ℚ_p` finite). For every
`i : ℤ`, every continuous cocycle `z : G_K → ℂ_p ⊗ V` for the twisted action `cpTensorAct V i`
(continuity for the product topology `tensorTopology` through a basis of `V`) is cohomologous to
`g ↦ log χ(g) · w` for some `w ∈ (ℂ_p(i) ⊗ V)^{G_K}` (`h1CpTwist_of_tateSen`). The inputs are the
Tate–Sen statement `TateSenH1`, the cyclotomic law for `t` (`TGalois`), `B_dR^{G_K} = K`
(`BdRInvK`) and de Rhamness.

## The proof

* For each `j`, a maximal `K`-independent finite subset `s j` of `Xⱼ = (ℂ_p(j) ⊗ V)^{G_K}`
  (`CpTwistH1.exists_KBasis`) spans `Xⱼ` over `K`; so `Xⱼ` is finite-dimensional with
  `dim_{ℚ_p} Xⱼ ≤ [K : ℚ_p] · #(s j)`.
* The union of the `s j` is `ℂ_p`-independent (`linearIndependent_cp_of_twists`), so it has at most
  `dim V` elements; and `∑ⱼ dim_{ℚ_p} Xⱼ ≥ dim_{ℚ_p} D_dR(V) = [K : ℚ_p] · dim V`
  (`finrank_Fil_le_succ` along the finite filtration). Hence the union is a `ℂ_p`-basis of
  `ℂ_p ⊗ V` made of twisted invariants (`CpTwistH1.exists_twistBasis`).
* In this basis the coordinates of `z` are continuous cocycles `G_K → ℂ_p` twisted by `i − j`, and
  `TateSenH1` computes them.

## Main results

* `h1CpTwist_of_tateSen`.
* In `CpTwistH1`: `exists_KBasis`, `card_le_of_KIndep`, `finite_Xinv`, `finrank_Xinv_le_card`,
  `exists_twistFamily`, `exists_twistBasis`; the Hodge–Tate inequality `sum_finrank_Xinv_le`
  (`∑ⱼ dim_{ℚ_p} Xⱼ ≤ [K : ℚ_p] · dim V` over any finite range of degrees) and, for de Rham `V`,
  the equality `sum_finrank_Xinv_eq` over the range of the filtration (with
  `le_sum_finrank_Xinv`).
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

namespace CpTwistH1

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  {V : TopRep.{u} ℚ_[p] (GK p K)}

variable (K) in
/-- `K ⊆ ℚ̄_p ⊆ ℂ_p`, as a map of `ℚ_p`-algebras. -/
def kAlg : K →ₐ[ℚ_[p]] ℂ_[p] :=
  IsScalarTower.toAlgHom ℚ_[p] K ℂ_[p]

/-- `kAlg K k` is `k`, viewed in `ℂ_p`. -/
theorem kAlg_apply (k : K) : kAlg K k = ((k : PadicAlgCl p) : ℂ_[p]) :=
  rfl

/-- Elements of `K` are fixed by `G_K` in `ℂ_p`. -/
theorem cpAct_kAlg (g : GK p K) (k : K) : cpAct p (g : GQp p) (kAlg K k) = kAlg K k := by
  rw [kAlg_apply, cpAct_coe, (IntermediateField.mem_fixingSubgroup_iff K (g : GQp p)).1 g.2 _ k.2]

/-- `dim_{ℂ_p} (ℂ_p ⊗ V) = dim_{ℚ_p} V`. -/
theorem finrank_cp_tensor [FiniteDimensional ℚ_[p] V] :
    Module.finrank ℂ_[p] (ℂ_[p] ⊗[ℚ_[p]] V) = Module.finrank ℚ_[p] V :=
  Module.finrank_baseChange

/-- A finite set of vectors of `ℂ_p ⊗ V` with no nontrivial `K`-linear relation, `K ⊆ ℂ_p` acting
on the left factor. -/
def KIndep (s : Finset (ℂ_[p] ⊗[ℚ_[p]] V)) : Prop :=
  ∀ c : ℂ_[p] ⊗[ℚ_[p]] V → K, ∑ y ∈ s, kAlg K (c y) • y = 0 → ∀ y ∈ s, c y = 0

/-- `K`-independence, for relations indexed by subsets of `s` itself. -/
theorem KIndep.sub {s : Finset (ℂ_[p] ⊗[ℚ_[p]] V)} (hs : KIndep s) (t : Finset s) (k : s → K)
    (hk : ∑ y ∈ t, kAlg K (k y) • (y : ℂ_[p] ⊗[ℚ_[p]] V) = 0) : ∀ y ∈ t, k y = 0 := by
  classical
  let c : ℂ_[p] ⊗[ℚ_[p]] V → K := fun v =>
    if h : v ∈ s then (if (⟨v, h⟩ : s) ∈ t then k ⟨v, h⟩ else 0) else 0
  have hcv : ∀ v : s, c v = if v ∈ t then k v else 0 := fun v => by
    simp [c, v.2]
  have hc : ∑ v ∈ s, kAlg K (c v) • v = 0 := by
    rw [← Finset.sum_attach s (fun v => kAlg K (c v) • v)]
    have e : ∀ v : s, kAlg K (c v) • (v : ℂ_[p] ⊗[ℚ_[p]] V) =
        if v ∈ t then kAlg K (k v) • (v : ℂ_[p] ⊗[ℚ_[p]] V) else 0 := fun v => by
      rw [hcv v]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun v _ => e v), Finset.sum_ite_mem,
      Finset.inter_eq_right.2 (fun x _ => Finset.mem_attach s x), hk]
  intro y hy
  have h := hs c hc y y.2
  simpa [hcv y, hy] using h

/-- **At most `dim V` elements**: a `K`-independent subset of `(ℂ_p(j) ⊗ V)^{G_K}` is
`ℂ_p`-independent (`linearIndependent_cp_of_twists`), so it has at most `dim_{ℚ_p} V` elements. -/
theorem card_le_of_KIndep [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] {j : ℤ}
    {s : Finset (ℂ_[p] ⊗[ℚ_[p]] V)} (hsX : ∀ y ∈ s, y ∈ Xinv V j) (hs : KIndep s) :
    s.card ≤ Module.finrank ℚ_[p] V := by
  have hli : LinearIndependent ℂ_[p] (fun y : s => (y : ℂ_[p] ⊗[ℚ_[p]] V)) :=
    linearIndependent_cp_of_twists (fun _ => j) _ (fun y g => hsX y y.2 g)
      (fun t k _ hk => hs.sub t k (by simpa only [kAlg_apply] using hk))
  have h := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe, finrank_cp_tensor] at h

/-- Adding a vector outside the `K`-span keeps a set `K`-independent. -/
theorem KIndep.insert [DecidableEq (ℂ_[p] ⊗[ℚ_[p]] V)] {s : Finset (ℂ_[p] ⊗[ℚ_[p]] V)}
    (hs : KIndep s) {x : ℂ_[p] ⊗[ℚ_[p]] V}
    (hx : ¬ ∃ c : ℂ_[p] ⊗[ℚ_[p]] V → K, x = ∑ y ∈ s, kAlg K (c y) • y) (hxs : x ∉ s) :
    KIndep (insert x s) := by
  intro c hc
  rw [Finset.sum_insert hxs] at hc
  have hcx : c x = 0 := by
    by_contra hne
    apply hx
    have hu : kAlg K (c x) ≠ 0 := (map_ne_zero (kAlg K)).2 hne
    have h1 : kAlg K (c x) • x = -∑ y ∈ s, kAlg K (c y) • y := eq_neg_of_add_eq_zero_left hc
    refine ⟨fun y => -(c y) / c x, ?_⟩
    calc x = (kAlg K (c x))⁻¹ • (kAlg K (c x) • x) := by
          rw [smul_smul, inv_mul_cancel₀ hu, one_smul]
      _ = ∑ y ∈ s, kAlg K (-(c y) / c x) • y := by
          rw [h1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [smul_smul, ← neg_smul, map_div₀, map_neg]
          congr 1
          ring
  rw [hcx, map_zero, zero_smul, zero_add] at hc
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hcx
  · exact hs c hc y hy

/-- **`K`-bases of the twisted invariants**: for each `j`, a `K`-independent finite subset of
`(ℂ_p(j) ⊗ V)^{G_K}` whose `K`-span contains `(ℂ_p(j) ⊗ V)^{G_K}`. -/
theorem exists_KBasis [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] (j : ℤ) :
    ∃ s : Finset (ℂ_[p] ⊗[ℚ_[p]] V), (∀ y ∈ s, y ∈ Xinv V j) ∧ KIndep s ∧
      ∀ x ∈ Xinv V j, ∃ c : ℂ_[p] ⊗[ℚ_[p]] V → K, x = ∑ y ∈ s, kAlg K (c y) • y := by
  classical
  let P : ℕ → Prop := fun m => ∃ s : Finset (ℂ_[p] ⊗[ℚ_[p]] V),
    (∀ y ∈ s, y ∈ Xinv V j) ∧ KIndep s ∧ s.card = m
  have hP0 : P 0 := ⟨∅, fun y hy => absurd hy (Finset.notMem_empty y),
    fun c _ y hy => absurd hy (Finset.notMem_empty y), rfl⟩
  obtain ⟨s, hsX, hs, hcard⟩ :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le (Module.finrank ℚ_[p] V)) hP0
  refine ⟨s, hsX, hs, fun x hx => ?_⟩
  by_contra hne
  have hxs : x ∉ s := fun h => hne ⟨fun y => if y = x then 1 else 0, by
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun h' => absurd h h')]
    simp⟩
  have hins := hs.insert hne hxs
  have hinsX : ∀ y ∈ insert x s, y ∈ Xinv V j := fun y hy => by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hx
    · exact hsX y hy
  have hle := card_le_of_KIndep hinsX hins
  rw [Finset.card_insert_of_notMem hxs] at hle
  have hP : P (s.card + 1) := ⟨insert x s, hinsX, hins, Finset.card_insert_of_notMem hxs⟩
  have := Nat.le_findGreatest hle hP
  omega

/-- `k ↦ ∑_{y ∈ s} k(y) · y`, from `K`-coefficients on `s`, as a `ℚ_p`-linear map. -/
def combo (s : Finset (ℂ_[p] ⊗[ℚ_[p]] V)) : (s → K) →ₗ[ℚ_[p]] ℂ_[p] ⊗[ℚ_[p]] V where
  toFun k := ∑ y : s, kAlg K (k y) • (y : ℂ_[p] ⊗[ℚ_[p]] V)
  map_add' k k' := by simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' q k := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Pi.smul_apply, Algebra.smul_def q (k y), map_mul, AlgHom.commutes, ← Algebra.smul_def,
      smul_assoc]

/-- The `K`-span of `s` is the range of `combo s`. -/
theorem le_range_combo {j : ℤ} {s : Finset (ℂ_[p] ⊗[ℚ_[p]] V)}
    (hspan : ∀ x ∈ Xinv V j, ∃ c : ℂ_[p] ⊗[ℚ_[p]] V → K, x = ∑ y ∈ s, kAlg K (c y) • y) :
    Xinv V j ≤ LinearMap.range (combo s) := by
  intro x hx
  obtain ⟨c, rfl⟩ := hspan x hx
  exact ⟨fun y => c y, Finset.sum_coe_sort s (fun y => kAlg K (c y) • y)⟩

/-- **`(ℂ_p(j) ⊗ V)^{G_K}` is finite-dimensional.** -/
theorem finite_Xinv [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] (j : ℤ) :
    Module.Finite ℚ_[p] (Xinv V j) := by
  obtain ⟨s, -, -, hspan⟩ := exists_KBasis (V := V) j
  exact Submodule.finiteDimensional_of_le (le_range_combo hspan)

/-- `dim_{ℚ_p} (ℂ_p(j) ⊗ V)^{G_K} ≤ [K : ℚ_p] · #s` for a finite `s` whose `K`-span contains it. -/
theorem finrank_Xinv_le_card [FiniteDimensional ℚ_[p] K] {j : ℤ}
    {s : Finset (ℂ_[p] ⊗[ℚ_[p]] V)}
    (hspan : ∀ x ∈ Xinv V j, ∃ c : ℂ_[p] ⊗[ℚ_[p]] V → K, x = ∑ y ∈ s, kAlg K (c y) • y) :
    Module.finrank ℚ_[p] (Xinv V j) ≤ Module.finrank ℚ_[p] K * s.card := by
  calc Module.finrank ℚ_[p] (Xinv V j)
      ≤ Module.finrank ℚ_[p] (LinearMap.range (combo s)) :=
        Submodule.finrank_mono (le_range_combo hspan)
    _ ≤ Module.finrank ℚ_[p] (s → K) := LinearMap.finrank_range_le _
    _ = Module.finrank ℚ_[p] K * s.card := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          smul_eq_mul, mul_comm]

section Count

variable [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V]

/-- The filtration telescopes: `dim Fil^{-M} ≤ dim Fil^{-M+t} + ∑_{k < t} dim X_{-M+k}`, where
`X_j = (ℂ_p(j) ⊗ V)^{G_K}` (`finrank_Fil_le_succ`). -/
theorem finrank_Fil_le_sum (hK : BdRInvK p K) (hgal : TGalois p) (M t : ℕ) :
    Module.finrank ℚ_[p] (Fil V (-(M : ℤ))) ≤
      Module.finrank ℚ_[p] (Fil V (-(M : ℤ) + t)) +
        ∑ k ∈ Finset.range t, Module.finrank ℚ_[p] (Xinv V (-(M : ℤ) + k)) := by
  induction t with
  | zero =>
    have e : -(M : ℤ) + ((0 : ℕ) : ℤ) = -(M : ℤ) := by simp
    rw [e, Finset.sum_range_zero, add_zero]
  | succ t ih =>
    have h := finrank_Fil_le_succ hK hgal (finite_Xinv (V := V)) (-(M : ℤ) + t)
    have e : -(M : ℤ) + t + 1 = -(M : ℤ) + ((t + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h
    rw [Finset.sum_range_succ]
    omega

/-- **The twisted invariants are large**: if `Fil^{-M} D_dR(V) = D_dR(V)` and `Fil^N D_dR(V) = 0`,
then `∑_{k < M + N} dim_{ℚ_p} (ℂ_p(k - M) ⊗ V)^{G_K} ≥ [K : ℚ_p] · dim V` for de Rham `V`. -/
theorem le_sum_finrank_Xinv (hK : BdRInvK p K) (hgal : TGalois p) (hV : IsDeRham V) {M N : ℕ}
    (hM : Fil V (-(M : ℤ)) = ⊤) (hN : Fil V (N : ℤ) = ⊥) :
    Module.finrank ℚ_[p] K * Module.finrank ℚ_[p] V ≤
      ∑ k ∈ Finset.range (M + N), Module.finrank ℚ_[p] (Xinv V (-(M : ℤ) + k)) := by
  have h := finrank_Fil_le_sum (V := V) hK hgal M (M + N)
  have e : -(M : ℤ) + ((M + N : ℕ) : ℤ) = N := by push_cast; ring
  rw [e, hN, finrank_bot, zero_add, hM, finrank_top] at h
  rwa [show Module.finrank ℚ_[p] (DdR V) = _ from hV] at h

/-- **Twisted invariants in finitely many degrees are jointly independent**: for `M T : ℕ`, a finite
`ℂ_p`-independent family `b` of twisted invariants (`b l ∈ (ℂ_p(deg l) ⊗ V)^{G_K}`) whose size `#L`
satisfies `∑_{k < T} dim_{ℚ_p} (ℂ_p(k - M) ⊗ V)^{G_K} ≤ [K : ℚ_p] · #L`. -/
theorem exists_twistFamily (M T : ℕ) :
    ∃ (L : Type u) (_ : Fintype L) (deg : L → ℤ) (b : L → ℂ_[p] ⊗[ℚ_[p]] V),
      (∀ l, b l ∈ Xinv V (deg l)) ∧ LinearIndependent ℂ_[p] b ∧
      ∑ k ∈ Finset.range T, Module.finrank ℚ_[p] (Xinv V (-(M : ℤ) + k)) ≤
        Module.finrank ℚ_[p] K * Fintype.card L := by
  classical
  choose s hsX hs hspan using fun j => exists_KBasis (V := V) j
  let dg : Fin T → ℤ := fun k => -(M : ℤ) + (k : ℕ)
  let L := Σ k : Fin T, ↥(s (dg k))
  let deg : L → ℤ := fun l => dg l.1
  let b : L → ℂ_[p] ⊗[ℚ_[p]] V := fun l => (l.2 : ℂ_[p] ⊗[ℚ_[p]] V)
  have hbX : ∀ l, b l ∈ Xinv V (deg l) := fun l => hsX (dg l.1) l.2 l.2.2
  have hli : LinearIndependent ℂ_[p] b := by
    refine linearIndependent_cp_of_twists deg b (fun l g => hbX l g) ?_
    intro t k hdeg hk l₀ hl₀
    have hfst : ∀ l ∈ t, l.1 = l₀.1 := fun l hl => by
      have h := hdeg l hl l₀ hl₀
      change -(M : ℤ) + ((l.1 : ℕ) : ℤ) = -(M : ℤ) + ((l₀.1 : ℕ) : ℤ) at h
      exact Fin.ext (by exact_mod_cast add_left_cancel h)
    let f : ↥(s (dg l₀.1)) → L := fun v => ⟨l₀.1, v⟩
    have hinj : Set.InjOn f (f ⁻¹' (t : Set L)) := fun a _ b _ h => by
      have h' : (⟨l₀.1, a⟩ : L) = ⟨l₀.1, b⟩ := h
      exact eq_of_heq (Sigma.mk.inj h').2
    have hsum := Finset.sum_preimage f t hinj
      (fun l => ((k l : PadicAlgCl p) : ℂ_[p]) • b l) (fun l hl hr => by
        exfalso
        apply hr
        obtain ⟨a, v⟩ := l
        have ha : a = l₀.1 := hfst ⟨a, v⟩ hl
        subst ha
        exact ⟨v, rfl⟩)
    rw [hk] at hsum
    have h0 := (hs (dg l₀.1)).sub (t.preimage f hinj) (fun v => k ⟨l₀.1, v⟩)
      (by simpa only [kAlg_apply] using hsum)
    exact h0 l₀.2 (Finset.mem_preimage.2 hl₀)
  have hcardL : Fintype.card L = ∑ k ∈ Finset.range T, (s (-(M : ℤ) + k)).card := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe]
    exact Fin.sum_univ_eq_sum_range (fun k => (s (-(M : ℤ) + k)).card) T
  refine ⟨L, inferInstance, deg, b, hbX, hli, ?_⟩
  rw [hcardL, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => finrank_Xinv_le_card (hspan _)

/-- **The Hodge–Tate inequality, in `ℚ_p`-dimensions**: for all `M T : ℕ`,
`∑_{k < T} dim_{ℚ_p} (ℂ_p(k - M) ⊗ V)^{G_K} ≤ [K : ℚ_p] · dim_{ℚ_p} V`. -/
theorem sum_finrank_Xinv_le (M T : ℕ) :
    ∑ k ∈ Finset.range T, Module.finrank ℚ_[p] (Xinv V (-(M : ℤ) + k)) ≤
      Module.finrank ℚ_[p] K * Module.finrank ℚ_[p] V := by
  obtain ⟨L, _, deg, b, -, hli, hle⟩ := exists_twistFamily (V := V) M T
  have h := hli.fintype_card_le_finrank
  rw [finrank_cp_tensor] at h
  exact hle.trans (Nat.mul_le_mul_left _ h)

/-- **The twisted invariants of a de Rham representation have full dimension**: if
`Fil^{-M} D_dR(V) = D_dR(V)` and `Fil^N D_dR(V) = 0`, then
`∑_{k < M + N} dim_{ℚ_p} (ℂ_p(k - M) ⊗ V)^{G_K} = [K : ℚ_p] · dim_{ℚ_p} V`. -/
theorem sum_finrank_Xinv_eq (hK : BdRInvK p K) (hgal : TGalois p) (hV : IsDeRham V) {M N : ℕ}
    (hM : Fil V (-(M : ℤ)) = ⊤) (hN : Fil V (N : ℤ) = ⊥) :
    ∑ k ∈ Finset.range (M + N), Module.finrank ℚ_[p] (Xinv V (-(M : ℤ) + k)) =
      Module.finrank ℚ_[p] K * Module.finrank ℚ_[p] V :=
  le_antisymm (sum_finrank_Xinv_le M (M + N)) (le_sum_finrank_Xinv hK hgal hV hM hN)

/-- **A `ℂ_p`-basis of `ℂ_p ⊗ V` made of twisted invariants**, for de Rham `V`: a finite index type
`L`, degrees `deg : L → ℤ` and a basis `B` with `B l ∈ (ℂ_p(deg l) ⊗ V)^{G_K}`. -/
theorem exists_twistBasis (hK : BdRInvK p K) (hgal : TGalois p) (hV : IsDeRham V) :
    ∃ (L : Type u) (_ : Fintype L) (deg : L → ℤ) (B : Module.Basis L ℂ_[p] (ℂ_[p] ⊗[ℚ_[p]] V)),
      ∀ l, B l ∈ Xinv V (deg l) := by
  obtain ⟨M, hM⟩ := exists_Fil_eq_top hK (V := V) (filBExhaustive_proof p)
  obtain ⟨N, hN⟩ := exists_Fil_eq_bot hK (V := V) (filBSeparated_proof p)
  obtain ⟨L, _, deg, b, hbX, hli, hle3⟩ := exists_twistFamily (V := V) M (M + N)
  have hle1 : Fintype.card L ≤ Module.finrank ℚ_[p] V := by
    have h := hli.fintype_card_le_finrank
    rwa [finrank_cp_tensor] at h
  have hle2 := le_sum_finrank_Xinv hK hgal hV hM hN
  have hpos : 0 < Module.finrank ℚ_[p] K := Module.finrank_pos
  have hcard : Fintype.card L = Module.finrank ℂ_[p] (ℂ_[p] ⊗[ℚ_[p]] V) := by
    rw [finrank_cp_tensor]
    exact le_antisymm hle1 (Nat.le_of_mul_le_mul_left (hle2.trans hle3) hpos)
  have hsp := hli.span_eq_top_of_card_eq_finrank' hcard
  refine ⟨L, inferInstance, deg, Module.Basis.mk hli hsp.ge, fun l => ?_⟩
  rw [Module.Basis.mk_apply]
  exact hbX l

end Count

end CpTwistH1

open CpTwistH1

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  {V : TopRep.{u} ℚ_[p] (GK p K)}

attribute [local instance] tensorTopology isTopologicalAddGroup_tensor continuousSMul_tensor

/-- **`H¹(G_K, ℂ_p(i) ⊗ V)` for de Rham `V`, from Tate–Sen.** Assume `TateSenH1`, the cyclotomic
law for `t` (`TGalois p`), `B_dR^{G_K} = K` (`BdRInvK p K`) and that `V` is finite-dimensional and
de Rham. Then for every `i : ℤ` and every cocycle `z : G_K → ℂ_p ⊗ V` for `cpTensorAct V i`
(`z (g h) = z g + g · z h`), continuous for the product topology `tensorTopology`, there are
`w ∈ (ℂ_p(i) ⊗ V)^{G_K}` and `x ∈ ℂ_p ⊗ V` with `z g = log χ(g) · w + (g · x − x)` for all `g`. -/
theorem h1CpTwist_of_tateSen (hTS : TateSenH1) (hgal : TGalois p) [FiniteDimensional ℚ_[p] K]
    (hK : BdRInvK p K) [FiniteDimensional ℚ_[p] V] (hV : IsDeRham V) :
    ∀ (i : ℤ) (z : GK p K → ℂ_[p] ⊗[ℚ_[p]] V),
      @Continuous _ _ _ (tensorTopology p (M := ℂ_[p]) (V := V)) z →
      (∀ g h, z (g * h) = z g + cpTensorAct V i g (z h)) →
      ∃ w ∈ Xinv V i, ∃ x : ℂ_[p] ⊗[ℚ_[p]] V, ∀ g,
        z g = (logChi p K g).toAdd • w + (cpTensorAct V i g x - x) := by
  intro i z hz hc
  obtain ⟨L, _, deg, B, hB⟩ := exists_twistBasis hK hgal hV
  have hcyc0 : ∀ σ : GQp p, cycPow p σ 0 = 1 := fun σ => by simp [cycPow]
  have htw : ∀ (g : GK p K) (l : L),
      cpTensorAct V i g (B l) = cycPow p (g : GQp p) (i - deg l) • B l := by
    intro g l
    have e := cpTensorAct_add (W := V) (i - deg l) (deg l) g (B l)
    rwa [sub_add_cancel, hB l g] at e
  let c : L → GK p K → ℂ_[p] := fun l g => B.equivFun (z g) l
  have hcoord : ∀ (g : GK p K) (y : ℂ_[p] ⊗[ℚ_[p]] V) (l : L), B.equivFun (cpTensorAct V i g y) l =
      cycPow p (g : GQp p) (i - deg l) • cpAct p (g : GQp p) (B.equivFun y l) := by
    intro g y l
    have e : ∀ m, cpTensorAct V i g (B.equivFun y m • B m) =
        (cycPow p (g : GQp p) (i - deg m) • cpAct p (g : GQp p) (B.equivFun y m)) • B m := by
      intro m
      rw [cpTensorAct_smul, htw, smul_assoc]
      exact smul_comm _ _ _
    conv_lhs => rw [← B.sum_equivFun y]
    rw [map_sum]
    simp only [e]
    rw [← Module.Basis.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
  have hcoc : ∀ l g h, c l (g * h) =
      c l g + cycPow p (g : GQp p) (i - deg l) • cpAct p (g : GQp p) (c l h) := by
    intro l g h
    simp only [c]
    rw [hc g h, map_add, Pi.add_apply, hcoord]
  have hcont : ∀ l, Continuous (c l) := by
    intro l
    let e := Module.finBasis ℚ_[p] V
    let ψ : (Fin (Module.finrank ℚ_[p] V) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] ⊗[ℚ_[p]] V :=
      { toFun := fun f => ∑ m, f m ⊗ₜ[ℚ_[p]] e m
        map_add' := fun f f' => by
          simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
        map_smul' := fun a f => by
          simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, TensorProduct.smul_tmul'] }
    have hψ : ∀ y, ψ (tensorBasisEquiv p e y) = y := fun y => by
      change ∑ m, tensorBasisEquiv p e y m ⊗ₜ[ℚ_[p]] e m = y
      rw [← tensorBasisEquiv_symm_apply, LinearEquiv.symm_apply_apply]
    have hφ : Continuous (((LinearMap.proj l : (L → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) ∘ₗ
        B.equivFun.toLinearMap) ∘ₗ ψ) :=
      LinearMap.continuous_of_finiteDimensional _
    have h2 : Continuous fun g => tensorBasisEquiv p e (z g) :=
      (continuous_tensorBasisEquiv p e).comp hz
    refine (hφ.comp h2).congr fun g => ?_
    change (B.equivFun (ψ (tensorBasisEquiv p e (z g)))) l = B.equivFun (z g) l
    rw [hψ]
  obtain ⟨hTS1, hTS2, -⟩ := hTS p K
  have hsol : ∀ l, ∃ a x : ℂ_[p], (∃ k : K, a = kAlg K k) ∧ (deg l ≠ i → a = 0) ∧
      ∀ g, c l g = a * algebraMap ℚ_[p] ℂ_[p] (logChi p K g).toAdd +
        (cycPow p (g : GQp p) (i - deg l) • cpAct p (g : GQp p) x - x) := by
    intro l
    by_cases hl : deg l = i
    · have h0 : i - deg l = 0 := by omega
      obtain ⟨a, x, hx⟩ := hTS2 (c l) (hcont l) (fun g h => by
        rw [hcoc, h0, hcyc0, one_smul])
      refine ⟨kAlg K a, x, ⟨a, rfl⟩, fun h => absurd hl h, fun g => ?_⟩
      rw [hx g, h0, hcyc0, one_smul, kAlg_apply]
    · obtain ⟨x, hx⟩ := hTS1 (i - deg l) (sub_ne_zero.2 (Ne.symm hl)) (c l) (hcont l) (hcoc l)
      refine ⟨0, x, ⟨0, (map_zero _).symm⟩, fun _ => rfl, fun g => ?_⟩
      rw [hx g, zero_mul, zero_add]
  choose a x hak ha hcl using hsol
  refine ⟨∑ l, a l • B l, Submodule.sum_mem _ fun l _ => ?_, ∑ l, x l • B l, fun g => ?_⟩
  · by_cases hl : deg l = i
    · obtain ⟨k, hk⟩ := hak l
      intro g
      rw [hk, cpTensorAct_smul, cpAct_kAlg, ← hl, hB l g]
    · rw [ha l hl, zero_smul]
      exact (Xinv V i).zero_mem
  · have hL : z g = ∑ l, (a l * algebraMap ℚ_[p] ℂ_[p] (logChi p K g).toAdd +
        (cycPow p (g : GQp p) (i - deg l) • cpAct p (g : GQp p) (x l) - x l)) • B l := by
      conv_lhs => rw [← B.sum_equivFun (z g)]
      exact Finset.sum_congr rfl fun l _ => congrArg (· • B l) (hcl l g)
    rw [hL, Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e1 : cpTensorAct V i g (x l • B l) =
        (cycPow p (g : GQp p) (i - deg l) • cpAct p (g : GQp p) (x l)) • B l := by
      rw [cpTensorAct_smul, htw, smul_assoc]
      exact smul_comm _ _ _
    have e2 : (logChi p K g).toAdd • (a l • B l) =
        (a l * algebraMap ℚ_[p] ℂ_[p] (logChi p K g).toAdd) • B l := by
      rw [mul_comm, mul_smul, algebraMap_smul ℂ_[p]]
    rw [e1, e2, add_smul, sub_smul]

end ZInQ.Contrib.PAdicHodge

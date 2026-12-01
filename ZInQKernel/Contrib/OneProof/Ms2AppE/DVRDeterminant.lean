import ZInQKernel.Contrib.CloudB3RC53.Torsion.Basic
import ZInQKernel.Contrib.OneProof.MsAppELengths.LengthAlgebra
import ZInQKernel.Contrib.OneProof.AppEK1.PositiveTorsion

/-!
# (E.4a) over the DVR `ℤ₂`: the torsion coordinate of a framed finite free model

Manuscript App. E, proof of Proposition `ex:app-even-scalar` (tex 7545–7589), at the centre
(tex 7653–7658, 7746–7752). The scalar is read against the inverse determinant line of a finite
free model of the positive complex; with a frame `(a, b)` of degree-one cocycles, its coordinate
is the torsion of the model augmented in degree zero by the frame (the convention of
`AppEK1/PositiveTorsion.lean`).

**The model.** Over the DVR `ℤ₂` a finite free complex whose cohomology vanishes outside degrees
`1, 2`, with `H²` finite, is (after a change of bases, by the elementary divisor theorem) in Smith
form `ℤ₂^σ --(diag e; 0; 0)--> ℤ₂^σ ⊕ ℤ₂² ⊕ ℤ₂^ρ --(0 | 0 | diag d)--> ℤ₂^ρ` with nonzero Smith
entries `e_s`, `d_i`. Its cocycles are `Z¹ = ℤ₂^σ ⊕ ℤ₂²` (`Coc1`), its cohomology
`H¹ = ⊕_s ℤ₂/e_s ⊕ ℤ₂²` (`SmithH1`) and `H² = ⊕_i ℤ₂/d_i` (`SmithH2`). This file works with the
Smith model (`smithD0`, `smithD1`; `ker_smithD0`, `smithH1Equiv`, `smithH2Equiv` identify its
cohomology); it does not prove the elementary divisor theorem for complexes.

## Results (all PROVED; lengths are `Module.length ℤ`)

* `length_Zq` — `ℓ(ℤ₂/x) = v₂(x)`;
* `length_two` — `ℓ(ℤ₂²/(ℤ₂u + ℤ₂w)) = ℓ(ℤ₂/det(u, w))` for `det(u, w) ≠ 0`;
* `torsion_framedSmithCx` — the torsion of the framed Smith complex is `det F · (det D)⁻¹`
  (`framedSmithCx_eq_smithPosCx`: for `σ = ∅` it is the tree's `smithPosCx`);
* `valuation_frameTorsion` — `v₂ τ = v₂ det(f̄₁, f̄₂) + Σ v₂(e_s) − Σ v₂(d_i)`;
* `dvr_determinant` — **the alternating-length formula**
  `v₂ τ = ℓ(H¹/(ℤ₂f̄₁ + ℤ₂f̄₂)) − ℓ H²` when the classes are `ℚ₂`-independent;
* `length_quot_frameSub_decomp`, `dvr_determinant_decomp` — **decomposition through the
  saturation**: `ℓ(H¹/(ℤ₂f̄₁ + ℤ₂f̄₂)) = p₀ + a_s + idx`, `p₀ = ℓ H¹_tors`, `a_s` the saturation
  index of `f̄₁` in `H¹/H¹_tors`, `idx` the index of `f̄₂` modulo the saturated line;
* `length_quot_decomp` — the same decomposition for submodules of an arbitrary abelian group.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open Module

/-- `ℤ₂/(x)`, as a `ℤ`-module. -/
abbrev Zq (x : ℤ_[2]) : Type := ℤ_[2] ⧸ (Submodule.span ℤ_[2] {x}).restrictScalars ℤ

theorem mem_restrict_span {x r : ℤ_[2]} :
    r ∈ (Submodule.span ℤ_[2] {x}).restrictScalars ℤ ↔ ∃ c : ℤ_[2], c * x = r := by
  rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
  rfl

theorem length_Zq_mul {x y : ℤ_[2]} (hy : y ≠ 0) :
    length ℤ (Zq (x * y)) = length ℤ (Zq x) + length ℤ (Zq y) := by
  let f : Zq x →ₗ[ℤ] Zq (x * y) :=
    Submodule.mapQ _ _ ((LinearMap.mulLeft ℤ_[2] y).restrictScalars ℤ) (by
      intro r hr
      obtain ⟨c, rfl⟩ := mem_restrict_span.1 hr
      refine mem_restrict_span.2 ⟨c, ?_⟩
      change c * (x * y) = y * (c * x)
      ring)
  let g : Zq (x * y) →ₗ[ℤ] Zq y :=
    Submodule.mapQ _ _ LinearMap.id (by
      intro r hr
      obtain ⟨c, rfl⟩ := mem_restrict_span.1 hr
      refine mem_restrict_span.2 ⟨c * x, ?_⟩
      ring)
  refine (length_eq_add_of_exact f g ?_ ?_ ?_)
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨c, hc⟩ := mem_restrict_span.1 hq
    simp only [LinearMap.restrictScalars_apply, LinearMap.mulLeft_apply] at hc
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    refine mem_restrict_span.2 ⟨c, mul_right_cancel₀ hy ?_⟩
    rw [mul_comm r, ← hc]; ring
  · intro q
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk r, rfl⟩
  · intro q
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · intro hq
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨c, hc⟩ := mem_restrict_span.1 hq
      refine ⟨Submodule.Quotient.mk c, ?_⟩
      rw [Submodule.mapQ_apply]
      simp only [LinearMap.restrictScalars_apply, LinearMap.mulLeft_apply, LinearMap.id_apply] at hc ⊢
      rw [← hc, mul_comm y c]
    · rintro ⟨q', hq'⟩
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
      rw [← hq', Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
      refine mem_restrict_span.2 ⟨c, ?_⟩
      change c * y = y * c
      ring

theorem length_Zq_of_isUnit {x : ℤ_[2]} (hx : IsUnit x) : length ℤ (Zq x) = 0 := by
  rw [length_eq_zero_iff]
  have h1 : Submodule.span ℤ_[2] {x} = ⊤ := Ideal.span_singleton_eq_top.2 hx
  have : (Submodule.span ℤ_[2] {x}).restrictScalars ℤ = ⊤ := by
    rw [h1, Submodule.restrictScalars_top]
  rw [Submodule.Quotient.subsingleton_iff]; exact this

theorem one_not_mem_span_two : (1 : ℤ_[2]) ∉ Ideal.span {(2 : ℤ_[2])} := by
  intro h
  have h' := (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) 1 1).2 (by simpa using h)
  norm_num at h'

theorem exists_rep_two (r : ℤ_[2]) : r ∈ Ideal.span {(2 : ℤ_[2])} ∨
    r - 1 ∈ Ideal.span {(2 : ℤ_[2])} := by
  obtain ⟨n, hn, hr⟩ := PadicInt.exists_mem_range (p := 2) r
  rw [PadicInt.maximalIdeal_eq_span_p] at hr
  interval_cases n
  · left; simpa using hr
  · right; simpa using hr

instance isSimpleModule_Zq_two : IsSimpleModule ℤ (Zq 2) := by
  have hrep : ∀ q : Zq 2, q = 0 ∨ q = Submodule.Quotient.mk 1 := by
    intro q
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rcases exists_rep_two r with h | h
    · left; exact (Submodule.Quotient.mk_eq_zero _).2 h
    · right; exact (Submodule.Quotient.eq _).2 h
  have hne : (Submodule.Quotient.mk 1 : Zq 2) ≠ 0 := by
    intro h
    exact one_not_mem_span_two ((Submodule.Quotient.mk_eq_zero _).1 h)
  have : Nontrivial (Zq 2) := ⟨⟨_, _, hne⟩⟩
  have key : ∀ N : Submodule ℤ (Zq 2), N = ⊥ ∨ N = ⊤ := by
    intro N
    by_cases h : Submodule.Quotient.mk 1 ∈ N
    · right
      rw [eq_top_iff]
      intro q _
      rcases hrep q with rfl | rfl
      · exact N.zero_mem
      · exact h
    · left
      rw [eq_bot_iff]
      intro q hq
      rcases hrep q with rfl | rfl
      · exact Submodule.zero_mem _
      · exact absurd hq h
  have : IsSimpleOrder (Submodule ℤ (Zq 2)) := ⟨key⟩
  constructor

theorem length_Zq_two : length ℤ (Zq 2) = 1 := length_eq_one_iff.2 inferInstance

theorem length_Zq_congr {x y : ℤ_[2]} (h : Associated x y) : length ℤ (Zq x) = length ℤ (Zq y) := by
  have h1 : Submodule.span ℤ_[2] {x} = Submodule.span ℤ_[2] {y} :=
    Ideal.span_singleton_eq_span_singleton.2 h
  have : (Submodule.span ℤ_[2] {x}).restrictScalars ℤ =
      (Submodule.span ℤ_[2] {y}).restrictScalars ℤ := by
    rw [h1]
  exact (Submodule.quotEquivOfEq _ _ this).length_eq

theorem length_Zq_two_pow (n : ℕ) : length ℤ (Zq (2 ^ n)) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, length_Zq_mul two_ne_zero, ih, length_Zq_two]; push_cast; rfl

/-- **`ℓ_ℤ(ℤ₂/(x)) = v₂(x)`** for `x ≠ 0`. -/
theorem length_Zq {x : ℤ_[2]} (hx : x ≠ 0) : length ℤ (Zq x) = x.valuation := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[2]ˣ, x = u * (2 : ℤ_[2]) ^ x.valuation :=
    ⟨_, by simpa using PadicInt.unitCoeff_spec hx⟩
  rw [length_Zq_congr (y := (2 : ℤ_[2]) ^ x.valuation), length_Zq_two_pow]
  refine ⟨u⁻¹, ?_⟩
  calc x * ↑u⁻¹ = (↑u * (2 : ℤ_[2]) ^ x.valuation) * ↑u⁻¹ := by rw [← hu]
    _ = _ := by rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]


/-! ### Rank two -/

/-- The free rank-two module `ℤ₂²`. -/
abbrev V2 : Type := Fin 2 → ℤ_[2]

/-- The `ℤ₂`-span of two vectors, as a `ℤ`-submodule. -/
abbrev span2 {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] (u w : M) : Submodule ℤ M :=
  (Submodule.span ℤ_[2] {u, w}).restrictScalars ℤ

theorem span_pair_sub_smul {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] (u w : M) (c : ℤ_[2]) :
    Submodule.span ℤ_[2] {u, w} = Submodule.span ℤ_[2] {u, w - c • u} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.mem_span_pair.2 ⟨c, 1, by simp⟩
  · rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.mem_span_pair.2 ⟨-c, 1, by simp [sub_eq_add_neg, add_comm]⟩

/-- **Triangular lattices.** `ℓ(ℤ₂²/⟨(a₁, a₂), (δ, 0)⟩) = ℓ(ℤ₂/δ) + ℓ(ℤ₂/a₂)` for `a₂ ≠ 0`. -/
theorem length_tri {a1 a2 δ : ℤ_[2]} (ha2 : a2 ≠ 0) :
    length ℤ (V2 ⧸ span2 ![a1, a2] ![δ, 0]) = length ℤ (Zq δ) + length ℤ (Zq a2) := by
  set N := span2 (![a1, a2] : V2) ![δ, 0]
  have memN : ∀ v : V2, v ∈ N ↔ ∃ r s : ℤ_[2], r • (![a1, a2] : V2) + s • ![δ, 0] = v := fun v =>
    Submodule.mem_span_pair
  let f : Zq δ →ₗ[ℤ] V2 ⧸ N :=
    Submodule.mapQ _ _ ((LinearMap.single ℤ_[2] (fun _ : Fin 2 => ℤ_[2]) 0).restrictScalars ℤ) (by
      intro r hr
      obtain ⟨c, rfl⟩ := mem_restrict_span.1 hr
      refine (memN _).2 ⟨0, c, ?_⟩
      ext i; fin_cases i <;> simp)
  let g : V2 ⧸ N →ₗ[ℤ] Zq a2 :=
    Submodule.mapQ _ _ ((LinearMap.proj (R := ℤ_[2]) (φ := fun _ : Fin 2 => ℤ_[2]) 1).restrictScalars ℤ) (by
      intro v hv
      obtain ⟨r, s, rfl⟩ := (memN v).1 hv
      exact mem_restrict_span.2 ⟨r, by simp⟩)
  refine length_eq_add_of_exact f g ?_ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨r, s, hrs⟩ := (memN _).1 hq
    have h1 := congrFun hrs 1
    have h0 := congrFun hrs 0
    simp at h1 h0
    rcases h1 with rfl | h1
    · rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact mem_restrict_span.2 ⟨s, by simpa using h0⟩
    · exact absurd h1 ha2
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨Submodule.Quotient.mk (Pi.single 1 y), ?_⟩
    rw [Submodule.mapQ_apply]
    simp
  · intro q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · intro hq
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨c, hc⟩ := mem_restrict_span.1 hq
      simp only [LinearMap.restrictScalars_apply, LinearMap.proj_apply] at hc
      refine ⟨Submodule.Quotient.mk (v 0 - c * a1), ?_⟩
      rw [Submodule.mapQ_apply, Submodule.Quotient.eq]
      refine (memN _).2 ⟨-c, 0, ?_⟩
      ext i; fin_cases i <;> simp [← hc]
    · rintro ⟨q', hq'⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
      rw [← hq', Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
      exact mem_restrict_span.2 ⟨0, by simp⟩

theorem span2_eq_of_dvd (u w : V2) (c : ℤ_[2]) (hc : w 1 = c * u 1) :
    span2 u w = span2 (![u 0, u 1] : V2) ![w 0 - c * u 0, 0] := by
  have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  have hw : w - c • u = ![w 0 - c * u 0, 0] := by
    ext i; fin_cases i <;> simp [hc]
  rw [span2, span2, span_pair_sub_smul u w c, hw, ← hu]

theorem length_two_aux (u w : V2) (hu : u 1 ≠ 0) (c : ℤ_[2]) (hc : w 1 = c * u 1) :
    length ℤ (V2 ⧸ span2 u w) = length ℤ (Zq (u 0 * w 1 - w 0 * u 1)) := by
  rw [(Submodule.quotEquivOfEq _ _ (span2_eq_of_dvd u w c hc)).length_eq, length_tri hu,
    ← length_Zq_mul hu]
  refine length_Zq_congr ⟨-1, ?_⟩
  rw [hc]; push_cast; ring

/-- **Index of a rank-two lattice** (PROVED): for `u, w ∈ ℤ₂²` with
`Δ = det(u, w) ≠ 0`, `ℓ_ℤ(ℤ₂²/(ℤ₂u + ℤ₂w)) = ℓ_ℤ(ℤ₂/Δ)`. -/
theorem length_two (u w : V2) (h : u 0 * w 1 - w 0 * u 1 ≠ 0) :
    length ℤ (V2 ⧸ span2 u w) = length ℤ (Zq (u 0 * w 1 - w 0 * u 1)) := by
  rcases ValuationRing.dvd_total (u 1) (w 1) with ⟨c, hc⟩ | ⟨c, hc⟩
  · have hu : u 1 ≠ 0 := by
      rintro h0; apply h; rw [hc, h0]; ring
    exact length_two_aux u w hu c (by rw [hc, mul_comm])
  · have hw : w 1 ≠ 0 := by
      rintro h0; apply h; rw [hc, h0]; ring
    have hs : span2 u w = span2 w u := by rw [span2, span2, Set.pair_comm]
    rw [hs, length_two_aux w u hw c (by rw [hc, mul_comm])]
    refine length_Zq_congr ⟨-1, ?_⟩
    push_cast; ring


/-! ### Saturation -/

section Sat

variable {M : Type*} [AddCommGroup M]

/-- **The saturation** of `A ≤ M`: the preimage of the torsion of `M/A`. -/
abbrev satur (A : Submodule ℤ M) : Submodule ℤ M := (Submodule.torsion ℤ (M ⧸ A)).comap A.mkQ

theorem le_satur (A : Submodule ℤ M) : A ≤ satur A := fun a ha => by
  rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).2 ha]
  exact Submodule.zero_mem _

/-- **Decomposition through the saturation** (PROVED): if `W ∩ sat(A) ≤ A`, then
`ℓ(M/(A + W)) = ℓ tors(M/A) + ℓ(M/(sat(A) + W))`. -/
theorem length_quot_sup_satur (A W : Submodule ℤ M) (h : W ⊓ satur A ≤ A) :
    length ℤ (M ⧸ (A ⊔ W)) =
      length ℤ (Submodule.torsion ℤ (M ⧸ A)) + length ℤ (M ⧸ (satur A ⊔ W)) := by
  let f : Submodule.torsion ℤ (M ⧸ A) →ₗ[ℤ] M ⧸ (A ⊔ W) :=
    (Submodule.mapQ _ _ LinearMap.id (le_sup_left : A ≤ A ⊔ W)).comp (Submodule.subtype _)
  let g : M ⧸ (A ⊔ W) →ₗ[ℤ] M ⧸ (satur A ⊔ W) :=
    Submodule.mapQ _ _ LinearMap.id (sup_le_sup_right (le_satur A) W)
  have hf : ∀ (s : M) (hs), f ⟨Submodule.Quotient.mk s, hs⟩ = Submodule.Quotient.mk s :=
    fun _ _ => rfl
  have hg : ∀ s : M, g (Submodule.Quotient.mk s) = Submodule.Quotient.mk s := fun _ => rfl
  refine length_eq_add_of_exact f g ?_ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨y, hy⟩ hfy
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hs : s ∈ satur A := hy
    rw [LinearMap.mem_ker, hf, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hfy
    obtain ⟨a, ha, w, hw, rfl⟩ := hfy
    have hw' : w ∈ satur A := by
      have : w = (a + w) - a := by abel
      rw [this]; exact Submodule.sub_mem _ hs (le_satur A ha)
    have hwA := h ⟨hw, hw'⟩
    rw [Submodule.mem_bot]
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero A).2 (Submodule.add_mem _ ha hwA))
  · intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk m, rfl⟩
  · intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · intro hq
      rw [hg, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hq
      obtain ⟨s, hs, w, hw, rfl⟩ := hq
      refine ⟨⟨Submodule.Quotient.mk s, hs⟩, ?_⟩
      show Submodule.Quotient.mk s = Submodule.Quotient.mk (s + w)
      rw [Submodule.Quotient.eq]
      exact Submodule.mem_sup_right (by simpa using Submodule.neg_mem _ hw)
    · rintro ⟨⟨y, hy⟩, hfy⟩
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hs : s ∈ satur A := hy
      rw [← hfy, hf, hg, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_left hs

end Sat

/-! ### The Smith model -/

section Smith

variable {σ ρ : Type} [Fintype σ] [Fintype ρ]

/-- **Degree-one cohomology of the Smith model**: `⊕_s ℤ₂/e_s ⊕ ℤ₂²`. -/
abbrev SmithH1 (e : σ → ℤ_[2]) : Type := ((s : σ) → Zq (e s)) × V2

/-- **Degree-two cohomology of the Smith model**: `⊕_i ℤ₂/d_i`. -/
abbrev SmithH2 (d : ρ → ℤ_[2]) : Type := (i : ρ) → Zq (d i)

/-- **Degree-one cocycles of the Smith model**: `ℤ₂^σ ⊕ ℤ₂²`. -/
abbrev Coc1 (σ : Type) : Type := (σ → ℤ_[2]) × V2

/-- The class map `Z¹ → H¹`. -/
def cls (e : σ → ℤ_[2]) : Coc1 σ →ₗ[ℤ] SmithH1 e :=
  LinearMap.prodMap (LinearMap.pi fun s => (Submodule.mkQ _).comp (LinearMap.proj s)) LinearMap.id

omit [Fintype σ] in
theorem cls_surjective (e : σ → ℤ_[2]) : Function.Surjective (cls e) := by
  rintro ⟨x, y⟩
  choose r hr using fun s => Submodule.Quotient.mk_surjective _ (x s)
  exact ⟨(r, y), Prod.ext (funext fun s => hr s) rfl⟩

omit [Fintype σ] in
@[simp] theorem snd_cls (e : σ → ℤ_[2]) (c : Coc1 σ) : (cls e c).2 = c.2 := rfl

theorem dvd_two_pow_valuation {x : ℤ_[2]} (hx : x ≠ 0) : x ∣ (2 : ℤ_[2]) ^ x.valuation := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[2]ˣ, x = u * (2 : ℤ_[2]) ^ x.valuation :=
    ⟨_, by simpa using PadicInt.unitCoeff_spec hx⟩
  refine ⟨↑u⁻¹, ?_⟩
  calc (2 : ℤ_[2]) ^ x.valuation = (↑u * (2 : ℤ_[2]) ^ x.valuation) * ↑u⁻¹ := by
        rw [mul_comm (↑u : ℤ_[2]), mul_assoc, Units.mul_inv, mul_one]
    _ = x * ↑u⁻¹ := by rw [← hu]

theorem zsmul_eq_zero_V2 {n : ℤ} (hn : n ≠ 0) {y : V2} (h : n • y = 0) : y = 0 := by
  rw [← Int.cast_smul_eq_zsmul ℤ_[2]] at h
  exact (smul_eq_zero.1 h).resolve_left (Int.cast_ne_zero.2 hn)

/-- **The torsion of `H¹` of the Smith model** is `⊕_s ℤ₂/e_s`, the kernel of the projection to
the free part. PROVED. -/
theorem torsion_SmithH1 (e : σ → ℤ_[2]) (he : ∀ s, e s ≠ 0) :
    Submodule.torsion ℤ (SmithH1 e) = LinearMap.ker (LinearMap.snd ℤ _ V2) := by
  ext ⟨x, y⟩
  rw [Submodule.mem_torsion_iff, LinearMap.mem_ker, LinearMap.snd_apply]
  constructor
  · rintro ⟨⟨n, hn⟩, h⟩
    have h2 := congrArg Prod.snd h
    exact zsmul_eq_zero_V2 (nonZeroDivisors.ne_zero hn) h2
  · rintro rfl
    refine ⟨⟨(2 : ℤ) ^ (∑ s, (e s).valuation), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
    refine Prod.ext (funext fun s => ?_) (by simp)
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x s)
    change ((2 : ℤ) ^ (∑ s, (e s).valuation)) • x s = 0
    rw [← hr, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    obtain ⟨c, hc⟩ := dvd_two_pow_valuation (he s)
    have hle : (e s).valuation ≤ ∑ s, (e s).valuation :=
      Finset.single_le_sum (f := fun t => (e t).valuation) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ s)
    refine mem_restrict_span.2 ⟨2 ^ (∑ s, (e s).valuation - (e s).valuation) * c * r, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℤ_[2], smul_eq_mul]
    push_cast
    calc 2 ^ (∑ s, (e s).valuation - (e s).valuation) * c * r * e s
        = 2 ^ (∑ s, (e s).valuation - (e s).valuation) * (e s * c) * r := by ring
      _ = 2 ^ (∑ s, (e s).valuation - (e s).valuation) * 2 ^ (e s).valuation * r := by rw [← hc]
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hle]

/-- `ℓ (H¹)_tors = Σ_s v₂(e_s)`. PROVED. -/
theorem length_torsion_SmithH1 (e : σ → ℤ_[2]) (he : ∀ s, e s ≠ 0) :
    length ℤ (Submodule.torsion ℤ (SmithH1 e)) = ((∑ s, (e s).valuation : ℕ) : ℕ∞) := by
  rw [torsion_SmithH1 e he]
  let φ : LinearMap.ker (LinearMap.snd ℤ ((s : σ) → Zq (e s)) V2) →ₗ[ℤ] ((s : σ) → Zq (e s)) :=
    (LinearMap.fst ℤ _ V2).comp (Submodule.subtype _)
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨⟨x, y⟩, hy⟩ ⟨⟨x', y'⟩, hy'⟩ h
      rw [LinearMap.mem_ker, LinearMap.snd_apply] at hy hy'
      exact Subtype.ext (Prod.ext h (hy.trans hy'.symm))
    · intro x
      exact ⟨⟨(x, 0), rfl⟩, rfl⟩
  rw [(LinearEquiv.ofBijective φ hφ).length_eq, length_pi_of_fintype, Nat.cast_sum]
  exact Finset.sum_congr rfl fun s _ => length_Zq (he s)

/-- `ℓ H² = Σ_i v₂(d_i)`. PROVED. -/
theorem length_SmithH2 (d : ρ → ℤ_[2]) (hd : ∀ i, d i ≠ 0) :
    length ℤ (SmithH2 d) = ((∑ i, (d i).valuation : ℕ) : ℕ∞) := by
  rw [length_pi_of_fintype, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => length_Zq (hd i)

end Smith


/-! ### The framed Smith complex and its torsion coordinate -/

section Cx

open Matrix ZInQ.Contrib.CloudB3RC53.Torsion

variable {K : Type*} [Field K] {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ]
  [DecidableEq ρ]

/-- **The framed Smith model** `K^κ --F--> K^κ ⊕ K^ρ --(0 | D)--> K^ρ` in degrees `0, 1, 2`.
With `κ = Fin 2 ⊕ σ`, the degree-zero term is the frame `K²` together with the degree-zero term
`K^σ` of a finite free model, the degree-one term is `K^{2 ⊕ σ}` (cocycles) `⊕ K^ρ`, and `D` is
the Smith block onto degree two. For `σ = ∅` this is `smithPosCx` of `AppEK1/PositiveTorsion`. -/
def framedSmithCx (F : Matrix κ κ K) (D : Matrix ρ ρ K) : BasedCx K (κ ⊕ ρ) (κ ⊕ ρ) where
  degE := Sum.elim (fun _ => 0) (fun _ => 2)
  degO := fun _ => 1
  even_degE := by rintro (i | i); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  odd_degO := fun _ => ⟨0, rfl⟩
  dOE := fromBlocks F 0 0 0
  dEO := fromBlocks 0 0 0 D
  dd_E := by rw [fromBlocks_multiply]; simp
  dd_O := by rw [fromBlocks_multiply]; simp
  deg_dOE := by
    rintro (i | i) (j | j) h
    · rfl
    · exact absurd rfl h
    · exact absurd rfl h
    · exact absurd rfl h
  deg_dEO := by
    rintro (i | i) (j | j) h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact absurd rfl h
    · rfl

/-- The explicit contraction of the framed Smith model for invertible `F` and `D`. -/
def framedSmithContraction (F : Matrix κ κ K) (D : Matrix ρ ρ K) (hF : F.det ≠ 0)
    (hD : D.det ≠ 0) : Contraction (framedSmithCx F D) where
  hOE := fromBlocks 0 0 0 D⁻¹
  hEO := fromBlocks F⁻¹ 0 0 0
  deg_hOE := by
    rintro (i | i) (j | j) h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact absurd rfl h
    · rfl
  deg_hEO := by
    rintro (i | i) (j | j) h
    · rfl
    · exact absurd rfl h
    · exact absurd rfl h
    · exact absurd rfl h
  htpy_E := by
    change fromBlocks 0 0 0 D * fromBlocks 0 0 0 D⁻¹ + fromBlocks F⁻¹ 0 0 0 * fromBlocks F 0 0 0 = 1
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD),
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF)]
    simp [fromBlocks_one]
  htpy_O := by
    change fromBlocks F 0 0 0 * fromBlocks F⁻¹ 0 0 0 + fromBlocks 0 0 0 D⁻¹ * fromBlocks 0 0 0 D = 1
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF),
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD)]
    simp [fromBlocks_one]

theorem tau_framedSmithCx (F : Matrix κ κ K) (D : Matrix ρ ρ K)
    (h : Contraction (framedSmithCx F D)) :
    tau (framedSmithCx F D) h (Equiv.refl _) = F.det * (h.hOE.toBlocks₂₂).det := by
  unfold tau
  have hblk : ((framedSmithCx F D).dOE + h.hOE).submatrix (Equiv.refl _) id =
      fromBlocks F h.hOE.toBlocks₁₂ 0 h.hOE.toBlocks₂₂ := by
    ext (i | i) (j | j)
    · have h0 : h.hOE (Sum.inl i) (Sum.inl j) = 0 := by
        by_contra hne
        have := h.deg_hOE _ _ hne
        change (1 : ℤ) = 0 + -1 at this
        omega
      simp [framedSmithCx, h0]
    · simp [framedSmithCx, toBlocks₁₂]
    · have h0 : h.hOE (Sum.inr i) (Sum.inl j) = 0 := by
        by_contra hne
        have := h.deg_hOE _ _ hne
        change (1 : ℤ) = 0 + -1 at this
        omega
      simp [framedSmithCx, h0]
    · simp [framedSmithCx, toBlocks₂₂]
  rw [hblk, det_fromBlocks_zero₂₁]

/-- **The torsion coordinate of the framed Smith model** (tex 7578–7583; PROVED): for
invertible `D`, `τ = det F · (det D)⁻¹`; if `det F = 0` (the frame does not span the cocycles
modulo coboundaries rationally) both sides vanish. -/
theorem torsion_framedSmithCx (F : Matrix κ κ K) (D : Matrix ρ ρ K) (hD : D.det ≠ 0) :
    torsion (framedSmithCx F D) (Equiv.refl _) = F.det * D.det⁻¹ := by
  by_cases hF : F.det = 0
  · rw [hF, zero_mul]
    unfold torsion
    split
    · rename_i hC
      have hu := isUnit_tau (framedSmithCx F D) hC.some (Equiv.refl _)
      rw [tau_framedSmithCx, hF, zero_mul] at hu
      exact absurd hu not_isUnit_zero
    · rfl
  · rw [← tau_eq_torsion _ (framedSmithContraction F D hF hD)]
    unfold tau
    have : ((framedSmithCx F D).dOE + (framedSmithContraction F D hF hD).hOE).submatrix
        (Equiv.refl _) id = fromBlocks F 0 0 D⁻¹ := by
      change (fromBlocks F 0 0 0 + fromBlocks 0 0 0 D⁻¹).submatrix (Equiv.refl _) id = _
      rw [fromBlocks_add]
      simp
    rw [this, det_fromBlocks_zero₂₁, det_nonsing_inv, Ring.inverse_eq_inv']

end Cx

/-! ### The frame over `ℤ₂` -/

section Frame

open Matrix ZInQ.Contrib.CloudB3RC53.Torsion

variable {σ ρ : Type} [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ]

/-- The free coordinates of the frame `(f₁, f₂)`: the `2 × 2` matrix with columns `f₁.2, f₂.2`. -/
def freeBlock (f₁ f₂ : Coc1 σ) : Matrix (Fin 2) (Fin 2) ℤ_[2] :=
  Matrix.of fun i j => (![f₁, f₂] j).2 i

/-- The augmented degree-zero differential: columns the frame `f₁, f₂` and the coboundaries
`e_s · ε_s` of the Smith model; rows the free and the torsion coordinates of `Z¹`. -/
def frameMat (e : σ → ℤ_[2]) (f₁ f₂ : Coc1 σ) : Matrix (Fin 2 ⊕ σ) (Fin 2 ⊕ σ) ℤ_[2] :=
  fromBlocks (freeBlock f₁ f₂) 0 (Matrix.of fun s j => (![f₁, f₂] j).1 s) (diagonal e)

/-- **The torsion coordinate of the Smith model augmented by the frame `(f₁, f₂)`**, in `ℚ₂`. -/
def frameTorsion (e : σ → ℤ_[2]) (d : ρ → ℤ_[2]) (f₁ f₂ : Coc1 σ) : ℚ_[2] :=
  torsion (framedSmithCx ((frameMat e f₁ f₂).map PadicInt.Coe.ringHom)
    (diagonal fun i => (d i : ℚ_[2]))) (Equiv.refl _)

/-- The rank-two determinant `det(f₁.2, f₂.2)`. -/
abbrev frameDet (f₁ f₂ : Coc1 σ) : ℤ_[2] := f₁.2 0 * f₂.2 1 - f₂.2 0 * f₁.2 1

omit [Fintype σ] [DecidableEq σ] in
theorem det_freeBlock (f₁ f₂ : Coc1 σ) : (freeBlock f₁ f₂).det = frameDet f₁ f₂ := by
  rw [det_fin_two]; simp [freeBlock]

theorem det_frameMat (e : σ → ℤ_[2]) (f₁ f₂ : Coc1 σ) :
    (frameMat e f₁ f₂).det = frameDet f₁ f₂ * ∏ s, e s := by
  rw [frameMat, det_fromBlocks_zero₁₂, det_freeBlock, det_diagonal]

/-- **The torsion coordinate, explicitly** (PROVED): it equals `det(f₁.2, f₂.2) · ∏ e_s / ∏ d_i`;
in particular it does not depend on the torsion coordinates of the frame (the lifts). -/
theorem frameTorsion_eq (e : σ → ℤ_[2]) (d : ρ → ℤ_[2]) (hd : ∀ i, d i ≠ 0) (f₁ f₂ : Coc1 σ) :
    frameTorsion e d f₁ f₂ =
      ((frameDet f₁ f₂ * ∏ s, e s : ℤ_[2]) : ℚ_[2]) * ((∏ i, d i : ℤ_[2]) : ℚ_[2])⁻¹ := by
  have hD : (diagonal fun i => (d i : ℚ_[2])).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => PadicInt.coe_ne_zero.2 (hd i)
  rw [frameTorsion, torsion_framedSmithCx _ _ hD, det_diagonal,
    show ((frameMat e f₁ f₂).map PadicInt.Coe.ringHom).det =
      PadicInt.Coe.ringHom (frameMat e f₁ f₂).det from (RingHom.map_det _ _).symm,
    det_frameMat, PadicInt.Coe.ringHom_apply]
  congr 2
  rw [← PadicInt.Coe.ringHom_apply, map_prod]
  rfl

omit [Fintype ρ] [DecidableEq ρ] in
theorem valuation_prod (s : Finset ρ) (d : ρ → ℤ_[2]) (hd : ∀ i, d i ≠ 0) :
    (∏ i ∈ s, d i).valuation = ∑ i ∈ s, (d i).valuation := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      PadicInt.valuation_mul (hd a) (Finset.prod_ne_zero_iff.mpr fun i _ => hd i), ih]

/-- **The valuation of the torsion coordinate** (PROVED):
`v₂ τ = v₂ det(f₁.2, f₂.2) + Σ_s v₂(e_s) − Σ_i v₂(d_i)`. -/
theorem valuation_frameTorsion (e : σ → ℤ_[2]) (d : ρ → ℤ_[2]) (he : ∀ s, e s ≠ 0)
    (hd : ∀ i, d i ≠ 0) (f₁ f₂ : Coc1 σ) (hΔ : frameDet f₁ f₂ ≠ 0) :
    (frameTorsion e d f₁ f₂).valuation =
      ((frameDet f₁ f₂).valuation : ℤ) + ((∑ s, (e s).valuation : ℕ) : ℤ) -
        ((∑ i, (d i).valuation : ℕ) : ℤ) := by
  have hE : (∏ s, e s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => he s
  have hDp : (∏ i, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have h1 : ((frameDet f₁ f₂ * ∏ s, e s : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
    exact PadicInt.coe_ne_zero.2 (mul_ne_zero hΔ hE)
  have h2 : ((∏ i, d i : ℤ_[2]) : ℚ_[2])⁻¹ ≠ 0 := inv_ne_zero (PadicInt.coe_ne_zero.2 hDp)
  rw [frameTorsion_eq e d hd, Padic.valuation_mul h1 h2, Padic.valuation_inv,
    PadicInt.valuation_coe, PadicInt.valuation_coe, PadicInt.valuation_mul hΔ hE,
    valuation_prod _ _ he, valuation_prod _ _ hd]
  push_cast
  ring

end Frame


/-! ### The alternating-length formula -/

section Headline

open ZInQ.Manuscript.MsAppELengths

theorem indep_of_det {u w : V2} (h : u 0 * w 1 - w 0 * u 1 ≠ 0) {c₁ c₂ : ℤ_[2]}
    (hc : c₁ • u + c₂ • w = 0) : c₁ = 0 ∧ c₂ = 0 := by
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  constructor
  · have : c₁ * (u 0 * w 1 - w 0 * u 1) = 0 := by linear_combination (w 1) * h0 - (w 0) * h1
    exact (mul_eq_zero.1 this).resolve_right h
  · have : c₂ * (u 0 * w 1 - w 0 * u 1) = 0 := by linear_combination (u 0) * h1 - (u 1) * h0
    exact (mul_eq_zero.1 this).resolve_right h

/-- The `ℤ₂`-line through `u`, as a `ℤ`-submodule. -/
abbrev line {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] (u : M) : Submodule ℤ M :=
  (Submodule.span ℤ_[2] {u}).restrictScalars ℤ

theorem span2_eq_sup {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] (u w : M) :
    span2 u w = line u ⊔ line w := by
  ext v
  simp only [Submodule.restrictScalars_mem, Submodule.mem_span_pair, Submodule.mem_sup,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, b, rfl⟩; exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩; exact ⟨a, b, rfl⟩

/-- In `ℤ₂²`, the second frame line meets the saturation of the first only inside the first,
when `det(u, w) ≠ 0`. PROVED. -/
theorem line_inf_satur_le {u w : V2} (h : u 0 * w 1 - w 0 * u 1 ≠ 0) :
    line w ⊓ satur (line u) ≤ line u := by
  rintro v ⟨hv, hs⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  obtain ⟨⟨n, hn⟩, hnv⟩ := (Submodule.mem_torsion_iff _).1 hs
  change n • (line u).mkQ (c • w) = 0 at hnv
  rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hnv
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 hnv
  have hrel : c' • u + (-((n : ℤ_[2]) * c)) • w = 0 := by
    rw [hc', ← Int.cast_smul_eq_zsmul ℤ_[2], smul_smul, neg_smul, add_neg_cancel]
  have hnc := (indep_of_det h hrel).2
  have hn0 : (n : ℤ_[2]) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hn)
  have hc0 : c = 0 := (mul_eq_zero.1 (neg_eq_zero.1 hnc)).resolve_left hn0
  rw [hc0, zero_smul]
  exact Submodule.zero_mem _

/-- **(E.4a) for rank two: the frame index decomposes through the saturation of `ā`**
(PROVED): `v₂ det(u, w) = ℓ tors(ℤ₂²/ℤ₂u) + ℓ(ℤ₂²/(sat(ℤ₂u) + ℤ₂w))`, i.e. the saturation
index `a_s` of `u` plus the index of `w` modulo the saturated line. -/
theorem valuation_det_decomp {u w : V2} (h : u 0 * w 1 - w 0 * u 1 ≠ 0) :
    (((u 0 * w 1 - w 0 * u 1).valuation : ℕ) : ℕ∞) =
      length ℤ (Submodule.torsion ℤ (V2 ⧸ line u)) + length ℤ (V2 ⧸ (satur (line u) ⊔ line w)) := by
  rw [← length_Zq h, ← length_two u w h, span2_eq_sup]
  exact length_quot_sup_satur _ _ (line_inf_satur_le h)

/-- **Decomposition through the saturation, general form** (PROVED): for `ℤ`-submodules `A, W`
of `M` with `(A + W) ∩ M_tors = 0` and `W ∩ sat(A + M_tors) ≤ A + M_tors`,
`ℓ(M/(A + W)) = ℓ M_tors + ℓ tors(M/(A + M_tors)) + ℓ(M/(sat(A + M_tors) + W))`:
the torsion length `p₀`, the saturation index `a_s` of `A`, and the index of `W` modulo the
saturation. -/
theorem length_quot_decomp {M : Type*} [AddCommGroup M] (A W : Submodule ℤ M)
    (h1 : (A ⊔ W) ⊓ Submodule.torsion ℤ M = ⊥)
    (h2 : W ⊓ satur (A ⊔ Submodule.torsion ℤ M) ≤ A ⊔ Submodule.torsion ℤ M) :
    length ℤ (M ⧸ (A ⊔ W)) = length ℤ (Submodule.torsion ℤ M) +
      length ℤ (Submodule.torsion ℤ (M ⧸ (A ⊔ Submodule.torsion ℤ M))) +
        length ℤ (M ⧸ (satur (A ⊔ Submodule.torsion ℤ M) ⊔ W)) := by
  have h := length_quot_add_torsion (R := ℤ) (A ⊔ W)
  rw [h1, show length ℤ (⊥ : Submodule ℤ M) = 0 from length_eq_zero_iff.2 inferInstance,
    add_zero] at h
  rw [h, add_assoc, show A ⊔ W ⊔ Submodule.torsion ℤ M = (A ⊔ Submodule.torsion ℤ M) ⊔ W by
    rw [sup_assoc, sup_comm W, ← sup_assoc], length_quot_sup_satur _ _ h2]

variable {σ ρ : Type} [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ]

/-- **The frame lattice** `ℤ₂f̄₁ + ℤ₂f̄₂ ⊆ H¹` of the Smith model. -/
def frameSub (e : σ → ℤ_[2]) (f₁ f₂ : Coc1 σ) : Submodule ℤ (SmithH1 e) :=
  (span2 f₁ f₂).map (cls e)

omit [DecidableEq σ] in
theorem frameSub_sup_torsion (e : σ → ℤ_[2]) (he : ∀ s, e s ≠ 0) (f₁ f₂ : Coc1 σ) :
    frameSub e f₁ f₂ ⊔ Submodule.torsion ℤ (SmithH1 e) =
      (span2 f₁.2 f₂.2).comap (LinearMap.snd ℤ _ V2) := by
  rw [torsion_SmithH1 e he]
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hc
      exact Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
    · intro h hh
      rw [LinearMap.mem_ker] at hh
      rw [Submodule.mem_comap, hh]
      exact Submodule.zero_mem _
  · intro h hh
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hh
    have hm : cls e (a • f₁ + b • f₂) ∈ frameSub e f₁ f₂ :=
      ⟨_, Submodule.mem_span_pair.2 ⟨a, b, rfl⟩, rfl⟩
    have hk : h - cls e (a • f₁ + b • f₂) ∈ LinearMap.ker (LinearMap.snd ℤ _ V2) := by
      rw [LinearMap.mem_ker, map_sub, LinearMap.snd_apply, LinearMap.snd_apply, snd_cls]
      simp only [Prod.snd_add, Prod.smul_snd]
      rw [LinearMap.snd_apply] at hab
      rw [hab, sub_self]
    have : h = cls e (a • f₁ + b • f₂) + (h - cls e (a • f₁ + b • f₂)) := by abel
    rw [this]
    exact Submodule.add_mem_sup hm hk

omit [DecidableEq σ] in
theorem frameSub_inf_torsion (e : σ → ℤ_[2]) (he : ∀ s, e s ≠ 0) (f₁ f₂ : Coc1 σ)
    (hΔ : frameDet f₁ f₂ ≠ 0) : frameSub e f₁ f₂ ⊓ Submodule.torsion ℤ (SmithH1 e) = ⊥ := by
  rw [torsion_SmithH1 e he, eq_bot_iff]
  rintro _ ⟨⟨c, hc, rfl⟩, hk⟩
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hc
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.snd_apply, snd_cls] at hk
  simp only [Prod.snd_add, Prod.smul_snd] at hk
  obtain ⟨rfl, rfl⟩ := indep_of_det hΔ hk
  simp

omit [DecidableEq σ] in
theorem length_quot_frameSub_sup (e : σ → ℤ_[2]) (he : ∀ s, e s ≠ 0) (f₁ f₂ : Coc1 σ) :
    length ℤ (SmithH1 e ⧸ (frameSub e f₁ f₂ ⊔ Submodule.torsion ℤ (SmithH1 e))) =
      length ℤ (V2 ⧸ span2 f₁.2 f₂.2) := by
  rw [frameSub_sup_torsion e he]
  let g : SmithH1 e →ₗ[ℤ] V2 ⧸ span2 f₁.2 f₂.2 :=
    (span2 f₁.2 f₂.2).mkQ.comp (LinearMap.snd ℤ _ V2)
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨(0, v), rfl⟩
  have hker : LinearMap.ker g = (span2 f₁.2 f₂.2).comap (LinearMap.snd ℤ _ V2) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [← hker]
  exact (g.quotKerEquivOfSurjective hg).length_eq

omit [DecidableEq σ] in
/-- `ℓ(H¹/(ℤ₂f̄₁ + ℤ₂f̄₂)) = Σ_s v₂(e_s) + v₂ det(f₁.2, f₂.2)`. PROVED. -/
theorem length_quot_frameSub (e : σ → ℤ_[2]) (he : ∀ s, e s ≠ 0) (f₁ f₂ : Coc1 σ)
    (hΔ : frameDet f₁ f₂ ≠ 0) :
    length ℤ (SmithH1 e ⧸ frameSub e f₁ f₂) =
      ((∑ s, (e s).valuation : ℕ) : ℕ∞) + ((frameDet f₁ f₂).valuation : ℕ∞) := by
  have h := length_quot_add_torsion (R := ℤ) (frameSub e f₁ f₂)
  rw [frameSub_inf_torsion e he f₁ f₂ hΔ,
    show length ℤ (⊥ : Submodule ℤ (SmithH1 e)) = 0 from length_eq_zero_iff.2 inferInstance,
    add_zero, length_torsion_SmithH1 e he, length_quot_frameSub_sup e he, length_two _ _ hΔ,
    length_Zq hΔ] at h
  exact h

/-- **The DVR determinant formula** (manuscript (E.4a), tex 7567–7589; PROVED). For the Smith
model over `ℤ₂` with nonzero Smith entries `e` (degree `0 → 1`) and `d` (degree `1 → 2`), and a
frame of cocycles `f₁, f₂` whose classes are `ℚ₂`-independent modulo torsion
(`det(f₁.2, f₂.2) ≠ 0`), the `2`-adic valuation of the torsion coordinate of the model augmented
by the frame is the alternating length `ℓ(H¹/(ℤ₂f̄₁ + ℤ₂f̄₂)) − ℓ H²`. -/
theorem dvr_determinant (e : σ → ℤ_[2]) (d : ρ → ℤ_[2]) (he : ∀ s, e s ≠ 0)
    (hd : ∀ i, d i ≠ 0) (f₁ f₂ : Coc1 σ) (hΔ : frameDet f₁ f₂ ≠ 0) :
    (frameTorsion e d f₁ f₂).valuation =
      ((length ℤ (SmithH1 e ⧸ frameSub e f₁ f₂)).toNat : ℤ) - (length ℤ (SmithH2 d)).toNat := by
  rw [valuation_frameTorsion e d he hd f₁ f₂ hΔ, length_quot_frameSub e he f₁ f₂ hΔ,
    length_SmithH2 d hd]
  simp only [ENat.toNat_add (ENat.natCast_ne_top _) (ENat.natCast_ne_top _), ENat.toNat_natCast]
  push_cast
  ring

omit [DecidableEq σ] in
/-- **The decomposition of the frame length** (PROVED): with `p₀ = ℓ H¹_tors`, `a_s` the
saturation index of `f̄₁` in `H¹/H¹_tors = ℤ₂²`, and the index of `f̄₂` modulo the saturated
line, `ℓ(H¹/(ℤ₂f̄₁ + ℤ₂f̄₂)) = p₀ + a_s + idx`. -/
theorem length_quot_frameSub_decomp (e : σ → ℤ_[2]) (he : ∀ s, e s ≠ 0) (f₁ f₂ : Coc1 σ)
    (hΔ : frameDet f₁ f₂ ≠ 0) :
    length ℤ (SmithH1 e ⧸ frameSub e f₁ f₂) =
      length ℤ (Submodule.torsion ℤ (SmithH1 e)) +
        length ℤ (Submodule.torsion ℤ (V2 ⧸ line f₁.2)) +
          length ℤ (V2 ⧸ (satur (line f₁.2) ⊔ line f₂.2)) := by
  rw [length_quot_frameSub e he f₁ f₂ hΔ, length_torsion_SmithH1 e he, add_assoc,
    valuation_det_decomp hΔ]

/-- **(E.4a) at a DVR, assembled** (PROVED):
`v₂ τ = p₀ + a_s + idx − ℓ H²`, in the notation of `length_quot_frameSub_decomp`. -/
theorem dvr_determinant_decomp (e : σ → ℤ_[2]) (d : ρ → ℤ_[2]) (he : ∀ s, e s ≠ 0)
    (hd : ∀ i, d i ≠ 0) (f₁ f₂ : Coc1 σ) (hΔ : frameDet f₁ f₂ ≠ 0) :
    (frameTorsion e d f₁ f₂).valuation =
      ((length ℤ (Submodule.torsion ℤ (SmithH1 e))).toNat : ℤ) +
        (length ℤ (Submodule.torsion ℤ (V2 ⧸ line f₁.2))).toNat +
          (length ℤ (V2 ⧸ (satur (line f₁.2) ⊔ line f₂.2))).toNat -
            (length ℤ (SmithH2 d)).toNat := by
  have hdec := valuation_det_decomp hΔ
  have hfin : length ℤ (Submodule.torsion ℤ (V2 ⧸ line f₁.2)) ≠ ⊤ ∧
      length ℤ (V2 ⧸ (satur (line f₁.2) ⊔ line f₂.2)) ≠ ⊤ := by
    have : length ℤ (Submodule.torsion ℤ (V2 ⧸ line f₁.2)) +
        length ℤ (V2 ⧸ (satur (line f₁.2) ⊔ line f₂.2)) ≠ ⊤ := by
      rw [← hdec]; exact ENat.natCast_ne_top _
    exact WithTop.add_ne_top.1 this
  rw [valuation_frameTorsion e d he hd f₁ f₂ hΔ, length_torsion_SmithH1 e he,
    length_SmithH2 d hd, ENat.toNat_natCast, ENat.toNat_natCast]
  have h2 := congrArg ENat.toNat hdec
  rw [ENat.toNat_natCast, ENat.toNat_add hfin.1 hfin.2] at h2
  rw [h2]
  push_cast
  ring

end Headline

/-! ### The Smith model as a complex -/

section SmithCx

variable {σ ρ : Type} [Fintype σ] [Fintype ρ]

/-- The degree-one term `ℤ₂^σ ⊕ ℤ₂² ⊕ ℤ₂^ρ` of the Smith model. -/
abbrev SC1 (σ ρ : Type) : Type := (σ → ℤ_[2]) × V2 × (ρ → ℤ_[2])

omit [Fintype σ] [Fintype ρ] in
/-- The Smith differential `d⁰ = (diag e; 0; 0) : ℤ₂^σ → ℤ₂^σ ⊕ ℤ₂² ⊕ ℤ₂^ρ`. -/
def smithD0 (e : σ → ℤ_[2]) : (σ → ℤ_[2]) →ₗ[ℤ] SC1 σ ρ where
  toFun y := (fun s => e s * y s, 0, 0)
  map_add' y y' := by
    refine Prod.ext (funext fun s => ?_) (Prod.ext (by simp) (by simp))
    simp [mul_add]
  map_smul' n y := by
    refine Prod.ext (funext fun s => ?_) (Prod.ext (by simp) (by simp))
    simp; ring

omit [Fintype σ] [Fintype ρ] in
/-- The Smith differential `d¹ = (0 | 0 | diag d) : ℤ₂^σ ⊕ ℤ₂² ⊕ ℤ₂^ρ → ℤ₂^ρ`. -/
def smithD1 (d : ρ → ℤ_[2]) : SC1 σ ρ →ₗ[ℤ] (ρ → ℤ_[2]) where
  toFun p i := d i * p.2.2 i
  map_add' p p' := funext fun i => by simp [mul_add]
  map_smul' n p := funext fun i => by simp; ring

omit [Fintype σ] [Fintype ρ] in
theorem smithD1_comp_smithD0 (e : σ → ℤ_[2]) (d : ρ → ℤ_[2]) :
    smithD1 (σ := σ) d ∘ₗ smithD0 (ρ := ρ) e = 0 := by
  ext y i
  simp [smithD1, smithD0]

omit [Fintype σ] [Fintype ρ] in
/-- **`H⁰` of the Smith model vanishes** (`e_s ≠ 0`). PROVED. -/
theorem ker_smithD0 (e : σ → ℤ_[2]) (he : ∀ s, e s ≠ 0) :
    LinearMap.ker (smithD0 (ρ := ρ) e) = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  have h := congrArg Prod.fst hy
  rw [Submodule.mem_bot]
  funext s
  have := congrFun h s
  exact (mul_eq_zero.1 this).resolve_left (he s)

omit [Fintype σ] [Fintype ρ] in
/-- **`H¹` of the Smith model is `SmithH1 e`**: `ker d¹ / im d⁰ ≅ ⊕_s ℤ₂/e_s ⊕ ℤ₂²`
(`d_i ≠ 0`). PROVED. -/
def smithH1Equiv (e : σ → ℤ_[2]) (d : ρ → ℤ_[2]) (hd : ∀ i, d i ≠ 0) :
    (LinearMap.ker (smithD1 (σ := σ) d) ⧸
      (LinearMap.range (smithD0 (ρ := ρ) e)).comap (LinearMap.ker (smithD1 (σ := σ) d)).subtype)
      ≃ₗ[ℤ] SmithH1 e := by
  let g0 : SC1 σ ρ →ₗ[ℤ] SmithH1 e :=
    LinearMap.prod (LinearMap.pi fun s => (Submodule.mkQ _).comp
      ((LinearMap.proj s).comp (LinearMap.fst ℤ _ _)))
      ((LinearMap.fst ℤ _ _).comp (LinearMap.snd ℤ _ _))
  let g : LinearMap.ker (smithD1 (σ := σ) d) →ₗ[ℤ] SmithH1 e := g0.comp (Submodule.subtype _)
  have hg : Function.Surjective g := by
    rintro ⟨q, v⟩
    choose r hr using fun s => Submodule.Quotient.mk_surjective _ (q s)
    refine ⟨⟨(r, v, 0), ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker]; funext i; simp [smithD1]
    · exact Prod.ext (funext fun s => hr s) rfl
  have hker : LinearMap.ker g =
      (LinearMap.range (smithD0 (ρ := ρ) e)).comap (LinearMap.ker (smithD1 (σ := σ) d)).subtype := by
    ext ⟨⟨y, v, w⟩, hp⟩
    have hw : w = 0 := by
      rw [LinearMap.mem_ker] at hp
      funext i
      exact (mul_eq_zero.1 (congrFun hp i)).resolve_left (hd i)
    subst hw
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range]
    constructor
    · intro h0
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      have hc : ∀ s, ∃ c, c * e s = y s := fun s => by
        have := congrFun h1 s
        exact mem_restrict_span.1 ((Submodule.Quotient.mk_eq_zero _).1 this)
      choose c hc using hc
      refine ⟨c, Prod.ext (funext fun s => ?_) (Prod.ext ?_ rfl)⟩
      · change e s * c s = y s; rw [mul_comm]; exact hc s
      · exact h2.symm
    · rintro ⟨c, hc⟩
      have h1 := congrArg Prod.fst hc
      have h2 := congrArg (fun p => p.2.1) hc
      refine Prod.ext (funext fun s => ?_) ?_
      · change Submodule.Quotient.mk (y s) = 0
        have h1s : e s * c s = y s := congrFun h1 s
        rw [Submodule.Quotient.mk_eq_zero, ← h1s]
        exact mem_restrict_span.2 ⟨c s, mul_comm _ _⟩
      · change v = 0; exact h2.symm
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hg)

omit [Fintype σ] [Fintype ρ] in
/-- **`H²` of the Smith model is `SmithH2 d`**: `ℤ₂^ρ / im d¹ ≅ ⊕_i ℤ₂/d_i`. PROVED. -/
def smithH2Equiv (d : ρ → ℤ_[2]) :
    ((ρ → ℤ_[2]) ⧸ LinearMap.range (smithD1 (σ := σ) d)) ≃ₗ[ℤ] SmithH2 d := by
  let g : (ρ → ℤ_[2]) →ₗ[ℤ] SmithH2 d :=
    LinearMap.pi fun i => (Submodule.mkQ _).comp (LinearMap.proj i)
  have hg : Function.Surjective g := by
    intro q
    choose r hr using fun i => Submodule.Quotient.mk_surjective _ (q i)
    exact ⟨r, funext fun i => hr i⟩
  have hker : LinearMap.ker g = LinearMap.range (smithD1 (σ := σ) d) := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h0
      have hc : ∀ i, ∃ c, c * d i = y i := fun i =>
        mem_restrict_span.1 ((Submodule.Quotient.mk_eq_zero _).1 (congrFun h0 i))
      choose c hc using hc
      refine ⟨(0, 0, c), funext fun i => ?_⟩
      change d i * c i = y i; rw [mul_comm]; exact hc i
    · rintro ⟨p, rfl⟩
      funext i
      change Submodule.Quotient.mk (d i * p.2.2 i) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact mem_restrict_span.2 ⟨p.2.2 i, mul_comm _ _⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hg)

end SmithCx

/-- For `σ = ∅` the framed Smith complex is the tree's `smithPosCx` (`AppEK1/PositiveTorsion`). -/
theorem framedSmithCx_eq_smithPosCx {K : Type*} [Field K] {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (A : Matrix (Fin 2) (Fin 2) K) (D : Matrix ρ ρ K) :
    framedSmithCx A D = ZInQ.Manuscript.AppEK1.smithPosCx A D := rfl

end ZInQ.Manuscript.Ms2AppE

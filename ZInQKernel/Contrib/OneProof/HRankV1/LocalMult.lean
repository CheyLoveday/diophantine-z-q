import ZInQKernel.Contrib.OneProof.HRankV1.Interfaces

/-!
# hRank V1, Phase 1, package L7: `LocalMult`

This file proves `localMult_holds : LocalMult`, the split-multiplicative output of package P-Loc
stated in `HRankV1/Interfaces.lean` (`LocalMult`).

## Statement

Let `E/ℚ` have split multiplicative reduction at `p`, let `ℓ ≠ p` be prime, and let `ρE` satisfy
`IsTateRep E ℓ ρE`. Assume the print row R2 (`DDTProp212a`: Darmon–Diamond–Taylor, *Fermat's
Last Theorem*, 2007 revision, Prop. 2.12 (a), p. 57) and the package Props `CyclotomicLocal`,
`LocalFrobeniusExists` and `TateRepExists`. Then:

* (A) `localCond (ρE.restrictLocal p) = 1`;
* (B) if `ρ` is conjugate to `ρE` in `GL₂(ℚ̄_ℓ)` and `ρ|_{G_{ℚ_p}}` has the form `(χε ∗; 0 χ)`
  for a continuous character `χ` trivial on inertia with `χ(σ) = c` at every local arithmetic
  Frobenius `σ`, then `c = 1`.

## Proof

* (A) `TateRepExists` (iii) gives a `ℚ_ℓ`-form `ρ'` of `ρE|_{G_{ℚ_p}}` with `IsTateMatrixRep`.
  R2 at the trivial character `δ = 1` (the split case) gives `m_p(ρ') = 1` over `ℚ_ℓ`. The
  dimension of a fixed subspace does not change under the field extension `ℚ_ℓ → ℚ̄_ℓ`
  (`LocalMult.codimInv_map_eq`), so `localCond (ρE.restrictLocal p) = m_p(ρ') = 1`
  (`LocalMult.localCond_map_eq`).
* (B) At a local arithmetic Frobenius `σ` (`LocalFrobeniusExists`), `ε(σ) = p`
  (`CyclotomicLocal` (ii)). R2's form `(ε ∗; 0 1)` gives `tr ρE(σ) = p + 1`, conjugation keeps
  the trace, and the local form gives `tr ρ(σ) = c·p + c`. So `(c − 1)(p + 1) = 0`, and `c = 1`
  as `ℚ̄_ℓ` has characteristic `0`.

The field-extension step, for `2 × 2` matrices: the fixed space of `{ρ(σ) : σ ∈ S}` in `k²` is
the common kernel of the rows of the matrices `ρ(σ) − 1`. It is all of `k²` iff every row
vanishes, and it is nonzero iff every two rows have vanishing `2 × 2` determinant. Both conditions
are polynomial identities in the entries, so an injective ring map `K → L` preserves and reflects
them, and the dimension (`0`, `1` or `2`) is the same over `K` and over `L`.

## Non-vacuity

`LocalMult.map_hyp_one` inhabits the hypothesis of the field-extension lemmas (trivial
representations over `ℚ_ℓ` and `ℚ̄_ℓ`), and `LocalMult.clauseB_hyps_inhabited` shows that, under
R2 and `TateRepExists`, every hypothesis of clause (B) holds at concrete data (`ρ = ρE`, `h = 1`,
`χ = 1`, `c = 1`, `g` from R2), so clause (B) is not vacuous.
-/

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankV1

open PkgI4 LadicCond ZInQ.Manuscript.PoleS12.HRankTwist.Local

namespace LocalMult

/-! ## Common kernels of rows in `K²` -/

section Rows

variable {K : Type*} [Field K] {ι : Type*}

/-- **Common kernel equal to `K²`.** For a family of row vectors `r a ∈ K²` (`a : ι`), every
`v ∈ K²` is orthogonal (dot product) to every `r a` iff every `r a` is zero. -/
theorem forall_dotProduct_eq_zero_iff (r : ι → Fin 2 → K) :
    (∀ v : Fin 2 → K, ∀ a, dotProduct (r a) v = 0) ↔ ∀ a, r a = 0 := by
  constructor
  · intro h a
    funext j
    have hj := h (Pi.single j 1) a
    rw [dotProduct_single, mul_one] at hj
    exact hj
  · intro h v a
    rw [h a, zero_dotProduct]

/-- **Nonzero common kernel.** For a family of row vectors `r a ∈ K²` (`a : ι`), some nonzero
`v ∈ K²` is orthogonal (dot product) to every `r a` iff every two rows have vanishing `2 × 2`
determinant `r a 0 * r b 1 - r a 1 * r b 0`. -/
theorem exists_ne_zero_dotProduct_eq_zero_iff (r : ι → Fin 2 → K) :
    (∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ a, dotProduct (r a) v = 0) ↔
      ∀ a b, r a 0 * r b 1 - r a 1 * r b 0 = 0 := by
  constructor
  · rintro ⟨v, hv, h⟩ a b
    have ha := h a
    have hb := h b
    simp only [dotProduct, Fin.sum_univ_two] at ha hb
    have h0 : (r a 0 * r b 1 - r a 1 * r b 0) * v 0 = 0 := by
      linear_combination r b 1 * ha - r a 1 * hb
    have h1 : (r a 0 * r b 1 - r a 1 * r b 0) * v 1 = 0 := by
      linear_combination r a 0 * hb - r b 0 * ha
    by_contra hne
    apply hv
    funext i
    fin_cases i
    · exact (mul_eq_zero.1 h0).resolve_left hne
    · exact (mul_eq_zero.1 h1).resolve_left hne
  · intro h
    by_cases hall : ∀ a, r a = 0
    · refine ⟨Pi.single 0 1, fun h0 => ?_, fun a => by rw [hall a, zero_dotProduct]⟩
      have h00 := congrFun h0 0
      simp at h00
    · obtain ⟨a₀, ha₀⟩ := not_forall.1 hall
      refine ⟨![-(r a₀ 1), r a₀ 0], fun h0 => ha₀ ?_, fun b => ?_⟩
      · have e0 := congrFun h0 0
        have e1 := congrFun h0 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
          neg_eq_zero] at e0 e1
        funext i
        fin_cases i
        · exact e1
        · exact e0
      · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination h a₀ b

/-- A submodule `W` of `K²` has dimension `2` iff `W = ⊤`. -/
theorem finrank_eq_two_iff (W : Submodule K (Fin 2 → K)) :
    Module.finrank K W = 2 ↔ W = ⊤ := by
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [h, Module.finrank_fin_fun]
  · rintro rfl
    rw [finrank_top, Module.finrank_fin_fun]

end Rows

/-! ## Fixed spaces under a field extension -/

section FieldExt

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L]

/-- The rows of the matrices `ρ(σ) − 1` for `σ ∈ S`, indexed by `(σ, i)` with `i` the row
number. -/
def rows (ρ : GQp p →* GL (Fin 2) K) (S : Set (GQp p)) (a : S × Fin 2) : Fin 2 → K :=
  ((ρ a.1 : Matrix (Fin 2) (Fin 2) K) - 1) a.2

/-- `v` lies in LadicCond's fixed space `invariants ρ S` (`HDecomp/Conductor/LadicCond.lean`: the
`v` fixed by every `ρ(σ)`, `σ ∈ S`) iff `v` is orthogonal to every row of every `ρ(σ) − 1`
(`rows ρ S`). -/
theorem mem_invariants_iff (ρ : GQp p →* GL (Fin 2) K) (S : Set (GQp p)) (v : Fin 2 → K) :
    v ∈ invariants ρ S ↔ ∀ a, dotProduct (rows ρ S a) v = 0 := by
  constructor
  · rintro hv ⟨⟨σ, hσ⟩, i⟩
    have h1 : (ρ σ : Matrix (Fin 2) (Fin 2) K).mulVec v = v := hv σ hσ
    have h2 : ((ρ σ : Matrix (Fin 2) (Fin 2) K) - 1).mulVec v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, h1, sub_self]
    exact congrFun h2 i
  · intro h
    show ∀ σ ∈ S, (ρ σ : Matrix (Fin 2) (Fin 2) K).mulVec v = v
    intro σ hσ
    have h2 : ((ρ σ : Matrix (Fin 2) (Fin 2) K) - 1).mulVec v = 0 :=
      funext fun i => h ⟨⟨σ, hσ⟩, i⟩
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h2

/-- `invariants ρ S = ⊤` iff every row of every `ρ(σ) − 1`, `σ ∈ S`, vanishes. -/
theorem invariants_eq_top_iff (ρ : GQp p →* GL (Fin 2) K) (S : Set (GQp p)) :
    invariants ρ S = ⊤ ↔ ∀ a, rows ρ S a = 0 := by
  rw [← forall_dotProduct_eq_zero_iff, Submodule.eq_top_iff']
  exact forall_congr' fun v => mem_invariants_iff ρ S v

/-- `invariants ρ S ≠ ⊥` iff every two rows of the matrices `ρ(σ) − 1`, `σ ∈ S`, have vanishing
`2 × 2` determinant. -/
theorem invariants_ne_bot_iff (ρ : GQp p →* GL (Fin 2) K) (S : Set (GQp p)) :
    invariants ρ S ≠ ⊥ ↔
      ∀ a b, rows ρ S a 0 * rows ρ S b 1 - rows ρ S a 1 * rows ρ S b 0 = 0 := by
  rw [← exists_ne_zero_dotProduct_eq_zero_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hv0⟩
    exact ⟨v, hv0, (mem_invariants_iff ρ S v).1 hv⟩
  · rintro ⟨v, hv0, hv⟩
    exact ⟨v, (mem_invariants_iff ρ S v).2 hv, hv0⟩

/-- The rows of `ρL(σ) − 1` are the images under `f` of the rows of `ρ(σ) − 1`, for a ring map
`f : K → L` and representations `ρ` over `K`, `ρL` over `L` with `ρL(σ) = f(ρ(σ))` entrywise for
every `σ` (hypothesis `hρ`). -/
theorem rows_map (f : K →+* L) (ρ : GQp p →* GL (Fin 2) K) (ρL : GQp p →* GL (Fin 2) L)
    (hρ : ∀ σ, (ρL σ : Matrix (Fin 2) (Fin 2) L) = (ρ σ : Matrix (Fin 2) (Fin 2) K).map f)
    (S : Set (GQp p)) (a : S × Fin 2) (j : Fin 2) :
    rows ρL S a j = f (rows ρ S a j) := by
  simp only [rows, Matrix.sub_apply, hρ, Matrix.map_apply, map_sub, Matrix.one_apply]
  split_ifs <;> simp

/-- **The dimension of a fixed space under a field extension (`2 × 2`).** For a ring map
`f : K → L` of fields (injective, as every ring map of fields) and representations `ρ` over `K`,
`ρL` over `L` of `G_{ℚ_p}` with `ρL(σ) = f(ρ(σ))` entrywise for every `σ` (hypothesis `hρ`), the
fixed spaces of every set `S ⊆ G_{ℚ_p}` have the same dimension. -/
theorem finrank_invariants_map (f : K →+* L) (ρ : GQp p →* GL (Fin 2) K)
    (ρL : GQp p →* GL (Fin 2) L)
    (hρ : ∀ σ, (ρL σ : Matrix (Fin 2) (Fin 2) L) = (ρ σ : Matrix (Fin 2) (Fin 2) K).map f)
    (S : Set (GQp p)) :
    Module.finrank L (invariants ρL S) = Module.finrank K (invariants ρ S) := by
  have hrow := rows_map f ρ ρL hρ S
  have htop : invariants ρL S = ⊤ ↔ invariants ρ S = ⊤ := by
    rw [invariants_eq_top_iff, invariants_eq_top_iff]
    refine forall_congr' fun a => ⟨fun h => funext fun j => ?_, fun h => funext fun j => ?_⟩
    · have hj := congrFun h j
      rw [hrow, Pi.zero_apply, map_eq_zero_iff f f.injective] at hj
      exact hj
    · rw [hrow, h, Pi.zero_apply, Pi.zero_apply, map_zero]
  have hbot : invariants ρL S ≠ ⊥ ↔ invariants ρ S ≠ ⊥ := by
    rw [invariants_ne_bot_iff, invariants_ne_bot_iff]
    refine forall_congr' fun a => forall_congr' fun b => ?_
    simp only [hrow, ← map_mul, ← map_sub]
    exact map_eq_zero_iff f f.injective
  have hK : Module.finrank K (invariants ρ S) ≤ 2 := by
    simpa using Submodule.finrank_le (invariants ρ S)
  have hL : Module.finrank L (invariants ρL S) ≤ 2 := by
    simpa using Submodule.finrank_le (invariants ρL S)
  have h2 : Module.finrank L (invariants ρL S) = 2 ↔ Module.finrank K (invariants ρ S) = 2 := by
    rw [finrank_eq_two_iff, finrank_eq_two_iff, htop]
  have h0 : Module.finrank L (invariants ρL S) = 0 ↔ Module.finrank K (invariants ρ S) = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.finrank_eq_zero, ← not_iff_not]
    exact hbot
  rcases (by omega : Module.finrank L (invariants ρL S) = 0 ∨
      Module.finrank L (invariants ρL S) = 1 ∨ Module.finrank L (invariants ρL S) = 2)
    with ha | ha | ha
  · rw [ha, h0.1 ha]
  · have hb0 : Module.finrank K (invariants ρ S) ≠ 0 := fun hb => by
      have := h0.2 hb
      omega
    have hb2 : Module.finrank K (invariants ρ S) ≠ 2 := fun hb => by
      have := h2.2 hb
      omega
    omega
  · rw [ha, h2.1 ha]

/-- **`codimInv` under a field extension (`2 × 2`).** For a ring map `f : K → L` of fields and
representations `ρ` over `K`, `ρL` over `L` of `G_{ℚ_p}` with `ρL(σ) = f(ρ(σ))` entrywise for
every `σ` (hypothesis `hρ`), `codimInv ρL S = codimInv ρ S` for every `S ⊆ G_{ℚ_p}` (LadicCond's
`codimInv`, `codim V^S = n − dim V^S`, `HDecomp/Conductor/LadicCond.lean`). -/
theorem codimInv_map_eq (f : K →+* L) (ρ : GQp p →* GL (Fin 2) K) (ρL : GQp p →* GL (Fin 2) L)
    (hρ : ∀ σ, (ρL σ : Matrix (Fin 2) (Fin 2) L) = (ρ σ : Matrix (Fin 2) (Fin 2) K).map f)
    (S : Set (GQp p)) : codimInv ρL S = codimInv ρ S := by
  rw [codimInv, codimInv, finrank_invariants_map f ρ ρL hρ S]

end FieldExt

/-- **R2's conductor `m_p` (`localCond`) under a field extension (`2 × 2`).** For a ring map
`f : K → L` of fields and representations `ρ` over `K`, `ρL` over `L` of `G_{ℚ_p}` with
`ρL(σ) = f(ρ(σ))` entrywise for every `σ` (hypothesis `hρ`), `localCond ρL = localCond ρ`: both
summands `codim V^{I_p}` and `∫₀^∞ codim V^{I_p^u} du` are unchanged (`codimInv_map_eq`).
`localCond` is stated in `HRankV1/Interfaces.lean`; it is the second printed form of `m_p` in
Darmon–Diamond–Taylor, p. 54, R2's reading step (vi). -/
theorem localCond_map_eq {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [Field L] (f : K →+* L)
    (ρ : GQp p →* GL (Fin 2) K) (ρL : GQp p →* GL (Fin 2) L)
    (hρ : ∀ σ, (ρL σ : Matrix (Fin 2) (Fin 2) L) = (ρ σ : Matrix (Fin 2) (Fin 2) K).map f) :
    localCond ρL = localCond ρ := by
  simp only [localCond, codimInv_map_eq f ρ ρL hρ]

/-- **Non-vacuity of `hρ`.** The trivial representations of `G_{ℚ_p}` over `ℚ_ℓ` and over
`ℚ̄_ℓ` satisfy the hypothesis `hρ` of `codimInv_map_eq` and `localCond_map_eq` for
`f = algebraMap ℚ_ℓ ℚ̄_ℓ`. -/
theorem map_hyp_one (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (σ : GQp p) :
    (((1 : GQp p →* GL (Fin 2) (PadicAlgCl ℓ)) σ : GL (Fin 2) (PadicAlgCl ℓ)) :
        Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
      (((1 : GQp p →* GL (Fin 2) ℚ_[ℓ]) σ : GL (Fin 2) ℚ_[ℓ]) :
        Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := by
  rw [MonoidHom.one_apply, MonoidHom.one_apply, Units.val_one, Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- Conjugation in `GL₂(K)` keeps the trace: `tr(g x g⁻¹) = tr x` for `g x : GL₂(K)`. -/
theorem trace_conj {K : Type*} [Field K] (g x : GL (Fin 2) K) :
    Matrix.trace ((g * x * g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      Matrix.trace (x : Matrix (Fin 2) (Fin 2) K) := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul,
    Matrix.one_mul]

end LocalMult

open LocalMult in
/-- **Package L7 (P-Loc, split multiplicative case): `LocalMult` holds.**

Hypotheses (the arguments of the Prop `LocalMult`, `HRankV1/Interfaces.lean`):
* `DDTProp212a` (row R2, Darmon–Diamond–Taylor, *Fermat's Last Theorem*, 2007 revision,
  Prop. 2.12 (a), p. 57; `HRankTwist/LocalPrints.lean`), used at the trivial character `δ = 1`;
* `CyclotomicLocal` (P-Loc), clause (ii): `ε(σ) = p` at a local arithmetic Frobenius;
* `LocalFrobeniusExists` (P-Gal): a local arithmetic Frobenius `σ ∈ G_{ℚ_p}`;
* `TateRepExists` (P-Gal), clause (iii): a `ℚ_ℓ`-form `ρ'` of `ρE|_{G_{ℚ_p}}` with
  `IsTateMatrixRep`;
* `E/ℚ` elliptic with split multiplicative reduction at `p` (Mathlib's
  `HasSplitMultiplicativeReduction` over `ℤ_p`), `ℓ ≠ p` prime, and `ρE` with
  `IsTateRep E ℓ ρE`.

Conclusions: (A) `localCond (ρE.restrictLocal p) = 1`; (B) for `ρ` conjugate to `ρE` by `h`, a
continuous `χ : G_{ℚ_p} → ℚ̄_ℓˣ` trivial on `inertiaSet` with `χ(σ) = c` at every local arithmetic
Frobenius `σ`, and a local form `g ρ(σ) g⁻¹ = (χ(σ)ε(σ) c'; 0 χ(σ))`, `c = 1`. (A) is R2's
conductor clause moved from `ℚ_ℓ` to `ℚ̄_ℓ` by `localCond_map_eq`; (B) compares the traces at one
local arithmetic Frobenius: `p + 1 = c·p + c`. -/
theorem localMult_holds : LocalMult := by
  intro hR2 hCyc hFrob hTate E _ p _ hsplit ℓ _ hℓp ρE hρE
  obtain ⟨ρ', hρ'T, hρ'⟩ := (hTate E ℓ).2.2 ρE hρE p
  obtain ⟨⟨g₀, hg₀⟩, hcond⟩ := hR2 E p hsplit.toHasMultiplicativeReduction 1 continuous_const
    (fun _ _ => rfl) (fun _ => rfl) (fun h => absurd hsplit h) ℓ ρ' hρ'T
  refine ⟨?_, ?_⟩
  · rw [localCond_map_eq (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) ρ' (ρE.restrictLocal p) hρ']
    exact hcond hℓp
  · rintro ρ h hconj c χ - - hχF ⟨g, hg⟩
    obtain ⟨σ, hσ⟩ := hFrob p
    have hε : epsLocal p ℓ σ = p := (hCyc p ℓ (Ne.symm hℓp)).2 σ hσ
    obtain ⟨c₀, hc₀⟩ := hg₀ σ
    have htr' : Matrix.trace (ρ' σ : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) = p + 1 := by
      rw [← trace_conj g₀ (ρ' σ), hc₀, MonoidHom.one_apply, Units.val_one, Int.cast_one,
        one_smul, Matrix.trace_fin_two_of, hε]
    have htrE : Matrix.trace (ρE.restrictLocal p σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
        p + 1 := by
      have hmap := congrArg (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) htr'
      rw [Matrix.trace_fin_two] at hmap
      rw [hρ' σ, Matrix.trace_fin_two, Matrix.map_apply, Matrix.map_apply, ← map_add, hmap,
        map_add, map_natCast, map_one]
    have htrρ : Matrix.trace (ρ.restrictLocal p σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
        p + 1 := by
      have hc : ρ.restrictLocal p σ = h * ρE.restrictLocal p σ * h⁻¹ := hconj (decomp p σ)
      rw [hc, trace_conj, htrE]
    obtain ⟨c', hc'⟩ := hg σ
    have hform := congrArg Matrix.trace hc'
    rw [trace_conj, htrρ, Matrix.trace_fin_two_of, hχF σ hσ, hε, map_natCast] at hform
    have hp1 : (p : PadicAlgCl ℓ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
    have hc1 : (c - 1) * ((p : PadicAlgCl ℓ) + 1) = 0 := by linear_combination -hform
    exact sub_eq_zero.1 ((mul_eq_zero.1 hc1).resolve_right hp1)

/-- **Non-vacuity of clause (B) of `LocalMult`.** Assume R2 (`DDTProp212a`, Darmon–Diamond–Taylor,
2007 revision, Prop. 2.12 (a), p. 57) and `TateRepExists` (P-Gal), and let `E/ℚ` be elliptic with
split multiplicative reduction at `p` (hypothesis `hsplit`), `ℓ` prime and `ρE` with
`IsTateRep E ℓ ρE` (hypothesis `hρE`). Then every hypothesis of clause (B) holds at concrete data:
`ρ = ρE`, `h = 1`, `χ = 1` (continuous, trivial on `inertiaSet`, value `c = 1` at every local
arithmetic Frobenius), and the local form `(χε ∗; 0 χ)` with `g` the image in `GL₂(ℚ̄_ℓ)` of R2's
conjugating matrix over `ℚ_ℓ`. So the conclusion `c = 1` of clause (B) is not vacuous. -/
theorem LocalMult.clauseB_hyps_inhabited (hR2 : DDTProp212a) (hTate : TateRepExists)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [Fact p.Prime]
    (hsplit : (E.baseChange ℚ_[p]).HasSplitMultiplicativeReduction ℤ_[p]) (ℓ : ℕ)
    [Fact ℓ.Prime] (ρE : GaloisRep ℓ 2) (hρE : IsTateRep E ℓ ρE) :
    (∀ σ : GQ, ρE.toHom σ = 1 * ρE.toHom σ * 1⁻¹) ∧
      Continuous (1 : GQp p →* (PadicAlgCl ℓ)ˣ) ∧
      (∀ σ ∈ (inertiaSet : Set (GQp p)), (1 : GQp p →* (PadicAlgCl ℓ)ˣ) σ = 1) ∧
      (∀ σ : GQp p, IsLocalArithFrob p σ →
        (((1 : GQp p →* (PadicAlgCl ℓ)ˣ) σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = 1) ∧
      ∃ g : GL (Fin 2) (PadicAlgCl ℓ), ∀ σ : GQp p, ∃ c' : PadicAlgCl ℓ,
        ((g * ρE.restrictLocal p σ * g⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)) :
            Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
          !![(((1 : GQp p →* (PadicAlgCl ℓ)ˣ) σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) *
              algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (epsLocal p ℓ σ), c';
            0, (((1 : GQp p →* (PadicAlgCl ℓ)ˣ) σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)] := by
  obtain ⟨ρ', hρ'T, hρ'⟩ := (hTate E ℓ).2.2 ρE hρE p
  obtain ⟨⟨g₀, hg₀⟩, -⟩ := hR2 E p hsplit.toHasMultiplicativeReduction 1 continuous_const
    (fun _ _ => rfl) (fun _ => rfl) (fun h => absurd hsplit h) ℓ ρ' hρ'T
  refine ⟨fun σ => by rw [one_mul, inv_one, mul_one], continuous_const, fun _ _ => rfl,
    fun _ _ => rfl, Matrix.GeneralLinearGroup.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) g₀,
    fun σ => ?_⟩
  obtain ⟨c₀, hc₀⟩ := hg₀ σ
  refine ⟨algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c₀, ?_⟩
  have key : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) g₀ *
      ρE.restrictLocal p σ * (Matrix.GeneralLinearGroup.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
        g₀)⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
      (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).mapMatrix
        ((g₀ * ρ' σ * g₀⁻¹ : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) := by
    rw [← map_inv, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, map_mul, map_mul,
      hρ' σ]
    rfl
  rw [key, hc₀]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end ZInQ.Manuscript.PoleS12.HRankV1

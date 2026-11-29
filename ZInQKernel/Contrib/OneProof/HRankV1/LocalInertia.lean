import ZInQKernel.Contrib.OneProof.HRankV1.Interfaces

/-!
# hRank V1, Phase 1, package L2a: local inertia and the local conductor (P-Gal / P-Loc)

Proofs of five interface statements of `HRankV1.Interfaces` about LadicCond's local inertia
`inertiaSet ⊆ G_{ℚ_p}` (the `σ` with `‖σ x − x‖ < 1` whenever `‖x‖ ≤ 1`; Serre, *Corps locaux*,
Ch. I §7 and Ch. IV §1) and R2's local conductor `localCond`:

* `localInertiaMaps_holds : LocalInertiaMaps`;
* `unramifiedLocal_holds : UnramifiedLocal`;
* `localTrivialCondZero_holds : LocalTrivialCondZero`;
* `unramifiedCondZero_holds : UnramifiedCondZero`;
* `condConjInvariant_holds : CondConjInvariant`.

Route.
1. `decomp p` is Mathlib's `Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[p])`, the restriction
   along an embedding `ι : ℚ̄ → ℚ̄_p` (`IsAlgClosed.lift`), so `ι ∘ decomp p σ = σ ∘ ι`
   (`LocalInertia.exists_decomp_commutes`).
2. The place: `v = {x ∈ ℚ̄ | ‖ι x‖ ≤ 1}` (`LocalInertia.ballSubring`), a valuation subring of `ℚ̄`
   in which `p` is a nonunit, as `‖p‖ = p⁻¹ < 1` in `ℚ̄_p`.
3. `ℚ_p`-automorphisms of `ℚ̄_p` preserve the spectral norm, so `decomp p σ` stabilizes `v`; for
   `σ ∈ inertiaSet` it acts trivially on the residue field of `v`, i.e. it lies in Mathlib's
   `inertiaSubgroup` of `v`.
4. Conductor: for `u > 0`, `upperAbs p u ⊆ inertiaSet` (Herbrand's `φ_L` is `≤ 0` on `(−∞, 0]`,
   so the index `ψ_L(u)` used by LadicCond's upper numbering is `≥ 0`); a set acting trivially has
   `codimInv = 0`; conjugation by `h ∈ GL₂(ℚ̄_ℓ)` maps invariant subspaces isomorphically.
-/

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankV1

open PkgI4 LadicCond
open scoped Pointwise

namespace LocalInertia

/-! ## 1. The embedding behind `decomp` -/

/-- **`decomp p` is the restriction along an embedding `ι : ℚ̄ → ℚ̄_p`.** LadicCond's `decomp p` is
Mathlib's `Field.absoluteGaloisGroup.map (algebraMap ℚ ℚ_[p])`, which restricts `σ ∈ G_{ℚ_p}`
(viewed as a `ℚ`-automorphism of `ℚ̄_p`) to the normal extension `ℚ̄/ℚ` embedded by
`ι = IsAlgClosed.lift`; hence `ι (decomp p σ x) = σ (ι x)` (`AlgEquiv.restrictNormal_commutes`;
Neukirch, *Algebraic Number Theory*, Ch. II §9: `G_{ℚ_p}` is the decomposition group of the
place cut out by `ι`). Hypothesis: `p` prime. -/
theorem exists_decomp_commutes (p : ℕ) [Fact p.Prime] :
    ∃ ι : Qbar →+* PadicAlgCl p, ∀ (σ : GQp p) (x : Qbar), ι (decomp p σ x) = σ (ι x) := by
  let _i1 : Algebra ℚ ℚ_[p] := (algebraMap ℚ ℚ_[p]).toAlgebra
  let g : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p] := IsAlgClosed.lift
  let _i2 : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℚ_[p]) := g.toAlgebra
  exact ⟨algebraMap (AlgebraicClosure ℚ) (AlgebraicClosure ℚ_[p]),
    fun σ x => AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) (AlgebraicClosure ℚ) x⟩

/-- **`ℚ_p`-automorphisms of `ℚ̄_p` are isometries.** The norm of `ℚ̄_p = PadicAlgCl p` is the
spectral norm over `ℚ_p` (`PadicAlgCl.spectralNorm_eq`), which every `ℚ_p`-automorphism preserves
(`spectralNorm_eq_of_equiv`; uniqueness of the extension of `|·|_p` to algebraic extensions,
Neukirch, *Algebraic Number Theory*, Ch. II (4.8)). Hypotheses: `p` prime, `σ ∈ G_{ℚ_p}`,
`y ∈ ℚ̄_p`. -/
theorem norm_galois_apply {p : ℕ} [Fact p.Prime] (σ : GQp p) (y : PadicAlgCl p) :
    ‖σ y‖ = ‖y‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq, ← spectralNorm_eq_of_equiv]

/-! ## 2. The place of `ℚ̄` cut out by `ι : ℚ̄ → ℚ̄_p` -/

/-- **The place of `ℚ̄` induced by `ι : ℚ̄ → ℚ̄_p`**: the valuation subring
`{x ∈ ℚ̄ | ‖ι x‖ ≤ 1}`, the pull-back along `ι` of the valuation ring of `ℚ̄_p` (closed under `+`
since the norm of `ℚ̄_p` is ultrametric; for every `x`, `x` or `x⁻¹` lies in it). Neukirch,
*Algebraic Number Theory*, Ch. II §8 (extensions of `|·|_p` from embeddings into `ℚ̄_p`).
Hypotheses: `p` prime, `ι : ℚ̄ →+* ℚ̄_p`. -/
def ballSubring (p : ℕ) [Fact p.Prime] (ι : Qbar →+* PadicAlgCl p) : ValuationSubring Qbar where
  carrier := {x | ‖ι x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, norm_mul] at ha hb ⊢
    exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' x := by
    by_cases h : ‖ι x‖ ≤ 1
    · exact Or.inl h
    · refine Or.inr ?_
      show ‖ι x⁻¹‖ ≤ 1
      rw [map_inv₀, norm_inv]
      exact inv_le_one_of_one_le₀ (not_le.mp h).le

/-- Membership in `ballSubring p ι` is `‖ι x‖ ≤ 1` (definitional). Hypotheses: `p` prime,
`ι : ℚ̄ →+* ℚ̄_p`, `x ∈ ℚ̄`. -/
theorem mem_ballSubring {p : ℕ} [Fact p.Prime] {ι : Qbar →+* PadicAlgCl p} {x : Qbar} :
    x ∈ ballSubring p ι ↔ ‖ι x‖ ≤ 1 :=
  Iff.rfl

/-- **Elements of norm `< 1` are in the maximal ideal of `v = ballSubring p ι`**: a unit `y` of
`v` has an inverse `z ∈ v`, and then `1 = ‖ι y‖ · ‖ι z‖ ≤ ‖ι y‖ < 1`. Hypotheses: `p` prime,
`ι : ℚ̄ →+* ℚ̄_p`, `hy : y ∈ v`, `h : ‖ι y‖ < 1`. -/
theorem mem_maximalIdeal_of_norm_lt_one {p : ℕ} [Fact p.Prime] {ι : Qbar →+* PadicAlgCl p}
    {y : Qbar} (hy : y ∈ ballSubring p ι) (h : ‖ι y‖ < 1) :
    (⟨y, hy⟩ : ballSubring p ι) ∈ IsLocalRing.maximalIdeal (ballSubring p ι) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have hmul := congrArg (fun z : ballSubring p ι => ‖ι (z : Qbar)‖) u.mul_inv
  have hw : ‖ι (((u⁻¹ : (ballSubring p ι)ˣ) : ballSubring p ι) : Qbar)‖ ≤ 1 :=
    ((u⁻¹ : (ballSubring p ι)ˣ) : ballSubring p ι).2
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, norm_mul, map_one,
    norm_one, hu] at hmul
  have hle := mul_le_mul_of_nonneg_left hw (norm_nonneg (ι y))
  linarith

/-- **`v = ballSubring p ι` lies over `p`**: `‖ι p‖ = ‖p‖_{ℚ̄_p} = p⁻¹ < 1` (LadicCond's
`norm_p_kbar`), so `p` is in the maximal ideal of `v`. Hypotheses: `p` prime,
`ι : ℚ̄ →+* ℚ̄_p`. -/
theorem liesOver_ballSubring {p : ℕ} [Fact p.Prime] (ι : Qbar →+* PadicAlgCl p) :
    LiesOver (ballSubring p ι) p := by
  have hp : ‖ι (p : Qbar)‖ < 1 := by
    rw [map_natCast, norm_p_kbar]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  exact ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mpr
    ⟨hp.le, mem_maximalIdeal_of_norm_lt_one hp.le hp⟩

/-! ## 3. Decomposition and inertia -/

/-- **`decomp p σ` stabilizes the place `v = ballSubring p ι`.** For `τ = decomp p σ`,
`‖ι (τ⁻¹ x)‖ = ‖σ⁻¹ (ι x)‖ = ‖ι x‖` (`norm_galois_apply`), so `τ • v = v`: `τ` lies in Mathlib's
decomposition subgroup of `v` (its stabilizer; Neukirch, *Algebraic Number Theory*, Ch. II §9).
Hypotheses: `p` prime, `hι : ι (decomp p σ' x) = σ' (ι x)` for all `σ'`, `x`, and
`σ ∈ G_{ℚ_p}`. -/
theorem decomp_mem_decompositionSubgroup {p : ℕ} [Fact p.Prime] {ι : Qbar →+* PadicAlgCl p}
    (hι : ∀ (σ : GQp p) (x : Qbar), ι (decomp p σ x) = σ (ι x)) (σ : GQp p) :
    decomp p σ ∈ (ballSubring p ι).decompositionSubgroup ℚ := by
  rw [MulAction.mem_stabilizer_iff]
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, ← map_inv,
    mem_ballSubring, mem_ballSubring, hι, norm_galois_apply]

/-- **Local inertia maps into Mathlib's inertia at `v = ballSubring p ι`.** For `σ ∈ inertiaSet`
(`‖σ y − y‖ < 1` whenever `‖y‖ ≤ 1`), `τ = decomp p σ` acts trivially on the residue field of `v`:
for `a ∈ v`, `‖ι (τ a − a)‖ = ‖σ (ι a) − ι a‖ < 1`, so `τ a ≡ a` modulo the maximal ideal
(Serre, *Corps locaux*, Ch. I §7: inertia is the kernel of the action on the residue field).
Hypotheses: `p` prime, `hι` as in `decomp_mem_decompositionSubgroup`, `hσ : σ ∈ inertiaSet`. -/
theorem decomp_mem_inertiaSubgroup {p : ℕ} [Fact p.Prime] {ι : Qbar →+* PadicAlgCl p}
    (hι : ∀ (σ : GQp p) (x : Qbar), ι (decomp p σ x) = σ (ι x)) {σ : GQp p}
    (hσ : σ ∈ (inertiaSet : Set (GQp p))) :
    (⟨decomp p σ, decomp_mem_decompositionSubgroup hι σ⟩ :
      (ballSubring p ι).decompositionSubgroup ℚ) ∈ (ballSubring p ι).inertiaSubgroup ℚ := by
  set τ : (ballSubring p ι).decompositionSubgroup ℚ :=
    ⟨decomp p σ, decomp_mem_decompositionSubgroup hι σ⟩
  refine (MonoidHom.mem_ker).mpr (RingEquiv.ext fun r => ?_)
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  change τ • IsLocalRing.residue _ a = IsLocalRing.residue _ a
  rw [← IsLocalRing.ResidueField.residue_smul]
  refine Ideal.Quotient.eq.mpr ?_
  have hcoe : ((τ • a - a : ballSubring p ι) : Qbar) = decomp p σ (a : Qbar) - (a : Qbar) :=
    rfl
  have hlt : ‖ι ((τ • a - a : ballSubring p ι) : Qbar)‖ < 1 := by
    rw [hcoe, map_sub, hι]
    exact hσ (ι a) a.2
  exact mem_maximalIdeal_of_norm_lt_one (τ • a - a).2 hlt

/-! ## 4. Upper ramification groups of positive index lie in local inertia -/

/-- **Herbrand's function is `≤ 0` on `(−∞, 0]`.** LadicCond's `phiAt L u = ∫₀ᵘ g_t / g_0 dt`
has a nonnegative integrand, so for `u ≤ 0` it equals `−∫ᵤ⁰ g_t / g_0 dt ≤ 0` (Serre,
*Corps locaux*, Ch. IV §3: `φ(u) = u` on `[−1, 0]`). Hypotheses: `p` prime, `L` an intermediate
field of `ℚ̄_p/ℚ_p`, `hu : u ≤ 0`. -/
theorem phiAt_nonpos {p : ℕ} [Fact p.Prime] (L : Fld p) {u : ℝ} (hu : u ≤ 0) :
    phiAt L u ≤ 0 := by
  rw [phiAt, intervalIntegral.integral_symm]
  exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hu fun t _ =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- **`G^u ⊆ I_p` for `u > 0`.** Let `σ ∈ upperAbs p u` and `‖x‖ ≤ 1`. Take a finite Galois
`L/ℚ_p` in `ℚ̄_p` containing `x` (`FiniteGaloisIntermediateField.adjoin`). As `φ_L ≤ 0` on
`(−∞, 0]` (`phiAt_nonpos`) and `u > 0`, the index `t = sInf {s | −1 ≤ s ∧ u ≤ φ_L(s)}` is `≥ 0`, so
`σ ∈ upperSet L u = ramSet L ⌈t⌉` and `‖σ x − x‖ ≤ ‖ϖ_L‖^{⌈t⌉+1} < 1` (Serre, *Corps locaux*,
Ch. IV §1 and §3: `G^u ⊆ G^0 = G_0`, the inertia group, for `u ≥ 0`). Hypotheses: `p` prime,
`hu : 0 < u`. -/
theorem upperAbs_subset_inertiaSet {p : ℕ} [Fact p.Prime] {u : ℝ} (hu : 0 < u) :
    upperAbs p u ⊆ (inertiaSet : Set (GQp p)) := by
  intro σ hσ x hx
  let L := FiniteGaloisIntermediateField.adjoin ℚ_[p] ({x} : Set (PadicAlgCl p))
  have hxL : x ∈ L.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin ℚ_[p] ({x} : Set (PadicAlgCl p)) rfl
  have hL : IsFinGal L.toIntermediateField := ⟨L.finiteDimensional, L.isGalois⟩
  have ht : 0 ≤ sInf {s : ℝ | -1 ≤ s ∧ u ≤ phiAt L.toIntermediateField s} := by
    refine Real.sInf_nonneg fun s hs => ?_
    by_contra hneg
    have := phiAt_nonpos L.toIntermediateField (not_le.mp hneg).le
    linarith [hs.2]
  have hmem := hσ L.toIntermediateField hL
  rw [upperSet, ramSetR, ite_eq_right (not_le.mpr (by linarith))] at hmem
  obtain ⟨ϖ, hϖ, hb⟩ := hmem
  exact (hb x hxL hx).trans_lt (pow_lt_one₀ (norm_nonneg _) hϖ.2.1 (Nat.succ_ne_zero _))

/-! ## 5. Conjugation and `codimInv` -/

/-- **Conjugate representations have the same `codimInv`.** If `ρ₂(σ) = h ρ₁(σ) h⁻¹` for every
`σ ∈ G_{ℚ_p}`, then `V^{ρ₂(S)} = h · V^{ρ₁(S)}` (`v` is `ρ₁(S)`-fixed iff `h v` is `ρ₂(S)`-fixed),
and `v ↦ h v` is a linear automorphism of `kⁿ`, so the invariant subspaces have equal dimension.
Hypotheses: `p` prime, `k` a field, `ρ₁ ρ₂ : G_{ℚ_p} →* GL_n(k)`, `h ∈ GL_n(k)`,
`hconj : ρ₂ σ = h ρ₁ σ h⁻¹` for all `σ`, `S ⊆ G_{ℚ_p}`. -/
theorem codimInv_conj {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] {n : ℕ}
    {ρ₁ ρ₂ : GQp p →* GL (Fin n) k} (h : GL (Fin n) k) (hconj : ∀ σ, ρ₂ σ = h * ρ₁ σ * h⁻¹)
    (S : Set (GQp p)) : codimInv ρ₂ S = codimInv ρ₁ S := by
  let e : (Fin n → k) ≃ₗ[k] (Fin n → k) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' (h : Matrix (Fin n) (Fin n) k))
      (Matrix.toLin' ((h⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))
      (by rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one])
  have he : ∀ w, e w = (h : Matrix (Fin n) (Fin n) k).mulVec w := fun w =>
    Matrix.toLin'_apply _ w
  have hmap : (invariants ρ₁ S).map (e : (Fin n → k) →ₗ[k] (Fin n → k)) = invariants ρ₂ S := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩ σ hσ
      have hw' : ((ρ₁ σ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec w = w := hw σ hσ
      change ((ρ₂ σ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec (e w) = e w
      rw [he, hconj σ, Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec, mul_assoc,
        Units.inv_mul, mul_one, ← Matrix.mulVec_mulVec, hw']
    · intro hv
      refine ⟨((h⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec v, fun σ hσ => ?_, ?_⟩
      · have hv' : ((ρ₂ σ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec v = v := hv σ hσ
        have h1 : ρ₁ σ = h⁻¹ * ρ₂ σ * h := by rw [hconj σ]; group
        change ((ρ₁ σ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec
            (((h⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec v) =
          ((h⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec v
        rw [h1, Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec, mul_assoc, Units.mul_inv,
          mul_one, ← Matrix.mulVec_mulVec, hv']
      · rw [LinearEquiv.coe_coe, he, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  unfold codimInv
  rw [← hmap, LinearEquiv.finrank_map_eq]

end LocalInertia

/-! ## 6. The interface statements -/

/-- **`LocalInertiaMaps` (P-Gal, core transport).** For every prime `p`, the place
`v = {x ∈ ℚ̄ | ‖ι x‖ ≤ 1}` of `ℚ̄` cut out by the embedding `ι : ℚ̄ → ℚ̄_p` behind `decomp p`
(`LocalInertia.exists_decomp_commutes`) lies over `p`, and `decomp p` maps every element of
LadicCond's `inertiaSet` to an element of Mathlib's inertia subgroup of `v`
(`LocalInertia.decomp_mem_inertiaSubgroup`; Serre, *Corps locaux*, Ch. I §7; Neukirch,
*Algebraic Number Theory*, Ch. II §9). Hypothesis (inside the statement): `p` prime. -/
theorem localInertiaMaps_holds : LocalInertiaMaps := by
  intro p _
  obtain ⟨ι, hι⟩ := LocalInertia.exists_decomp_commutes p
  exact ⟨LocalInertia.ballSubring p ι, LocalInertia.liesOver_ballSubring ι, fun σ hσ =>
    ⟨_, LocalInertia.decomp_mem_inertiaSubgroup hι hσ, rfl⟩⟩

/-- **`UnramifiedLocal` (P-Gal).** If `ρ` is unramified at `p` (Mathlib's inertia at every place of
`ℚ̄` above `p` acts trivially), then `ρ.restrictLocal p` is trivial on `inertiaSet`: by
`localInertiaMaps_holds`, `decomp p σ` lies in the inertia subgroup of a place above `p` for
`σ ∈ inertiaSet`. Hypotheses (inside the statement): `ℓ`, `p` prime, `ρ : GaloisRep ℓ 2`,
`ρ.UnramifiedAt p`, `σ ∈ inertiaSet`. -/
theorem unramifiedLocal_holds : UnramifiedLocal := by
  intro ℓ _ ρ p _ hρ σ hσ
  obtain ⟨v, hv, hmaps⟩ := localInertiaMaps_holds p
  obtain ⟨τ, hτ, hτσ⟩ := hmaps σ hσ
  have h1 := hρ v hv τ hτ
  rw [hτσ] at h1
  exact h1

/-- **`LocalTrivialCondZero` (P-Loc).** If `ρ.restrictLocal p` is trivial on `inertiaSet`, then
`localCond (ρ.restrictLocal p) = codim V^{I_p} + ∫₀^∞ codim V^{G^u} du = 0`: the first term
vanishes since `I_p` acts trivially (`codimInv_eq_zero`), and the integrand vanishes on `u > 0`
since `G^u ⊆ I_p` there (`LocalInertia.upperAbs_subset_inertiaSet`; Serre–Tate 1968 §2,
unramified ⇒ conductor exponent `0`). Hypotheses (inside the statement): `ℓ`, `p` prime,
`ρ : GaloisRep ℓ 2`, `ρ.restrictLocal p σ = 1` for `σ ∈ inertiaSet`. -/
theorem localTrivialCondZero_holds : LocalTrivialCondZero := by
  intro ℓ _ ρ p _ h
  have hint : ∫ u in Set.Ioi (0 : ℝ), (codimInv (ρ.restrictLocal p) (upperAbs p u) : ℝ) = 0 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))
      fun u hu => by
        simp only [codimInv_eq_zero fun σ hσ =>
          h σ (LocalInertia.upperAbs_subset_inertiaSet (Set.mem_Ioi.mp hu) hσ), Nat.cast_zero]]
    simp
  rw [localCond, codimInv_eq_zero h, hint]
  simp

/-- **`UnramifiedCondZero` (P-Loc / P-Gal).** A representation unramified at `p` has local
conductor `0` at `p`: `unramifiedLocal_holds` makes `ρ.restrictLocal p` trivial on `inertiaSet`,
and `localTrivialCondZero_holds` concludes. The hypothesis `p ≠ ℓ` of the statement is not needed.
Hypotheses (inside the statement): `ℓ`, `p` prime, `ρ : GaloisRep ℓ 2`, `p ≠ ℓ`,
`ρ.UnramifiedAt p`. -/
theorem unramifiedCondZero_holds : UnramifiedCondZero := by
  intro ℓ _ ρ p _ _ hρ
  exact localTrivialCondZero_holds ℓ ρ p (unramifiedLocal_holds ℓ ρ p hρ)

/-- **`CondConjInvariant` (P-Loc).** If `ρ₂.toHom σ = h ρ₁.toHom σ h⁻¹` for all `σ ∈ G_ℚ`, the same
holds for the restrictions to `G_{ℚ_p}`, so every `codimInv` in `localCond` agrees
(`LocalInertia.codimInv_conj`: `h` maps `ρ₁`-invariants onto `ρ₂`-invariants). Hypotheses (inside
the statement): `ℓ`, `p` prime, `ρ₁ ρ₂ : GaloisRep ℓ 2`, `h ∈ GL₂(ℚ̄_ℓ)`, the conjugacy. -/
theorem condConjInvariant_holds : CondConjInvariant := by
  intro ℓ _ ρ₁ ρ₂ h hconj p _
  have hc : ∀ S : Set (GQp p),
      codimInv (ρ₂.restrictLocal p) S = codimInv (ρ₁.restrictLocal p) S :=
    LocalInertia.codimInv_conj h fun σ => hconj (decomp p σ)
  simp only [localCond, hc]

/-! ## 7. Non-vacuity: concrete inhabitants of the data in the statements -/

namespace LocalInertia

/-- **A concrete `GaloisRep ℓ 2`**: the trivial representation `σ ↦ 1` (a constant map, hence
continuous). It inhabits the data `ρ : GaloisRep ℓ 2` of the statements above. Hypothesis: `ℓ`
prime. -/
def trivialRep (ℓ : ℕ) [Fact ℓ.Prime] : GaloisRep ℓ 2 :=
  ⟨1, continuous_const⟩

/-- The trivial representation is unramified at every `p` (the hypothesis of `UnramifiedLocal` and
`UnramifiedCondZero` is satisfiable). Hypotheses: `ℓ` prime, `p : ℕ`. -/
theorem trivialRep_unramifiedAt (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) : (trivialRep ℓ).UnramifiedAt p :=
  fun _ _ _ _ => rfl

/-- The trivial representation is trivial on local inertia (the hypothesis of
`LocalTrivialCondZero` is satisfiable), and its local conductor is `0`. Hypotheses: `ℓ`, `p`
prime. -/
theorem trivialRep_localCond (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) [Fact p.Prime] :
    (∀ σ ∈ (inertiaSet : Set (GQp p)), (trivialRep ℓ).restrictLocal p σ = 1) ∧
      localCond ((trivialRep ℓ).restrictLocal p) = 0 :=
  ⟨fun _ _ => rfl, localTrivialCondZero_holds ℓ (trivialRep ℓ) p fun _ _ => rfl⟩

/-- The conjugacy hypothesis of `CondConjInvariant` is satisfiable: `ρ₂ = ρ₁` and `h = 1`.
Hypotheses: `ℓ` prime, `ρ : GaloisRep ℓ 2`. -/
theorem conj_one (ℓ : ℕ) [Fact ℓ.Prime] (ρ : GaloisRep ℓ 2) :
    ∀ σ : GQ, ρ.toHom σ = 1 * ρ.toHom σ * 1⁻¹ := fun σ => by
  rw [inv_one, mul_one, one_mul]

/-- LadicCond's `inertiaSet` contains `1`, so the clause of `LocalInertiaMaps` over `inertiaSet`
is not vacuous. Hypothesis: `p` prime. -/
theorem one_mem_inertiaSet (p : ℕ) [Fact p.Prime] : (1 : GQp p) ∈ (inertiaSet : Set (GQp p)) :=
  wildSet_subset_inertiaSet one_mem_wildSet

end LocalInertia

end ZInQ.Manuscript.PoleS12.HRankV1

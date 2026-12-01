import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Cochains

/-!
# Vanishing of continuous cohomology with rational coefficients

For a compact, totally disconnected topological group `G` (a profinite group) and a discrete
module `M` over a field `k` of characteristic zero on which `G` acts trivially, the continuous
inhomogeneous cochain complex `C^•_cont(G, M)` (`contCochains`) is exact in every positive degree:
every continuous `n`-cocycle with `n ≥ 1` is the coboundary of a continuous `(n − 1)`-cochain
(`contCochains_exact`), so `Hⁿ_cont(G, M) = 0` for `n ≥ 1` (`contCohomology_isZero`), and the
differential vanishes in degree zero (`contCochains_d_zero`).

Proof (averaging over a finite quotient). A continuous cochain `f : G^{m+1} → M` with values in
a discrete module is invariant under right translation of its first variable by an open normal
subgroup `N` (tube lemma over the compact space `G × G^m`, then an open normal subgroup inside a
neighbourhood of `1`). With `Q = G/N` finite and `A(y) = |Q|⁻¹ Σ_{q ∈ Q} f(q̃, y)` (`q̃` any lift),
summing the cocycle relation at `(q̃, x)` over `q` gives `f = dA`, since `q ↦ q x₀` permutes `Q`.
This is the standard argument that continuous cohomology of a profinite group is torsion in
positive degrees (Serre, *Galois Cohomology*, I §2.2, Cor. 1; Neukirch–Schmidt–Wingberg,
*Cohomology of Number Fields*, I §2).

Kinds: all declarations are genuine definitions or PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.PrimRegular

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex

universe u

section Tuple

variable {α : Type*}

theorem contractNth_zero_cons {m : ℕ} (op : α → α → α) (a : α) (x : Fin (m + 1) → α) :
    Fin.contractNth 0 op (Fin.cons a x : Fin (m + 2) → α) = Fin.cons (op a (x 0)) (Fin.tail x) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    simp
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]
    simp [Fin.tail]

theorem contractNth_succ_cons {m : ℕ} (j : Fin (m + 1)) (op : α → α → α) (a : α)
    (x : Fin (m + 1) → α) :
    Fin.contractNth j.succ op (Fin.cons a x : Fin (m + 2) → α) =
      Fin.cons a (Fin.contractNth j op x) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]
    simp
  · rcases lt_trichotomy (i : ℕ) j with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h)]
      simp only [Fin.cons_succ]
      rw [Fin.contractNth_apply_of_lt _ _ _ _ h, ← Fin.succ_castSucc, Fin.cons_succ]
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h)]
      simp only [Fin.cons_succ]
      rw [Fin.contractNth_apply_of_eq _ _ _ _ h, ← Fin.succ_castSucc, Fin.cons_succ]
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h)]
      simp only [Fin.cons_succ]
      rw [Fin.contractNth_apply_of_gt _ _ _ _ h]

end Tuple

section Avg

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem continuous_cons_of {X : Type*} [TopologicalSpace X] {m : ℕ} {a : X → G}
    {x : X → Fin m → G} (ha : Continuous a) (hx : Continuous x) :
    Continuous fun p => (Fin.cons (a p) (x p) : Fin (m + 1) → G) :=
  Continuous.finCons (A := fun _ => G) ha hx

omit [ContinuousAdd M] in
theorem exists_openNormalSubgroup_invariant {m : ℕ} (f : (Fin (m + 1) → G) → M)
    (hf : Continuous f) :
    ∃ N : OpenNormalSubgroup G, ∀ (g h : G), h ∈ N → ∀ x : Fin m → G,
      f (Fin.cons (g * h) x) = f (Fin.cons g x) := by
  let Ψ : (G × (Fin m → G)) × G → M := fun p =>
    f (Fin.cons (p.1.1 * p.2) p.1.2) - f (Fin.cons p.1.1 p.1.2)
  have hΨ : Continuous Ψ := by
    refine (hf.comp ?_).sub (hf.comp ?_)
    · exact continuous_cons_of ((continuous_fst.comp continuous_fst).mul continuous_snd)
        (continuous_snd.comp continuous_fst)
    · exact continuous_cons_of (continuous_fst.comp continuous_fst)
        (continuous_snd.comp continuous_fst)
  have hopen : IsOpen (Ψ ⁻¹' {0}) := hΨ.isOpen_preimage _ (isOpen_discrete _)
  obtain ⟨u, v, -, hv, hsu, h1v, huv⟩ := generalized_tube_lemma (isCompact_univ) (isCompact_singleton (x := (1 : G)))
    hopen (by
      rintro ⟨q, h⟩ ⟨-, hh⟩
      simp only [Set.mem_singleton_iff] at hh
      subst hh
      simp [Ψ])
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hv (h1v rfl)
  refine ⟨N, fun g h hh x => ?_⟩
  have := huv (Set.mk_mem_prod (hsu (Set.mem_univ (g, x))) (hN hh))
  simpa [Ψ, sub_eq_zero] using this


variable {k : Type u} [Field k] [CharZero k] [Module k M] [MulAction G M]

theorem cocycle_eq_coboundary (htriv : ∀ (g : G) (y : M), g • y = y) (m : ℕ)
    (f : (Fin (m + 1) → G) → M) (hf : Continuous f)
    (hdf : ∀ y : Fin (m + 2) → G, y 0 • f (fun i => y i.succ) +
      ∑ j : Fin (m + 2), (-1 : k) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) y) = 0) :
    ∃ A : (Fin m → G) → M, Continuous A ∧ ∀ x : Fin (m + 1) → G,
      f x = x 0 • A (fun i => x i.succ) +
        ∑ j : Fin (m + 1), (-1 : k) ^ ((j : ℕ) + 1) • A (Fin.contractNth j (· * ·) x) := by
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_invariant f hf
  have : Finite (G ⧸ N.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen N.toSubgroup N.isOpen
  let : Fintype (G ⧸ N.toSubgroup) := Fintype.ofFinite _
  set c : k := (Fintype.card (G ⧸ N.toSubgroup) : k) with hc_def
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let S : (Fin m → G) → M := fun y => ∑ q : G ⧸ N.toSubgroup, f (Fin.cons q.out y)
  refine ⟨fun y => c⁻¹ • S y, ?_, fun x => ?_⟩
  · exact (continuous_of_discreteTopology (f := fun y : M => c⁻¹ • y)).comp
      (continuous_finsetSum _ fun q _ => hf.comp (continuous_cons_of continuous_const continuous_id))
  -- the reindexing `q ↦ q · x₀`
  have hre : ∀ (g : G) (y : Fin m → G),
      ∑ q : G ⧸ N.toSubgroup, f (Fin.cons (q.out * g) y) = S y := by
    intro g y
    refine Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk g : G ⧸ N.toSubgroup)) _ _ ?_
    intro q
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup (q.out * g)
    simp only [Equiv.coe_mulRight]
    rw [show q * (QuotientGroup.mk g : G ⧸ N.toSubgroup) = QuotientGroup.mk (q.out * g) by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'], hh, hN _ _ h.2]
  -- the cocycle relation at `(q.out, x)`
  have key : ∀ q : G ⧸ N.toSubgroup, f x - f (Fin.cons (q.out * x 0) (Fin.tail x)) +
      ∑ j : Fin (m + 1), (-1 : k) ^ (j : ℕ) • f (Fin.cons q.out (Fin.contractNth j (· * ·) x)) =
        0 := by
    intro q
    have h := hdf (Fin.cons q.out x)
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cons_zero, Fin.cons_succ, htriv, contractNth_zero_cons, contractNth_succ_cons,
      Fin.val_zero, Fin.val_succ, zero_add, pow_succ, mul_neg, mul_one,
      neg_neg] at h
    rw [← h, sub_eq_add_neg, pow_zero, neg_smul, one_smul, add_assoc]
  have hsum := Finset.sum_eq_zero (s := Finset.univ) (fun (q : G ⧸ N.toSubgroup) _ => key q)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Finset.sum_comm] at hsum
  simp only [← Finset.smul_sum, hre] at hsum
  rw [← Nat.cast_smul_eq_nsmul k, ← hc_def] at hsum
  have e : f x = c⁻¹ • (c • f x) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hS : c • f x = S (Fin.tail x) - ∑ j : Fin (m + 1), (-1 : k) ^ (j : ℕ) •
      S (Fin.contractNth j (· * ·) x) := by
    rw [← sub_eq_zero, ← hsum]
    abel
  have hneg : ∑ j : Fin (m + 1), (-1 : k) ^ ((j : ℕ) + 1) • (c⁻¹ • S (Fin.contractNth j (· * ·) x))
      = -(c⁻¹ • ∑ j : Fin (m + 1), (-1 : k) ^ (j : ℕ) • S (Fin.contractNth j (· * ·) x)) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, smul_smul, smul_smul, ← neg_smul]
    congr 1
    ring
  simp only [htriv]
  rw [hneg, e, hS, smul_sub, sub_eq_add_neg]
  rfl

end Avg

/-! ### The continuous cochain complex -/

section Complex

variable {k : Type u} [Field k] [CharZero k]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {M : Type u} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul G M]

/-- **Exactness of `C^•_cont(G, M)` in positive degrees**: for a compact, totally disconnected
group `G` and a discrete `k`-module `M` with trivial action (`k` of characteristic zero), every
continuous `(m+1)`-cocycle is the coboundary of a continuous `m`-cochain. Kind: PROVED. -/
theorem contCochains_exact (htriv : ∀ (g : G) (y : M), g • y = y) (m : ℕ)
    (f : (contCochains k G M).X (m + 1))
    (hf : ((contCochains k G M).d (m + 1) (m + 2)).hom f = 0) :
    ∃ a : (contCochains k G M).X m, ((contCochains k G M).d m (m + 1)).hom a = f := by
  obtain ⟨A, hA, hfA⟩ := cocycle_eq_coboundary (k := k) htriv m
    (asFun k G M ((contSubCx k G M).el f : contCochain k G M (m + 1))) f.2 (fun y => by
      have h := congrArg (fun z => asFun k G M (((contSubCx k G M).el z :
        contCochain k G M (m + 2)) : (groupCohomology.inhomogeneousCochains
          (rep k G M)).X (m + 2)) y) hf
      simp only at h
      rw [contCochains_d_apply] at h
      exact h)
  refine ⟨(contSubCx k G M).ofSub ⟨A, hA⟩, ?_⟩
  apply Subtype.ext
  funext x
  have := contCochains_d_apply (k := k) (G := G) (M := M) m ((contSubCx k G M).ofSub ⟨A, hA⟩) x
  exact this.trans (hfA x).symm

omit [CharZero k] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The differential vanishes in degree zero** (trivial action: `(da)(g) = g • a − a = 0`).
Kind: PROVED. -/
theorem contCochains_d_zero (htriv : ∀ (g : G) (y : M), g • y = y)
    (a : (contCochains k G M).X 0) : ((contCochains k G M).d 0 1).hom a = 0 := by
  apply Subtype.ext
  funext x
  have h := contCochains_d_apply (k := k) (G := G) (M := M) 0 a x
  refine h.trans ?_
  rw [htriv, Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one, neg_one_smul,
    Subsingleton.elim (Fin.contractNth 0 (· * ·) x) (fun i => x i.succ), add_neg_cancel]
  rfl

/-- **`Hⁿ_cont(G, M) = 0` for `n ≥ 1`** (compact, totally disconnected `G`; discrete `M` over a
field of characteristic zero; trivial action). Kind: PROVED. -/
theorem contCohomology_isZero (htriv : ∀ (g : G) (y : M), g • y = y) (m : ℕ) :
    Limits.IsZero (contCohomology k G M (m + 1)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro f hf
  exact contCochains_exact htriv m f hf

end Complex

end ZInQ.Manuscript.RC.PrimRegular

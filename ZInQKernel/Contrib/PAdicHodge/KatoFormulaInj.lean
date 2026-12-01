import ZInQKernel.Contrib.PAdicHodge.DeRhamComparison
import ZInQKernel.Contrib.PAdicHodge.GradedCp
import ZInQKernel.Contrib.PAdicHodge.LogChi
import ZInQKernel.Contrib.OneProof.TateTwistInvariants

/-!
# Injectivity of `d ↦ [log χ · d]` on `D_dR(V)` (the `kappa_inj` half of Kato's formula)

For a de Rham representation `V` of `G_K` and `d ∈ D_dR(V)`: if `log χ(g) · d = g b − b` for some
`b ∈ B_dR ⊗ V` and every `g ∈ G_K`, then `d = 0`. This is the injectivity of Berger's
`κ : D_dR(V) → H¹(K, B_dR ⊗ V)`, `d ↦ [g ↦ log χ(g) d]` (Berger, *Bloch and Kato's exponential map:
three explicit formulas*, II.5), in coboundary form: the field `kappa_inj` of `KatoFormulaInput (logChi p K) V`.

The proof follows the route of Fontaine (Astérisque 295, Prop. 2.15 and its use for `B_dR`):

1. **Coordinates.** A `B_dR`-basis `(e_j)` of `B_dR ⊗ V` consisting of `G_K`-invariant elements exists
   for de Rham `V` (the comparison, `exists_bdR_basis_of_isDeRham`). The diagonal action is semilinear
   (`bdRTensorAct_smul_bdR`), so the coordinates of `d` are invariant and the relation holds coordinatewise:
   `log χ(g) · a_j = g b_j − b_j`.
2. **Division.** If some `a_j ≠ 0`, then `y = a_j⁻¹ b_j` satisfies `g y − y = log χ(g)` in `B_dR`
   (`exists_logChi_coboundary_of_ne_zero`).
3. **No pole.** If `g y − y ∈ Fil⁰ B_dR` for all `g`, then `y ∈ Fil⁰ B_dR = B_dR⁺` (`mem_FilB_zero_of_sub`): for
   `y ∈ Fil⁻ⁿ B_dR`, `n ≥ 1`, the leading coefficient `gr⁻ⁿ(y) ∈ ℂ_p` is fixed by
   `σ ↦ χ(σ)⁻ⁿ σ` (`gradedMap_bdrAct`), hence `0` by Tate's theorem on twists (`tateTwistInvariants_proof`),
   and `y ∈ Fil⁻ⁿ⁺¹ B_dR`.
4. **θ.** For `y ∈ B_dR⁺`, `θ(y) ∈ ℂ_p` satisfies `log χ(g) = g θ(y) − θ(y)`, contradicting the
   Tate–Sen leaf `TateSenH1` (its third clause: the class of `log χ` in `H¹(G_K, ℂ_p)` is nonzero).

Hypotheses carried explicitly: `TateSenH1` (leaf), `TGalois p` (`σ(t) = χ(σ) t`, to be supplied by
`tB_galois`), and `BdRInvK p K` (`B_dR^{G_K} = K`, the comparison's input).
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]

section Scalar

/-- A `ℚ_p`-scalar lies in `Fil⁰ B_dR = B_dR⁺`. -/
theorem algebraMap_mem_FilB_zero (c : ℚ_[p]) : algebraMap ℚ_[p] (BdR p) c ∈ FilB p 0 :=
  (mem_FilB_iff p 0 _).mpr ⟨ZInQ.Contrib.G9.qpToPlus p c, by
    rw [tPow_zero, one_mul]
    exact (ZInQ.Contrib.G9.qpToBdR_eq p c).symm⟩

/-- `gr⁰` of a `ℚ_p`-scalar is the scalar. -/
theorem gradedMap_zero_algebraMap (c : ℚ_[p]) :
    gradedMap p 0 ⟨algebraMap ℚ_[p] (BdR p) c, algebraMap_mem_FilB_zero c⟩ = algebraMap ℚ_[p] ℂ_[p] c := by
  rw [gradedMap_apply, filBLift_unique p 0 _ (ZInQ.Contrib.G9.qpToPlus p c) (by
    rw [tPow_zero, one_mul]
    exact (ZInQ.Contrib.G9.qpToBdR_eq p c).symm), ZInQ.Contrib.G9.thetaPlusCp_qpToPlus]

theorem cycPow_zero' (σ : GQp p) : cycPow p σ 0 = 1 := by
  simp [cycPow]

variable (K) in
/-- **No pole** (PROVED): if `g y − y ∈ Fil⁰ B_dR` for every `g ∈ G_K`, then `y ∈ Fil⁰ B_dR`. The leading
coefficient of a pole of order `n ≥ 1` is a `G_K`-invariant of `ℂ_p(−n)`, which vanishes by Tate. -/
theorem mem_FilB_zero_of_sub (hgal : TGalois p) {y : BdR p}
    (hy : ∀ g : GK p K, bdrAct p (g : GQp p) y - y ∈ FilB p 0) : y ∈ FilB p 0 := by
  obtain ⟨n, hn⟩ := exists_mem_FilB_neg p y
  induction n generalizing y with
  | zero => simpa using hn
  | succ n ih =>
    apply ih hy
    set i : ℤ := -((n + 1 : ℕ) : ℤ) with hi
    have hi1 : i + 1 = -(n : ℤ) := by rw [hi]; push_cast; ring
    have hle : FilB p 0 ≤ FilB p (i + 1) := FilB_antitone p (by rw [hi1]; omega)
    let x : FilB p i := ⟨y, hn⟩
    have hz : ∀ σ ∈ K.fixingSubgroup, cycPow p σ i • cpAct p σ (gradedMap p i x) = gradedMap p i x := by
      intro σ hσ
      rw [← gradedMap_bdrAct hgal σ i x]
      have hsub : (⟨bdrAct p σ y, bdrAct_mem_FilB hgal σ hn⟩ : FilB p i) - x ∈
          LinearMap.ker (gradedMap p i) := by
        rw [ker_gradedMap]
        exact hle (hy ⟨σ, hσ⟩)
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hsub
      exact hsub
    have h0 : gradedMap p i x = 0 :=
      ZInQ.Contrib.CloudB3W11.tateTwistInvariants_proof p K i (by rw [hi]; omega) _ hz
    have hmem : x ∈ LinearMap.ker (gradedMap p i) := h0
    rw [ker_gradedMap] at hmem
    have hmem' : y ∈ FilB p (i + 1) := hmem
    rwa [hi1] at hmem'

variable (K) in
/-- **No `G_K`-coboundary in `B_dR` equals `log χ`** (PROVED from `TateSenH1`): there is no `y ∈ B_dR` with
`g y − y = log χ(g)` for all `g ∈ G_K`. -/
theorem not_exists_logChi_coboundary (hTS : TateSenH1) (hgal : TGalois p) :
    ¬ ∃ y : BdR p, ∀ g : GK p K,
      bdrAct p (g : GQp p) y - y = algebraMap ℚ_[p] (BdR p) (Multiplicative.toAdd (logChi p K g)) := by
  rintro ⟨y, hy⟩
  have hy0 : y ∈ FilB p 0 :=
    mem_FilB_zero_of_sub K hgal fun g => (hy g).symm ▸ algebraMap_mem_FilB_zero _
  let x : FilB p 0 := ⟨y, hy0⟩
  apply (hTS p K).2.2
  refine ⟨gradedMap p 0 x, fun g => ?_⟩
  have h1 := gradedMap_bdrAct hgal (g : GQp p) 0 x
  rw [cycPow_zero', one_smul] at h1
  have h2 : (⟨bdrAct p (g : GQp p) y, bdrAct_mem_FilB hgal (g : GQp p) hy0⟩ : FilB p 0) - x =
      ⟨algebraMap ℚ_[p] (BdR p) (Multiplicative.toAdd (logChi p K g)), algebraMap_mem_FilB_zero _⟩ :=
    Subtype.ext (hy g)
  have h3 := congrArg (gradedMap p 0) h2
  rw [map_sub, h1, gradedMap_zero_algebraMap] at h3
  exact h3.symm

omit [FiniteDimensional ℚ_[p] K] in
variable (K) in
/-- **Division** (PROVED): an invariant `a ≠ 0` with `log χ(g) a = g b − b` gives a coboundary
`y = a⁻¹ b` with `g y − y = log χ(g)`. -/
theorem exists_logChi_coboundary_of_ne_zero {a b : BdR p} (ha : ∀ g : GK p K, bdrAct p (g : GQp p) a = a)
    (hb : ∀ g : GK p K, Multiplicative.toAdd (logChi p K g) • a = bdrAct p (g : GQp p) b - b) (ha0 : a ≠ 0) :
    ∃ y : BdR p, ∀ g : GK p K,
      bdrAct p (g : GQp p) y - y = algebraMap ℚ_[p] (BdR p) (Multiplicative.toAdd (logChi p K g)) := by
  obtain ⟨u, rfl⟩ := bdR_isUnit_of_ne_zero p ha0
  refine ⟨(↑u⁻¹ : BdR p) * b, fun g => ?_⟩
  have hinv : bdrAct p (g : GQp p) (↑u⁻¹ : BdR p) = ↑u⁻¹ := by
    have h := congrArg (bdrAct p (g : GQp p)) u.inv_mul
    rw [map_mul, ha g, map_one] at h
    calc bdrAct p (g : GQp p) (↑u⁻¹ : BdR p)
        = bdrAct p (g : GQp p) (↑u⁻¹ : BdR p) * ((u : BdR p) * ↑u⁻¹) := by rw [u.mul_inv, mul_one]
      _ = (bdrAct p (g : GQp p) (↑u⁻¹ : BdR p) * u) * ↑u⁻¹ := by ring
      _ = ↑u⁻¹ := by rw [h, one_mul]
  rw [map_mul, hinv, ← mul_sub, ← hb g, Algebra.smul_def, mul_left_comm, u.inv_mul, mul_one]

variable (K) in
/-- **The scalar case** (PROVED): an invariant `a ∈ B_dR` with `log χ(g) a = g b − b` for all `g` is `0`. -/
theorem eq_zero_of_logChi_smul_eq (hTS : TateSenH1) (hgal : TGalois p) {a b : BdR p}
    (ha : ∀ g : GK p K, bdrAct p (g : GQp p) a = a)
    (hb : ∀ g : GK p K, Multiplicative.toAdd (logChi p K g) • a = bdrAct p (g : GQp p) b - b) : a = 0 := by
  by_contra ha0
  exact not_exists_logChi_coboundary K hTS hgal (exists_logChi_coboundary_of_ne_zero K ha hb ha0)

end Scalar

section Vector

variable {V : TopRep.{u} ℚ_[p] (GK p K)}

omit [FiniteDimensional ℚ_[p] K] in
/-- **The diagonal action is semilinear over `B_dR`**: `g (β x) = g(β) g(x)`. -/
theorem bdRTensorAct_smul_bdR (g : GK p K) (β : BdR p) (x : BdR p ⊗[ℚ_[p]] V) :
    bdRTensorAct V g (β • x) = bdrAct p (g : GQp p) β • bdRTensorAct V g x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, bdRTensorAct_tmul, bdRTensorAct_tmul, map_mul,
      TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- **`κ` is injective on `D_dR(V)`** (PROVED from `TateSenH1`, `σ(t) = χ(σ) t` and `B_dR^{G_K} = K`): for de
Rham `V`, `d ∈ D_dR(V)` with `log χ(g) · d = g b − b` for all `g ∈ G_K` is `0`. This is the field `kappa_inj` of
`KatoFormulaInput (logChi p K) V`. -/
theorem kappa_inj_of_tateSen (hTS : TateSenH1) (hgal : TGalois p) (hK : BdRInvK p K)
    [FiniteDimensional ℚ_[p] V] (hV : ZInQ.Contrib.PAdicHodge.IsDeRham V) (d : DdR V)
    (hd : ∃ b : BdR p ⊗[ℚ_[p]] V, ∀ g,
      (logChi p K g).toAdd • (d : BdR p ⊗[ℚ_[p]] V) = bdRTensorAct V g b - b) : d = 0 := by
  obtain ⟨b, hb⟩ := hd
  obtain ⟨e, hli, hsp⟩ := exists_bdR_basis_of_isDeRham hK hV
  let B := Module.Basis.mk hli hsp.ge
  have hB : ∀ i, (B i : BdR p ⊗[ℚ_[p]] V) = (e i : BdR p ⊗[ℚ_[p]] V) := fun i => Module.Basis.mk_apply hli hsp.ge i
  have hinvB : ∀ (g : GK p K) i, bdRTensorAct V g (B i) = B i := fun g i => by
    rw [hB]
    exact (e i).2 g
  have hrepr : ∀ (g : GK p K) (x : BdR p ⊗[ℚ_[p]] V) i,
      B.repr (bdRTensorAct V g x) i = bdrAct p (g : GQp p) (B.repr x i) := by
    intro g x i
    have hx : bdRTensorAct V g x = ∑ j, bdrAct p (g : GQp p) (B.repr x j) • B j := by
      conv_lhs => rw [← B.sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [bdRTensorAct_smul_bdR, hinvB]
    rw [hx, B.repr_sum_self]
  have hcoord : ∀ i, B.repr (d : BdR p ⊗[ℚ_[p]] V) i = 0 := by
    intro i
    refine eq_zero_of_logChi_smul_eq K hTS hgal (b := B.repr b i) (fun g => ?_) (fun g => ?_)
    · rw [← hrepr, (d : DdR V).2 g]
    · have h := congrArg (fun x => B.repr x i) (hb g)
      have hs : B.repr ((logChi p K g).toAdd • (d : BdR p ⊗[ℚ_[p]] V)) =
          (logChi p K g).toAdd • B.repr (d : BdR p ⊗[ℚ_[p]] V) :=
        B.repr.toLinearMap.map_smul_of_tower _ _
      simp only [map_sub, Finsupp.sub_apply] at h
      rw [hs, Finsupp.smul_apply] at h
      rw [h, hrepr]
  have hzero : (d : BdR p ⊗[ℚ_[p]] V) = 0 := by
    rw [← B.sum_repr (d : BdR p ⊗[ℚ_[p]] V)]
    exact Finset.sum_eq_zero fun i _ => by rw [hcoord i, zero_smul]
  exact Subtype.ext hzero

end Vector

end ZInQ.Contrib.PAdicHodge

end

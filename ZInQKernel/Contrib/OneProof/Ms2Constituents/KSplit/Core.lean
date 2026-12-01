import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Model
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Indep

/-!
# Lane N4-KSPLIT: the block realization, faithfulness, the Hecke formula and the finite matching

Manuscript `diophantine_zq.tex`, App G (tex 10319–10344, 10437–10441), on the constituent model
`ksplitModel` of `KSplit.Model`. All results PROVED:

* `ksplitBlocks`: the three-block realization `F = ½ (θB − b₁ θΘ₁ − b_p θΘ_{p})` with the Fourier
  coefficients `thetaMul (B)`, `thetaMul (Θ₁)`, `thetaMul (Θ_{p})` (tex 10338–10344), from the
  decompositions of the weight-two blocks;
* `ksplit_faithful`: the constituent expansions are linearly independent at the positive indices
  (the global independence of degenerate newforms and Eisenstein series), so a vector is
  determined by its Fourier coefficients;
* `ksplit_hhecke`: at a Frobenius element at a good prime `q ∤ p` outside the levels, the
  coefficient at `p²` of `t(Fr_q) F` is the coefficient of `θ H_{p}` at `p² q` (the good Hecke
  formula on every constituent, tex 10326–10333, 10437–10441);
* `ksplit_htr`: the coefficient at `p²` of `t(g) F`, modulo `2 𝒪_coef`, is constant on the coset of
  `φ` modulo the fixing group of a finite extension (continuity of the constituent
  representations in the topology of `𝒪_coef`, tex 10437–10441).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open Finset AppE EvenReading AddressGenuine Wiring PrintsAnalytic PrintsArith O12Local
open O12Eisenstein ZInQ.Manuscript.RC.Even _root_.ZInQ.Manuscript.RC.KSplit KSplitSeed
open KsplitHpacket
open ZInQ.Manuscript.RC.CompanionUnit ZInQ.Manuscript.RC.AddressLeaf
open ZInQ.Manuscript.RC.KSplitSeedDischarge
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.MsKSplit
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global

/-! ## Constant terms -/

/-- Every global sequence vanishes at `0` (PROVED; for the newforms, a cusp form has no constant
term). -/
theorem GDatum.seq_zero : ∀ k : GDatum, k.seq 0 = 0
  | .inl k => by
    change degen (ZInQ.Contrib.G9.PkgI4.coeff (k.f.toCuspForm : ZInQ.Contrib.G9.PkgI4.CF k.M 2))
      k.d 0 = 0
    simp only [degen, dvd_zero, ite_true, Nat.zero_div]
    exact CuspFormClass.qExpansion_coeff_zero _ one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map k.M)
  | .inr (.inl e) => by
    change degen (sigmaPsiPhi e.ψ e.φ) e.t 0 = 0
    simp [degen, sigmaPsiPhi]
  | .inr (.inr t) => by
    change trivialEisSeq t.t 0 = 0
    simp [trivialEisSeq, degen]

section Core

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSource C hk S)
variable (h : ModularGaloisLeaves) (hI : CoefRingCompletions) {p : ℕ}
variable (Hd : HalfIntegralBlocks G D.m₂ p)

theorem thetaMul_zero (b : ℕ → ℂ) (hb : b 0 = 0) : thetaMul b 0 = 0 := by
  simp [thetaMul, hb]

theorem Bp_zero : Bp (evenCoeff G) ((fun n : ℕ => G.P.η n) p) p 0 = 0 := by
  have hz : evenCoeff G 0 = 0 := evenCoeff_of_dvd G (two_mem_support G) (dvd_zero 2)
  simp [Bp, hz]

theorem unaryTheta_zero' (M J : ℕ) : unaryTheta (fun n : ℕ => G.P.η n) M J 0 = 0 := by
  unfold unaryTheta
  refine Finset.sum_eq_zero fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hx
  exact absurd hx.2.1 (by omega)

/-! ## The blocks -/

open Classical in
/-- The constituents of a decomposition. -/
def suppOf {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (c : (ALLIndex M χ ⊕ EisKey M χ) →₀ ℂ) :
    Set (Idx D G h Hd) :=
  {i | ∃ x ∈ c.support, GDatum.forget x = i.1}

theorem vecOf_supported {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (c : (ALLIndex M χ ⊕ EisKey M χ) →₀ ℂ) :
    SupportedOn (suppOf D G h Hd c) (vecOf D G h Hd c) := by
  classical
  intro i hi
  simp only [vecOf, gcoef, Finsupp.sum]
  rw [Finset.sum_eq_zero fun x hx => by
    simp only [show ¬ GDatum.forget x = i.1 from fun e => hi ⟨x, hx, e⟩, ite_false], map_zero]

theorem mem_dataSet_B : ∀ x ∈ (decB D G h Hd).support, GDatum.forget x ∈ dataSet D G h Hd := by
  classical
  intro x hx
  refine baseSet_sub D G h Hd ?_
  simp only [baseSet, Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inl ⟨x, hx, rfl⟩)

theorem mem_dataSet_P : ∀ x ∈ (decP D G h Hd).support, GDatum.forget x ∈ dataSet D G h Hd := by
  classical
  intro x hx
  refine baseSet_sub D G h Hd ?_
  simp only [baseSet, Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inr ⟨x, hx, rfl⟩)

theorem mem_dataSet_One : ∀ x ∈ (decOne D G h Hd).support,
    GDatum.forget x ∈ dataSet D G h Hd := by
  classical
  intro x hx
  refine baseSet_sub D G h Hd ?_
  simp only [baseSet, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨x, hx, rfl⟩

/-- The realization of a decomposition (PROVED): at every index, including `0`. -/
theorem realize_of_dec {N' : ℕ} [NeZero N'] {χ : DirichletCharacter ℂ N'}
    (c : (ALLIndex N' χ ⊕ EisKey N' χ) →₀ ℂ)
    (hc : ∀ x ∈ c.support, GDatum.forget x ∈ dataSet D G h Hd) (b : ℕ → ℂ) (hb : b 0 = 0)
    (hdec : ∀ n, n ≠ 0 → (c.sum fun x a => a * (GDatum.forget x).seq n) = thetaMul b n)
    (n : ℕ) : toC (fourierM D G h hI Hd (vecOf D G h Hd c) n) = thetaMul b n := by
  rw [fourierM_vecOf D G h hI Hd c hc n, toC_ofC]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [thetaMul_zero b hb]
    simp [Finsupp.sum, GDatum.seq_zero]
  · exact hdec n hn.ne'

variable {D G h hI Hd}

theorem coeffIndex_eq {hInt : TraceOrbitIntegral D G h hI Hd} (n : ℕ) :
    coeffIndex (ksplitFourier hInt) (0 : ℕ) n = n := by
  unfold coeffIndex
  split <;> simp_all

/-- **The three-block realization** (PROVED, definition). -/
def ksplitBlocks (hInt : TraceOrbitIntegral D G h hI Hd) :
    BlockRealization (ksplitFourier hInt) (0 : ℕ) toC (evenCoeff G) (fun n => G.P.η n) D.m₂ p where
  blockB := ⟨suppOf D G h Hd (decB D G h Hd), vecOf D G h Hd (decB D G h Hd),
    vecOf_supported D G h Hd _⟩
  blockOne := ⟨suppOf D G h Hd (decOne D G h Hd), vecOf D G h Hd (decOne D G h Hd),
    vecOf_supported D G h Hd _⟩
  blockP := ⟨suppOf D G h Hd (decP D G h Hd), vecOf D G h Hd (decP D G h Hd),
    vecOf_supported D G h Hd _⟩
  b₁ := b1 G p
  bₚ := bP G p
  b₁_eq := rfl
  bₚ_eq := rfl
  sum_eq := rfl
  realize_B n := by
    rw [coeffIndex_eq]
    exact realize_of_dec D G h hI Hd _ (mem_dataSet_B D G h Hd) _ (Bp_zero G)
      (exists_wt2_decomposition h Hd.formB Hd.expB).choose_spec n
  realize_one n := by
    rw [coeffIndex_eq]
    exact realize_of_dec D G h hI Hd _ (mem_dataSet_One D G h Hd) _ (unaryTheta_zero' G _ _)
      (exists_wt2_decomposition h Hd.formOne Hd.expOne).choose_spec n
  realize_p n := by
    rw [coeffIndex_eq]
    exact realize_of_dec D G h hI Hd _ (mem_dataSet_P D G h Hd) _ (unaryTheta_zero' G _ _)
      (exists_wt2_decomposition h Hd.formP Hd.expP).choose_spec n

variable (D G h hI Hd)

/-! ## Faithfulness -/

/-- **The constituent expansions are linearly independent at the positive indices** (PROVED
from the global independence of the leaves and the transfer to `CoefC`). -/
theorem ksplit_indep : LinearIndependent CoefC
    (fun i : Idx D G h Hd => fun n : {n : ℕ // n ≠ 0} => expM D G h hI Hd i n) := by
  have h0 : LinearIndependent ℂ (fun i : Idx D G h Hd => pos i.1.seq) :=
    (linearIndependent_global h).comp (fun i : Idx D G h Hd => i.1) Subtype.val_injective
  have h1 := linearIndependent_map_of_linearIndependent ofC
    (fun i : Idx D G h Hd => pos i.1.seq) h0
  convert h1 using 1
  funext i n
  exact (constituentOf_spec h hI D.T₂ i.1).1 n

/-- **Faithfulness** (PROVED): a vector of constituent coordinates is determined by its Fourier
coefficients at the positive indices. -/
theorem fourierM_inj {v w : Idx D G h Hd → CoefC}
    (hvw : ∀ n : {n : ℕ // n ≠ 0}, fourierM D G h hI Hd v n.1 = fourierM D G h hI Hd w n.1) :
    v = w := by
  have hli := (Fintype.linearIndependent_iff).1 (ksplit_indep D G h hI Hd) (v - w) (by
    funext n
    have e := hvw n
    simp only [fourierM, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier_apply] at e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib, Pi.zero_apply]
    rw [e, sub_self])
  funext i
  exact sub_eq_zero.1 (hli i)

/-! ## The Hecke formula at good primes -/

/-- The level primes of all constituents of the model. -/
def avoidM : Finset ℕ :=
  Finset.univ.biUnion fun i : Idx D G h Hd => (constituentOf h hI D.T₂ i.1).level

theorem fourierM_tV (g : GalQ) (v : Idx D G h Hd → CoefC) (n : ℕ) :
    fourierM D G h hI Hd (tV (rhoM D G h hI Hd) g v) n =
      ∑ i, (↑(rhoM D G h hI Hd i g) : Matrix (Fin 2) (Fin 2) CoefC).trace * v i *
        expM D G h hI Hd i n := by
  simp only [fourierM, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier_apply,
    ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.tV_apply]

/-- **The good Hecke formula on the model** (PROVED from the Hecke field of every constituent): at
a Frobenius element at a good prime `q` outside the levels and prime to `n ≠ 0`, the coefficient
at `n` of `t(Fr_q) v` is the coefficient of `v` at `q n`. -/
theorem fourierM_tV_frob (v : Idx D G h Hd → CoefC) {q : ℕ} (hq : D.T₂.Good q)
    (hqa : q ∉ avoidM D G h hI Hd) {g : GalQ} (hg : IsFrobAt g q) {n : ℕ} (hn : n ≠ 0)
    (hqn : ¬ q ∣ n) :
    fourierM D G h hI Hd (tV (rhoM D G h hI Hd) g v) n = fourierM D G h hI Hd v (q * n) := by
  rw [fourierM_tV]
  simp only [fourierM, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hql : q ∉ (constituentOf h hI D.T₂ i.1).level := fun hm =>
    hqa (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hm⟩)
  have e := (constituentOf h hI D.T₂ i.1).hecke q hq hql g hg n hn
  simp only [hqn, ite_false, add_zero] at e
  change (↑((constituentOf h hI D.T₂ i.1).ρ g) : Matrix (Fin 2) (Fin 2) CoefC).trace * v i *
    (constituentOf h hI D.T₂ i.1).e n = v i * (constituentOf h hI D.T₂ i.1).e (q * n)
  rw [mul_comm _ (v i), mul_assoc, e]

/-! ## The finite Galois matching -/

/-- `2 𝒪_coef` as an additive subgroup of `CoefC`. -/
def twoO : AddSubgroup CoefC where
  carrier := {x | ‖toΩ x‖ ≤ ‖(2 : PadicAlgCl 2)‖}
  add_mem' {x y} hx hy := by
    change ‖toΩ (x + y)‖ ≤ _
    rw [map_add]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hx hy)
  zero_mem' := by
    change ‖toΩ 0‖ ≤ _
    rw [map_zero, norm_zero]
    exact norm_nonneg _
  neg_mem' {x} hx := by
    change ‖toΩ (-x)‖ ≤ _
    rw [map_neg, norm_neg]
    exact hx

theorem inTwoO_of_mem {z : CoefC} (hz : z ∈ twoO) : InTwoO coefO.toSubring (toC z) := by
  refine ⟨toC z / 2, ?_, ?_⟩
  · change toC z / 2 ∈ coefO
    rw [mem_coefO, map_div₀, map_ofNat, norm_div]
    have h2 : (0 : ℝ) < ‖(2 : PadicAlgCl 2)‖ := by rw [norm_two_omega]; norm_num
    exact (div_le_one₀ h2).2 (show ‖toΩ z‖ ≤ ‖(2 : PadicAlgCl 2)‖ from hz)
  · show toC z = 2 * (toC z / 2)
    rw [mul_div_left_comm, div_self (two_ne_zero (α := ℂ)), mul_one]

theorem isOpen_twoO : IsOpen (twoO : Set CoefC) := by
  have h : (twoO : Set CoefC) = toΩ ⁻¹' Metric.closedBall 0 ‖(2 : PadicAlgCl 2)‖ := by
    ext x
    simp only [Set.mem_preimage, mem_closedBall_zero_iff]
    rfl
  rw [h]
  refine (IsUltrametricDist.isOpen_closedBall _ ?_).preimage continuous_toΩ
  rw [norm_two_omega]
  norm_num

theorem continuous_fourierM_tV (v : Idx D G h Hd → CoefC) (n : ℕ) :
    Continuous fun g => fourierM D G h hI Hd (tV (rhoM D G h hI Hd) g v) n := by
  simp only [fourierM_tV]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((Continuous.matrix_trace (constituentOf h hI D.T₂ i.1).cont).mul
    continuous_const).mul continuous_const

/-- **The finite Galois matching** (PROVED from continuity): there is a finite extension `E` such
that every `g` agreeing with `φ` on `E` has the same coefficient at `n` of `t(g) v` modulo
`2 𝒪_coef`. -/
theorem exists_finite_match (v : Idx D G h Hd → CoefC) (n : ℕ) (φ : GalQ) :
    ∃ E : IntermediateField ℚ PrintsArith.Qbar, FiniteDimensional ℚ E ∧ ∀ g : GalQ, (∀ x ∈ E, g x = φ x) →
      InTwoO coefO.toSubring
        (toC (fourierM D G h hI Hd (tV (rhoM D G h hI Hd) φ v) n) -
          toC (fourierM D G h hI Hd (tV (rhoM D G h hI Hd) g v) n)) := by
  set f := fun g => fourierM D G h hI Hd (tV (rhoM D G h hI Hd) g v) n with hf
  have hW : IsOpen {g : GalQ | f g - f φ ∈ twoO} :=
    isOpen_twoO.preimage ((continuous_fourierM_tV D G h hI Hd v n).sub continuous_const)
  have hn : (fun σ => φ * σ) ⁻¹' {g : GalQ | f g - f φ ∈ twoO} ∈ nhds (1 : GalQ) :=
    ((continuous_const.mul continuous_id).isOpen_preimage _ hW).mem_nhds
      (by simp [sub_self, twoO.zero_mem])
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ PrintsArith.Qbar _).1 hn
  refine ⟨E, hE, fun g hg => ?_⟩
  have hσ : φ⁻¹ * g ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    change φ⁻¹ (g x) = x
    rw [hg x hx]
    exact φ.symm_apply_apply x
  have hmem := hsub hσ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_inv_cancel_left] at hmem
  have hneg : f φ - f g ∈ twoO := by
    have := twoO.neg_mem hmem
    rwa [neg_sub] at this
  exact inTwoO_of_mem hneg

end Core

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit

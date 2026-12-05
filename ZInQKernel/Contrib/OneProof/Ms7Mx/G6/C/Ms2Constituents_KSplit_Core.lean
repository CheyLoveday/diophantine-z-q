import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_Model

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Core` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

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
section Core

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSourceNC C hk S)
variable (h : ModularGaloisLeaves) (hI : CoefRingCompletions) {p : ℕ}
variable (Hd : HalfIntegralBlocksNC G D.m₂ p)
theorem Bp_zeroNC : Bp (evenCoeffNC G) ((fun n : ℕ => G.P.η n) p) p 0 = 0 := by
  have hz : evenCoeffNC G 0 = 0 := evenCoeff_of_dvdNC G (two_mem_supportNC G) (dvd_zero 2)
  simp [Bp, hz]

theorem unaryTheta_zero'NC (M J : ℕ) : unaryTheta (fun n : ℕ => G.P.η n) M J 0 = 0 := by
  unfold unaryTheta
  refine Finset.sum_eq_zero fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hx
  exact absurd hx.2.1 (by omega)

open Classical in
/-- The constituents of a decomposition. -/
def suppOfNC {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (c : (ALLIndex M χ ⊕ EisKey M χ) →₀ ℂ) :
    Set (IdxNC D G h Hd) :=
  {i | ∃ x ∈ c.support, GDatum.forget x = i.1}

theorem vecOf_supportedNC {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (c : (ALLIndex M χ ⊕ EisKey M χ) →₀ ℂ) :
    SupportedOn (suppOfNC D G h Hd c) (vecOfNC D G h Hd c) := by
  classical
  intro i hi
  simp only [vecOfNC, gcoef, Finsupp.sum]
  rw [Finset.sum_eq_zero fun x hx => by
    simp only [show ¬ GDatum.forget x = i.1 from fun e => hi ⟨x, hx, e⟩, ite_false], map_zero]

theorem mem_dataSet_BNC : ∀ x ∈ (decBNC D G h Hd).support, GDatum.forget x ∈ dataSetNC D G h Hd := by
  classical
  intro x hx
  refine baseSet_subNC D G h Hd ?_
  simp only [baseSetNC, Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inl ⟨x, hx, rfl⟩)

theorem mem_dataSet_PNC : ∀ x ∈ (decPNC D G h Hd).support, GDatum.forget x ∈ dataSetNC D G h Hd := by
  classical
  intro x hx
  refine baseSet_subNC D G h Hd ?_
  simp only [baseSetNC, Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inr ⟨x, hx, rfl⟩)

theorem mem_dataSet_OneNC : ∀ x ∈ (decOneNC D G h Hd).support,
    GDatum.forget x ∈ dataSetNC D G h Hd := by
  classical
  intro x hx
  refine baseSet_subNC D G h Hd ?_
  simp only [baseSetNC, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨x, hx, rfl⟩

/-- The realization of a decomposition (PROVED): at every index, including `0`. -/
theorem realize_of_decNC {N' : ℕ} [NeZero N'] {χ : DirichletCharacter ℂ N'}
    (c : (ALLIndex N' χ ⊕ EisKey N' χ) →₀ ℂ)
    (hc : ∀ x ∈ c.support, GDatum.forget x ∈ dataSetNC D G h Hd) (b : ℕ → ℂ) (hb : b 0 = 0)
    (hdec : ∀ n, n ≠ 0 → (c.sum fun x a => a * (GDatum.forget x).seq n) = thetaMul b n)
    (n : ℕ) : toC (fourierMNC D G h hI Hd (vecOfNC D G h Hd c) n) = thetaMul b n := by
  rw [fourierM_vecOfNC D G h hI Hd c hc n, toC_ofC]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [thetaMul_zero b hb]
    simp [Finsupp.sum, GDatum.seq_zero]
  · exact hdec n hn.ne'

variable {D G h hI Hd}
theorem coeffIndex_eqNC {hInt : TraceOrbitIntegralNC D G h hI Hd} (n : ℕ) :
    coeffIndex (ksplitFourierNC hInt) (0 : ℕ) n = n := by
  unfold coeffIndex
  split <;> simp_all

/-- **The three-block realization** (PROVED, definition). -/
def ksplitBlocksNC (hInt : TraceOrbitIntegralNC D G h hI Hd) :
    BlockRealization (ksplitFourierNC hInt) (0 : ℕ) toC (evenCoeffNC G) (fun n => G.P.η n) D.m₂ p where
  blockB := ⟨suppOfNC D G h Hd (decBNC D G h Hd), vecOfNC D G h Hd (decBNC D G h Hd),
    vecOf_supportedNC D G h Hd _⟩
  blockOne := ⟨suppOfNC D G h Hd (decOneNC D G h Hd), vecOfNC D G h Hd (decOneNC D G h Hd),
    vecOf_supportedNC D G h Hd _⟩
  blockP := ⟨suppOfNC D G h Hd (decPNC D G h Hd), vecOfNC D G h Hd (decPNC D G h Hd),
    vecOf_supportedNC D G h Hd _⟩
  b₁ := b1NC G p
  bₚ := bPNC G p
  b₁_eq := rfl
  bₚ_eq := rfl
  sum_eq := rfl
  realize_B n := by
    rw [coeffIndex_eqNC]
    exact realize_of_decNC D G h hI Hd _ (mem_dataSet_BNC D G h Hd) _ (Bp_zeroNC G)
      (exists_wt2_decomposition h Hd.formB Hd.expB).choose_spec n
  realize_one n := by
    rw [coeffIndex_eqNC]
    exact realize_of_decNC D G h hI Hd _ (mem_dataSet_OneNC D G h Hd) _ (unaryTheta_zero'NC G _ _)
      (exists_wt2_decomposition h Hd.formOne Hd.expOne).choose_spec n
  realize_p n := by
    rw [coeffIndex_eqNC]
    exact realize_of_decNC D G h hI Hd _ (mem_dataSet_PNC D G h Hd) _ (unaryTheta_zero'NC G _ _)
      (exists_wt2_decomposition h Hd.formP Hd.expP).choose_spec n

variable (D G h hI Hd)
/-- The level primes of all constituents of the model. -/
def avoidMNC : Finset ℕ :=
  Finset.univ.biUnion fun i : IdxNC D G h Hd => (constituentOf h hI D.T₂ i.1).level

theorem fourierM_tVNC (g : GalQ) (v : IdxNC D G h Hd → CoefC) (n : ℕ) :
    fourierMNC D G h hI Hd (tV (rhoMNC D G h hI Hd) g v) n =
      ∑ i, (↑(rhoMNC D G h hI Hd i g) : Matrix (Fin 2) (Fin 2) CoefC).trace * v i *
        expMNC D G h hI Hd i n := by
  simp only [fourierMNC, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier_apply,
    ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.tV_apply]

/-- **The good Hecke formula on the model** (PROVED from the Hecke field of every constituent): at
a Frobenius element at a good prime `q` outside the levels and prime to `n ≠ 0`, the coefficient
at `n` of `t(Fr_q) v` is the coefficient of `v` at `q n`. -/
theorem fourierM_tV_frobNC (v : IdxNC D G h Hd → CoefC) {q : ℕ} (hq : D.T₂.Good q)
    (hqa : q ∉ avoidMNC D G h hI Hd) {g : GalQ} (hg : IsFrobAt g q) {n : ℕ} (hn : n ≠ 0)
    (hqn : ¬ q ∣ n) :
    fourierMNC D G h hI Hd (tV (rhoMNC D G h hI Hd) g v) n = fourierMNC D G h hI Hd v (q * n) := by
  rw [fourierM_tVNC]
  simp only [fourierMNC, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hql : q ∉ (constituentOf h hI D.T₂ i.1).level := fun hm =>
    hqa (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hm⟩)
  have e := (constituentOf h hI D.T₂ i.1).hecke q hq hql g hg n hn
  simp only [hqn, ite_false, add_zero] at e
  change (↑((constituentOf h hI D.T₂ i.1).ρ g) : Matrix (Fin 2) (Fin 2) CoefC).trace * v i *
    (constituentOf h hI D.T₂ i.1).e n = v i * (constituentOf h hI D.T₂ i.1).e (q * n)
  rw [mul_comm _ (v i), mul_assoc, e]

theorem continuous_fourierM_tVNC (v : IdxNC D G h Hd → CoefC) (n : ℕ) :
    Continuous fun g => fourierMNC D G h hI Hd (tV (rhoMNC D G h hI Hd) g v) n := by
  simp only [fourierM_tVNC]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((Continuous.matrix_trace (constituentOf h hI D.T₂ i.1).cont).mul
    continuous_const).mul continuous_const

/-- **The finite Galois matching** (PROVED from continuity): there is a finite extension `E` such
that every `g` agreeing with `φ` on `E` has the same coefficient at `n` of `t(g) v` modulo
`2 𝒪_coef`. -/
theorem exists_finite_matchNC (v : IdxNC D G h Hd → CoefC) (n : ℕ) (φ : GalQ) :
    ∃ E : IntermediateField ℚ PrintsArith.Qbar, FiniteDimensional ℚ E ∧ ∀ g : GalQ, (∀ x ∈ E, g x = φ x) →
      InTwoO coefO.toSubring
        (toC (fourierMNC D G h hI Hd (tV (rhoMNC D G h hI Hd) φ v) n) -
          toC (fourierMNC D G h hI Hd (tV (rhoMNC D G h hI Hd) g v) n)) := by
  set f := fun g => fourierMNC D G h hI Hd (tV (rhoMNC D G h hI Hd) g v) n with hf
  have hW : IsOpen {g : GalQ | f g - f φ ∈ twoO} :=
    isOpen_twoO.preimage ((continuous_fourierM_tVNC D G h hI Hd v n).sub continuous_const)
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

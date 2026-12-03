import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Local2
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_LocalRam

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Local2` (generated): its declarations over the central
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
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.MsKSplit
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open Matrix
section Blocks

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSourceNC C hk S)
variable (h : ModularGaloisLeaves) (hI : CoefRingCompletions) {p : ℕ} [hpF : Fact p.Prime]
variable (Hd : HalfIntegralBlocksNC G D.m₂ p)
theorem base_classNC (i : GDatum) (hi : i ∈ baseSetNC D G h Hd) :
    RamD D h hI (p := p) i ∨ (¬ p ∣ GDatum.cond i ∧ ¬ p ∣ GDatum.deg i) := by
  classical
  have hp : p.Prime := Fact.out
  simp only [baseSetNC, Finset.mem_union, Finset.mem_image] at hi
  rcases hi with (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := ram_of_ctxNC D G h hI Hd hp x
    exact Or.inl ⟨h1, h2, h3⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := ram_of_ctxNC D G h hI Hd hp x
    exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr (old_of_level x Hd.p_N₁)

theorem pmul_memNC (b : GDatum) (hb : b ∈ baseSetNC D G h Hd) (hc : ¬ p ∣ GDatum.cond b) :
    pmulD p (Fact.out : p.Prime).pos b ∈ dataSetNC D G h Hd := by
  classical
  rw [← pmulO_old b hc]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))

theorem trivP_memNC : trivP p (Fact.out : p.Prime).one_lt ∈ dataSetNC D G h Hd := by
  classical
  refine Finset.mem_union_right _ ?_
  rw [dite_eq_left (Fact.out : p.Prime).one_lt]
  exact Finset.mem_singleton_self _

/-- **The classification of the data of the model** (PROVED). -/
theorem classifyNC (i : GDatum) (hi : i ∈ dataSetNC D G h Hd) :
    RamD D h hI (p := p) i ∨
    (i ∈ baseSetNC D G h Hd ∧ ¬ p ∣ GDatum.cond i ∧ ¬ p ∣ GDatum.deg i) ∨
    (∃ b ∈ baseSetNC D G h Hd, ¬ p ∣ GDatum.cond b ∧ ¬ p ∣ GDatum.deg b ∧
      i = pmulD p (Fact.out : p.Prime).pos b) ∨
    i = trivP p (Fact.out : p.Prime).one_lt := by
  classical
  simp only [dataSetNC, Finset.mem_union, Finset.mem_image] at hi
  rcases hi with (hb | ⟨b, hb, rfl⟩) | hT
  · rcases base_classNC D G h hI Hd i hb with hr | ho
    · exact Or.inl hr
    · exact Or.inr (Or.inl ⟨hb, ho⟩)
  · rcases base_classNC D G h hI Hd b hb with hr | ho
    · rw [pmulO_ram b hr.1]
      exact Or.inl hr
    · rw [pmulO_old b ho.1]
      exact Or.inr (Or.inr (Or.inl ⟨b, hb, ho.1, ho.2, rfl⟩))
  · rw [dite_eq_left (Fact.out : p.Prime).one_lt, Finset.mem_singleton] at hT
    exact Or.inr (Or.inr (Or.inr hT))

/-- **The operator `U_p` on the constituent coordinates.** -/
def UpMNC : (IdxNC D G h Hd → CoefC) →ₗ[CoefC] (IdxNC D G h Hd → CoefC) where
  toFun v i := ∑ j, v j * ofC (colU p (Fact.out : p.Prime).one_lt j.1 i.1)
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem UpM_applyNC (v : IdxNC D G h Hd → CoefC) (i : IdxNC D G h Hd) :
    UpMNC D G h Hd v i = ∑ j, v j * ofC (colU p (Fact.out : p.Prime).one_lt j.1 i.1) := rfl

include hI in
/-- The Fourier identity of one column (PROVED from the classification). -/
theorem col_fourierNC (j : IdxNC D G h Hd) (n : ℕ) :
    ∑ i : IdxNC D G h Hd, colU p (Fact.out : p.Prime).one_lt j.1 i.1 * i.1.seq n =
      j.1.seq (p * n) := by
  have hp : p.Prime := Fact.out
  rw [Finset.sum_coe_sort (dataSetNC D G h Hd)
    (fun i => colU p (Fact.out : p.Prime).one_lt j.1 i * i.seq n)]
  rcases classifyNC D G h hI Hd j.1 j.2 with hr | ⟨hb, hc, hd⟩ | ⟨b, hb, hc, hd, he⟩ | hT
  · exact col_fourier_ram hp j.1 hr.1 hr.2.1 _ j.2 n
  · exact col_fourier_base hp j.1 hc hd _ j.2 (pmul_memNC D G h Hd j.1 hb hc) (trivP_memNC D G h Hd) n
  · rw [he]
    exact col_fourier_partner hp b hc hd _ (baseSet_subNC D G h Hd hb) (trivP_memNC D G h Hd) n
  · rw [hT]
    exact col_fourier_trivP hp _ (trivP_memNC D G h Hd) n

/-- **The Fourier identity of `U_p`**: `(U_p v)[n] = v[p n]` (PROVED). -/
theorem fourierM_UpMNC (v : IdxNC D G h Hd → CoefC) (n : ℕ) :
    fourierMNC D G h hI Hd (UpMNC D G h Hd v) n = fourierMNC D G h hI Hd v (p * n) := by
  simp only [fourierMNC, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier_apply, UpM_applyNC]
  have he : ∀ (i : IdxNC D G h Hd) (m : ℕ), expMNC D G h hI Hd i m = ofC (i.1.seq m) :=
    fun i m => (constituentOf_spec h hI D.T₂ i.1).1 m
  simp only [he, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc := col_fourierNC D G h hI Hd j n
  have e : ∑ i : IdxNC D G h Hd, v j * ofC (colU p (Fact.out : p.Prime).one_lt j.1 i.1) *
      ofC (i.1.seq n) = v j * ofC (∑ i : IdxNC D G h Hd,
        colU p (Fact.out : p.Prime).one_lt j.1 i.1 * i.1.seq n) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_assoc]
  rw [e, hc]

theorem ram_of_memNC (i : IdxNC D G h Hd) (hi : p ∣ GDatum.cond i.1) : RamD D h hI (p := p) i.1 := by
  rcases classifyNC D G h hI Hd i.1 i.2 with hr | ⟨-, hc, -⟩ | ⟨b, -, hc, -, he⟩ | hT
  · exact hr
  · exact absurd hi hc
  · rw [he, cond_pmulD] at hi
    exact absurd hi hc
  · rw [hT] at hi
    exact absurd hi not_ram_trivP

/-- **The local blocks at a local pair** (PROVED, definition): every coordinate active, the
ramified coordinates `p ∣ cond`, the operator `U_p`. -/
def ksplitLBNC (hInt : TraceOrbitIntegralNC D G h hI Hd) (P : O12.LocalPair p) :
    O12.LocalBlocks (ksplitModelNC hInt) ({p} : Finset ℕ) P where
  active := Set.univ
  ramified := {i | p ∣ GDatum.cond i.1}
  Up := UpMNC D G h Hd
  supported := fun i hi => absurd (Set.mem_univ i) hi
  preserves_ramified := by
    intro v hv i hi
    have hic : ¬ p ∣ GDatum.cond i.1 := fun hc => hi ⟨Set.mem_univ _, hc⟩
    change UpMNC D G h Hd v i = 0
    rw [UpM_applyNC]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : p ∣ GDatum.cond j.1
    · rw [colU_ram_ne _ j.1 i.1 hj (fun e => hic (e ▸ hj)), map_zero, mul_zero]
    · rw [hv j (fun h' => hj h'.2), zero_mul]
  old := fun i _ hr => ((constituentOf_local h hI D.T₂ i.1).1 p Fact.out
    (p_ne_twoNC D G Hd Fact.out) hr).1 P.Q P.maximal P.above P.τ P.inertia
  newLine := by
    intro i hi
    have hr := ram_of_memNC D G h hI Hd i hi.2
    obtain ⟨b, mu, h1, h2⟩ := hr.2.2 P.Q P.maximal P.above P.τ P.inertia P.flip P.φ P.frob
    refine ⟨b, ofC (lamQ p i.1), mu, h1, h2, fun v _ => ?_⟩
    change UpMNC D G h Hd v i = _
    rw [UpM_applyNC, Finset.sum_eq_single i]
    · rw [colU_ram_self _ _ hi.2, mul_comm]
    · intro j _ hji
      by_cases hj : p ∣ GDatum.cond j.1
      · rw [colU_ram_ne _ j.1 i.1 hj (fun e => hji (Subtype.ext e).symm), map_zero, mul_zero]
      · rw [colU_old_ram _ j.1 i.1 hj hi.2, map_zero, mul_zero]
    · intro hni
      exact absurd (Finset.mem_univ i) hni

theorem ksplitLB_upAtOneNC (hInt : TraceOrbitIntegralNC D G h hI Hd) (P : O12.LocalPair p) :
    (ksplitFourierNC hInt).UpAtOne (ksplitLBNC D G h hI Hd hInt P) (Fact.out : p.Prime).ne_zero := by
  intro v _
  change fourierMNC D G h hI Hd (UpMNC D G h Hd v) 1 = fourierMNC D G h hI Hd v p
  rw [fourierM_UpMNC, mul_one]

theorem ksplitLB_shiftNC (hInt : TraceOrbitIntegralNC D G h hI Hd) (P : O12.LocalPair p) :
    UpShift (ksplitFourierNC hInt) (ksplitLBNC D G h hI Hd hInt P) (Fact.out : p.Prime).ne_zero := by
  intro v _ k _
  change fourierMNC D G h hI Hd (UpMNC D G h Hd v) (p ^ k) = fourierMNC D G h hI Hd v (p ^ (k + 1))
  rw [fourierM_UpMNC, pow_succ']

end Blocks

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit

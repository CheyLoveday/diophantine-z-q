import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Local3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_Local2

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Local3` (generated): its declarations over the central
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
section Cubic

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSourceNC C hk S)
variable (h : ModularGaloisLeaves) (hI : CoefRingCompletions) {p : ℕ} [hpF : Fact p.Prime]
variable (Hd : HalfIntegralBlocksNC G D.m₂ p)
open Classical in
/-- The coordinate vector of a datum. -/
def evNC (x : GDatum) (hx : x ∈ dataSetNC D G h Hd) : IdxNC D G h Hd → CoefC :=
  Pi.single (⟨x, hx⟩ : IdxNC D G h Hd) 1

theorem UpM_evNC (x : GDatum) (hx : x ∈ dataSetNC D G h Hd) :
    UpMNC D G h Hd (evNC D G h Hd x hx) =
      fun i => ofC (colU p (Fact.out : p.Prime).one_lt x i.1) := by
  classical
  funext i
  rw [UpM_applyNC, Finset.sum_eq_single (⟨x, hx⟩ : IdxNC D G h Hd)]
  · rw [evNC, Pi.single_eq_same, one_mul]
  · intro j _ hj
    rw [evNC, Pi.single_eq_of_ne hj, zero_mul]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

omit hpF in
theorem sgl_evNC (y : GDatum) (hy : y ∈ dataSetNC D G h Hd) (c : ℂ) :
    (fun i : IdxNC D G h Hd => ofC (sgl y c i.1)) = ofC c • evNC D G h Hd y hy := by
  classical
  funext i
  rw [Pi.smul_apply, smul_eq_mul, evNC]
  by_cases hi : i = ⟨y, hy⟩
  · subst hi
    rw [sgl_apply_self, Pi.single_eq_same, mul_one]
  · have hne : i.1 ≠ y := fun e => hi (Subtype.ext e)
    rw [sgl_apply_ne _ hne, Pi.single_eq_of_ne hi, mul_zero, map_zero]

omit hpF in
theorem scalarOp_evNC (c : IdxNC D G h Hd → CoefC) (x : GDatum) (hx : x ∈ dataSetNC D G h Hd) :
    scalarOp c (evNC D G h Hd x hx) = c ⟨x, hx⟩ • evNC D G h Hd x hx := by
  classical
  funext i
  rw [scalarOp_apply, Pi.smul_apply, smul_eq_mul, evNC]
  by_cases hi : i = ⟨x, hx⟩
  · subst hi
    rfl
  · rw [Pi.single_eq_of_ne hi, mul_zero, mul_zero]

include Hd in
/-- Trace and determinant of `φ` on an old coordinate (PROVED from the local specification). -/
theorem trdet_oldNC (P : O12.LocalPair p) (x : GDatum) (hc : ¬ p ∣ GDatum.cond x) :
    (↑((constituentOf h hI D.T₂ x).ρ P.φ) : Matrix (Fin 2) (Fin 2) CoefC).trace =
      ofC (lamQ p x) ∧
    (↑((constituentOf h hI D.T₂ x).ρ P.φ) : Matrix (Fin 2) (Fin 2) CoefC).det =
      (p : CoefC) * ofC (datumChar x p) :=
  ((constituentOf_local h hI D.T₂ x).1 p Fact.out (p_ne_twoNC D G Hd Fact.out) hc).2 P.φ (frobP P)

theorem tV_evNC (P : O12.LocalPair p) (x : GDatum) (hx : x ∈ dataSetNC D G h Hd)
    (hc : ¬ p ∣ GDatum.cond x) :
    tV (rhoMNC D G h hI Hd) P.φ (evNC D G h Hd x hx) = ofC (lamQ p x) • evNC D G h Hd x hx := by
  rw [tV, scalarOp_evNC]
  exact congrArg (· • evNC D G h Hd x hx) (trdet_oldNC D G h hI Hd P x hc).1

theorem dV_evNC (P : O12.LocalPair p) (x : GDatum) (hx : x ∈ dataSetNC D G h Hd)
    (hc : ¬ p ∣ GDatum.cond x) :
    dV (rhoMNC D G h hI Hd) P.φ (evNC D G h Hd x hx) =
      ((p : CoefC) * ofC (datumChar x p)) • evNC D G h Hd x hx := by
  rw [dV, scalarOp_evNC]
  exact congrArg (· • evNC D G h Hd x hx) (trdet_oldNC D G h hI Hd P x hc).2

variable {D G h hI Hd}
variable (hInt : TraceOrbitIntegralNC D G h hI Hd) (P : O12.LocalPair p)
/-- **The old pair of an old newform or `E_2^{ψ,φ,t}` constituent** (PROVED). -/
def pairBaseNC (b : GDatum) (hb : b ∈ baseSetNC D G h Hd) (hc : ¬ p ∣ GDatum.cond b)
    (hbt : ¬ ∃ t : TrivDatum, b = .inr (.inr t)) (hd : ¬ p ∣ GDatum.deg b) :
    OldPair (ksplitLBNC D G h hI Hd hInt P) where
  g := evNC D G h Hd b (baseSet_subNC D G h Hd hb)
  vg := evNC D G h Hd _ (pmul_memNC D G h Hd b hb hc)
  a := ofC (lamQ p b)
  δ := (p : CoefC) * ofC (datumChar b p)
  t_g := tV_evNC D G h hI Hd P b _ hc
  t_vg := by
    have := tV_evNC D G h hI Hd P _ (pmul_memNC D G h Hd b hb hc) (by rwa [cond_pmulD])
    rwa [lamQ_pmulD] at this
  d_g := dV_evNC D G h hI Hd P b _ hc
  d_vg := by
    have := dV_evNC D G h hI Hd P _ (pmul_memNC D G h Hd b hb hc) (by rwa [cond_pmulD])
    rwa [datumChar_pmulD] at this
  up_g := by
    change UpMNC D G h Hd _ = _
    rw [UpM_evNC, colU_base _ b hc hd hbt]
    have e : (fun i : IdxNC D G h Hd => ofC ((sgl b (lamQ p b) -
        sgl (pmulD p (Fact.out : p.Prime).pos b) (p * datumChar b p)) i.1)) =
        (fun i : IdxNC D G h Hd => ofC (sgl b (lamQ p b) i.1)) -
          (fun i : IdxNC D G h Hd => ofC (sgl (pmulD p (Fact.out : p.Prime).pos b)
            (p * datumChar b p) i.1)) := by
      funext i
      simp only [Pi.sub_apply, map_sub]
    rw [e, sgl_evNC, sgl_evNC, map_mul, map_natCast]
  up_vg := by
    change UpMNC D G h Hd _ = _
    rw [UpM_evNC, colU_partner _ b hc hbt, sgl_evNC, map_one, one_smul]

/-- **The old pair of an old `T_t`** (PROVED). -/
def pairTrivNC (t : TrivDatum) (hb : (.inr (.inr t) : GDatum) ∈ baseSetNC D G h Hd)
    (hd : ¬ p ∣ t.t) : OldPair (ksplitLBNC D G h hI Hd hInt P) where
  g := evNC D G h Hd _ (baseSet_subNC D G h Hd hb)
  vg := (p : CoefC)⁻¹ • (evNC D G h Hd _ (pmul_memNC D G h Hd _ hb not_ram_triv) -
    evNC D G h Hd _ (trivP_memNC D G h Hd))
  a := 1 + p
  δ := p
  t_g := by
    rw [tV_evNC D G h hI Hd P _ _ not_ram_triv]
    rfl
  t_vg := by
    rw [map_smul, map_sub, tV_evNC D G h hI Hd P _ _ (by rw [cond_pmulD]; exact not_ram_triv),
      tV_evNC D G h hI Hd P _ _ not_ram_trivP, lamQ_pmulD]
    have l1 : ofC (lamQ p (.inr (.inr t))) = 1 + p := rfl
    have l2 : ofC (lamQ p (trivP p (Fact.out : p.Prime).one_lt)) = 1 + p := rfl
    rw [l1, l2]
    module
  d_g := by
    rw [dV_evNC D G h hI Hd P _ _ not_ram_triv]
    change ((p : CoefC) * 1) • _ = _
    rw [mul_one]
  d_vg := by
    rw [map_smul, map_sub, dV_evNC D G h hI Hd P _ _ (by rw [cond_pmulD]; exact not_ram_triv),
      dV_evNC D G h hI Hd P _ _ not_ram_trivP, datumChar_pmulD]
    have l1 : ofC (datumChar (.inr (.inr t)) p) = 1 := rfl
    have l2 : ofC (datumChar (trivP p (Fact.out : p.Prime).one_lt) p) = 1 := rfl
    rw [l1, l2]
    module
  up_g := by
    change UpMNC D G h Hd _ = _
    rw [UpM_evNC, colU_base_triv _ t hd]
    have e : (fun i : IdxNC D G h Hd => ofC ((sgl (.inr (.inr t)) (1 + p) +
        sgl (trivP p (Fact.out : p.Prime).one_lt) 1 -
        sgl (pmulD p (Fact.out : p.Prime).pos (.inr (.inr t))) 1) i.1)) =
        (fun i : IdxNC D G h Hd => ofC (sgl (.inr (.inr t)) (1 + p) i.1)) +
          (fun i : IdxNC D G h Hd => ofC (sgl (trivP p (Fact.out : p.Prime).one_lt) 1 i.1)) -
          (fun i : IdxNC D G h Hd => ofC (sgl (pmulD p (Fact.out : p.Prime).pos (.inr (.inr t))) 1
            i.1)) := by
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, map_sub, map_add]
    rw [e, sgl_evNC D G h Hd _ (baseSet_subNC D G h Hd hb), sgl_evNC D G h Hd _ (trivP_memNC D G h Hd),
      sgl_evNC D G h Hd _ (pmul_memNC D G h Hd _ hb not_ram_triv), smul_smul,
      mul_inv_cancel₀ p_coef_ne, one_smul]
    have l1 : ofC ((1 : ℂ) + p) = 1 + p := rfl
    have l2 : ofC (1 : ℂ) = 1 := rfl
    rw [l1, l2]
    module
  up_vg := by
    change UpMNC D G h Hd _ = _
    rw [map_smul, map_sub, UpM_evNC, UpM_evNC, colU_partner_triv, colU_trivP]
    have e : (fun i : IdxNC D G h Hd => ofC ((sgl (.inr (.inr t)) p +
        sgl (trivP p (Fact.out : p.Prime).one_lt) 1) i.1)) =
        (fun i : IdxNC D G h Hd => ofC (sgl (.inr (.inr t)) p i.1)) +
          (fun i : IdxNC D G h Hd => ofC (sgl (trivP p (Fact.out : p.Prime).one_lt) 1 i.1)) := by
      funext i
      simp only [Pi.add_apply, map_add]
    rw [e, sgl_evNC D G h Hd _ (baseSet_subNC D G h Hd hb), sgl_evNC D G h Hd _ (trivP_memNC D G h Hd)]
    simp only [add_sub_cancel_right]
    have l1 : ofC (p : ℂ) = (p : CoefC) := rfl
    rw [l1, smul_smul, inv_mul_cancel₀ p_coef_ne, one_smul]

/-- **The old pair `(T_p, T_p)`** (PROVED). -/
def pairTrivPNC : OldPair (ksplitLBNC D G h hI Hd hInt P) where
  g := evNC D G h Hd _ (trivP_memNC D G h Hd)
  vg := evNC D G h Hd _ (trivP_memNC D G h Hd)
  a := 1 + p
  δ := p
  t_g := by
    rw [tV_evNC D G h hI Hd P _ _ not_ram_trivP]
    rfl
  t_vg := by
    rw [tV_evNC D G h hI Hd P _ _ not_ram_trivP]
    rfl
  d_g := by
    rw [dV_evNC D G h hI Hd P _ _ not_ram_trivP]
    change ((p : CoefC) * 1) • _ = _
    rw [mul_one]
  d_vg := by
    rw [dV_evNC D G h hI Hd P _ _ not_ram_trivP]
    change ((p : CoefC) * 1) • _ = _
    rw [mul_one]
  up_g := by
    change UpMNC D G h Hd _ = _
    rw [UpM_evNC, colU_trivP, sgl_evNC, map_one, one_smul, ← sub_smul, add_sub_cancel_right,
      one_smul]
  up_vg := by
    change UpMNC D G h Hd _ = _
    rw [UpM_evNC, colU_trivP, sgl_evNC, map_one, one_smul]

/-- Each old coordinate vector lies in the span of the old pairs (PROVED). -/
theorem ev_mem_spanNC (x : GDatum) (hx : x ∈ dataSetNC D G h Hd) (hio : ¬ p ∣ GDatum.cond x) :
    evNC D G h Hd x hx ∈ Submodule.span CoefC
      {w | ∃ Q : OldPair (ksplitLBNC D G h hI Hd hInt P), w = Q.g ∨ w = Q.vg} := by
  rcases classifyNC D G h hI Hd x hx with hr | ⟨hb, hc, hd⟩ | ⟨b, hb, hc, hd, he⟩ | hT
  · exact absurd hr.1 hio
  · by_cases hxt : ∃ t : TrivDatum, x = .inr (.inr t)
    · obtain ⟨t, rfl⟩ := hxt
      exact Submodule.subset_span ⟨pairTrivNC hInt P t hb hd, Or.inl rfl⟩
    · exact Submodule.subset_span ⟨pairBaseNC hInt P x hb hc hxt hd, Or.inl rfl⟩
  · subst he
    by_cases hbt : ∃ t : TrivDatum, b = .inr (.inr t)
    · obtain ⟨t, rfl⟩ := hbt
      have hdt : ¬ p ∣ t.t := hd
      have e : evNC D G h Hd _ hx = (p : CoefC) • (pairTrivNC hInt P t hb hdt).vg +
          (pairTrivPNC hInt P).g := by
        change _ = (p : CoefC) • ((p : CoefC)⁻¹ • (evNC D G h Hd _ (pmul_memNC D G h Hd _ hb
          not_ram_triv) - evNC D G h Hd _ (trivP_memNC D G h Hd))) + evNC D G h Hd _ (trivP_memNC D G h Hd)
        rw [smul_smul, mul_inv_cancel₀ p_coef_ne, one_smul, sub_add_cancel]
      rw [e]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨pairTrivNC hInt P t hb hdt, Or.inr rfl⟩)) (Submodule.subset_span ⟨pairTrivPNC hInt P, Or.inl rfl⟩)
    · exact Submodule.subset_span ⟨pairBaseNC hInt P b hb hc hbt hd, Or.inr rfl⟩
  · subst hT
    exact Submodule.subset_span ⟨pairTrivPNC hInt P, Or.inl rfl⟩

/-- **The old cubic on the singleton model** (PROVED). -/
theorem ksplitLB_oldNC : OldBlockCubic (ksplitLBNC D G h hI Hd hInt P) := by
  classical
  refine oldBlockCubic_of_pairs _ (fun v _ i hi => absurd (Set.mem_univ i) hi) ?_
  intro v hv
  have hsum : v = ∑ i : IdxNC D G h Hd, v i • evNC D G h Hd i.1 i.2 := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [evNC]
    · intro b _ hb
      simp [evNC, hb.symm]
    · intro hn
      exact absurd (Finset.mem_univ j) hn
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hio : p ∣ GDatum.cond i.1
  · have h0 : v i = 0 := hv i fun h' => h'.2 hio
    rw [h0, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (ev_mem_spanNC hInt P i.1 i.2 hio)

end Cubic

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit

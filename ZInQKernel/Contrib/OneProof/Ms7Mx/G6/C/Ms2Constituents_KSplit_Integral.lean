import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Integral
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_Det

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Integral` (generated): its declarations over the central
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
section Int

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSourceNC C hk S)
variable (h : ModularGaloisLeaves) (hI : CoefRingCompletions) {p : ℕ}
variable (Hd : HalfIntegralBlocksNC G D.m₂ p)
/-- The primes excluded from the diamond words. -/
def avoidINC : Finset ℕ := avoidMNC D G h hI Hd ∪ (2 * (4 * Hd.N) * p * D.m₂).primeFactors

/-- The nebentypus value of a coordinate. -/
def chiINC (i : IdxNC D G h Hd) (q : ℕ) : CoefC := (constituentOf h hI D.T₂ i.1).χ q

/-- The diamond word `⟨q₁⟩ ⋯ ⟨q_k⟩`. -/
def dwNC (L : List ℕ) : (IdxNC D G h Hd → CoefC) →ₗ[CoefC] (IdxNC D G h Hd → CoefC) :=
  scalarOp fun i => (L.map (chiINC D G h hI Hd i)).prod

/-- The vectors whose diamond translates by good primes have integral Fourier coefficients. -/
def MsetNC : Set (IdxNC D G h Hd → CoefC) :=
  {v | ∀ L : List ℕ, (∀ q ∈ L, q.Prime ∧ q ∉ avoidINC D G h hI Hd) → ∀ n,
    fourierMNC D G h hI Hd (dwNC D G h hI Hd L v) n ∈ intO}

theorem fourierM_zeroNC (v : IdxNC D G h Hd → CoefC) : fourierMNC D G h hI Hd v 0 = 0 := by
  simp only [fourierMNC, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  change v i * (constituentOf h hI D.T₂ i.1).e 0 = 0
  rw [(constituentOf_spec h hI D.T₂ i.1).1 0, GDatum.seq_zero, map_zero, mul_zero]

theorem dw_tVNC (L : List ℕ) (g : GalQ) (v : IdxNC D G h Hd → CoefC) :
    dwNC D G h hI Hd L (tV (rhoMNC D G h hI Hd) g v) = tV (rhoMNC D G h hI Hd) g (dwNC D G h hI Hd L v) := by
  funext i
  simp only [dwNC, scalarOp_apply, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.tV_apply]
  ring

theorem good_of_avoidINC [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hqa : q ∉ avoidINC D G h hI Hd) :
    D.T₂.Good q ∧ q ∉ avoidMNC D G h hI Hd ∧ q ≠ 2 ∧ q.Coprime (4 * Hd.N) ∧ ¬ q ∣ 4 * Hd.N * p := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hm0 : 2 * (4 * Hd.N) * p * D.m₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (mul_ne_zero (by norm_num) Hd.neN.ne)) hp0) D.m₂_pos.ne'
  have hnd : ¬ q ∣ 2 * (4 * Hd.N) * p * D.m₂ := fun hd =>
    hqa (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hq, hd, hm0⟩))
  have h1 : q.Coprime D.m₂ :=
    (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd => hnd (dvd_mul_of_dvd_right hd _)
  have h2 : q ∉ avoidMNC D G h hI Hd := fun hm => hqa (Finset.mem_union_left _ hm)
  have h3 : q ≠ 2 := by
    intro e
    apply hnd
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) _
  have h5 : ¬ q ∣ 4 * Hd.N * p := by
    intro hd
    apply hnd
    rw [show 2 * (4 * Hd.N) * p * D.m₂ = 2 * (4 * Hd.N * p) * D.m₂ by ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 2) _
  have h4 : q.Coprime (4 * Hd.N) :=
    (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd => h5 (dvd_mul_of_dvd_left hd p)
  exact ⟨⟨hq, h1⟩, h2, h3, h4, h5⟩

/-- The good Hecke formula on a diamond translate (PROVED). -/
theorem fourierM_dw_tV_frobNC [Fact p.Prime] (v : IdxNC D G h Hd → CoefC) (L : List ℕ) {q : ℕ} (hq : q.Prime)
    (hqa : q ∉ avoidINC D G h hI Hd) {g : GalQ} (hg : IsFrobAt g q) (n : ℕ) :
    fourierMNC D G h hI Hd (dwNC D G h hI Hd L (tV (rhoMNC D G h hI Hd) g v)) n =
      fourierMNC D G h hI Hd (dwNC D G h hI Hd L v) (q * n) +
        if q ∣ n then (q : CoefC) * fourierMNC D G h hI Hd (dwNC D G h hI Hd (q :: L) v) (n / q)
        else 0 := by
  obtain ⟨hgood, hqm, -⟩ := good_of_avoidINC D G h hI Hd hq hqa
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [fourierM_zeroNC]
  rw [dw_tVNC, fourierM_tVNC]
  simp only [fourierMNC, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier_apply]
  have key : ∀ i : IdxNC D G h Hd,
      (↑(rhoMNC D G h hI Hd i g) : Matrix (Fin 2) (Fin 2) CoefC).trace *
        dwNC D G h hI Hd L v i * expMNC D G h hI Hd i n =
      dwNC D G h hI Hd L v i * expMNC D G h hI Hd i (q * n) +
        if q ∣ n then (q : CoefC) * (dwNC D G h hI Hd (q :: L) v i * expMNC D G h hI Hd i (n / q))
        else 0 := by
    intro i
    have hql : q ∉ (constituentOf h hI D.T₂ i.1).level := fun hm =>
      hqm (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hm⟩)
    have e := (constituentOf h hI D.T₂ i.1).hecke q hgood hql g hg n hn.ne'
    change (↑((constituentOf h hI D.T₂ i.1).ρ g) : Matrix (Fin 2) (Fin 2) CoefC).trace *
        dwNC D G h hI Hd L v i * (constituentOf h hI D.T₂ i.1).e n = _
    rw [mul_comm _ (dwNC D G h hI Hd L v i), mul_assoc, e]
    simp only [dwNC, scalarOp_apply, List.map_cons, List.prod_cons, chiINC, expMNC]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib]
  split_ifs
  · rw [Finset.mul_sum]
  · simp

theorem dV_frobNC [Fact p.Prime] (v : IdxNC D G h Hd → CoefC) {q : ℕ} (hq : q.Prime)
    (hqa : q ∉ avoidINC D G h hI Hd) {g : GalQ} (hg : IsFrobAt g q) :
    dV (rhoMNC D G h hI Hd) g v = (q : CoefC) • dwNC D G h hI Hd [q] v := by
  obtain ⟨hgood, hqm, -⟩ := good_of_avoidINC D G h hI Hd hq hqa
  funext i
  have hql : q ∉ (constituentOf h hI D.T₂ i.1).level := fun hm =>
    hqm (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hm⟩)
  have e := (constituentOf h hI D.T₂ i.1).det q hgood hql g hg
  simp only [ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.dV_apply, Pi.smul_apply, smul_eq_mul, dwNC,
    scalarOp_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, chiINC]
  change (↑((constituentOf h hI D.T₂ i.1).ρ g) : Matrix (Fin 2) (Fin 2) CoefC).det * v i = _
  rw [e, mul_assoc]

theorem dw_consNC (L : List ℕ) (q : ℕ) (v : IdxNC D G h Hd → CoefC) :
    dwNC D G h hI Hd L (dwNC D G h hI Hd [q] v) = dwNC D G h hI Hd (q :: L) v := by
  funext i
  simp only [dwNC, scalarOp_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  ring

theorem tV_frob_memNC [Fact p.Prime] {v : IdxNC D G h Hd → CoefC} (hv : v ∈ MsetNC D G h hI Hd) {q : ℕ}
    (hq : q.Prime) (hqa : q ∉ avoidINC D G h hI Hd) {g : GalQ} (hg : IsFrobAt g q) :
    tV (rhoMNC D G h hI Hd) g v ∈ MsetNC D G h hI Hd := by
  intro L hL n
  rw [fourierM_dw_tV_frobNC D G h hI Hd v L hq hqa hg n]
  refine intO.add_mem (hv L hL _) ?_
  split_ifs
  · exact intO_mul (intO_natCast q) (hv (q :: L) (fun r hr => by
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨hq, hqa⟩
      · exact hL r hr) _)
  · exact intO.zero_mem

theorem dV_frob_memNC [Fact p.Prime] {v : IdxNC D G h Hd → CoefC} (hv : v ∈ MsetNC D G h hI Hd) {q : ℕ}
    (hq : q.Prime) (hqa : q ∉ avoidINC D G h hI Hd) {g : GalQ} (hg : IsFrobAt g q) :
    dV (rhoMNC D G h hI Hd) g v ∈ MsetNC D G h hI Hd := by
  intro L hL n
  rw [dV_frobNC D G h hI Hd v hq hqa hg, map_smul, dw_consNC, map_smul, Pi.smul_apply, smul_eq_mul]
  exact intO_mul (intO_natCast q) (hv (q :: L) (fun r hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨hq, hqa⟩
    · exact hL r hr) _)

theorem continuous_fourierM_dwNC (L : List ℕ) (n : ℕ) :
    Continuous fun v : IdxNC D G h Hd → CoefC => fourierMNC D G h hI Hd (dwNC D G h hI Hd L v) n := by
  simp only [fourierMNC, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier_apply, dwNC, scalarOp_apply]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.mul (continuous_apply i)).mul continuous_const

theorem isClosed_MsetNC : IsClosed (MsetNC D G h hI Hd) := by
  have : MsetNC D G h hI Hd = ⋂ L : List ℕ, ⋂ (_ : ∀ q ∈ L, q.Prime ∧ q ∉ avoidINC D G h hI Hd),
      ⋂ n : ℕ, (fun v => fourierMNC D G h hI Hd (dwNC D G h hI Hd L v) n) ⁻¹' (intO : Set CoefC) := by
    ext v
    simp only [MsetNC, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
  rw [this]
  exact isClosed_iInter fun L => isClosed_iInter fun _ => isClosed_iInter fun n =>
    isClosed_intO.preimage (continuous_fourierM_dwNC D G h hI Hd L n)

theorem dense_frob_avoidINC :
    Dense {g : GalQ | ∃ q, q.Prime ∧ q ∉ avoidINC D G h hI Hd ∧ IsFrobAt g q} :=
  (TraceLimits.dense_arithmeticFrobenius (avoidINC D G h hI Hd)).mono (by
    rintro g ⟨q, hq, ha, hf⟩
    exact ⟨q, hq, ha, (isFrobAt_iff_c10 hq).2 hf⟩)

theorem tV_memNC [Fact p.Prime] {v : IdxNC D G h Hd → CoefC} (hv : v ∈ MsetNC D G h hI Hd) (g : GalQ) :
    tV (rhoMNC D G h hI Hd) g v ∈ MsetNC D G h hI Hd := by
  have hc : Continuous fun g => tV (rhoMNC D G h hI Hd) g v := by
    refine continuous_pi fun i => ?_
    simp only [ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.tV_apply]
    exact (Continuous.matrix_trace (constituentOf h hI D.T₂ i.1).cont).mul continuous_const
  have hcl : IsClosed {g | tV (rhoMNC D G h hI Hd) g v ∈ MsetNC D G h hI Hd} :=
    (isClosed_MsetNC D G h hI Hd).preimage hc
  have hsub : {g : GalQ | ∃ q, q.Prime ∧ q ∉ avoidINC D G h hI Hd ∧ IsFrobAt g q} ⊆
      {g | tV (rhoMNC D G h hI Hd) g v ∈ MsetNC D G h hI Hd} := by
    rintro g ⟨q, hq, ha, hf⟩
    exact tV_frob_memNC D G h hI Hd hv hq ha hf
  have := closure_minimal hsub hcl
  rw [(dense_frob_avoidINC D G h hI Hd).closure_eq] at this
  exact this (Set.mem_univ g)

theorem dV_memNC [Fact p.Prime] {v : IdxNC D G h Hd → CoefC} (hv : v ∈ MsetNC D G h hI Hd) (g : GalQ) :
    dV (rhoMNC D G h hI Hd) g v ∈ MsetNC D G h hI Hd := by
  have hc : Continuous fun g => dV (rhoMNC D G h hI Hd) g v := by
    refine continuous_pi fun i => ?_
    simp only [ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.dV_apply]
    exact (Continuous.matrix_det (constituentOf h hI D.T₂ i.1).cont).mul continuous_const
  have hcl : IsClosed {g | dV (rhoMNC D G h hI Hd) g v ∈ MsetNC D G h hI Hd} :=
    (isClosed_MsetNC D G h hI Hd).preimage hc
  have hsub : {g : GalQ | ∃ q, q.Prime ∧ q ∉ avoidINC D G h hI Hd ∧ IsFrobAt g q} ⊆
      {g | dV (rhoMNC D G h hI Hd) g v ∈ MsetNC D G h hI Hd} := by
    rintro g ⟨q, hq, ha, hf⟩
    exact dV_frob_memNC D G h hI Hd hv hq ha hf
  have := closure_minimal hsub hcl
  rw [(dense_frob_avoidINC D G h hI Hd).closure_eq] at this
  exact this (Set.mem_univ g)

theorem prod_chiINC [Fact p.Prime] {M : ℕ} [NeZero M] (hM : M ∣ 4 * Hd.N)
    {χ : DirichletCharacter ℂ M}
    (x : ALLIndex M χ ⊕ EisKey M χ) (i : IdxNC D G h Hd)
    (hx : GDatum.forget x = i.1) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime ∧ q ∉ avoidINC D G h hI Hd) :
    (L.map (chiINC D G h hI Hd i)).prod = (L.map fun q : ℕ => ofC (χ (q : ZMod M))).prod := by
  congr 1
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨hqp, hqa⟩ := hL q hq
  obtain ⟨-, -, -, hqN', -⟩ := good_of_avoidINC D G h hI Hd hqp hqa
  have hqN : q.Coprime M := Nat.Coprime.coprime_dvd_right hM hqN'
  simp only [chiINC]
  rw [(constituentOf_spec h hI D.T₂ i.1).2.1 q hqp, ← hx, datumChar_forget x hqN]

theorem dw_vecOfNC [Fact p.Prime] {M : ℕ} [NeZero M] (hM : M ∣ 4 * Hd.N)
    {χ : DirichletCharacter ℂ M}
    (c : (ALLIndex M χ ⊕ EisKey M χ) →₀ ℂ) (L : List ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ q ∉ avoidINC D G h hI Hd) (i : IdxNC D G h Hd) :
    (L.map (chiINC D G h hI Hd i)).prod * vecOfNC D G h Hd c i =
      (L.map fun q : ℕ => ofC (χ (q : ZMod M))).prod * vecOfNC D G h Hd c i := by
  by_cases hz : gcoef c i.1 = 0
  · simp [vecOfNC, hz]
  · obtain ⟨x, -, hx⟩ := gcoef_ne_zero c hz
    rw [prod_chiINC D G h hI Hd hM x i hx L hL]

theorem fourierM_vecFNC (n : ℕ) :
    toC (fourierMNC D G h hI Hd (vecFNC D G h Hd) n) =
      thetaMul (Hp (evenCoeffNC G) (fun n => G.P.η n) D.m₂ p) n := by
  have hB := realize_of_decNC D G h hI Hd _ (mem_dataSet_BNC D G h Hd) _ (Bp_zeroNC G)
    (exists_wt2_decomposition h Hd.formB Hd.expB).choose_spec n
  have h1 := realize_of_decNC D G h hI Hd _ (mem_dataSet_OneNC D G h Hd) _ (unaryTheta_zero'NC G _ _)
    (exists_wt2_decomposition h Hd.formOne Hd.expOne).choose_spec n
  have hP := realize_of_decNC D G h hI Hd _ (mem_dataSet_PNC D G h Hd) _ (unaryTheta_zero'NC G _ _)
    (exists_wt2_decomposition h Hd.formP Hd.expP).choose_spec n
  unfold vecFNC
  simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  change toC (2 : CoefC)⁻¹ * (toC (fourierMNC D G h hI Hd (vecOfNC D G h Hd (decBNC D G h Hd)) n) -
    toC (b1NC G p) * toC (fourierMNC D G h hI Hd (vecOfNC D G h Hd (decOneNC D G h Hd)) n) -
    toC (bPNC G p) * toC (fourierMNC D G h hI Hd (vecOfNC D G h Hd (decPNC D G h Hd)) n)) = _
  have e2 : toC (2 : CoefC)⁻¹ = (2 : ℂ)⁻¹ := rfl
  have eb1 : toC (b1NC G p) = Bp (evenCoeffNC G) ((fun n : ℕ => G.P.η n) p) p 1 := rfl
  have ebP : toC (bPNC G p) = Bp (evenCoeffNC G) ((fun n : ℕ => G.P.η n) p) p p := rfl
  rw [hB, h1, hP, e2, eb1, ebP]
  change _ = thetaMul (fun n => (Bp (evenCoeffNC G) ((fun n : ℕ => G.P.η n) p) p n -
    Bp (evenCoeffNC G) ((fun n : ℕ => G.P.η n) p) p 1 * unaryTheta (fun n : ℕ => G.P.η n) D.m₂ 1 n -
    Bp (evenCoeffNC G) ((fun n : ℕ => G.P.η n) p) p p *
      unaryTheta (fun n : ℕ => G.P.η n) D.m₂ p n) / 2) n
  rw [thetaMul_linear]
  ring

theorem unaryTheta_memNC (M J n : ℕ) : unaryTheta (fun n : ℕ => G.P.η n) M J n ∈ coefO :=
  coefO.toSubring.sum_mem fun m _ =>
    coefO.mul_mem _ _ (hηO_of_sourceONC G m) (coefO_natCast m)

theorem sign_prodNC [Fact p.Prime] (L : List ℕ) (hL : ∀ q ∈ L, q.Prime ∧ q ∉ avoidINC D G h hI Hd) :
    (L.map fun q : ℕ => ofC (Hd.κ (q : ZMod (4 * Hd.N)))).prod = 1 ∨
      (L.map fun q : ℕ => ofC (Hd.κ (q : ZMod (4 * Hd.N)))).prod = -1 := by
  induction L with
  | nil => exact Or.inl rfl
  | cons q L ih =>
    have ih' := ih fun r hr => hL r (List.mem_cons_of_mem q hr)
    obtain ⟨hqp, hqa⟩ := hL q List.mem_cons_self
    obtain ⟨-, -, hq2, -, hqd⟩ := good_of_avoidINC D G h hI Hd hqp hqa
    have hk := Hd.κ_frob q hqp hq2 hqd
    have : Fact q.Prime := ⟨hqp⟩
    have hne : ((p : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => hqd (dvd_mul_of_dvd_right hd _)
    have hs : ofC (Hd.κ (q : ZMod (4 * Hd.N))) = 1 ∨ ofC (Hd.κ (q : ZMod (4 * Hd.N))) = -1 := by
      rw [hk]
      rcases legendreSym.eq_one_or_neg_one q hne with e | e
      · left; rw [e, Int.cast_one, map_one]
      · right; rw [e, Int.cast_neg, Int.cast_one, map_neg, map_one]
    rw [List.map_cons, List.prod_cons]
    rcases hs with e | e <;> rcases ih' with f | f <;> rw [e, f] <;> simp

/-- **The singleton form lies in `MsetNC`** (PROVED from the integrality of `H` and of `b₁`). -/
theorem vecF_memNC [Fact p.Prime]
    (hHp : ∀ n, Hp (evenCoeffNC G) (fun n => G.P.η n) D.m₂ p n ∈ coefO)
    (hb1 : Bp (evenCoeffNC G) ((fun n : ℕ => G.P.η n) p) p 1 ∈ coefO) :
    vecFNC D G h Hd ∈ MsetNC D G h hI Hd := by
  intro L hL n
  set lB : CoefC := (L.map fun q : ℕ => ofC (chiBNC D G Hd (q : ZMod (4 * Hd.N)))).prod with hlB
  set l1 : CoefC := (L.map fun q : ℕ => ofC (Hd.ψ₀ (q : ZMod (4 * Hd.N₁)))).prod with hl1
  set sg : CoefC := (L.map fun q : ℕ => ofC (Hd.κ (q : ZMod (4 * Hd.N)))).prod with hsg
  have hsplit : lB = l1 * sg := by
    rw [hlB, hl1, hsg, ← List.prod_map_mul]
    exact congrArg List.prod (List.map_congr_left fun q hq => by
      obtain ⟨hqp, hqa⟩ := hL q hq
      obtain ⟨-, -, -, hqN, -⟩ := good_of_avoidINC D G h hI Hd hqp hqa
      simp only [chiBNC, MulChar.coeToFun_mul, Pi.mul_apply, map_mul]
      rw [psi1_eqNC D G Hd hqN])
  have hdw : dwNC D G h hI Hd L (vecFNC D G h Hd) =
      lB • vecFNC D G h Hd + (2⁻¹ * b1NC G p * (lB - l1)) • vecOfNC D G h Hd (decOneNC D G h Hd) := by
    funext i
    have eB := dw_vecOfNC D G h hI Hd dvd_rfl (decBNC D G h Hd) L hL i
    have e1 := dw_vecOfNC D G h hI Hd Hd.hN₁ (decOneNC D G h Hd) L hL i
    have eP := dw_vecOfNC D G h hI Hd dvd_rfl (decPNC D G h Hd) L hL i
    simp only [dwNC, scalarOp_apply, vecFNC, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    rw [← hlB] at eB eP
    rw [← hl1] at e1
    linear_combination (2 : CoefC)⁻¹ * eB - (2⁻¹ * b1NC G p) * e1 - (2⁻¹ * bPNC G p) * eP
  rw [hdw, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hlBm : lB ∈ intO := intO_list_prod _ fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact intO_ofC (coefO_dirichlet _ _)
  have hl1m : l1 ∈ intO := intO_list_prod _ fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact intO_ofC (coefO_dirichlet _ _)
  have hF : fourierMNC D G h hI Hd (vecFNC D G h Hd) n ∈ intO :=
    mem_intO.2 (by rw [fourierM_vecFNC]; exact thetaMul_mem hHp n)
  have hT : fourierMNC D G h hI Hd (vecOfNC D G h Hd (decOneNC D G h Hd)) n ∈ intO := by
    refine mem_intO.2 ?_
    rw [realize_of_decNC D G h hI Hd _ (mem_dataSet_OneNC D G h Hd) _ (unaryTheta_zero'NC G _ _)
      (exists_wt2_decomposition h Hd.formOne Hd.expOne).choose_spec n]
    exact thetaMul_mem (unaryTheta_memNC G _ _) n
  have hc : 2⁻¹ * b1NC G p * (lB - l1) ∈ intO := by
    rw [hsplit]
    rcases sign_prodNC D G h hI Hd L hL with e | e <;> rw [← hsg] at e
    · rw [e, mul_one, sub_self, mul_zero]
      exact intO.zero_mem
    · rw [e]
      have : (2 : CoefC)⁻¹ * b1NC G p * (l1 * -1 - l1) = -(b1NC G p * l1) := by
        have h2 : (2 : CoefC) ≠ 0 := two_ne_zero (α := ℂ)
        field_simp
        ring
      rw [this]
      exact intO.neg_mem (intO_mul (intO_ofC hb1) hl1m)
  exact intO.add_mem (intO_mul hlBm hF) (intO_mul hc hT)

/-- **`TraceOrbitIntegralNC` from the integrality of `H` and `b₁`** (PROVED). -/
theorem traceOrbitIntegral_ofNC [Fact p.Prime]
    (hHp : ∀ n, Hp (evenCoeffNC G) (fun n => G.P.η n) D.m₂ p n ∈ coefO)
    (hb1 : Bp (evenCoeffNC G) ((fun n : ℕ => G.P.η n) p) p 1 ∈ coefO) :
    TraceOrbitIntegralNC D G h hI Hd := by
  have horb : ∀ v, Orbit (rhoMNC D G h hI Hd) (vecFNC D G h Hd) v → v ∈ MsetNC D G h hI Hd := by
    intro v hv
    induction hv with
    | base => exact vecF_memNC D G h hI Hd hHp hb1
    | trace g _ ih => exact tV_memNC D G h hI Hd ih g
    | det g _ ih => exact dV_memNC D G h hI Hd ih g
  intro v hv n
  have := horb v hv [] (fun q hq => absurd hq List.not_mem_nil) n
  have hid : dwNC D G h hI Hd [] v = v := by
    funext i
    simp [dwNC, scalarOp_apply]
  rw [hid] at this
  exact mem_intO.1 this

end Int

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit

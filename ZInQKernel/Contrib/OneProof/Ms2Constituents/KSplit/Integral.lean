import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Det

/-!
# Lane N4-KSPLIT: the integrality of the trace module

Manuscript `diophantine_zq.tex`, App F (tex 9655–9668) for `U = {p}`: "the translates remain
integral … Chebotarev and continuity make scalar trace and determinant operators limits of good
Hecke and diamond operations, so they preserve this module".

`traceOrbitIntegral_of` (PROVED) discharges `TraceOrbitIntegral` from the integrality of the
coefficients of `H_{p}` and of `b₁ = B[1]` (both PROVED at the seed level in `MsKSplit`:
`Hp_mem_of_source` and the ordinary lower bound). The argument follows the manuscript:

* `Mset`: the vectors all of whose diamond translates `⟨q₁⟩ ⋯ ⟨q_k⟩ v` (good primes `q_j`) have
  integral Fourier coefficients. It is closed in the coefficient topology.
* At a Frobenius element at a good prime, `t(Fr_q)` and `d(Fr_q) = q ⟨q⟩` preserve `Mset` (the
  good Hecke formula of every constituent and the Frobenius determinant).
* By continuity of the representations and Chebotarev density, every `t(g)` and `d(g)` preserves
  `Mset`.
* `F ∈ Mset`: on the three blocks the diamond `⟨Q⟩` acts by the block characters, so
  `⟨Q⟩ F = ψ_B(Q) F + ½ b₁ (ψ_B(Q) − ψ₁(Q)) θ Θ₁`, with `ψ_B / ψ₁ = κ` quadratic
  (tex 9655–9660), `H` integral, `b₁` integral and `θ Θ₁` integral.
-/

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

/-! ## The integral elements of `CoefC` -/

/-- `𝒪_coef` as an additive subgroup of `CoefC`. -/
def intO : AddSubgroup CoefC where
  carrier := {x | ‖toΩ x‖ ≤ 1}
  add_mem' {x y} hx hy := by
    change ‖toΩ (x + y)‖ ≤ 1
    rw [map_add]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hx hy)
  zero_mem' := by
    change ‖toΩ 0‖ ≤ 1
    rw [map_zero, norm_zero]
    exact zero_le_one
  neg_mem' {x} hx := by
    change ‖toΩ (-x)‖ ≤ 1
    rw [map_neg, norm_neg]
    exact hx

theorem mem_intO {x : CoefC} : x ∈ intO ↔ toC x ∈ coefO := mem_coefO.symm

theorem isClosed_intO : IsClosed (intO : Set CoefC) := by
  have h : (intO : Set CoefC) = toΩ ⁻¹' Metric.closedBall 0 1 := by
    ext x
    simp only [Set.mem_preimage, mem_closedBall_zero_iff]
    rfl
  rw [h]
  exact Metric.isClosed_closedBall.preimage continuous_toΩ

theorem intO_mul {x y : CoefC} (hx : x ∈ intO) (hy : y ∈ intO) : x * y ∈ intO := by
  rw [mem_intO] at *
  exact coefO.mul_mem _ _ hx hy

theorem intO_natCast (n : ℕ) : (n : CoefC) ∈ intO := by
  rw [mem_intO]
  exact coefO_natCast n

theorem intO_ofC {z : ℂ} (hz : z ∈ coefO) : ofC z ∈ intO := mem_intO.2 hz

theorem intO_sum {ι : Type*} (s : Finset ι) (f : ι → CoefC) (hf : ∀ i ∈ s, f i ∈ intO) :
    ∑ i ∈ s, f i ∈ intO :=
  AddSubgroup.sum_mem _ hf

theorem intO_list_prod (l : List CoefC) (hl : ∀ x ∈ l, x ∈ intO) : l.prod ∈ intO := by
  induction l with
  | nil => exact mem_intO.2 coefO.one_mem
  | cons a l ih =>
    rw [List.prod_cons]
    exact intO_mul (hl a List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

theorem thetaMul_mem {b : ℕ → ℂ} (hb : ∀ m, b m ∈ coefO) (n : ℕ) :
    thetaMul b n ∈ coefO := by
  unfold thetaMul
  refine coefO.add_mem _ _ (hb n) (coefO.mul_mem _ _ (coefO_natCast 2) ?_)
  exact coefO.toSubring.sum_mem fun j _ => hb _

section Int

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSource C hk S)
variable (h : ModularGaloisLeaves) (hI : CoefRingCompletions) {p : ℕ}
variable (Hd : HalfIntegralBlocks G D.m₂ p)

/-- The primes excluded from the diamond words. -/
def avoidI : Finset ℕ := avoidM D G h hI Hd ∪ (2 * (4 * Hd.N) * p * D.m₂).primeFactors

/-- The nebentypus value of a coordinate. -/
def chiI (i : Idx D G h Hd) (q : ℕ) : CoefC := (constituentOf h hI D.T₂ i.1).χ q

/-- The diamond word `⟨q₁⟩ ⋯ ⟨q_k⟩`. -/
def dw (L : List ℕ) : (Idx D G h Hd → CoefC) →ₗ[CoefC] (Idx D G h Hd → CoefC) :=
  scalarOp fun i => (L.map (chiI D G h hI Hd i)).prod

/-- The vectors whose diamond translates by good primes have integral Fourier coefficients. -/
def Mset : Set (Idx D G h Hd → CoefC) :=
  {v | ∀ L : List ℕ, (∀ q ∈ L, q.Prime ∧ q ∉ avoidI D G h hI Hd) → ∀ n,
    fourierM D G h hI Hd (dw D G h hI Hd L v) n ∈ intO}

theorem fourierM_zero (v : Idx D G h Hd → CoefC) : fourierM D G h hI Hd v 0 = 0 := by
  simp only [fourierM, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  change v i * (constituentOf h hI D.T₂ i.1).e 0 = 0
  rw [(constituentOf_spec h hI D.T₂ i.1).1 0, GDatum.seq_zero, map_zero, mul_zero]

theorem dw_tV (L : List ℕ) (g : GalQ) (v : Idx D G h Hd → CoefC) :
    dw D G h hI Hd L (tV (rhoM D G h hI Hd) g v) = tV (rhoM D G h hI Hd) g (dw D G h hI Hd L v) := by
  funext i
  simp only [dw, scalarOp_apply, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.tV_apply]
  ring

theorem dw_dV (L : List ℕ) (g : GalQ) (v : Idx D G h Hd → CoefC) :
    dw D G h hI Hd L (dV (rhoM D G h hI Hd) g v) = dV (rhoM D G h hI Hd) g (dw D G h hI Hd L v) := by
  funext i
  simp only [dw, scalarOp_apply, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.dV_apply]
  ring

theorem good_of_avoidI [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hqa : q ∉ avoidI D G h hI Hd) :
    D.T₂.Good q ∧ q ∉ avoidM D G h hI Hd ∧ q ≠ 2 ∧ q.Coprime (4 * Hd.N) ∧ ¬ q ∣ 4 * Hd.N * p := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hm0 : 2 * (4 * Hd.N) * p * D.m₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (mul_ne_zero (by norm_num) Hd.neN.ne)) hp0) D.m₂_pos.ne'
  have hnd : ¬ q ∣ 2 * (4 * Hd.N) * p * D.m₂ := fun hd =>
    hqa (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hq, hd, hm0⟩))
  have h1 : q.Coprime D.m₂ :=
    (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd => hnd (dvd_mul_of_dvd_right hd _)
  have h2 : q ∉ avoidM D G h hI Hd := fun hm => hqa (Finset.mem_union_left _ hm)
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
theorem fourierM_dw_tV_frob [Fact p.Prime] (v : Idx D G h Hd → CoefC) (L : List ℕ) {q : ℕ} (hq : q.Prime)
    (hqa : q ∉ avoidI D G h hI Hd) {g : GalQ} (hg : IsFrobAt g q) (n : ℕ) :
    fourierM D G h hI Hd (dw D G h hI Hd L (tV (rhoM D G h hI Hd) g v)) n =
      fourierM D G h hI Hd (dw D G h hI Hd L v) (q * n) +
        if q ∣ n then (q : CoefC) * fourierM D G h hI Hd (dw D G h hI Hd (q :: L) v) (n / q)
        else 0 := by
  obtain ⟨hgood, hqm, -⟩ := good_of_avoidI D G h hI Hd hq hqa
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [fourierM_zero]
  rw [dw_tV, fourierM_tV]
  simp only [fourierM, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier_apply]
  have key : ∀ i : Idx D G h Hd,
      (↑(rhoM D G h hI Hd i g) : Matrix (Fin 2) (Fin 2) CoefC).trace *
        dw D G h hI Hd L v i * expM D G h hI Hd i n =
      dw D G h hI Hd L v i * expM D G h hI Hd i (q * n) +
        if q ∣ n then (q : CoefC) * (dw D G h hI Hd (q :: L) v i * expM D G h hI Hd i (n / q))
        else 0 := by
    intro i
    have hql : q ∉ (constituentOf h hI D.T₂ i.1).level := fun hm =>
      hqm (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hm⟩)
    have e := (constituentOf h hI D.T₂ i.1).hecke q hgood hql g hg n hn.ne'
    change (↑((constituentOf h hI D.T₂ i.1).ρ g) : Matrix (Fin 2) (Fin 2) CoefC).trace *
        dw D G h hI Hd L v i * (constituentOf h hI D.T₂ i.1).e n = _
    rw [mul_comm _ (dw D G h hI Hd L v i), mul_assoc, e]
    simp only [dw, scalarOp_apply, List.map_cons, List.prod_cons, chiI, expM]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib]
  split_ifs
  · rw [Finset.mul_sum]
  · simp

theorem dV_frob [Fact p.Prime] (v : Idx D G h Hd → CoefC) {q : ℕ} (hq : q.Prime)
    (hqa : q ∉ avoidI D G h hI Hd) {g : GalQ} (hg : IsFrobAt g q) :
    dV (rhoM D G h hI Hd) g v = (q : CoefC) • dw D G h hI Hd [q] v := by
  obtain ⟨hgood, hqm, -⟩ := good_of_avoidI D G h hI Hd hq hqa
  funext i
  have hql : q ∉ (constituentOf h hI D.T₂ i.1).level := fun hm =>
    hqm (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hm⟩)
  have e := (constituentOf h hI D.T₂ i.1).det q hgood hql g hg
  simp only [ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.dV_apply, Pi.smul_apply, smul_eq_mul, dw,
    scalarOp_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, chiI]
  change (↑((constituentOf h hI D.T₂ i.1).ρ g) : Matrix (Fin 2) (Fin 2) CoefC).det * v i = _
  rw [e, mul_assoc]

theorem dw_cons (L : List ℕ) (q : ℕ) (v : Idx D G h Hd → CoefC) :
    dw D G h hI Hd L (dw D G h hI Hd [q] v) = dw D G h hI Hd (q :: L) v := by
  funext i
  simp only [dw, scalarOp_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  ring

theorem tV_frob_mem [Fact p.Prime] {v : Idx D G h Hd → CoefC} (hv : v ∈ Mset D G h hI Hd) {q : ℕ}
    (hq : q.Prime) (hqa : q ∉ avoidI D G h hI Hd) {g : GalQ} (hg : IsFrobAt g q) :
    tV (rhoM D G h hI Hd) g v ∈ Mset D G h hI Hd := by
  intro L hL n
  rw [fourierM_dw_tV_frob D G h hI Hd v L hq hqa hg n]
  refine intO.add_mem (hv L hL _) ?_
  split_ifs
  · exact intO_mul (intO_natCast q) (hv (q :: L) (fun r hr => by
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨hq, hqa⟩
      · exact hL r hr) _)
  · exact intO.zero_mem

theorem dV_frob_mem [Fact p.Prime] {v : Idx D G h Hd → CoefC} (hv : v ∈ Mset D G h hI Hd) {q : ℕ}
    (hq : q.Prime) (hqa : q ∉ avoidI D G h hI Hd) {g : GalQ} (hg : IsFrobAt g q) :
    dV (rhoM D G h hI Hd) g v ∈ Mset D G h hI Hd := by
  intro L hL n
  rw [dV_frob D G h hI Hd v hq hqa hg, map_smul, dw_cons, map_smul, Pi.smul_apply, smul_eq_mul]
  exact intO_mul (intO_natCast q) (hv (q :: L) (fun r hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨hq, hqa⟩
    · exact hL r hr) _)

theorem continuous_fourierM_dw (L : List ℕ) (n : ℕ) :
    Continuous fun v : Idx D G h Hd → CoefC => fourierM D G h hI Hd (dw D G h hI Hd L v) n := by
  simp only [fourierM, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier_apply, dw, scalarOp_apply]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.mul (continuous_apply i)).mul continuous_const

theorem isClosed_Mset : IsClosed (Mset D G h hI Hd) := by
  have : Mset D G h hI Hd = ⋂ L : List ℕ, ⋂ (_ : ∀ q ∈ L, q.Prime ∧ q ∉ avoidI D G h hI Hd),
      ⋂ n : ℕ, (fun v => fourierM D G h hI Hd (dw D G h hI Hd L v) n) ⁻¹' (intO : Set CoefC) := by
    ext v
    simp only [Mset, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
  rw [this]
  exact isClosed_iInter fun L => isClosed_iInter fun _ => isClosed_iInter fun n =>
    isClosed_intO.preimage (continuous_fourierM_dw D G h hI Hd L n)

theorem dense_frob_avoidI :
    Dense {g : GalQ | ∃ q, q.Prime ∧ q ∉ avoidI D G h hI Hd ∧ IsFrobAt g q} :=
  (TraceLimits.dense_arithmeticFrobenius (avoidI D G h hI Hd)).mono (by
    rintro g ⟨q, hq, ha, hf⟩
    exact ⟨q, hq, ha, (isFrobAt_iff_c10 hq).2 hf⟩)

theorem tV_mem [Fact p.Prime] {v : Idx D G h Hd → CoefC} (hv : v ∈ Mset D G h hI Hd) (g : GalQ) :
    tV (rhoM D G h hI Hd) g v ∈ Mset D G h hI Hd := by
  have hc : Continuous fun g => tV (rhoM D G h hI Hd) g v := by
    refine continuous_pi fun i => ?_
    simp only [ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.tV_apply]
    exact (Continuous.matrix_trace (constituentOf h hI D.T₂ i.1).cont).mul continuous_const
  have hcl : IsClosed {g | tV (rhoM D G h hI Hd) g v ∈ Mset D G h hI Hd} :=
    (isClosed_Mset D G h hI Hd).preimage hc
  have hsub : {g : GalQ | ∃ q, q.Prime ∧ q ∉ avoidI D G h hI Hd ∧ IsFrobAt g q} ⊆
      {g | tV (rhoM D G h hI Hd) g v ∈ Mset D G h hI Hd} := by
    rintro g ⟨q, hq, ha, hf⟩
    exact tV_frob_mem D G h hI Hd hv hq ha hf
  have := closure_minimal hsub hcl
  rw [(dense_frob_avoidI D G h hI Hd).closure_eq] at this
  exact this (Set.mem_univ g)

theorem dV_mem [Fact p.Prime] {v : Idx D G h Hd → CoefC} (hv : v ∈ Mset D G h hI Hd) (g : GalQ) :
    dV (rhoM D G h hI Hd) g v ∈ Mset D G h hI Hd := by
  have hc : Continuous fun g => dV (rhoM D G h hI Hd) g v := by
    refine continuous_pi fun i => ?_
    simp only [ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.dV_apply]
    exact (Continuous.matrix_det (constituentOf h hI D.T₂ i.1).cont).mul continuous_const
  have hcl : IsClosed {g | dV (rhoM D G h hI Hd) g v ∈ Mset D G h hI Hd} :=
    (isClosed_Mset D G h hI Hd).preimage hc
  have hsub : {g : GalQ | ∃ q, q.Prime ∧ q ∉ avoidI D G h hI Hd ∧ IsFrobAt g q} ⊆
      {g | dV (rhoM D G h hI Hd) g v ∈ Mset D G h hI Hd} := by
    rintro g ⟨q, hq, ha, hf⟩
    exact dV_frob_mem D G h hI Hd hv hq ha hf
  have := closure_minimal hsub hcl
  rw [(dense_frob_avoidI D G h hI Hd).closure_eq] at this
  exact this (Set.mem_univ g)

/-! ## The singleton form lies in `Mset` -/

theorem gcoef_ne_zero {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (c : (ALLIndex M χ ⊕ EisKey M χ) →₀ ℂ) {k : GDatum} (hk : gcoef c k ≠ 0) :
    ∃ x ∈ c.support, GDatum.forget x = k := by
  classical
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  by_contra hcon
  push Not at hcon
  exact hne (by simp [hcon x hx])

theorem prod_chiI [Fact p.Prime] {M : ℕ} [NeZero M] (hM : M ∣ 4 * Hd.N)
    {χ : DirichletCharacter ℂ M}
    (x : ALLIndex M χ ⊕ EisKey M χ) (i : Idx D G h Hd)
    (hx : GDatum.forget x = i.1) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime ∧ q ∉ avoidI D G h hI Hd) :
    (L.map (chiI D G h hI Hd i)).prod = (L.map fun q : ℕ => ofC (χ (q : ZMod M))).prod := by
  congr 1
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨hqp, hqa⟩ := hL q hq
  obtain ⟨-, -, -, hqN', -⟩ := good_of_avoidI D G h hI Hd hqp hqa
  have hqN : q.Coprime M := Nat.Coprime.coprime_dvd_right hM hqN'
  simp only [chiI]
  rw [(constituentOf_spec h hI D.T₂ i.1).2.1 q hqp, ← hx, datumChar_forget x hqN]

theorem dw_vecOf [Fact p.Prime] {M : ℕ} [NeZero M] (hM : M ∣ 4 * Hd.N)
    {χ : DirichletCharacter ℂ M}
    (c : (ALLIndex M χ ⊕ EisKey M χ) →₀ ℂ) (L : List ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ q ∉ avoidI D G h hI Hd) (i : Idx D G h Hd) :
    (L.map (chiI D G h hI Hd i)).prod * vecOf D G h Hd c i =
      (L.map fun q : ℕ => ofC (χ (q : ZMod M))).prod * vecOf D G h Hd c i := by
  by_cases hz : gcoef c i.1 = 0
  · simp [vecOf, hz]
  · obtain ⟨x, -, hx⟩ := gcoef_ne_zero c hz
    rw [prod_chiI D G h hI Hd hM x i hx L hL]

theorem fourierM_vecF (n : ℕ) :
    toC (fourierM D G h hI Hd (vecF D G h Hd) n) =
      thetaMul (Hp (evenCoeff G) (fun n => G.P.η n) D.m₂ p) n := by
  have hB := realize_of_dec D G h hI Hd _ (mem_dataSet_B D G h Hd) _ (Bp_zero G)
    (exists_wt2_decomposition h Hd.formB Hd.expB).choose_spec n
  have h1 := realize_of_dec D G h hI Hd _ (mem_dataSet_One D G h Hd) _ (unaryTheta_zero' G _ _)
    (exists_wt2_decomposition h Hd.formOne Hd.expOne).choose_spec n
  have hP := realize_of_dec D G h hI Hd _ (mem_dataSet_P D G h Hd) _ (unaryTheta_zero' G _ _)
    (exists_wt2_decomposition h Hd.formP Hd.expP).choose_spec n
  unfold vecF
  simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  change toC (2 : CoefC)⁻¹ * (toC (fourierM D G h hI Hd (vecOf D G h Hd (decB D G h Hd)) n) -
    toC (b1 G p) * toC (fourierM D G h hI Hd (vecOf D G h Hd (decOne D G h Hd)) n) -
    toC (bP G p) * toC (fourierM D G h hI Hd (vecOf D G h Hd (decP D G h Hd)) n)) = _
  have e2 : toC (2 : CoefC)⁻¹ = (2 : ℂ)⁻¹ := rfl
  have eb1 : toC (b1 G p) = Bp (evenCoeff G) ((fun n : ℕ => G.P.η n) p) p 1 := rfl
  have ebP : toC (bP G p) = Bp (evenCoeff G) ((fun n : ℕ => G.P.η n) p) p p := rfl
  rw [hB, h1, hP, e2, eb1, ebP]
  change _ = thetaMul (fun n => (Bp (evenCoeff G) ((fun n : ℕ => G.P.η n) p) p n -
    Bp (evenCoeff G) ((fun n : ℕ => G.P.η n) p) p 1 * unaryTheta (fun n : ℕ => G.P.η n) D.m₂ 1 n -
    Bp (evenCoeff G) ((fun n : ℕ => G.P.η n) p) p p *
      unaryTheta (fun n : ℕ => G.P.η n) D.m₂ p n) / 2) n
  rw [thetaMul_linear]
  ring

theorem unaryTheta_mem (M J n : ℕ) : unaryTheta (fun n : ℕ => G.P.η n) M J n ∈ coefO :=
  coefO.toSubring.sum_mem fun m _ =>
    coefO.mul_mem _ _ (hηO_of_sourceO G m) (coefO_natCast m)

theorem sign_prod [Fact p.Prime] (L : List ℕ) (hL : ∀ q ∈ L, q.Prime ∧ q ∉ avoidI D G h hI Hd) :
    (L.map fun q : ℕ => ofC (Hd.κ (q : ZMod (4 * Hd.N)))).prod = 1 ∨
      (L.map fun q : ℕ => ofC (Hd.κ (q : ZMod (4 * Hd.N)))).prod = -1 := by
  induction L with
  | nil => exact Or.inl rfl
  | cons q L ih =>
    have ih' := ih fun r hr => hL r (List.mem_cons_of_mem q hr)
    obtain ⟨hqp, hqa⟩ := hL q List.mem_cons_self
    obtain ⟨-, -, hq2, -, hqd⟩ := good_of_avoidI D G h hI Hd hqp hqa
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

/-- **The singleton form lies in `Mset`** (PROVED from the integrality of `H` and of `b₁`). -/
theorem vecF_mem [Fact p.Prime]
    (hHp : ∀ n, Hp (evenCoeff G) (fun n => G.P.η n) D.m₂ p n ∈ coefO)
    (hb1 : Bp (evenCoeff G) ((fun n : ℕ => G.P.η n) p) p 1 ∈ coefO) :
    vecF D G h Hd ∈ Mset D G h hI Hd := by
  intro L hL n
  set lB : CoefC := (L.map fun q : ℕ => ofC (chiB D G Hd (q : ZMod (4 * Hd.N)))).prod with hlB
  set l1 : CoefC := (L.map fun q : ℕ => ofC (Hd.ψ₀ (q : ZMod (4 * Hd.N₁)))).prod with hl1
  set sg : CoefC := (L.map fun q : ℕ => ofC (Hd.κ (q : ZMod (4 * Hd.N)))).prod with hsg
  have hsplit : lB = l1 * sg := by
    rw [hlB, hl1, hsg, ← List.prod_map_mul]
    exact congrArg List.prod (List.map_congr_left fun q hq => by
      obtain ⟨hqp, hqa⟩ := hL q hq
      obtain ⟨-, -, -, hqN, -⟩ := good_of_avoidI D G h hI Hd hqp hqa
      simp only [chiB, MulChar.coeToFun_mul, Pi.mul_apply, map_mul]
      rw [psi1_eq D G Hd hqN])
  have hdw : dw D G h hI Hd L (vecF D G h Hd) =
      lB • vecF D G h Hd + (2⁻¹ * b1 G p * (lB - l1)) • vecOf D G h Hd (decOne D G h Hd) := by
    funext i
    have eB := dw_vecOf D G h hI Hd dvd_rfl (decB D G h Hd) L hL i
    have e1 := dw_vecOf D G h hI Hd Hd.hN₁ (decOne D G h Hd) L hL i
    have eP := dw_vecOf D G h hI Hd dvd_rfl (decP D G h Hd) L hL i
    simp only [dw, scalarOp_apply, vecF, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    rw [← hlB] at eB eP
    rw [← hl1] at e1
    linear_combination (2 : CoefC)⁻¹ * eB - (2⁻¹ * b1 G p) * e1 - (2⁻¹ * bP G p) * eP
  rw [hdw, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hlBm : lB ∈ intO := intO_list_prod _ fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact intO_ofC (coefO_dirichlet _ _)
  have hl1m : l1 ∈ intO := intO_list_prod _ fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact intO_ofC (coefO_dirichlet _ _)
  have hF : fourierM D G h hI Hd (vecF D G h Hd) n ∈ intO :=
    mem_intO.2 (by rw [fourierM_vecF]; exact thetaMul_mem hHp n)
  have hT : fourierM D G h hI Hd (vecOf D G h Hd (decOne D G h Hd)) n ∈ intO := by
    refine mem_intO.2 ?_
    rw [realize_of_dec D G h hI Hd _ (mem_dataSet_One D G h Hd) _ (unaryTheta_zero' G _ _)
      (exists_wt2_decomposition h Hd.formOne Hd.expOne).choose_spec n]
    exact thetaMul_mem (unaryTheta_mem G _ _) n
  have hc : 2⁻¹ * b1 G p * (lB - l1) ∈ intO := by
    rw [hsplit]
    rcases sign_prod D G h hI Hd L hL with e | e <;> rw [← hsg] at e
    · rw [e, mul_one, sub_self, mul_zero]
      exact intO.zero_mem
    · rw [e]
      have : (2 : CoefC)⁻¹ * b1 G p * (l1 * -1 - l1) = -(b1 G p * l1) := by
        have h2 : (2 : CoefC) ≠ 0 := two_ne_zero (α := ℂ)
        field_simp
        ring
      rw [this]
      exact intO.neg_mem (intO_mul (intO_ofC hb1) hl1m)
  exact intO.add_mem (intO_mul hlBm hF) (intO_mul hc hT)

/-- **`TraceOrbitIntegral` from the integrality of `H` and `b₁`** (PROVED). -/
theorem traceOrbitIntegral_of [Fact p.Prime]
    (hHp : ∀ n, Hp (evenCoeff G) (fun n => G.P.η n) D.m₂ p n ∈ coefO)
    (hb1 : Bp (evenCoeff G) ((fun n : ℕ => G.P.η n) p) p 1 ∈ coefO) :
    TraceOrbitIntegral D G h hI Hd := by
  have horb : ∀ v, Orbit (rhoM D G h hI Hd) (vecF D G h Hd) v → v ∈ Mset D G h hI Hd := by
    intro v hv
    induction hv with
    | base => exact vecF_mem D G h hI Hd hHp hb1
    | trace g _ ih => exact tV_mem D G h hI Hd ih g
    | det g _ ih => exact dV_mem D G h hI Hd ih g
  intro v hv n
  have := horb v hv [] (fun q hq => absurd hq List.not_mem_nil) n
  have hid : dw D G h hI Hd [] v = v := by
    funext i
    simp [dw, scalarOp_apply]
  rw [hid] at this
  exact mem_intO.1 this

end Int

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit

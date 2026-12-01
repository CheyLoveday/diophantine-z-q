import ZInQKernel.Contrib.OneProof.MsHeegnerStages.Fibre0
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate19Pin

/-!
# The fibre `t = 0` of the genuine stage chains and of their inner limit

Manuscript `diophantine_zq.tex`, (4.5) "in the fibre `t = 0`" (tex 3912–3921), with the lifted
stage matrix data of Lemma `ex:limits-inner-limit` (tex 4385–4451) and the specialization of the
retained data (tex 4341–4369, 4444–4448).

The package matrices `stageMatsOn` are entrywise chosen lifts to `Λ` of the stage data over
`A_s`; at a retained stage `s ∈ G`:

* **`stageMatsOn_map`**: they reduce by `stageMk s` to the matrix data of the chain;
  `stageMatsOn_d0`, `stageMatsOn_zP0`: to the model matrix of `C_∅` and the model coordinates of
  its class;
* **`stageMatsOn_fibre0_d0`**, **`stageMatsOn_fibre0_class`**: the fibre `t = 0` of the state of
  `C_∅` (`CMState.fibre0`) has model matrix and class coordinates the constant coefficients of the
  lifts, reduced modulo `2^s`;
* the same for the genuine stage chains on the staged presentation, `StageChainsS.*`;
* **`ulimVec_constantCoeff_zP0`**, **`ulimMat_constantCoeff_d0`**: the inner limit of the constant
  coefficients is the constant coefficient of the inner limit (lane RC30's `ulim_constantCoeff`);
  **`fibre0_limit_spec_zP0`**, `fibre0_limit_spec_d0`: at every precision `k`, for `U`-many stages,
  the `t = 0` stage data agree with the `t = 0` specialization of the limit modulo `2^k`;
* `StageChainsS.fibre0_class_limit`: the fibre-`t = 0` class coordinates of the genuine chains at
  `U`-many stages, and their agreement with the limit at every precision.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsHeegnerStages

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (stageIdeal ulim ulimVec ulimMat ulimVec_apply ulimMat_apply
  SplitInclusion MilneADT_I_2_8 eventually_sub_ulim_mem stageIdeal_isOpen)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage constantCoeff_mem_twoAdicStage
  ulim_constantCoeff)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open scoped PowerSeries.WithPiTopology

/-! ### The package matrices at a retained stage -/

section StagesOn

variable {ι : Type} [DecidableEq ι] {Cx : ∀ s, Finset ι → GCx (StageRing s)}
  {Ex : ∀ s (T : Finset ι) (p : ι), SplitInclusion (Cx s T) (Cx s (insert p T))}
  {m0 m1 m2 : ℕ} {pidx : ℕ → ι} {n : ℕ} (G : Set ℕ)
  (cd : ∀ s, s ∈ G → CMChainData (Cx s) (Ex s) m0 m1 m2 pidx n)
  (bw : ∀ s i, (Cx s (insert (pidx i) (chainT pidx i))).X 0)
  (μ : ∀ s i, (Cx s (chainT pidx i)).X 3 →ₗ[StageRing s] StageRing s)

/-- **The package matrices reduce to the matrix data of the chain** at a retained stage
(tex 4385–4451). Kind: PROVED. -/
theorem stageMatsOn_map {s : ℕ} (h : s ∈ G) :
    (stageMatsOn G cd bw μ s).map (stageMk s) = (cd s h).toChainMat (bw s) (μ s) := by
  unfold stageMatsOn
  rw [dite_eq_left h]
  exact ChainMat.liftAlong_map _ _ _

/-- **The model matrix of `C_∅`**: `stageMk s ((mats s).d0 a b) = st0.d0 a b` (tex 4385–4451).
Kind: PROVED. -/
theorem stageMatsOn_d0 {s : ℕ} (h : s ∈ G) :
    (stageMatsOn G cd bw μ s).d0.map (stageMk s) = (cd s h).st0.d0 :=
  congrArg ChainMat.d0 (stageMatsOn_map G cd bw μ h)

/-- Entrywise form of `stageMatsOn_d0`. Kind: PROVED. -/
theorem stageMk_stageMatsOn_d0 {s : ℕ} (h : s ∈ G) (a b) :
    stageMk s ((stageMatsOn G cd bw μ s).d0 a b) = (cd s h).st0.d0 a b :=
  congrFun (congrFun (stageMatsOn_d0 G cd bw μ h) a) b

/-- **The model coordinates of the class of `C_∅`**: `stageMk s ∘ (mats s).zP0 = p(z)`
(tex 4153, 4385–4451). Kind: PROVED. -/
theorem stageMatsOn_zP0 {s : ℕ} (h : s ∈ G) :
    stageMk s ∘ (stageMatsOn G cd bw μ s).zP0 = (cd s h).st0.R.p.f 1 1 rfl (cd s h).st0.z :=
  congrArg ChainMat.zP0 (stageMatsOn_map G cd bw μ h)

/-- **The fibre `t = 0` of the model matrix of `C_∅`** (tex 3912–3916, 4385–4451): the constant
coefficients of the lifts, modulo `2^s`. Kind: PROVED. -/
theorem stageMatsOn_fibre0_d0 {s : ℕ} (h : s ∈ G) :
    (CMState.fibre0 (cd s h).st0).d0 = (stageMatsOn G cd bw μ s).d0.map (fib0Λ s) := by
  rw [CMState.fibre0_d0, ← stageMatsOn_d0 G cd bw μ h, Matrix.map_map, ← RingHom.coe_comp,
    fib0_comp_stageMk]

/-- Entrywise form: `(st0.fibre0).d0 a b = mk (constantCoeff ((mats s).d0 a b))`. Kind: PROVED. -/
theorem stageMatsOn_fibre0_d0_apply {s : ℕ} (h : s ∈ G) (a b) :
    (CMState.fibre0 (cd s h).st0).d0 a b = Ideal.Quotient.mk (twoAdicStage s)
      (PowerSeries.constantCoeff ((stageMatsOn G cd bw μ s).d0 a b)) := by
  rw [stageMatsOn_fibre0_d0 G cd bw μ h]
  rfl

/-- **The fibre `t = 0` of the class of `C_∅` in model coordinates** (tex 3912–3916, 4153,
4385–4451): `p(z ⊗ 1) = mk ∘ constantCoeff ∘ (mats s).zP0`. Kind: PROVED. -/
theorem stageMatsOn_fibre0_class {s : ℕ} (h : s ∈ G) :
    (CMState.fibre0 (cd s h).st0).R.p.f 1 1 rfl (CMState.fibre0 (cd s h).st0).z =
      (fun a => Ideal.Quotient.mk (twoAdicStage s)
        (PowerSeries.constantCoeff ((stageMatsOn G cd bw μ s).zP0 a)) :
        cD1 m0 m1 0 → ℤ_[2] ⧸ twoAdicStage s) := by
  rw [CMState.fibre0_p_z, ← stageMatsOn_zP0 G cd bw μ h]
  funext a
  exact fib0_stageMk s _

end StagesOn

/-! ### The inner limit and `t = 0` -/

section Limit

variable {m0 m1 m2 : ℕ}

/-- **The inner limit of the `t = 0` classes is the `t = 0` class of the inner limit**
(tex 3912–3916, 4444–4448; lane RC30's `ulim_constantCoeff`). Kind: PROVED. -/
theorem ulimVec_constantCoeff_zP0 (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ) :
    ulimVec U (fun s => PowerSeries.constantCoeff ∘ (c s).zP0) =
      PowerSeries.constantCoeff ∘ (limitChain c U).zP0 :=
  funext fun a => ulim_constantCoeff U (fun s => (c s).zP0 a)

/-- **The inner limit of the `t = 0` model matrices is the `t = 0` model matrix of the inner
limit** (tex 3912–3916, 4444–4448). Kind: PROVED. -/
theorem ulimMat_constantCoeff_d0 (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ) :
    ulimMat U (fun s => (c s).d0.map PowerSeries.constantCoeff) =
      (limitChain c U).d0.map PowerSeries.constantCoeff := by
  refine Matrix.ext fun a b => ?_
  exact ulim_constantCoeff U (fun s => (c s).d0 a b)

/-- **At every precision `k`, the `t = 0` stage classes are the `t = 0` class of the limit modulo
`2^k`, for `U`-many stages** (tex 3912–3916, 4446). Kind: PROVED. -/
theorem fibre0_limit_spec_zP0 (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ) (k : ℕ) (a) :
    ∀ᶠ s in (U : Filter ℕ), PowerSeries.constantCoeff ((c s).zP0 a) -
      PowerSeries.constantCoeff ((limitChain c U).zP0 a) ∈ twoAdicStage k :=
  (limit_spec_zP c U k 0 a).mono fun _ hs => by
    rw [← map_sub]
    exact constantCoeff_mem_twoAdicStage hs

/-- The same for the model matrix of `C_∅` (tex 3912–3916, 4446). Kind: PROVED. -/
theorem fibre0_limit_spec_d0 (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ) (k : ℕ) (a b) :
    ∀ᶠ s in (U : Filter ℕ), PowerSeries.constantCoeff ((c s).d0 a b) -
      PowerSeries.constantCoeff ((limitChain c U).d0 a b) ∈ twoAdicStage k :=
  (eventually_sub_ulim_mem (stageIdeal_isOpen k) U (fun s => (c s).d0 a b)).mono fun _ hs => by
    rw [← map_sub]
    exact constantCoeff_mem_twoAdicStage hs

/-- **Determinants of retained matrices commute with `t ↦ 0`** (tex 4341–4369: the determinant
data of the retained models specialize by the ring map): `det (fib0Λ(M)) = mk (constantCoeff
(det M))`. Kind: PROVED. -/
theorem fib0Λ_det {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (M : Matrix ι ι LamI) :
    (M.map (fib0Λ s)).det =
      Ideal.Quotient.mk (twoAdicStage s) (PowerSeries.constantCoeff M.det) :=
  (RingHom.map_det (fib0Λ s) M).symm

end Limit

/-! ### The genuine stage chains on the staged presentation -/

section Genuine

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Central ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}

/-- **The package matrices of the genuine stage chains reduce to the chain's matrix data**
(tex 4385–4451). Kind: PROVED. -/
theorem StageChainsS.mats_map (Q : StageChainsS P h28 hI hInj G HC) {s : ℕ} (h : s ∈ G) :
    (Q.mats s).map (stageMk s) =
      ((Q.gs s h).toChainM h28 hI hInj).toChainMat (Q.bw s) (Q.μ s) :=
  stageMatsOn_map (Cx := stagedCx P) (Ex := stagedSw P) G
    (fun s h => (Q.gs s h).toChainM h28 hI hInj) Q.bw Q.μ h

/-- **`stageMk s ((mats s).d0 a b) = st0.d0 a b`** for the genuine chains (tex 4385–4451).
Kind: PROVED. -/
theorem StageChainsS.stageMk_d0 (Q : StageChainsS P h28 hI hInj G HC) {s : ℕ} (h : s ∈ G) (a b) :
    stageMk s ((Q.mats s).d0 a b) = (Q.gs s h).st0.d0 a b :=
  congrFun (congrFun (congrArg ChainMat.d0 (StageChainsS.mats_map Q h)) a) b

/-- **`stageMk s ∘ (mats s).zP0` is the model coordinate vector of `st0.z`** for the genuine
chains (tex 4153, 4385–4451). Kind: PROVED. -/
theorem StageChainsS.stageMk_zP0 (Q : StageChainsS P h28 hI hInj G HC) {s : ℕ} (h : s ∈ G) :
    stageMk s ∘ (Q.mats s).zP0 = (Q.gs s h).st0.R.p.f 1 1 rfl (Q.gs s h).st0.z :=
  congrArg ChainMat.zP0 (StageChainsS.mats_map Q h)

/-- **The fibre `t = 0` of the model matrix of `C_∅` of the genuine chains** (tex 3912–3916):
`(st0.fibre0).d0 a b = mk (constantCoeff ((mats s).d0 a b))`. Kind: PROVED. -/
theorem StageChainsS.fibre0_d0 (Q : StageChainsS P h28 hI hInj G HC) {s : ℕ} (h : s ∈ G) (a b) :
    (CMState.fibre0 (Q.gs s h).st0).d0 a b =
      Ideal.Quotient.mk (twoAdicStage s) (PowerSeries.constantCoeff ((Q.mats s).d0 a b)) := by
  rw [CMState.fibre0_d0, Matrix.map_apply, ← StageChainsS.stageMk_d0 Q h a b, fib0_stageMk]

/-- **The fibre `t = 0` of the class of `C_∅` of the genuine chains in model coordinates**
(tex 3912–3916, 4153): `p(z ⊗ 1) = mk ∘ constantCoeff ∘ (mats s).zP0`. Kind: PROVED. -/
theorem StageChainsS.fibre0_class (Q : StageChainsS P h28 hI hInj G HC) {s : ℕ} (h : s ∈ G) :
    (CMState.fibre0 (Q.gs s h).st0).R.p.f 1 1 rfl (CMState.fibre0 (Q.gs s h).st0).z =
      (fun a => Ideal.Quotient.mk (twoAdicStage s)
        (PowerSeries.constantCoeff ((Q.mats s).zP0 a)) :
        cD1 Q.m0 Q.m1 0 → ℤ_[2] ⧸ twoAdicStage s) := by
  rw [CMState.fibre0_p_z, ← StageChainsS.stageMk_zP0 Q h]
  funext a
  exact fib0_stageMk s _

/-- **The inner limit of the `t = 0` classes of the genuine chains** (tex 3912–3916, 4444–4448).
Kind: PROVED. -/
theorem StageChainsS.ulimVec_constantCoeff_zP0 (Q : StageChainsS P h28 hI hInj G HC)
    (U : Ultrafilter ℕ) :
    ulimVec U (fun s => PowerSeries.constantCoeff ∘ (Q.mats s).zP0) =
      PowerSeries.constantCoeff ∘ (limitChain Q.mats U).zP0 :=
  MsHeegnerStages.ulimVec_constantCoeff_zP0 Q.mats U

/-- **The inner limit of the `t = 0` model matrices of the genuine chains** (tex 3912–3916,
4444–4448). Kind: PROVED. -/
theorem StageChainsS.ulimMat_constantCoeff_d0 (Q : StageChainsS P h28 hI hInj G HC)
    (U : Ultrafilter ℕ) :
    ulimMat U (fun s => (Q.mats s).d0.map PowerSeries.constantCoeff) =
      (limitChain Q.mats U).d0.map PowerSeries.constantCoeff :=
  MsHeegnerStages.ulimMat_constantCoeff_d0 Q.mats U

/-- **The fibre-`t = 0` classes of the genuine chains at `U`-many stages and the limit**
(tex 3912–3921, 4444–4448): when the retained stages are `U`-many, for `U`-many stages `s ∈ G`
the model coordinates of `z ⊗ 1` in the fibre `t = 0` are the reductions modulo `2^s` of
`constantCoeff ∘ (mats s).zP0`, and these agree modulo `2^k` with the `t = 0` specialization of
the limit class. Kind: PROVED. -/
theorem StageChainsS.fibre0_class_limit (Q : StageChainsS P h28 hI hInj G HC)
    (U : Ultrafilter ℕ) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) (k : ℕ) :
    ∀ᶠ s in (U : Filter ℕ), ∃ h : s ∈ G,
      (CMState.fibre0 (Q.gs s h).st0).R.p.f 1 1 rfl (CMState.fibre0 (Q.gs s h).st0).z =
        (fun a => Ideal.Quotient.mk (twoAdicStage s)
          (PowerSeries.constantCoeff ((Q.mats s).zP0 a)) :
          cD1 Q.m0 Q.m1 0 → ℤ_[2] ⧸ twoAdicStage s) ∧
      ∀ a, PowerSeries.constantCoeff ((Q.mats s).zP0 a) -
        PowerSeries.constantCoeff ((limitChain Q.mats U).zP0 a) ∈ twoAdicStage k := by
  have hall : ∀ᶠ s in (U : Filter ℕ), ∀ a, PowerSeries.constantCoeff ((Q.mats s).zP0 a) -
      PowerSeries.constantCoeff ((limitChain Q.mats U).zP0 a) ∈ twoAdicStage k :=
    Filter.eventually_all.mpr fun a => fibre0_limit_spec_zP0 Q.mats U k a
  filter_upwards [hG, hall] with s hs hk
  exact ⟨hs, StageChainsS.fibre0_class Q hs, hk⟩

end Genuine

end ZInQ.Contrib.OneProof.MsHeegnerStages

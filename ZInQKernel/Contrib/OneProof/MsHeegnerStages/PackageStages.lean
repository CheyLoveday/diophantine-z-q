import ZInQKernel.Contrib.OneProof.MsHeegnerStages.StageCoordinates

/-!
# Base zero: the retained boundaries (4.5) on the package's own stage models

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-central-specialization` (tex 3895–3921): "The
split norm relation gives an actual finite-stage boundary `z_i(0) − L m_i j_i(b_h) = d v_i`,
`m_i = a_{r_i} − 2χ_h(r_i)` (4.5) [...] Retain `v_i`", at the base `h₀ = 1` (`χ₁ = 1`), read in
the coordinates of the retained finite free models of the stages (Lemma `ex:limits-inner-limit`,
tex 4391–4451), and its limit (tex 3919–3921, 4447–4448).

`InnerLimit45Base` (the form used by the current base-zero core) carries its own stage
coordinates `zeta`, `dd`, ranks `N`, `M0` and comparison `pi0`. Here the coordinates of the class
and of the model differential are **not** fields: they are the `t = 0` data of the package's own
stage models (`stageZeta c i`, `stageD0 c i`), the ranks are those models' ranks, and the
comparison is the identity of the step-0 model.

* `PackageStages45 c U P` (data): for the stage chain `c` and the ultrafilter `U`, the fixed
  multiplier `L ≠ 0`, the split-norm stage `stage i` (`SplitNormStage`, (4.1) at `(1, r_i)`), the
  lifted model coordinates `jay i` of the stage Kummer cycle `j_i(b₁)` of the specified point,
  the retained witnesses `vv i`, and (4.5) at `U`-many stages modulo `(2^i)` (`hstage`);
* `PackageStages45.mu` (definition): `m = lim_U m_i ∈ ℤ₂`;
* **`PackageStages45.limit_identity`**, **`limit_identity_rat`** (PROVED): in the limit,
  `ρ(zP0) = L m · j + ρ(d⁰) v` exactly, with `j` the ultralimit of the Kummer coordinates;
* **`PackageStages45.ofRetained`** (PROVED, a constructor): the stage data from one
  `RetainedStage45` per stage (lane RC25's Selmer-cone form of (4.5)) whose model coordinates of
  `z_i(0)` and model differential are those of the package's stage model; `hstage` is then
  `RetainedStage45.exists_witness`, i.e. `boundary45_finite`;
* **`InnerLimit45Base.limit_dd_eq_zero_of_injective`** (PROVED): an obstruction for the current
  form. If the comparison `pi0` of an `InnerLimit45Base` is injective (e.g. the identity of the
  step-0 model, which is what the package's own stage models give), then `hpi` forces the limit
  differential `d⁰(0)` to vanish. So the current core's field
  `limit : InnerLimit45Base P N (centralCycle c U)` cannot in general be fed by the genuine stage
  models: it asks for the exact central cycle vector, where the text gives (4.5) only up to the
  boundary `d v` (tex 3912–3916, 4345–4348: "makes the specialization of the actual cycle `z`
  zero" in cohomology).

Kinds: definitions, data and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsHeegnerStages

open Matrix Filter Topology
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.BaseZeroAssembly
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open scoped PowerSeries.WithPiTopology

variable {m0 m1 m2 : ℕ}

/-- **The retained boundaries (4.5) at the base, on the package's own stage models**
(tex 3912–3921, 4391–4451). The class coordinates `stageZeta c i` and the differential
`stageD0 c i` are those of the stage models `c i`; the fields are:

* `L`, `hL`: the fixed multiplier of Proposition `ex:arith-finite-heegner` ("with the same fixed
  `L`", tex 2860, 3897);
* `stage i`: the split-norm stage at the moving prime `r_i` ((4.1) at `(1, r_i)`, tex 2924–2932;
  the PRINT Cai–Chen–Liu, Trans. AMS 370 (2018), Thm 2.15, p. 3730, enters through its `hnorm`);
* `jay i`: lifts to `ℤ₂` of the model coordinates of the stage Kummer cycle `j_i(b₁)` of the
  specified point (tex 3912–3916);
* `vv i`: the retained witnesses (tex 3919);
* `hstage`: (4.5) modulo `(2^i)` at `U`-many stages. -/
structure PackageStages45 {G : Type} [AddCommGroup G] (c : ℕ → ChainMat LamI m0 m1 m2)
    (U : Ultrafilter ℕ) (P : G) : Type 1 where
  /-- the fixed multiplier `L` -/
  L : ℤ
  /-- `L ≠ 0` -/
  hL : L ≠ 0
  /-- the split-norm stages -/
  stage : ℕ → SplitNormStage P
  /-- the lifted model coordinates of `j_i(b₁)` (pinned only in the limit) -/
  jay : ℕ → cD1 m0 m1 0 → ℤ_[2]
  /-- the retained witnesses `v_i` -/
  vv : ℕ → Fin m0 → ℤ_[2]
  /-- (4.5) at the stage `i`, modulo `(2^i)` -/
  hstage : ∀ᶠ i in (U : Filter ℕ), ∀ a : cD1 m0 m1 0,
    stageZeta c i a - ((L * ((stage i).a - 2) : ℤ) : ℤ_[2]) * jay i a - (stageD0 c i *ᵥ vv i) a ∈
      twoAdicStage i

namespace PackageStages45

variable {G : Type} [AddCommGroup G] {c : ℕ → ChainMat LamI m0 m1 m2} {U : Ultrafilter ℕ} {P : G}
  (B : PackageStages45 c U P)

/-- The moving multiplier `m_i = a_{r_i} − 2` in `ℤ₂` (tex 3915 at `h = 1`). Definition. -/
def mult (i : ℕ) : ℤ_[2] :=
  (((B.stage i).a - 2 : ℤ) : ℤ_[2])

/-- The limit multiplier `m = lim_U m_i ∈ ℤ₂` (tex 3901, 3968). Definition. -/
def mu : ℤ_[2] :=
  ulim U B.mult

/-- **The retained boundary survives the inner limit** (tex 3919–3921, 4447–4448): in the
coordinates of the limit model at `t = 0`, `z(0) − L m j − d v = 0` exactly. PROVED. -/
theorem limit_identity (hU : (U : Filter ℕ) ≤ cofinite) (a : cD1 m0 m1 0) :
    ulimVec U (stageZeta c) a - (B.L : ℤ_[2]) * B.mu * ulimVec U B.jay a -
      (ulimMat U (stageD0 c) *ᵥ ulimVec U B.vv) a = 0 := by
  have hT : Tendsto (fun i => stageZeta c i a - (B.L : ℤ_[2]) * B.mult i * B.jay i a -
      (stageD0 c i *ᵥ B.vv i) a) (U : Filter ℕ)
      (𝓝 (ulimVec U (stageZeta c) a - (B.L : ℤ_[2]) * B.mu * ulimVec U B.jay a -
        (ulimMat U (stageD0 c) *ᵥ ulimVec U B.vv) a)) := by
    have h1 : Tendsto (fun i => stageZeta c i a) (U : Filter ℕ) (𝓝 (ulimVec U (stageZeta c) a)) :=
      tendsto_ulim U (fun i => stageZeta c i a)
    have h2 : Tendsto B.mult (U : Filter ℕ) (𝓝 B.mu) := tendsto_ulim U B.mult
    have h3 : Tendsto (fun i => B.jay i a) (U : Filter ℕ) (𝓝 (ulimVec U B.jay a)) :=
      tendsto_ulim U (fun i => B.jay i a)
    have h4 : Tendsto (fun i => (stageD0 c i *ᵥ B.vv i) a) (U : Filter ℕ)
        (𝓝 ((ulimMat U (stageD0 c) *ᵥ ulimVec U B.vv) a)) := by
      rw [← ulimVec_mulVec]
      exact tendsto_ulim U (fun i => (stageD0 c i *ᵥ B.vv i) a)
    exact (h1.sub ((tendsto_const_nhds.mul h2).mul h3)).sub h4
  have h0 : Tendsto (fun i => stageZeta c i a - (B.L : ℤ_[2]) * B.mult i * B.jay i a -
      (stageD0 c i *ᵥ B.vv i) a) (U : Filter ℕ) (𝓝 0) := by
    refine tendsto_zero_of_eventually_mem twoAdicStage_tendsToZero hU
      (B.hstage.mono fun i hi => ?_)
    have h := hi a
    simp only [mult]
    push_cast at h ⊢
    exact h
  exact tendsto_nhds_unique hT h0

/-- **The limit identity in `ℚ₂`** (tex 3919–3921, 3961–3968): the central cycle of the limit
model is `L m` times the limit Kummer coordinates plus a central boundary. PROVED. -/
theorem limit_identity_rat (hU : (U : Filter ℕ) ≤ cofinite) :
    toQ (ulimVec U (stageZeta c)) =
      ((B.L : ℚ_[2]) * (B.mu : ℚ_[2])) • toQ (ulimVec U B.jay) +
        (ulimMat U (stageD0 c)).map PadicInt.Coe.ringHom *ᵥ toQ (ulimVec U B.vv) := by
  funext a
  have h' : ulimVec U (stageZeta c) a = (B.L : ℤ_[2]) * B.mu * ulimVec U B.jay a +
      (ulimMat U (stageD0 c) *ᵥ ulimVec U B.vv) a := by
    rw [← sub_eq_zero, ← B.limit_identity hU a]
    ring
  have hm := RingHom.map_mulVec (PadicInt.Coe.ringHom (p := 2)) (ulimMat U (stageD0 c))
    (ulimVec U B.vv) a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change PadicInt.Coe.ringHom (ulimVec U (stageZeta c) a) = _
  rw [h', map_add, map_mul, map_mul, map_intCast, hm]
  rfl

end PackageStages45

/-- **The stage data from retained Selmer-cone stages** (tex 3912–3919): one
`RetainedStage45` per stage (lane RC25's cone form of (4.5)), with its model coordinates of
`z_i(0)` and its model differential equal to those of the package's stage model (reindexed by
`e : cD1 m₀ m₁ 0 ≃ Fin N`). The witnesses are those of `RetainedStage45.exists_witness`
(`boundary45_finite`), and `hstage` holds at every stage. PROVED (a constructor). -/
def PackageStages45.ofRetained {G : Type} [AddCommGroup G] {P : G}
    (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ) (L : ℤ) (hL : L ≠ 0) {N : ℕ}
    (e : cD1 m0 m1 0 ≃ Fin N) (C : ∀ i, RetainedStage45 P L i N m0)
    (hzeta : ∀ i a, (C i).zeta (e a) = stageZeta c i a)
    (hdC : ∀ i a b, (C i).dC (e a) b = stageD0 c i a b) :
    PackageStages45 c U P where
  L := L
  hL := hL
  stage := fun i => (C i).S
  jay := fun i a => (C i).jay (e a)
  vv := fun i => Classical.choose (C i).exists_witness
  hstage := Eventually.of_forall fun i a => by
    have h := Classical.choose_spec (C i).exists_witness (e a)
    have hrow : ((C i).dC *ᵥ Classical.choose (C i).exists_witness) (e a) =
        (stageD0 c i *ᵥ Classical.choose (C i).exists_witness) a := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun b _ => by rw [hdC]
    rw [hzeta, hrow] at h
    exact h

/-- **Obstruction for the current form of the boundary data** (PROVED): if the comparison `pi0`
of an `InnerLimit45Base` is injective, then its field `hpi` forces the limit differential from
degree zero to degree one to vanish. -/
theorem InnerLimit45Base.limit_dd_eq_zero_of_injective {G : Type} [AddCommGroup G] {P : G}
    {n : ℕ} {zbar : Fin n → ℚ_[2]} (B : InnerLimit45Base P n zbar)
    (hinj : Function.Injective B.pi0) :
    (ulimMat B.U B.dd).map PadicInt.Coe.ringHom = 0 := by
  have hv : ∀ v : Fin B.M0 → ℚ_[2], (ulimMat B.U B.dd).map PadicInt.Coe.ringHom *ᵥ v = 0 :=
    fun v => hinj ((B.hpi v).trans (map_zero B.pi0).symm)
  ext a b
  have h := congrFun (hv (Pi.single b 1)) a
  simpa [Matrix.mulVec_single] using h

end ZInQ.Contrib.OneProof.MsHeegnerStages

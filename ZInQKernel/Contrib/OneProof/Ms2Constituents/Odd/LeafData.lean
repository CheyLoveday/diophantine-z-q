import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.LeafCoords

/-!
# Lane N4-ODD: the constituent inputs at an odd stage from the leaves

Manuscript `diophantine_zq.tex`, App F (tex 9618–9873) at an actual odd stage whose character
ring is `𝒪_v`, `v ∣ 2` a place of a number field `F ⊆ ℂ`.

* `oddCoordData_of_leaves` (definition; every field PROVED from the printed leaves
  `ModularGaloisLeaves`, the coefficient field `CoeffRealization` (INFRA) and the manuscript
  inputs `OddBUForm`, `OddThetaJForm`);
* `ctx_cases_o` (PROVED): every constituent of `F_U` is new at an added prime `p ∈ U` with
  ramified quadratic character (`θ B_U`, and `θ Θ_J` with `p ∣ J`), or has level prime to `p`
  (`θ Θ_J`, `p ∤ J`; tex 9754–9760);
* `oddLocalData_of_leaves` (definition; PROVED);
* `oddConstituentInputs_of_leaves` (definition).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.OddPkg

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenPlace ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.ThetaCoeff
open ZInQ.Manuscript.RC.MsOddModel ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.Ms2Constituents.Even
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} {T : TypeData L ε}
variable {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F}
variable {N M : ℕ} {hN : 0 < N} {m : ℤ}
  {st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N M hN m}
variable (R : CoeffRealization V) (h : ModularGaloisLeaves) {δ : ℤ} {Wc : ℕ}

/-- **The constituent data of `θ H_U` at the stage from the leaves** (definition; every field
PROVED from the leaves, the coefficient field and `OddBUForm`, `OddThetaJForm`). -/
def oddCoordData_of_leaves (adm : ℕ → Prop) (hB : OddBUForm T st δ Wc) (hJ : OddThetaJForm T st)
    (hgood : ∀ r, T.Good r → (actualS (ιR R) st).Good r) :
    OddCoordData T (actualE (ιR R) st) δ Wc adm where
  K := R.K
  m := mR R
  maximal := mR_maximal R
  two_mem := two_mem_mR R
  integral_inclusion := algR_inj R
  sys := eigenSystem R T h
  RU := fun _ => ⊤
  localRings := localRings_top R
  finRes := finRes_top R
  B_mem := fun _ _ _ => Subring.mem_top _
  HU_mem := fun _ _ _ => Subring.mem_top _
  unary_mem := fun _ _ _ => Subring.mem_top _
  eta_mem := fun _ _ => Subring.mem_top _
  eta_root := fun r hr => actualE_phase (ιR R) st r (hgood r hr)
  sU := sUQo T st h δ Wc hB hJ
  levelIn := fun U hU => levelIn_auxo R hB hJ U hU
  cJ := fun J k => R.σ (cJQo T st h hJ J k)
  cJ_supp := fun U _ J hJs => cJ_supp_auxo R hB hJ U J hJs
  cJ_coeff := fun U hU J hJs n hn => cJ_coeff_auxo R hB hJ U hU J hJs n hn
  ψU := ψUOo R h hB
  ψU_mem := fun _ _ => Subring.mem_top _
  vB := fun U k => R.σ (cBQo T st h δ Wc hB U k)
  vB_supp := fun U _ => vB_supp_auxo R hB hJ U
  formsB := fun U hU hv n hn => formsB_auxo R hB hJ U hU hv n hn
  nebB := fun U hU r hr hrU k hk => nebB_auxo R hB U hU r hr hrU k hk
  nebJ := fun U hU J hJs r hr hrU k hk => nebJ_auxo R hJ U hU J hJs r hr hrU k hk
  ratio := fun U hU J hJs r hr hrU => ratio_auxo R hB U hU J hJs r hr hrU

/-- The ramified case at `p`. -/
def RamOKo (p : ℕ) (k : GDatum) : Prop :=
  (p ∣ GDatum.cond k ∧ ¬ p ∣ GDatum.deg k) ∧
    BridgeB.LineLocal ((eigenSystem R T h).ρ k) p (lamK h R p k)

/-- **Every constituent of `F_U` is ramified-new or unramified at an added prime** (PROVED;
tex 9754–9760). -/
theorem ctx_cases_o (hB : OddBUForm T st δ Wc) (hJ : OddThetaJForm T st) {U : Finset ℕ}
    (hU : EigenSystem.GoodSet T U) {p : ℕ} (hpU : p ∈ U) {k : GDatum}
    (hk : k ∈ sUQo T st h δ Wc hB hJ U) :
    RamOKo (T := T) R h p k ∨ (¬ p ∣ GDatum.cond k ∧ ¬ p ∣ GDatum.deg k) := by
  have hpg := hU p hpU
  have hp2 : p ≠ 2 := good_odd T hpg
  rcases mem_sUQo_cases hB hJ hk with hkB | ⟨J, hJs, hkJ⟩
  · have hgB := goodB_of_mem hB hkB
    rw [cBQo_eq hB hgB] at hkB
    obtain ⟨x, rfl⟩ := (bDo T st h δ Wc hB U hgB).hsupp k hkB
    have lc := (bDo T st h δ Wc hB U hgB).lc
    exact Or.inl (ramified_of_ctx h R T x hpg.1 hp2 (lc.exact p hpU).1 (lc.exact p hpU).2
      (lc.quad p hpU))
  · obtain ⟨hJo, -⟩ := subscript_spec' hU hJs
    rw [cJQo_eq hJ hJo] at hkJ
    obtain ⟨x, rfl⟩ := (jDo T st h hJ J hJo).hsupp k hkJ
    have lc := (jDo T st h hJ J hJo).lc
    by_cases hpJ : p ∈ J.primeFactors
    · exact Or.inl (ramified_of_ctx h R T x hpg.1 hp2 (lc.exact p hpJ).1
        (lc.exact p hpJ).2 (lc.quad p hpJ))
    · exact Or.inr (unramified_of_ctx x fun hd => hpJ (lc.good p hpg.1 hd hpg))

theorem up_one_auxo (hB : OddBUForm T st δ Wc) (hJ : OddThetaJForm T st) (U : Finset ℕ)
    (hU : EigenSystem.GoodSet T U) (p : ℕ) (hpU : p ∈ U) (v : GDatum → R.K) :
    MsEvenModel.fourier (eigenSystem R T h).e (sUQo T st h δ Wc hB hJ U)
        (scalarOp (lamK h R p) v) 1 =
      MsEvenModel.fourier (eigenSystem R T h).e (sUQo T st h δ Wc hB hJ U) v p := by
  change ∑ k ∈ sUQo T st h δ Wc hB hJ U, scalarOp (lamK h R p) v k * (gConst R T h k).e 1 =
    ∑ k ∈ sUQo T st h δ Wc hB hJ U, v k * (gConst R T h k).e p
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpd : ¬ p ∣ GDatum.deg k := by
    rcases ctx_cases_o R h hB hJ hU hpU hk with hr | hu
    · exact hr.1.2
    · exact hu.2
  rw [scalarOp_apply, e_p_eq h R T (hU p hpU).1 k hpd]
  ring

/-- **The local structure at the added primes from the leaves** (definition; PROVED). -/
def oddLocalData_of_leaves (adm : ℕ → Prop) (hB : OddBUForm T st δ Wc)
    (hJ : OddThetaJForm T st) (hgood : ∀ r, T.Good r → (actualS (ιR R) st).Good r) :
    OddLocalData (oddCoordData_of_leaves R h adm hB hJ hgood) where
  ram := fun _ p => {k : GDatum | p ∣ GDatum.cond k}
  Up := fun _ p => scalarOp (lamK h R p)
  Up_supp := fun _ _ _ _ _ hv => scalarOp_mem_supp _ hv
  Up_one := fun U hU p hpU v _ => up_one_auxo R h hB hJ U hU p hpU v
  Up_ram := fun _ _ p _ v hv => up_ram_aux R h p _ v hv
  old := fun U hU p hpU k hk hram => by
    have hpg := hU p hpU
    rcases ctx_cases_o R h hB hJ hU hpU hk with hr | hu
    · exact absurd hr.1.1 hram
    · exact not_mem_level T R h hpg.1 (good_odd T hpg) k hu.1 hu.2
  line := fun U hU p hpU k hk => by
    refine ⟨lamK h R p k, fun _ _ => scalarOp_apply _ _ _, ?_⟩
    rcases ctx_cases_o R h hB hJ hU hpU hk.1 with hr | hu
    · exact hr.2
    · exact absurd hk.2 hu.1

end ZInQ.Manuscript.RC.Ms2Constituents.OddPkg

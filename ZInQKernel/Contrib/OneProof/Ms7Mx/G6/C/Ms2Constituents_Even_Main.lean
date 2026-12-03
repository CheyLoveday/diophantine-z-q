import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Main
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_Even_CoordData

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Main` (generated): its declarations over the central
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

noncomputable section
namespace ZInQ.Manuscript.RC.Ms2Constituents.Even

open ZInQ.Manuscript ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.EvenPlace ZInQ.Manuscript.RC.KSplit
open ZInQ.Manuscript.RC.KSplitSeed ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable {D : LabelData W} {G : GenuineEvenSourceNC L hk S} {V : Place F}
  {H : PhaseScalarsAtNC G.P V} {hS : D.m₂.primeFactors = S}
  {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}
variable (R : CoeffRealization V) (h : ModularGaloisLeaves) (i : Fin 2)
/-- **Every constituent of `F_U` is ramified-new or unramified at an added prime** (PROVED). -/
theorem ctx_casesNC (hB : BUFormNC D G V H hS hlow)
    (hJ : ThetaJFormNC D G V H i) {U : Finset ℕ} (hU : EigenSystem.GoodSet D.T₂ U) {p : ℕ}
    (hpU : p ∈ U) {k : GDatum} (hk : k ∈ sUQNC D G V H hS hlow h i hB hJ U) :
    RamOK (D := D) R h p k ∨ (¬ p ∣ GDatum.cond k ∧ ¬ p ∣ GDatum.deg k) := by
  have hpg := hU p hpU
  have hp2 : p ≠ 2 := good_odd D.T₂ hpg
  rcases mem_sUQ_casesNC h i hB hJ hk with hkB | ⟨J, hJs, hkJ⟩
  · rw [cBQ_eqNC h hB hU] at hkB
    obtain ⟨x, rfl⟩ := (bDNC D G V H hS hlow h hB U hU).hsupp k hkB
    have lc := (bDNC D G V H hS hlow h hB U hU).lc
    exact Or.inl (ramified_of_ctx h R D.T₂ x hpg.1 hp2 (lc.exact p hpU).1 (lc.exact p hpU).2
      (lc.quad p hpU))
  · obtain ⟨hJo, hJU⟩ := subscript_spec hU hJs
    rw [cJQ_eqNC h i hJ hJo] at hkJ
    obtain ⟨x, rfl⟩ := (jDNC D G V H h i hJ J hJo).hsupp k hkJ
    have lc := (jDNC D G V H h i hJ J hJo).lc
    by_cases hpJ : p ∈ J.primeFactors
    · exact Or.inl (ramified_of_ctx h R D.T₂ x hpg.1 hp2 (lc.exact p hpJ).1
        (lc.exact p hpJ).2 (lc.quad p hpJ))
    · exact Or.inr (unramified_of_ctx x fun hd => hpJ (lc.good p hpg.1 hd hpg))

theorem up_one_auxNC (hB : BUFormNC D G V H hS hlow)
    (hJ : ThetaJFormNC D G V H i) (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U) (p : ℕ)
    (hpU : p ∈ U) (v : GDatum → R.K) :
    MsEvenModel.fourier (eigenSystem R D.T₂ h).e (sUQNC D G V H hS hlow h i hB hJ U)
        (scalarOp (lamK h R p) v) 1 =
      MsEvenModel.fourier (eigenSystem R D.T₂ h).e (sUQNC D G V H hS hlow h i hB hJ U) v p := by
  change ∑ k ∈ sUQNC D G V H hS hlow h i hB hJ U, scalarOp (lamK h R p) v k * (gConst R D.T₂ h k).e 1 =
    ∑ k ∈ sUQNC D G V H hS hlow h i hB hJ U, v k * (gConst R D.T₂ h k).e p
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpd : ¬ p ∣ GDatum.deg k := by
    rcases ctx_casesNC R h i hB hJ hU hpU hk with hr | hu
    · exact hr.1.2
    · exact hu.2
  rw [scalarOp_apply, e_p_eq h R D.T₂ (hU p hpU).1 k hpd]
  ring

theorem old_auxNC (hB : BUFormNC D G V H hS hlow)
    (hJ : ThetaJFormNC D G V H i) (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U) (p : ℕ)
    (hpU : p ∈ U) (k : GDatum) (hk : k ∈ sUQNC D G V H hS hlow h i hB hJ U)
    (hram : ¬ p ∣ GDatum.cond k) : p ∉ (gConst R D.T₂ h k).level := by
  have hpg := hU p hpU
  rcases ctx_casesNC R h i hB hJ hU hpU hk with hr | hu
  · exact absurd hr.1.1 hram
  · exact not_mem_level D.T₂ R h hpg.1 (good_odd D.T₂ hpg) k hu.1 hu.2

theorem line_auxNC (hB : BUFormNC D G V H hS hlow)
    (hJ : ThetaJFormNC D G V H i) (U : Finset ℕ) (hU : EigenSystem.GoodSet D.T₂ U) (p : ℕ)
    (hpU : p ∈ U) (k : GDatum) (hk : k ∈ sUQNC D G V H hS hlow h i hB hJ U)
    (hram : p ∣ GDatum.cond k) :
    BridgeB.LineLocal ((eigenSystem R D.T₂ h).ρ k) p (lamK h R p k) := by
  rcases ctx_casesNC R h i hB hJ hU hpU hk with hr | hu
  · exact hr.2
  · exact absurd hram hu.1

variable (D G V H hS hlow) in
/-- **The manuscript's local structure at the added primes** (PROVED from the leaves, the
coefficient field, `BUFormNC` and `ThetaJFormNC`). -/
def msLocalData_of_leavesNC (hB : BUFormNC D G V H hS hlow)
    (hJ : ThetaJFormNC D G V H i) (phase : PhaseOriginNC G.P) :
    MsLocalDataNC (msCoordData_of_leavesNC D G V H hS hlow R h i hB hJ phase) :=
  bridgeB_msLocalDataNC (msCoordData_of_leavesNC D G V H hS hlow R h i hB hJ phase)
    (fun _ p => {k : GDatum | p ∣ GDatum.cond k})
    (fun _ p => scalarOp (lamK h R p))
    (fun _ _ _ _ _ hv => scalarOp_mem_supp _ hv)
    (fun U hU p hpU v _ => up_one_auxNC R h i hB hJ U hU p hpU v)
    (fun _ _ p _ v hv => up_ram_aux R h p _ v hv)
    (fun U hU p hpU k hk hram => old_auxNC R h i hB hJ U hU p hpU k hk hram)
    (fun U hU p hpU k hk => ⟨lamK h R p k, fun _ _ => scalarOp_apply _ _ _,
      line_auxNC R h i hB hJ U hU p hpU k hk.1 hk.2⟩)

end ZInQ.Manuscript.RC.Ms2Constituents.Even

import ZInQKernel.Contrib.OneProof.Ms7E10.StepData

/-!
# The zero retention chain, as data

`Ms7E10.RetentionChain P G` (tex 4157–4175) is inhabited by zero data
(`Ms7E10.nonempty_retentionChain`): retentions with zero targets, zero classes, zero trace and the
required point factor. Here that witness is a definition, so that the producers built on it are
explicit about it (the retention chain is a weak pin: zero data satisfy it).

* **`zeroRetentionChain`** (definition): the zero retention chain;
* `zeroRetentionChain_zP`, `zeroRetentionChain_zS`, `zeroRetentionChain_tr` (PROVED, `rfl`): its
  classes and trace are `0`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms76Sat

open NumberField IsDedekindDomain
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Contrib.OneProof.Ms7E10
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom)
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The zero retention chain** (tex 4157–4175; weak): at every retained stage and switch, the
retention with zero targets, zero classes `z_S = z_P = 0`, zero trace and the point factor
`e_q`. Definition. -/
def zeroRetentionChain (G : Set ℕ) : RetentionChain P G := by
  classical
  refine { R := fun s _ i hi => ?_, he := ?_, closedR := ?_, closedP0 := ?_, share := ?_ }
  · exact
      { DPp := suppDataS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s)
          (P.place s) (famX P s s) (famEU P s s) (chainT P.pidx i)
        US := (suppDataS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s)
          (P.place s) (famX P s s) (famEU P s s) (chainT P.pidx i)).U
        fS := idGHom _
        I := Classical.choice (nonempty_switchRetentionInputs _ _ _ _ _)
        tr := 0
        htr := fun _ => rfl
        zS := 0
        zP := 0
        e := pointFactor (leafTrS P s i) (leafZ P s i) (leafZi P s i)
        b := 0
        hlift := by rw [map_zero, map_zero, smul_zero, add_zero] }
  · intro s h i hi
    rfl
  · intro s h i hi
    exact LinearMap.ext fun _ => rfl
  · intro s h h0
    exact LinearMap.ext fun _ => rfl
  · intro s h i hi
    exact LinearMap.ext fun _ => rfl

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- The primitive classes of the zero retention chain are `0`. PROVED. -/
theorem zeroRetentionChain_zP (G : Set ℕ) (s : ℕ) (h : s ∈ G) (i : ℕ) (hi : i < P.ps.length) :
    ((zeroRetentionChain P G).R s h i hi).zP = 0 :=
  rfl

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- The relaxed classes of the zero retention chain are `0`. PROVED. -/
theorem zeroRetentionChain_zS (G : Set ℕ) (s : ℕ) (h : s ∈ G) (i : ℕ) (hi : i < P.ps.length) :
    ((zeroRetentionChain P G).R s h i hi).zS = 0 :=
  rfl

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- The traces of the zero retention chain are `0`. PROVED. -/
theorem zeroRetentionChain_tr (G : Set ℕ) (s : ℕ) (h : s ∈ G) (i : ℕ) (hi : i < P.ps.length) :
    ((zeroRetentionChain P G).R s h i hi).tr = 0 :=
  rfl

end ZInQ.Contrib.OneProof.Ms76Sat

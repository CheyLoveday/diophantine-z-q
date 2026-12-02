import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.Square
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTTrace2
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTG2
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.RedExt
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.RedReg

/-!
# Integral global duality from the printed Poitou–Tate sequence

`NekovarIntegralGlobalDuality` from the two printed rows `NSWPoitouTateMod2` and
`NSWLocalInvariantMod2`. Reduce the coefficients modulo two, `A = ℤ/2 ⊗ M`, `A' = ℤ/2 ⊗ M'`,
`T̄ = ℤ/2 ⊗ ℤ₂(1)` (a line with trivial action), with the reduced perfect pairing and the reduced
trace. The mod-two global duality holds for these data; after extension of scalars the integral
map pulled back to the models agrees with it up to degreewise bijections; and reduction detects
quasi-isomorphisms between bounded complexes of finite free `ℤ₂`-modules.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.NekR4

open CategoryTheory
open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWLocInv
open ZInQ.Contrib.OneProof.Ms7Mx.R17.PTCoef ZInQ.Contrib.OneProof.Ms7Mx.R17.PTTrace2
open ZInQ.Contrib.OneProof.Ms7Mx.R17.PTG2
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPair ZInQ.Contrib.OneProof.Ms7Mx.R17.RedExt
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedTop ZInQ.Contrib.OneProof.Ms7Mx.R17.RedReg
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedTrace ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPhi
open ZInQ.Contrib.OneProof.Ms7Mx.R17.ExtQI ZInQ.Contrib.OneProof.Ms7Mx.R17.Square

/-- **Integral global duality from the two printed rows.** -/
theorem nekovarIntegralGlobalDuality_of_prints (hPT : NSWPoitouTateMod2)
    (hLoc : NSWLocalInvariantMod2) : NekovarIntegralGlobalDuality := by
  intro K _ _ hK S hS h2 M M' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    β hβ hβc hb hbf tr htr h3 P P' hP hP' c c' hc hc'
  have : IsModuleTopology ℤ_[2] (IntegralTate1 K S) :=
    inferInstanceAs (IsModuleTopology ℤ_[2] ℤ_[2])
  -- the mod-two coefficient modules
  let : DistribMulAction (GKS K S) (RedExt.E2 M) := actE2 M (GKS K S)
  let : DistribMulAction (GKS K S) (RedExt.E2 M') := actE2 M' (GKS K S)
  let : DistribMulAction (GKS K S) (RedExt.E2 (IntegralTate1 K S)) :=
    actE2 (IntegralTate1 K S) (GKS K S)
  have : SMulCommClass (GKS K S) (ZMod 2) (RedExt.E2 M) := smulCommClass_actE2 M _
  have : SMulCommClass (GKS K S) (ZMod 2) (RedExt.E2 M') := smulCommClass_actE2 M' _
  have : SMulCommClass (GKS K S) (ZMod 2) (RedExt.E2 (IntegralTate1 K S)) :=
    smulCommClass_actE2 (IntegralTate1 K S) _
  let : TopologicalSpace (RedExt.E2 M) := ⊥
  let : TopologicalSpace (RedExt.E2 M') := ⊥
  let : TopologicalSpace (RedExt.E2 (IntegralTate1 K S)) := ⊥
  have : DiscreteTopology (RedExt.E2 M) := ⟨rfl⟩
  have : DiscreteTopology (RedExt.E2 M') := ⟨rfl⟩
  have : DiscreteTopology (RedExt.E2 (IntegralTate1 K S)) := ⟨rfl⟩
  have : ContinuousAdd (RedExt.E2 M) := ⟨continuous_of_discreteTopology⟩
  have : ContinuousAdd (RedExt.E2 M') := ⟨continuous_of_discreteTopology⟩
  have : ContinuousAdd (RedExt.E2 (IntegralTate1 K S)) := ⟨continuous_of_discreteTopology⟩
  have : ContinuousConstSMul (ZMod 2) (RedExt.E2 M) := ⟨fun _ => continuous_of_discreteTopology⟩
  have : ContinuousConstSMul (ZMod 2) (RedExt.E2 M') := ⟨fun _ => continuous_of_discreteTopology⟩
  have : ContinuousConstSMul (ZMod 2) (RedExt.E2 (IntegralTate1 K S)) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  have : ContinuousSMul (GKS K S) (RedExt.E2 M) := continuousSMul_actE2 M _
  have : ContinuousSMul (GKS K S) (RedExt.E2 M') := continuousSMul_actE2 M' _
  have : ContinuousSMul (GKS K S) (RedExt.E2 (IntegralTate1 K S)) :=
    continuousSMul_actE2 (IntegralTate1 K S) _
  have : Module.Finite (ZMod 2) (RedExt.E2 M) := (pi2_isRed M).finite
  have : Module.Finite (ZMod 2) (RedExt.E2 M') := (pi2_isRed M').finite
  have : Finite (RedExt.E2 M) := Module.finite_of_finite (ZMod 2)
  have : Finite (RedExt.E2 M') := Module.finite_of_finite (ZMod 2)
  -- the reduced pairing
  let β' := redPair (pi2_isRed M) (pi2_isRed M') (pi2_isRed (IntegralTate1 K S)) β
  have hkey : ∀ m m', β' (pi2 M m) (pi2 M' m') = pi2 (IntegralTate1 K S) (β m m') :=
    redPair_apply _ _ _ β
  have hβ' : ∀ (g : GKS K S) (a : RedExt.E2 M) (b : RedExt.E2 M'), β' (g • a) (g • b) = g • β' a b := by
    intro g a b
    obtain ⟨m, rfl⟩ := (pi2_isRed M).surj a
    obtain ⟨m', rfl⟩ := (pi2_isRed M').surj b
    rw [← pi2_equiv, ← pi2_equiv, hkey, hkey, hβ, pi2_equiv]
  have hβc' : Continuous fun x : RedExt.E2 M × RedExt.E2 M' => β' x.1 x.2 :=
    continuous_of_discreteTopology
  have hb' : Function.Bijective β' := redPair_bijective _ _ _ β hb
  have hbf' : Function.Bijective β'.flip := by
    rw [redPair_flip]
    exact redPair_bijective _ _ _ β.flip hbf
  -- the reduced cyclotomic line
  have hunit : ∀ (g : GKS K S) (x : IntegralTate1 K S), ∃ u : ℤ_[2], IsUnit u ∧ g • x = u • x :=
    fun g x => ⟨_, Units.isUnit _, (ContinuousCharacterLine.equiv ℤ_[2] _).injective (by
      rw [ContinuousCharacterLine.smul_def, map_smul, smul_eq_mul])⟩
  have htriv := trivial_actE2 (IntegralTate1 K S) (GKS K S) hunit
  obtain ⟨e⟩ := nonempty_equiv_E2 (IntegralTate1 K S)
    (ContinuousCharacterLine.finrank_eq_one ℤ_[2] _)
  have : Finite (RedExt.E2 (IntegralTate1 K S)) := Finite.of_equiv _ e.symm.toEquiv
  have : Finite (Places K S) := hS.to_subtype
  choose t ht hiso using hLoc K S (RedExt.E2 (IntegralTate1 K S)) ⟨e⟩ htriv
  have HT := hPT K hK S hS h2 _ _ _ ⟨e⟩ htriv (betaT e) (betaT_equivariant htriv e)
    (betaT_continuous e) (betaT_bijective e) (betaT_flip_bijective e) t ht hiso
  -- the reduced trace and mod-two global duality
  have hc2 := continuous_pi2 (IntegralTate1 K S)
  have hd2 := fun {X : Type} [TopologicalSpace X] (u : X → IntegralTate1 K S) =>
    exists_continuous_half (M := IntegralTate1 K S) u
  let rTr := rT (pi2 (IntegralTate1 K S)) (pi2_isRed _) hc2 (pi2_equiv _ (GKS K S)) hd2
    β hβ hβc β' hβ' hβc'
  have h3' := inducesIsoH3_of_exists β' hβ' hβc' htriv e t HT (redTr rTr 3 tr)
    (redTr_d rTr 3 tr 2 rfl htr) (redTr_one rTr 3 tr 4 rfl h3.2)
  have hG2 := globalDualityMod2_of_prints hPT hLoc K hK S hS h2 _ _ _ ⟨e⟩ htriv β' hβ' hβc'
    hb' hbf' (redTr rTr 3 tr) (redTr_d rTr 3 tr 2 rfl htr) h3'
  have hsq := quasiIso_extH (pi2 (IntegralTate1 K S)) (pi2_isRed _) hc2 (pi2_equiv _ (GKS K S))
    hd2 β hβ hβc β' hβ' hβc' (pi2 M) (pi2_isRed M) (continuous_pi2 M) (pi2_equiv M (GKS K S))
    (fun u => exists_continuous_half (M := M) u) (pi2 M') (pi2_isRed M') (continuous_pi2 M')
    (pi2_equiv M' (GKS K S)) (fun u => exists_continuous_half (M := M') u) hkey tr htr hG2
    P' hP'.2 c' hc' (fun n => @reg_of_free (P'.X n) _ _ (hP'.2 n).1) (reg_compact (reg_of_free M'))
  -- reduction detects the quasi-isomorphism
  have hfree : ∀ n, Module.Free ℤ_[2] ((dualCx P' 3).X n) := fun n => by
    have := (hP'.2 (3 - n)).1
    have := (hP'.2 (3 - n)).2
    exact inferInstanceAs (Module.Free ℤ_[2] (Module.Dual ℤ_[2] (P'.X (3 - n))))
  have hfin : ∀ n, Module.Finite ℤ_[2] ((dualCx P' 3).X n) := fun n => by
    have := (hP'.2 (3 - n)).1
    have := (hP'.2 (3 - n)).2
    exact inferInstanceAs (Module.Finite ℤ_[2] (Module.Dual ℤ_[2] (P'.X (3 - n))))
  refine @quasiIso_of_modTwo_quasiIso _ _ _ (fun n => (hP.2 n).1) (fun n => (hP.2 n).2) hfree hfin ?_
  change QuasiIso (extMap.map (GHom.toCC c ≫ GHom.toCC (ghomComp (globalDualityMap
    (strictPairData ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) β
      hβ hβc) tr htr) (dualHom c' 3))))
  rw [Functor.map_comp]
  have h1 := quasiIso_ext (GHom.toCC c) (fun n => @reg_of_free (P.X n) _ _ (hP.2 n).1)
    (reg_nat (reg_of_free M)) hc
  have h2 := (ZInQ.Contrib.OneProof.Ms7Mx.R17.ExtRed.quasiIso_ext_iff _).2 hsq
  exact quasiIso_comp (hφ := h1) (hφ' := h2) _ _

end ZInQ.Contrib.OneProof.Ms7Mx.R17.NekR4

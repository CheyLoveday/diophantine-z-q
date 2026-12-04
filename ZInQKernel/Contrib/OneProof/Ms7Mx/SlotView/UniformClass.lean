import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Core
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.StageOfAnchor

/-!
# G-E, re-pin RP: the actual class of `C_∅` at one anchored datum per address

Manuscript `diophantine_zq.tex`: one choice of CM points and orientations for the whole chain
(tex 2914–2930), the actual class `z` of `C_∅` (tex 3877–3892, 4153), the fixed multiplier `L`
(tex 3864–3866).

The tree's actual class `NoChainE2Inputs.zAct` is built from the anchored datum
`NoChainE2Inputs.datum`, a choice made separately at each stage. Its only use of that choice is
the full anchor (`NoChainE2Inputs.anchor`). This file builds the same class from an arbitrary full
anchor (`zActOf`), checks that the tree's class is the case of the stagewise anchor
(`zActOf_anchor`, by `rfl`), and takes the anchor of the printed datum `printDatum` of the
stage's Cai–Chen–Liu print instead (`zActU`). The printed datum depends only on the print's
statement, which is the same at every stage of an address (`datumU_eq`): one datum per address.

* `hcopOf`, `actualPtOf`, `gOf`, `hlocOf`, `uOf`, **`zActOf`** (definitions and PROVED): the
  construction of `NoChainE2Inputs.zAct` with the anchor as a parameter;
* **`zActOf_anchor`** (PROVED, `rfl`): at the stagewise anchor it is the tree's `zAct`;
* `nc_g_closedOf`, `nc_u_closedOf`, **`zActOf_closed`** (PROVED): it is a cocycle;
* `datumU`, `anchorU`, `normRelationsU` (definition and PROVED): the printed datum of the stage;
  **`zActU`**, **`zActU_closed`**;
* **`ncZU`**, **`ncZU_closed`** (definition and PROVED): the actual classes of `C_∅` at the printed
  datum, with the type of `E9.ncZ`; **`datumU_eq`** (PROVED, `rfl`): one datum for all stages;
* **`zL`**, **`zL_closed`** (definition and PROVED): the classes `L • ncZU` for the fixed
  multiplier `L`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.PrintsArith (HeegnerPointData)
open ZInQ.Contrib.CloudB3E2.NormCochain (FullAnchor heegnerActual gx exists_ux stageIsoA
  groupRingTop)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres NoChainE2Inputs cx0 famM0 famConds0 placeE famXE
  famEUE famEUE_i hwE id_units_injective0)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs noChainPresOf noChainE2InputsOf nc_inj2)
open ZInQ.Contrib.OneProof.Ms4Repair (CCLData)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open scoped Classical
open scoped PowerSeries.WithPiTopology
attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass groupRingTop
attribute [local instance] acoefTop acoefTop_discrete stageIsoA

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

section Of

variable {N : NoChainPres C D F x G.toFamily} {t : ℕ} (I : NoChainE2Inputs N t)
  {H : HeegnerPointData (Ecurve ℓ)} (hA : FullAnchor (Ecurve ℓ) C.K I.cp I.emb I.κ H)

omit [(Ecurve ℓ).IsElliptic] in
include hA in
/-- The conductor is prime to `N D_K` for any full anchor (PROVED, as `NoChainE2Inputs.hcop`). -/
theorem hcopOf : Nat.Coprime I.d (H.N * H.DK.natAbs) := by
  rw [hA.anchor.1, hA.anchor.2.1]
  exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left 2 (by ring)) I.hd2

/-- **The actual Heegner point of conductor `d` at the stage, for a given full anchor**
(tex 3080–3084, 3203–3215): `NoChainE2Inputs.actualPt` with the anchor as a parameter.
Kind: definition. -/
def actualPtOf :=
  heegnerActual (Δ := (Acoef (t + 1))ˣ) (Ecurve ℓ) (Set.Subset.refl (N.S₀ (t + 1)))
    (Set.Subset.refl (N.S₀ (t + 1))) (Set.Subset.refl (N.S₀ (t + 1))) (t + 1) (N.sh (t + 1))
    (N.hs (t + 1)) (N.hs0 (t + 1)) (HasFullTwoTorsion.full (t + 1)) (N.piU (t + 1))
    (MonoidHom.id _) (placesTwoN C.K ℓ) (id_units_injective0 (t + 1)) (N.psiTrivialU (t + 1))
    (placeE N (t + 1)) (Tp := ∅) hA (Set.Subset.refl (N.S₀ (t + 1))) I.d (hcopOf I hA) I.hSd
    (NoChainE2Inputs.hm (N := N) (t := t)) I.hgood I.hα (fun j => j.1.elim)

/-- Lane E2's class of `actualPtOf`, with its own type (as `NoChainE2Inputs.gE2`).
Kind: definition. -/
def gE2Of :=
  letI := Classical.decEq (Places C.K (N.S₀ (t + 1)))
  let push := gx (Δ := (Acoef (t + 1))ˣ) (Set.Subset.refl (N.S₀ (t + 1)))
    (Set.Subset.refl (N.S₀ (t + 1))) (Set.Subset.refl (N.S₀ (t + 1)))
    ((Ecurve ℓ).baseChange C.K) (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))
    (HasFullTwoTorsion.full (t + 1)) (N.piU (t + 1)) (MonoidHom.id _) (placesTwoN C.K ℓ)
    (StageRing (t + 1)) (placeE N (t + 1))
  push (actualPtOf I hA)

/-- The class of `actualPtOf` in the global complex of `M_{t+1}` (as `NoChainE2Inputs.g`).
Kind: definition. -/
def gOf : (globalCx (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1))) (famM0 N (t + 1) (t + 1))).X 1 :=
  gE2Of I hA

/-- **The local lift of the class in the old conditions** (PROVED, the proof of
`NoChainE2Inputs.hloc` with the anchor as a parameter). -/
theorem hlocOf :
    ∃ u : (piCx (presCondS C.K (N.S₀ (t + 1)) (N.S₀ (t + 1)) (StageRing (t + 1))
        (famM0 N (t + 1) (t + 1)) (famConds0 N (t + 1) (t + 1)) (placeE N (t + 1))
        (famXE N (t + 1) (t + 1)) (famEUE N (t + 1) (t + 1)) ∅).U).X 1,
      (piMap (presCondS C.K (N.S₀ (t + 1)) (N.S₀ (t + 1)) (StageRing (t + 1))
        (famM0 N (t + 1) (t + 1)) (famConds0 N (t + 1) (t + 1)) (placeE N (t + 1))
        (famXE N (t + 1) (t + 1)) (famEUE N (t + 1) (t + 1)) ∅).i).f 1 1 rfl u =
      (resS (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1)))
        (presGv C.K (N.S₀ (t + 1)) (N.S₀ (t + 1)) (placeE N (t + 1)))
        (presLoc C.K (N.S₀ (t + 1)) (N.S₀ (t + 1)) (placeE N (t + 1)))
        (famM0 N (t + 1) (t + 1))).f 1 1 rfl (gOf I hA) := by
  let _ := Classical.decEq (Places C.K (N.S₀ (t + 1)))
  have : ∀ jj : Empty × Bool, ContinuousSMul (GUr C.K (placeE N (t + 1) jj).1)
      (urRep (MonoidAlgebra ℤ (Acoef (t + 1))ˣ)
        (ZInQ.Contrib.CloudB3E2.NormCochain.shapMod₀ (Δ := (Acoef (t + 1))ˣ)
          ((Ecurve ℓ).baseChange C.K) (t + 1)
          (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) (N.piU (t + 1)))
        (newPlace (placeE N (t + 1) jj) (hwE N (t + 1) jj))).V := fun jj =>
    urRep_continuousSMul (MonoidAlgebra ℤ (Acoef (t + 1))ˣ)
      (ZInQ.Contrib.CloudB3E2.NormCochain.shapMod₀ (Δ := (Acoef (t + 1))ˣ)
          ((Ecurve ℓ).baseChange C.K) (t + 1)
        (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) (N.piU (t + 1)))
      (newPlace (placeE N (t + 1) jj) (hwE N (t + 1) jj))
  have := fun jj => Ms7E9.NoChainE2Inputs.urContU (N := N) (t := t) jj
  have h0 := exists_ux (Δ := (Acoef (t + 1))ˣ) (Set.Subset.refl (N.S₀ (t + 1)))
    (Set.Subset.refl (N.S₀ (t + 1))) (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K)
    (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) (HasFullTwoTorsion.full (t + 1))
    (N.piU (t + 1)) (MonoidHom.id _) (placesTwoN C.K ℓ) (id_units_injective0 (t + 1))
    (N.psiTrivialU (t + 1)) (StageRing (t + 1)) (placeE N (t + 1)) (hwE N (t + 1))
  have h := h0 (famEUE N (t + 1) (t + 1)) (famEUE_i N (t + 1) (t + 1)) (actualPtOf I hA)
  exact h

/-- The chosen local lift (definition; the class does not depend on it). -/
def uOf := Classical.choose (hlocOf I hA)

/-- **The actual class `z` of `C_∅` at the stage `t + 1`, for a given full anchor**
(tex 3877–3892, 4153): `NoChainE2Inputs.zAct` with the anchor as a parameter. Kind: definition. -/
def zActOf : (cx0 N (t + 1)).X 1 :=
  presClass C.K (N.S₀ (t + 1)) (N.S₀ (t + 1)) (famM0 N (t + 1)) (famConds0 N (t + 1))
    (placeE N (t + 1)) (famXE N (t + 1)) (famEUE N (t + 1)) (t + 1) ∅ (gOf I hA) (uOf I hA)

/-- **At the stagewise anchor, `zActOf` is the tree's class** (PROVED, `rfl`): the construction is
unchanged; only the anchor is a parameter. -/
theorem zActOf_anchor : zActOf I I.anchor = I.zAct := rfl

/-- The class of `actualPtOf` is a cocycle (PROVED, as `E9.nc_g_closed`). -/
theorem nc_g_closedOf :
    (globalCx (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1))) (famM0 N (t + 1) (t + 1))).d 1 2 rfl
      (gOf I hA) = 0 := by
  have h := ZInQ.Contrib.OneProof.Ms7Mx.gx_closed (k := StageRing (t + 1)) (ψ := MonoidHom.id _)
    (actualPtOf I hA)
  exact h

/-- The local lift is closed (PROVED, as `E9.nc_u_closed`). -/
theorem nc_u_closedOf :
    (piCx (presCondS C.K (N.S₀ (t + 1)) (N.S₀ (t + 1)) (StageRing (t + 1))
      (famM0 N (t + 1) (t + 1)) (famConds0 N (t + 1) (t + 1)) (placeE N (t + 1))
      (famXE N (t + 1) (t + 1)) (famEUE N (t + 1) (t + 1)) ∅).U).d 1 2 rfl (uOf I hA) = 0 := by
  apply nc_inj2
  have hu := Classical.choose_spec (hlocOf I hA)
  rw [map_zero, (piMap _).comm 1 2 1 2 rfl rfl rfl rfl]
  change (piCx _).d 1 2 rfl ((piMap _).f 1 1 rfl (Classical.choose (hlocOf I hA))) = 0
  rw [hu, ← (resS _ _ _ _ _).comm 1 2 1 2 rfl rfl rfl rfl, nc_g_closedOf I hA, map_zero]

/-- **`zActOf` is a cocycle** (tex 3877–3892, 4153, 4157–4171; PROVED, as `E9.zAct_closed`). -/
theorem zActOf_closed : (cx0 N (t + 1)).d 1 2 rfl (zActOf I hA) = 0 :=
  ZInQ.Contrib.OneProof.Ms7E10.selClass_closed (suppDataS C.K (N.S₀ (t + 1)) (N.S₀ (t + 1))
    (StageRing (t + 1)) (famM0 N (t + 1) (t + 1)) (famConds0 N (t + 1) (t + 1)) (placeE N (t + 1))
    (famXE N (t + 1) (t + 1)) (famEUE N (t + 1) (t + 1)) ∅) (gOf I hA) (uOf I hA)
    (nc_g_closedOf I hA) (nc_u_closedOf I hA) (Classical.choose_spec (hlocOf I hA))

end Of

section Printed

variable {N : NoChainPres C D F x G.toFamily} {t : ℕ} (I : NoChainE2Inputs N t)

/-- **The printed datum of the stage** (tex 2914–2936): the datum of `exists_normRelations` for the
stage's Cai–Chen–Liu print. Kind: definition. -/
def datumU : HeegnerPointData (Ecurve ℓ) :=
  ZInQ.Contrib.OneProof.MsHeegnerStages.printDatum I.print I.unitFactor_eq_one

omit [(Ecurve ℓ).IsElliptic] in
/-- Its full anchor (PROVED). -/
theorem anchorU : FullAnchor (Ecurve ℓ) C.K I.cp I.emb I.κ (datumU I) :=
  ZInQ.Contrib.OneProof.MsHeegnerStages.printDatum_anchor I.print I.unitFactor_eq_one

omit [(Ecurve ℓ).IsElliptic] in
/-- Its norm relations (PROVED). -/
theorem normRelationsU : (datumU I).NormRelations :=
  ZInQ.Contrib.OneProof.MsHeegnerStages.printDatum_normRelations I.print I.unitFactor_eq_one

/-- **The actual class at the printed datum** (definition). -/
def zActU : (cx0 N (t + 1)).X 1 := zActOf I (anchorU I)

/-- It is a cocycle (PROVED). -/
theorem zActU_closed : (cx0 N (t + 1)).d 1 2 rfl (zActU I) = 0 := zActOf_closed I (anchorU I)

end Printed

section Build

variable (I : NoChainInputs (D := D) (x := x) G) (cd : CCLData C) (hcomp : CompanionFact D)
  (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)

/-- **The actual classes of `C_∅` at one anchored datum per address** (tex 2914–2930, 3877–3892,
4153): `zActU` at the positive stages, with the type of `E9.ncZ`. Kind: definition. -/
def ncZU : ∀ s, (cx0 (noChainPresOf I) s).X 1
  | 0 => 0
  | t + 1 => zActU (noChainE2InputsOf I cd hcomp hrk t)

/-- They are cocycles (PROVED). -/
theorem ncZU_closed : ∀ s, (cx0 (noChainPresOf I) s).d 1 2 rfl (ncZU I cd hcomp hrk s) = 0
  | 0 => map_zero _
  | _ + 1 => zActU_closed _

/-- **One datum for every stage** (PROVED, `rfl`): the printed datum of the stage `t + 1` is the
printed datum of the address's print `cd.print`, the same at every stage. -/
theorem datumU_eq (hu : ZInQ.Manuscript.RC.PrintsArith.cclUnitFactor C.K 1 = 1) (t : ℕ) :
    datumU (noChainE2InputsOf I cd hcomp hrk t) =
      ZInQ.Contrib.OneProof.MsHeegnerStages.printDatum cd.print hu := rfl

/-- **The classes `z = L · z_act` for the fixed multiplier `L`** (tex 3864–3866). Kind:
definition. -/
def zL (L : ℤ) (s : ℕ) : (cx0 (noChainPresOf I) s).X 1 := L • ncZU I cd hcomp hrk s

/-- They are cocycles (PROVED). -/
theorem zL_closed (L : ℤ) (s : ℕ) :
    (cx0 (noChainPresOf I) s).d 1 2 rfl (zL I cd hcomp hrk L s) = 0 := by
  rw [zL, map_zsmul, ncZU_closed, smul_zero]

end Build

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView

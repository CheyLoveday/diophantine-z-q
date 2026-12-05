import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.SelModelDual
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Core

/-!
# Retained models of `C_{∅^⊥}` and `τ^*C_∅` (the start pin's `RY`, `RZ`)

Manuscript `diophantine_zq.tex`, tex 2794–2813, 3705–3711, 3808–3810, 3837–3848 (the orthogonal and
conjugate data) and Lemma `ex:limits-inner-limit` / `ex:limits-residual-bound` (tex 4391–4648).

* `dOldCondT`, `dOldCondD` (definitions): the transported (`selT`: Kummer / full) and orthogonal
  (`selD`: Kummer / zero) conditions against the reference ones over `A_{j+1}`;
* `condT_free`, `condD_free` (PROVED): the condition terms are free;
* **`countsT`**, **`countsD`** (PROVED from the prints): the two residual counts;
* **`exists_models_DT`** (PROVED from the prints, on `E9.exists_cx0_st0`'s hypotheses): retained
  models of one shape for both complexes at `U`-many stages of `G`;
* **`models_DT_nonempty`** (PROVED from the prints): the non-vacuity witness at the headline's
  no-chain data `noChainPresOf I`, at a positive stage.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.HeegnerAlgebra
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom zeroGHom)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  gcxBaseChange)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (finite_bcoef BCoef)
open ZInQ.Contrib.CloudB3E1Torsion (stW stH CondSEquiv kummerAtCond' fullAtCond zeroAtCond)
open ZInQ.Contrib.CloudB3E2.St0Shape (oldCond)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (stW_eq_cubic)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit resRank
  finrank_homology_add residualSel_counts)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres placeE)
open ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (nc_fullTorsion_two nc_finrank_eq_two nc_totallyComplex
  nc_two_mem_S₀ nc_two_mem_twoN)
open scoped Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass acoefTop acoefTop_discrete
attribute [local instance] ZInQ.Contrib.OneProof.Ms7Mx.E9.ncTwist_isElliptic

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ)

/-! ### The conditions against the reference -/

/-- The dual coefficient modules are free over the stage rings. Kind: PROVED. -/
local instance famMD_free (s s' : ℕ) : Module.Free (StageRing s') (famMD N s s') :=
  Module.Free.of_basis (dBasis N s s')

/-- The absent chain representations are free (vacuously). Kind: PROVED. -/
local instance famXD_free (s s' : ℕ) (j : Empty × Bool) :
    Module.Free (StageRing s') (famXD N s s' j).V :=
  j.1.elim

/-- **The transported condition of `τ^*C_∅` against the reference** (label `1`).
Kind: definition. -/
def dOldCondT (s j : ℕ) (v : Places C.K (N.S₀ s)) (h : v.1 ∈ N.S₀ s) :
    CondSEquiv (Set.Subset.refl (N.S₀ s)) (stageEquiv (j + 1)) (dM N s j) (dM_smul N s j) v
      (oldCond (Set.Subset.refl (N.S₀ s))
        (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaD N s s'))
        (famCondsT N s) (j + 1) v h)
      (dStd N 1 s j v) := by
  by_cases hP : v.1 ∈ placesTwoN C.K ℓ
  · have e1 : oldCond (Set.Subset.refl (N.S₀ s))
        (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaD N s s'))
        (famCondsT N s) (j + 1) v h = condKD N s j v hP := by
      unfold oldCond famCondsT ofCondAt condT condPair
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hP)]
    rw [e1]
    unfold condKD
    rw [show dStd N 1 s j v = kummerAt (k := Acoef (j + 1)) v _ (2 ^ (j + 1)) (dIota N s j v)
      (dIota_smul N s j v) by unfold dStd standardOldAt dLabel; simp only [hP, ↓reduceIte]; rfl]
    exact kummerAtCond' (Set.Subset.refl (N.S₀ s)) (stageEquiv (j + 1)) (dM N s j)
      (dM_smul N s j) v _ _ _ _ _ _ (fun t => by simp [dIota, hP])
  · have e1 : oldCond (Set.Subset.refl (N.S₀ s))
        (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaD N s s'))
        (famCondsT N s) (j + 1) v h =
        fullAt C.K (N.S₀ s) (StageRing (j + 1)) (famMD N s (j + 1)) v := by
      unfold oldCond famCondsT ofCondAt condT condPair
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hP)]
    rw [e1, show dStd N 1 s j v = fullAt C.K (N.S₀ s) (Acoef (j + 1))
      (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaD N s (j + 1))) v
      by unfold dStd standardOldAt dLabel; simp only [hP, ↓reduceIte]; rfl]
    exact fullAtCond (Set.Subset.refl (N.S₀ s)) (stageEquiv (j + 1)) (dM N s j) (dM_smul N s j) v

/-- **The orthogonal condition of `C_{∅^⊥}` against the reference** (label `0`).
Kind: definition. -/
def dOldCondD (s j : ℕ) (v : Places C.K (N.S₀ s)) (h : v.1 ∈ N.S₀ s) :
    CondSEquiv (Set.Subset.refl (N.S₀ s)) (stageEquiv (j + 1)) (dM N s j) (dM_smul N s j) v
      (oldCond (Set.Subset.refl (N.S₀ s))
        (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaD N s s'))
        (famCondsD N s) (j + 1) v h)
      (dStd N 0 s j v) := by
  by_cases hP : v.1 ∈ placesTwoN C.K ℓ
  · have e1 : oldCond (Set.Subset.refl (N.S₀ s))
        (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaD N s s'))
        (famCondsD N s) (j + 1) v h = condKD N s j v hP := by
      unfold oldCond famCondsD ofCondAt condD condPair
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hP)]
    rw [e1]
    unfold condKD
    rw [show dStd N 0 s j v = kummerAt (k := Acoef (j + 1)) v _ (2 ^ (j + 1)) (dIota N s j v)
      (dIota_smul N s j v) by unfold dStd standardOldAt dLabel; simp only [hP, ↓reduceIte]; rfl]
    exact kummerAtCond' (Set.Subset.refl (N.S₀ s)) (stageEquiv (j + 1)) (dM N s j)
      (dM_smul N s j) v _ _ _ _ _ _ (fun t => by simp [dIota, hP])
  · have e1 : oldCond (Set.Subset.refl (N.S₀ s))
        (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaD N s s'))
        (famCondsD N s) (j + 1) v h =
        zeroAt C.K (N.S₀ s) (StageRing (j + 1)) (famMD N s (j + 1)) v := by
      unfold oldCond famCondsD ofCondAt condD condPair
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hP)]
    rw [e1, show dStd N 0 s j v = zeroAt C.K (N.S₀ s) (Acoef (j + 1))
      (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaD N s (j + 1))) v
      by unfold dStd standardOldAt dLabel; simp only [hP, ↓reduceIte]]
    exact zeroAtCond (Set.Subset.refl (N.S₀ s)) (stageEquiv (j + 1)) (dM N s j) (dM_smul N s j) v

/-! ### Free terms -/

open scoped Classical in
/-- **The Kummer term of the dual twist is free** over the stage ring (tex 3413–3438, 4409–4414),
as `KummerFree.free_kumTerm_stage` with `α^{-1}`. Kind: PROVED. -/
theorem free_kumTermD (s j : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ) :
    Module.Free (StageRing (j + 1)) (kumTerm (StageRing (j + 1))
      (ResMod (locMap C.K (N.S₀ s) v.1) (famMD N s (j + 1)))
      (kummerIotaS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (j + 1) (N.sh s)
        (N.hs s) (N.hs0 s) (alphaD N s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v)) := by
  let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := ZMod (2 ^ (j + 1))) (j + 1))
  have hT : ∀ t : TorsS C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ),
      (2 ^ (j + 1)) • t = 0 := fun t => Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.1 t.2)
  let ψe : TorsAlg (v.1.adicCompletion C.K) (localTwist (stW (ℓ := ℓ) (C := C))
        (stH (Fam := F) (x := x) (C := C)) v.1) (2 ^ (j + 1)) ≃+
      TorsS C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ) :=
    (twistTors ((stW (ℓ := ℓ) (C := C)).baseChange (v.1.adicCompletion C.K))
      (algebraMap C.K (v.1.adicCompletion C.K) (stH (Fam := F) (x := x) (C := C)))
      two_ne_zero (localSqrt_ne_zero (N.sh s) (N.hs0 s) v.1)
      (localSqrt_sq (N.sh s) (N.hs s) v.1) (2 ^ (j + 1))).trans
      (compTorsEquiv (stW (ℓ := ℓ) (C := C)) (2 ^ (j + 1)) (HasFullTwoTorsion.full (j + 1))
        v.1).symm
  let Θ : CoefMod (Acoef (j + 1)) (alphaD N s (j + 1))
      (TorsS C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ)) ≃+
      ResMod (locMap C.K (N.S₀ s) v.1) (famMD N s (j + 1)) := AddEquiv.refl _
  have hΘ : ∀ (c : StageRing (j + 1)) x, Θ (stageEquiv (j + 1) c • x) = c • Θ x :=
    fun _ _ => rfl
  have hιeq : ∀ u, kummerIotaS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (j + 1)
      (N.sh s) (N.hs s) (N.hs0 s) (alphaD N s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v u =
      Θ (oneTmul (Acoef (j + 1)) (alphaD N s (j + 1)) _ (ψe u)) := fun _ => rfl
  refine free_kumTerm _ (kummerIotaS_smul (Set.Subset.refl (N.S₀ s)) _ (j + 1) (N.sh s)
      (N.hs s) (N.hs0 s) (alphaD N s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v
      (alphaD_locallyQuad N s j v hP))
    (coef_span _ (stageEquiv (j + 1)) Θ hΘ ψe _ hιeq)
    (fun i => (pb.basis.coord i).toAddMonoidHom.comp (stageEquiv (j + 1)).toAddMonoidHom)
    (fun i => Classical.choose (coef_sep _ hT (stageEquiv (j + 1)) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom))
    (fun i a t => Classical.choose_spec (coef_sep _ hT (stageEquiv (j + 1)) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom) a t) ?_
  intro a ha
  apply (stageEquiv (j + 1)).injective
  rw [map_zero]
  exact pb.basis.forall_coord_eq_zero_iff.1 ha

/-- The Kummer condition of the dual twist has free terms. Kind: PROVED. -/
theorem condKD_free (s j : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ) (n : ℤ) :
    Module.Free (StageRing (j + 1)) ((condKD N s j v hP).U.X n) := by
  have : Module.Flat (StageRing (j + 1))
      (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) (j + 1) (alphaD N s (j + 1))) :=
    haveI := Module.Free.of_basis (dBasis N s (j + 1))
    inferInstance
  have hM : Module.Flat (StageRing (j + 1)) (ResMod (locMap C.K (N.S₀ s) v.1) (famMD N s (j + 1))) :=
    inferInstanceAs (Module.Flat (StageRing (j + 1))
      (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) (j + 1) (alphaD N s (j + 1))))
  exact free_kummerConditionIn_X (stageRing_isNilpotent_maximalIdeal (j + 1)) _
    (kummerIotaS_smul (Set.Subset.refl (N.S₀ s)) _ (j + 1) (N.sh s) (N.hs s) (N.hs0 s)
      (alphaD N s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v (alphaD_locallyQuad N s j v hP))
    (free_kumTermD N s j v hP) n

/-- The transported conditions have free terms. Kind: PROVED. -/
theorem condT_free (s j : ℕ) (v : Places C.K (N.S₀ s)) (n : ℤ) :
    Module.Free (StageRing (j + 1)) ((condT N s j v).U.X n) := by
  unfold condT condPair
  by_cases hP : v.1 ∈ placesTwoN C.K ℓ
  · rw [dite_eq_left_of_eq_true (eq_true hP)]
    exact condKD_free N s j v hP n
  · rw [dite_eq_right_of_eq_false (eq_false hP)]
    have : Module.Flat (StageRing (j + 1))
        (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) (j + 1) (alphaD N s (j + 1))) :=
      haveI := Module.Free.of_basis (dBasis N s (j + 1))
      inferInstance
    have hM : Module.Flat (StageRing (j + 1))
        (ResMod (locMap C.K (N.S₀ s) v.1) (famMD N s (j + 1))) :=
      inferInstanceAs (Module.Flat (StageRing (j + 1))
        (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) (j + 1) (alphaD N s (j + 1))))
    exact ZInQ.Contrib.RC53Assist.InnerLimitArith.free_natX _ (fun i =>
      ZInQ.Contrib.RC53Assist.InnerLimitArith.free_contCochains (R := StageRing (j + 1))
        (G := Gloc C.K v.1) (M := ResMod (locMap C.K (N.S₀ s) v.1) (famMD N s (j + 1)))
        (stageRing_isNilpotent_maximalIdeal (j + 1)) i) n

/-- The orthogonal conditions have free terms. Kind: PROVED. -/
theorem condD_free (s j : ℕ) (v : Places C.K (N.S₀ s)) (n : ℤ) :
    Module.Free (StageRing (j + 1)) ((condD N s j v).U.X n) := by
  unfold condD condPair
  by_cases hP : v.1 ∈ placesTwoN C.K ℓ
  · rw [dite_eq_left_of_eq_true (eq_true hP)]
    exact condKD_free N s j v hP n
  · rw [dite_eq_right_of_eq_false (eq_false hP)]
    exact inferInstanceAs (Module.Free (StageRing (j + 1)) PUnit)

/-- The terms of `selCx (selT N s)` are flat. Kind: PROVED. -/
theorem selT_flat (s : ℕ) [NeZero s] (hS₀ : (N.S₀ s).Finite) (n : ℤ) :
    Module.Flat (StageRing s) ((dCx N (fun s => famCondsT N s) s).X n) := by
  let _ : Fintype (Places C.K (N.S₀ s)) := hS₀.fintype
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
  have := ZInQ.Manuscript.RC.Wiring.genCx_free C.K (N.S₀ (j + 1)) (N.S₀ (j + 1))
    (famMD N (j + 1)) (famCondsT N (j + 1)) (placeE N (j + 1)) (famXD N (j + 1))
    (famEUD N (j + 1)) (j + 1) (fun v n => condT_free N (j + 1) j v n) (∅ : Finset Empty) n
  infer_instance

/-- The terms of `selCx (selD N s)` are flat. Kind: PROVED. -/
theorem selD_flat (s : ℕ) [NeZero s] (hS₀ : (N.S₀ s).Finite) (n : ℤ) :
    Module.Flat (StageRing s) ((dCx N (fun s => famCondsD N s) s).X n) := by
  let _ : Fintype (Places C.K (N.S₀ s)) := hS₀.fintype
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
  have := ZInQ.Manuscript.RC.Wiring.genCx_free C.K (N.S₀ (j + 1)) (N.S₀ (j + 1))
    (famMD N (j + 1)) (famCondsD N (j + 1)) (placeE N (j + 1)) (famXD N (j + 1))
    (famEUD N (j + 1)) (j + 1) (fun v n => condD_free N (j + 1) j v n) (∅ : Finset Empty) n
  infer_instance

/-! ### The counts -/

/-- **A Kummer reference condition has `u⁰ ≤ 2`**: its degree-zero term is the coefficient
module, of residual dimension two. Kind: PROVED. -/
theorem dKummer_u0_le (o s j : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ) :
    resRank (dStd N o s j v).U 0 ≤ 2 := by
  rw [dStd_U_kum N o s j v hP]
  unfold resRank
  let k := ResidueField (Acoef (j + 1))
  let M₁ := ResMod (locMap C.K (N.S₀ s) v.1)
    (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaD N s (j + 1)))
  let U := kummerConditionIn (Acoef (j + 1)) (dIota N s j v) (dIota_smul N s j v)
  have hE2 := nc_fullTorsion_two N s
  have e0 : (gcxBaseChange k U).X 0 ≃ₗ[k] BCoef (Acoef (j + 1)) k M₁ :=
    cocycleConditionBaseChangeZeroEquiv _ _ k
  have hMb : Module.finrank (ZMod 2)
      (inflatedResidualModule (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C))) = 2 :=
    (torsTwoLinear (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) hE2).finrank_eq.trans
      ZInQ.Contrib.CloudB3RC53.RankCounts.finrank_zmod2_sq
  have hd : Module.finrank k (BCoef (Acoef (j + 1)) k M₁) = 2 :=
    (scalar_finrank_eq (stageResidueFieldEquiv (j + 1))
      (inflatedLocalCoefResidualEquiv (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) j
        (alphaD N s (j + 1)) ((N.full s).full (j + 1)) ((N.full s).full j) hE2 v)).trans hMb
  have : Finite M₁ := inferInstanceAs (Finite (Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1)
    (alphaD N s (j + 1))))
  have : Finite (BCoef (Acoef (j + 1)) k M₁) := finite_bcoef _ _ _
  have : Module.Finite k (BCoef (Acoef (j + 1)) k M₁) := Module.Finite.of_finite
  have : Module.Finite k ((gcxBaseChange k U).X 0) := Module.Finite.equiv e0.symm
  have h := finrank_homology_add (gcxBaseChange k U) 0
  have hk := Submodule.finrank_le (LinearMap.ker ((gcxBaseChange k U).d 0 (0 + 1) rfl))
  rw [e0.finrank_eq, hd] at hk
  show Module.finrank k ((gcxBaseChange k U).toCC.homology 0) ≤ 2
  omega

/-- **The two counts for `τ^*C_∅`** (tex 4519–4575). Kind: PROVED from the prints. -/
theorem countsT (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (hk0 : D.kfin < 0) (j : ℕ)
    (hSfin : (N.S₀ (j + 1)).Finite) :
    dRefRk N 1 j 0 + dRefRk N 1 j 2 = dRefRk N 1 j 1 + dRefRk N 1 j 3 ∧
      2 * ({v : Places C.K (N.S₀ (j + 1)) | v.1 ∈ N.S₀ (j + 1) ∧
        v.1 ∉ placesTwoN C.K ℓ}.ncard : ℤ) ≤ (dRefRk N 1 j 1 : ℤ) - dRefRk N 1 j 0 + 2 :=
  residualSel_counts (Set.Subset.refl (N.S₀ (j + 1))) (stW (ℓ := ℓ) (C := C)) j
    (alphaD N (j + 1) (j + 1)) (fun v _ => dStd N 1 (j + 1) j v)
    ((N.full (j + 1)).full (j + 1)) ((N.full (j + 1)).full j)
    (nc_fullTorsion_two N (j + 1)) stW_eq_cubic h410 h51 h28 h23 hlcd hloc hglob
    (nc_finrank_eq_two N hk0) (nc_totallyComplex N hk0) hSfin (nc_two_mem_S₀ N j)
    (placesTwoN C.K ℓ) nc_two_mem_twoN (fun v _ hP => dStd_U_full N (j + 1) j v hP)
    (fun v _ hP => dStd_term N 1 (j + 1) j v hP) (fun v _ _ n => dStd_finite N hloc hlcd 1 (j + 1) j v n)
    (fun v _ hP => dKummerResidualCount N 1 (j + 1) j v hP)

/-- **The two counts for `C_{∅^⊥}`** (tex 4519–4575, 3837–3848): the zero places are the full
places of `C_∅`. Kind: PROVED from the prints. -/
theorem countsD (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (hk0 : D.kfin < 0) (j : ℕ)
    (hSfin : (N.S₀ (j + 1)).Finite) :
    dRefRk N 0 j 0 + dRefRk N 0 j 2 = dRefRk N 0 j 1 + dRefRk N 0 j 3 ∧
      2 * ({v : Places C.K (N.S₀ (j + 1)) | v.1 ∈ N.S₀ (j + 1) ∧
        v.1 ∉ placesTwoN C.K ℓ}.ncard : ℤ) ≤ (dRefRk N 0 j 1 : ℤ) - dRefRk N 0 j 0 + 2 :=
  residualSel_counts_KZ (Set.Subset.refl (N.S₀ (j + 1))) (stW (ℓ := ℓ) (C := C)) j
    (alphaD N (j + 1) (j + 1)) (fun v _ => dStd N 0 (j + 1) j v)
    ((N.full (j + 1)).full (j + 1)) ((N.full (j + 1)).full j)
    (nc_fullTorsion_two N (j + 1)) stW_eq_cubic h410 h51 h28 h23 hlcd hloc hglob
    (nc_finrank_eq_two N hk0) (nc_totallyComplex N hk0) hSfin (nc_two_mem_S₀ N j)
    (placesTwoN C.K ℓ) (placesTwoN C.K ℓ)ᶜ nc_two_mem_twoN (fun _ h h' => h' h)
    (fun v _ hZ => dStd_U_zero N (j + 1) j v hZ) (fun _ _ hK hZ => absurd hK hZ)
    (fun v _ hP => dStd_term N 0 (j + 1) j v hP) (fun v _ _ n => dStd_finite N hloc hlcd 0 (j + 1) j v n)
    (fun v _ hP => dKummerResidualCount N 0 (j + 1) j v hP)
    (fun v _ hP => dKummer_u0_le N 0 (j + 1) j v hP) (fun v hv => absurd v.2 hv)

/-! ### The models -/

/-- **Retained models of one shape for `C_{∅^⊥}` and `τ^*C_∅`** (tex 4391–4451, 4519–4575): on
the hypotheses of `E9.exists_cx0_st0`, at `U`-many stages of `G`. This discharges a3-i's
`hModels`. Kind: PROVED from the named prints. -/
theorem exists_models_DT (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hS₁ : S₁.Finite)
    (hsub : ∀ s, N.S₀ s ⊆ S₁ ∪ placesOf C.K (Ψ.r s : ℤ))
    (hsplit : MovingPrimesSplit Ψ) (G : Set ℕ) (U : Ultrafilter ℕ)
    (hpos : ∀ s ∈ G, 0 < s) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) :
    ∃ mY mZ : ℕ × ℕ × ℕ, ∀ᶠ s in (U : Filter ℕ), s ∈ G ∧
      Nonempty (SPF.RModel mY.1 mY.2.1 mY.2.2 (selCx (SPF.selD N s))) ∧
      Nonempty (SPF.RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (SPF.selT N s))) := by
  obtain ⟨mY, hY⟩ := exists_d_models N 0 (fun s => famCondsD N s) (dOldCondD N) (Or.inl rfl)
    h410 h51 h28 h23 hlcd hloc hglob hk0 hS₁ hsub hsplit G U hpos hG
    (fun s _ hS n => selD_flat N s hS n)
    (fun j hS => countsD N h410 h51 h28 h23 hlcd hloc hglob hk0 j hS)
  obtain ⟨mZ, hZ⟩ := exists_d_models N 1 (fun s => famCondsT N s) (dOldCondT N) (Or.inr rfl)
    h410 h51 h28 h23 hlcd hloc hglob hk0 hS₁ hsub hsplit G U hpos hG
    (fun s _ hS n => selT_flat N s hS n)
    (fun j hS => countsT N h410 h51 h28 h23 hlcd hloc hglob hk0 j hS)
  refine ⟨mY, mZ, ?_⟩
  filter_upwards [hY, hZ] with s hy hz
  exact ⟨hy.1, hy.2, hz.2⟩

/-! ### Non-vacuity at the headline's no-chain data -/

section NV

open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs noChainPresOf NoChainPrints nc_support
  nc_fixed_finite nc_pos_eventually)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)

variable {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **Non-vacuity of `RY`, `RZ`** (rule 7): at the headline's no-chain presentation
`noChainPresOf I`, with the support bound `nc_support` / `nc_fixed_finite` and the positive stages
(as `E9.exists_ncShape`), there is a positive stage `s` at which both `selCx (selD …)` and
`selCx (selT …)` have retained models (of the shapes `mY`, `mZ`). Kind: PROVED from the named
prints, the companion fact and split moving primes. -/
theorem models_DT_nonempty (I : NoChainInputs (D := D) (x := x) G) (pr : NoChainPrints)
    (hcomp : CompanionFact D) (hsplit : MovingPrimesSplit G.toFamily) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) :
    ∃ mY mZ : ℕ × ℕ × ℕ, ∃ s, 0 < s ∧
      Nonempty (SPF.RModel mY.1 mY.2.1 mY.2.2 (selCx (SPF.selD (noChainPresOf I) s))) ∧
      Nonempty (SPF.RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (SPF.selT (noChainPresOf I) s))) := by
  obtain ⟨mY, mZ, h⟩ := exists_models_DT (noChainPresOf I) pr.h410 pr.h51 pr.h28 pr.h23
    pr.hlcd pr.hloc pr.hglob hcomp.1 (nc_fixed_finite I) (nc_support I) hsplit
    {s : ℕ | 0 < s} U (fun _ hs => hs) (nc_pos_eventually U hU)
  obtain ⟨s, hs⟩ := h.exists
  exact ⟨mY, mZ, s, hs⟩

end NV

end ZInQ.Contrib.OneProof.Ms7Mx.SPW

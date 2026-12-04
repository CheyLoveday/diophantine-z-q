import ZInQKernel.Contrib.OneProof.Ms7Mx.SPF.Pin
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.SelModelShared

/-!
# Retained models of the stage complexes on the dual coefficient module

Manuscript `diophantine_zq.tex`: the dual twist `M(α^{-1})` (tex 2794–2805), the orthogonal and
transported conditions (tex 2810–2813, 3808–3810), the start pin's complexes `C_{∅^⊥}` and
`τ^*C_∅` (tex 3705–3711, 3837–3848), and Lemma `ex:limits-inner-limit` / `ex:limits-residual-bound`
(tex 4391–4648) for their retained models.

The stage complexes `selCx (SPF.selD N s)` and `selCx (SPF.selT N s)` are genuine support complexes
over `S₀(s)` of the dual module `M(α^{-1})`, with no chain index, whose conditions are Kummer for the
dual twist above `2N` and, elsewhere, zero (`selD`) or full (`selT`). This file does, for both at
once (the label `o` off `2N`: `0` zero, `1` full), what `E9.NoChain.Residual` / `Models` do for
`C_∅`, with `α := alphaD = α^{-1}`:

* `dLabel`, `dIota`, `dStd` (definitions): the reference conditions over `A_{j+1}`;
* **`genCxResidualIso_d`**, **`resRk_d_eq`** (PROVED): residual cohomology of the stage complex is
  that of the reference complex, from per-place `CondSEquiv`s;
* **`dRef_finite`**, **`dRef_finrank_le`**, **`dRef_range`**, **`dResidualBound`** (PROVED from
  the prints): finiteness, the uniform bound and the range `[0, 3]`;
* **`dKummerResidualCount`** (PROVED): the residual Kummer count for the dual twist;
* **`exists_d_models`** (PROVED from the prints and the per-family inputs): retained models of one
  shape at `U`-many stages.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.HeegnerAlgebra
open ZInQ.Manuscript.RC.TwistDictionary
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  ResidualCohomologyFinite gcxBaseChange)
open ZInQ.Contrib.CloudB3E1Torsion (stW stH CondSEquiv kummerAtCond' fullAtCond zeroAtCond
  actualForm_residual)
open ZInQ.Contrib.CloudB3E2.St0Shape (actualFormConds oldCond GenCxResidualIso
  genCxResidualIso_of_actualForm)
open ZInQ.Contrib.CloudB3E2.NormCochain (isLocallyQuadAt_stage)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (resRk resRk_eq pkTerm
  actualSelmer_finrank_le_of_places fullAt_residual_bound stW_eq_cubic exists_shaped_st0_of_bound)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (KummerResidualCount twoDeg
  MovingPrimesSplit)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres placeE hwE)
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (alphaD famMD famXD famEUD)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (ncTwist_isElliptic nc_fullTorsion_two ncard_S₀_le
  nc_twoN_finite nc_radicand nc_totallyComplex nc_two_mem_S₀ nc_two_mem_twoN
  localKummerCount_ncTwist ncTwoTorsionRational two_le_full_nc nc_finrank_eq_two)
open scoped Classical
open scoped PowerSeries.WithPiTopology
open scoped ZInQ.Contrib.OneProof.Ms7Mx.SPF

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass acoefTop acoefTop_discrete
attribute [local instance] ZInQ.Contrib.OneProof.Ms7Mx.E9.ncTwist_isElliptic

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ)

/-! ### The reference conditions -/

/-- **The reference labels**: Kummer (`2`) above `2N`, `o` elsewhere (`0` zero, `1` full).
Kind: definition. -/
def dLabel (o s : ℕ) (v : Places C.K (N.S₀ s)) : ℕ :=
  if v.1 ∈ placesTwoN C.K ℓ then 2 else o

/-- **The reference coefficient maps of the dual twist**: `kummerIotaS` for `α^{-1}` above `2N`,
`0` elsewhere. Kind: definition. -/
def dIota (s j : ℕ) (v : Places C.K (N.S₀ s)) :
    TorsAlg (v.1.adicCompletion C.K) (localTwist (stW (ℓ := ℓ) (C := C))
      (stH (Fam := F) (x := x) (C := C)) v.1) (2 ^ (j + 1)) →+
      ResMod (locMap C.K (N.S₀ s) v.1)
        (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaD N s (j + 1))) :=
  if v.1 ∈ placesTwoN C.K ℓ then
    kummerIotaS (Set.Subset.refl (N.S₀ s)) _ (j + 1) (N.sh s) (N.hs s) (N.hs0 s)
      (alphaD N s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v
  else 0

omit [(Ecurve ℓ).IsElliptic] in
/-- The dual character is locally quadratic above `2N`. Kind: PROVED. -/
theorem alphaD_locallyQuad (s j : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ) :
    IsLocallyQuadAt (j + 1) (alphaD N s (j + 1)) (quadChar (N.sh s) (N.hs s) (N.hs0 s)) v.1 :=
  isLocallyQuadAt_charInv (isLocallyQuadAt_stage (j + 1) (N.sh s) (N.hs s) (N.hs0 s)
    (N.ξ s) (N.ψf s (j + 1)) (N.hΨ s (j + 1)) v.1 hP)

/-- The reference coefficient maps are equivariant. Kind: PROVED. -/
theorem dIota_smul (s j : ℕ) (v : Places C.K (N.S₀ s)) (σ : Gloc C.K v.1)
    (t : TorsAlg (v.1.adicCompletion C.K) (localTwist (stW (ℓ := ℓ) (C := C))
      (stH (Fam := F) (x := x) (C := C)) v.1) (2 ^ (j + 1))) :
    dIota N s j v (σ • t) = σ • dIota N s j v t := by
  unfold dIota
  split_ifs with hP
  · exact kummerIotaS_smul (Set.Subset.refl (N.S₀ s)) _ (j + 1) (N.sh s) (N.hs s) (N.hs0 s)
      (alphaD N s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v
      (alphaD_locallyQuad N s j v hP) σ t
  · simp

/-- The dual coefficient module of the stage `s` at the precision `j + 1`. Kind: definition. -/
abbrev dM (s j : ℕ) : Type :=
  Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaD N s (j + 1))

omit [(Ecurve ℓ).IsElliptic] in
/-- Its `StageRing`-module structure is that over `A_{j+1}` through `stageEquiv`. Kind: PROVED. -/
theorem dM_smul (s j : ℕ) (r : StageRing (j + 1)) (m : dM N s j) :
    r • m = stageEquiv (j + 1) r • m := rfl

/-- **The reference condition** at `v ∈ S₀(s)` over `A_{j+1}`, with label `o` off `2N`.
Kind: definition. -/
abbrev dStd (o s j : ℕ) (v : Places C.K (N.S₀ s)) :
    CondAt C.K (N.S₀ s) (Acoef (j + 1))
      (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaD N s (j + 1))) v :=
  standardOldAt C.K (N.S₀ s) (Acoef (j + 1))
    (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaD N s (j + 1))) v
    (dLabel N o s v) (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := F) (x := x) (C := C)) v.1)
    (2 ^ (j + 1)) (dIota N s j v) (dIota_smul N s j v)

/-- Above `2N` the reference condition is the Kummer condition. Kind: PROVED. -/
theorem dStd_U_kum (o s j : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ) :
    (dStd N o s j v).U = kummerConditionIn (Acoef (j + 1)) (dIota N s j v) (dIota_smul N s j v) := by
  unfold dStd standardOldAt dLabel
  simp only [hP, ↓reduceIte]
  rfl

/-- Off `2N` with label `1` the reference condition is full. Kind: PROVED. -/
theorem dStd_U_full (s j : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∉ placesTwoN C.K ℓ) :
    (dStd N 1 s j v).U = locAt C.K (N.S₀ s) (Acoef (j + 1))
      (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaD N s (j + 1))) v := by
  unfold dStd standardOldAt dLabel
  simp only [hP, ↓reduceIte]
  rfl

/-- Off `2N` with label `0` the reference condition is zero. Kind: PROVED. -/
theorem dStd_U_zero (s j : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∉ placesTwoN C.K ℓ) :
    (dStd N 0 s j v).U = (zeroAt C.K (N.S₀ s) (Acoef (j + 1))
      (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
        (alphaD N s (j + 1))) v).U := by
  unfold dStd standardOldAt dLabel
  simp only [hP, ↓reduceIte]

/-- Above `2N` the reference condition lives in degrees `0, 1`. Kind: PROVED. -/
theorem dStd_term (o s j : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ)
    (n : ℤ) (hn : n < 0 ∨ 1 < n) : Subsingleton ((dStd N o s j v).U.X n) := by
  rw [dStd_U_kum N o s j v hP]
  exact cocycleCondition_term_range _ _ n hn

/-- The reference conditions have finite residual cohomology. Kind: PROVED from the prints. -/
theorem dStd_finite (hloc : MilneLocalFiniteness) (hlcd : MilneLocalDimensionTwo) (o s j : ℕ)
    (v : Places C.K (N.S₀ s)) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1))) (dStd N o s j v).U).toCC.homology n) :=
  (standardOldAt_residual_bound (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) j
    (alphaD N s (j + 1)) ((N.full s).full (j + 1)) ((N.full s).full j)
    (nc_fullTorsion_two N s) v (dLabel N o s v)
    (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := F) (x := x) (C := C)) v.1)
    (2 ^ (j + 1)) (dIota N s j v) (dIota_smul N s j v) hloc hlcd n).1

/-! ### The residual Kummer count for the dual twist -/

omit [(Ecurve ℓ).IsElliptic] in
include N in
/-- `h ≠ 0` (as `E9.ncStH_ne_zero`), with no `IsDomain` search: a nonzero element of the field
`K_S` is a unit. Kind: PROVED. -/
theorem dStH_ne_zero : (stH (Fam := F) (x := x) (C := C)) ≠ 0 := by
  intro h0
  have h := N.hs 0
  change N.sh 0 ^ 2 = algebraMap C.K _ (stH (Fam := F) (x := x) (C := C)) at h
  rw [h0, map_zero] at h
  let _ : Nontrivial (KS C.K (N.S₀ 0)) := DivisionRing.toNontrivial
  exact ((Ne.isUnit (N.hs0 0)).pow 2).ne_zero h

include N in
/-- **Mattuck's count for the local twist** (as `E9.localKummerCount_ncTwist`, through
`dStH_ne_zero`). Kind: PROVED. -/
theorem dLocalKummerCount (w : HeightOneSpectrum (𝓞 C.K)) :
    LocalKummerCount (localTwist (stW (ℓ := ℓ) (C := C))
      (stH (Fam := F) (x := x) (C := C)) w) (twoDeg w) :=
  ZInQ.Contrib.OneProof.Ms7Mx.EM.localKummerCount_cubicTwist (Nat.cast_ne_zero.2 ell_ne_zero) _
    stW_eq_cubic (F.h x) (dStH_ne_zero N) w

/-- At a place above `2N` the reference coefficient map is `kummerIotaS` for `α^{-1}`.
Kind: PROVED. -/
theorem dIota_eq (s j : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ) :
    dIota N s j v = kummerIotaS (Set.Subset.refl (N.S₀ s)) _ (j + 1) (N.sh s)
      (N.hs s) (N.hs0 s) (alphaD N s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v := by
  unfold dIota
  simp only [hP, ↓reduceIte]

/-- The rank-two basis of the dual coefficient module over the stage ring. Kind: definition. -/
def dBasis (s s' : ℕ) : Module.Basis (Fin 2) (StageRing s')
    (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) s' (alphaD N s s')) :=
  Module.Basis.ofEquivFun ((stageCoefEquiv s' _ (alphaD N s s')).trans
    (stageBasis (ZInQ.Manuscript.RC.LambdaCoef.tateBasis (K := C.K) (S := N.S₀ s)
      (W := (Ecurve ℓ).baseChange C.K)) s'))

/-- **The residual Kummer count of the dual twist** (tex 3413–3438, 4551–4556): at every positive
stage and every place of `S₀` above `2N`, the reference Kummer condition has `h¹ = h⁰ + d_w`.
Kind: PROVED. -/
theorem dKummerResidualCount (o s j : ℕ) (v : Places C.K (N.S₀ s))
    (hP : v.1 ∈ placesTwoN C.K ℓ) :
    KummerResidualCount (dStd N o s j v).U (twoDeg v.1) := by
  unfold KummerResidualCount
  rw [dStd_U_kum N o s j v hP]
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
      ResMod (locMap C.K (N.S₀ s) v.1)
        (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (alphaD N s (j + 1))) :=
    AddEquiv.refl _
  have hΘ : ∀ (c : Acoef (j + 1)) x, Θ (RingEquiv.refl (Acoef (j + 1)) c • x) = c • Θ x :=
    fun _ _ => rfl
  have hιeq : ∀ u, dIota N s j v u =
      Θ (oneTmul (Acoef (j + 1)) (alphaD N s (j + 1)) _ (ψe u)) := by
    intro u
    rw [dIota_eq N s j v hP]
    rfl
  let b0 : Module.Basis (Fin 2) (Acoef (j + 1))
      (Mcoef C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K) (j + 1) (alphaD N s (j + 1))) :=
    (dBasis N s (j + 1)).mapCoeffs (stageEquiv (j + 1)) (fun _ _ => rfl)
  exact residual_kummer_count (k := Acoef (j + 1)) (m := 2 ^ (j + 1))
    (dvd_pow_self 2 (Nat.succ_ne_zero j)) (ncTwoTorsionRational v.1)
    (show Nat.card _ = 2 ^ (2 + twoDeg v.1) from dLocalKummerCount N v.1)
    (dIota N s j v) (dIota_smul N s j v)
    (coef_span _ (RingEquiv.refl _) Θ hΘ ψe _ hιeq)
    (fun i => (pb.basis.coord i).toAddMonoidHom)
    (fun i => Classical.choose (coef_sep _ hT (RingEquiv.refl _) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom))
    (fun i a t => Classical.choose_spec (coef_sep _ hT (RingEquiv.refl _) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom) a t)
    (fun a ha => pb.basis.forall_coord_eq_zero_iff.1 ha) b0

/-! ### The generic family -/

section Generic

variable (o : ℕ)
  (fc : ∀ s s' : ℕ, LocalConditions (StageRing s') (GKS C.K (N.S₀ s))
    (fun v : Places C.K (N.S₀ s) => Gloc C.K v.1) (fun v => locMap C.K (N.S₀ s) v.1)
    (famMD N s s'))
  (hc : ∀ s j (v : Places C.K (N.S₀ s)) (h : v.1 ∈ N.S₀ s),
    CondSEquiv (Set.Subset.refl (N.S₀ s)) (stageEquiv (j + 1)) (dM N s j) (dM_smul N s j) v
      (oldCond (Set.Subset.refl (N.S₀ s))
        (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaD N s s'))
        (fc s) (j + 1) v h)
      (dStd N o s j v))

/-- **The stage complex of the family** `fc` of conditions on the dual module: the genuine support
complex over `S₀(s)` at the precision `s`, with no chain index. Kind: definition. -/
abbrev dCx (s : ℕ) : GCx (StageRing s) :=
  genCx C.K (N.S₀ s) (N.S₀ s) (famMD N s) (fc s) (placeE N s) (famXD N s) (famEUD N s) s ∅

/-- The (absent) chain representations in the form of `genCxResidualIso_of_actualForm`.
Kind: definition. -/
abbrev dX (s : ℕ) : (s' : ℕ) → (j : Empty × Bool) → TopRep (StageRing s') (GUr C.K (placeE N s j).1) :=
  fun s' j => urRep (StageRing s') (Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaD N s s'))
    (newPlace (placeE N s j) (hwE N s j))

/-- The (absent) chain splits for `dX`. Kind: definition. -/
def dEU (s s' : ℕ) (j : Empty × Bool) :
    SplitInclusion (genuineUq C.K (N.S₀ s) (StageRing s') (placeE N s j) (dX N s s' j))
      (genuineLq C.K (N.S₀ s) (StageRing s') (famMD N s s') (placeE N s j)) :=
  j.1.elim

omit [(Ecurve ℓ).IsElliptic] in
/-- **With no chain place the chain data do not matter**: the stage complex is the one with the
chain data `dX`, `dEU` (both indexed by the empty type). Kind: PROVED. -/
theorem dCx_eq (s : ℕ) : dCx N fc s =
    genCx C.K (N.S₀ s) (N.S₀ s) (famMD N s) (fc s) (placeE N s) (dX N s) (dEU N s) s ∅ := by
  have key : ∀ (X1 X2 : (s' : ℕ) → (j : Empty × Bool) → TopRep (StageRing s')
      (GUr C.K (placeE N s j).1))
      (E1 : ∀ s' j, SplitInclusion (genuineUq C.K (N.S₀ s) (StageRing s') (placeE N s j) (X1 s' j))
        (genuineLq C.K (N.S₀ s) (StageRing s') (famMD N s s') (placeE N s j)))
      (E2 : ∀ s' j, SplitInclusion (genuineUq C.K (N.S₀ s) (StageRing s') (placeE N s j) (X2 s' j))
        (genuineLq C.K (N.S₀ s) (StageRing s') (famMD N s s') (placeE N s j))),
      genCx C.K (N.S₀ s) (N.S₀ s) (famMD N s) (fc s) (placeE N s) X1 E1 s ∅ =
        genCx C.K (N.S₀ s) (N.S₀ s) (famMD N s) (fc s) (placeE N s) X2 E2 s ∅ := by
    intro X1 X2 E1 E2
    obtain rfl : X1 = X2 := funext fun _ => funext fun j => j.1.elim
    obtain rfl : E1 = E2 := funext fun _ => funext fun j => j.1.elim
    rfl
  exact key _ _ _ _

include hc in
/-- The residual comparison at one precision. Kind: PROVED. -/
theorem d_residual (s j : ℕ) (n : ℤ) :
    (Module.Finite (ResidueField (StageRing (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (N.S₀ s) (StageRing (j + 1)) (famMD N s (j + 1))
          (actualFormConds (Set.Subset.refl (N.S₀ s))
            (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaD N s s'))
            (fc s) (j + 1)))) n) ↔
      Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (alphaD N s (j + 1)) (fun v _ => dStd N o s j v))) n)) ∧
    Module.finrank (ResidueField (StageRing (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (N.S₀ s) (StageRing (j + 1)) (famMD N s (j + 1))
          (actualFormConds (Set.Subset.refl (N.S₀ s))
            (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaD N s s'))
            (fc s) (j + 1)))) n) =
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (alphaD N s (j + 1)) (fun v _ => dStd N o s j v))) n) :=
  actualForm_residual (fun v h => hc s j v h) n

include hc in
/-- **`GenCxResidualIso` for the dual stage complex** (tex 4385–4414): the chain index is empty.
Kind: PROVED. -/
theorem genCxResidualIso_d (s : ℕ) {Rk : ℕ → ℤ → ℕ}
    (hfin : ∀ j n, Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
      (selCx (actualSelData (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
        (alphaD N s (j + 1)) (fun v _ => dStd N o s j v))) n))
    (hrank : ∀ j n, Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
      (selCx (actualSelData (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
        (alphaD N s (j + 1)) (fun v _ => dStd N o s j v))) n) = Rk (j + 1) n) :
    GenCxResidualIso C.K (N.S₀ s) (N.S₀ s) (famMD N s) (fc s) (placeE N s) (dX N s)
      (dEU N s) Rk :=
  genCxResidualIso_of_actualForm (Set.Subset.refl (N.S₀ s))
    (fun s' => Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaD N s s'))
    (fc s) (placeE N s) (hwE N s) (dEU N s) (fun _ j => j.1.elim)
    (fun j _ _ => j.1.elim) (fun _ hv => Or.inl hv)
    (fun s' hs' n => match s', hs' with
      | 0, h => absurd rfl h.ne
      | j + 1, _ => (d_residual N o fc hc s j n).1.2 (hfin j n))
    (fun s' hs' n => match s', hs' with
      | 0, h => absurd rfl h.ne
      | j + 1, _ => (d_residual N o fc hc s j n).2.trans (hrank j n))

/-- **The reference complexes have finite residual cohomology** (Milne ADT I.2.1 and I.4.15).
Kind: PROVED from the prints. -/
theorem dRef_finite (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (s : ℕ) (hSfin : (N.S₀ s).Finite) (j : ℕ) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (alphaD N s (j + 1)) (fun v _ => dStd N o s j v))) n) := by
  have h2 : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ N.S₀ s := fun v hv =>
    ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
      (stW (ℓ := ℓ) (C := C)) v hv
  let A := Acoef (j + 1)
  let M₀ := Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaD N s (j + 1))
  let c := fun (v : Places C.K (N.S₀ s)) (_ : v.1 ∈ N.S₀ s) => dStd N o s j v
  have : Finite A := inferInstanceAs (Finite (Acoef (j + 1)))
  have : Finite M₀ := inferInstanceAs (Finite M₀)
  have : Finite (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (alphaD N s (j + 1))) :=
    inferInstanceAs (Finite (Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (alphaD N s (j + 1))))
  have hfinRes : ResidualCohomologyFinite (selCx (galoisSelData C.K (N.S₀ s) A
      (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaD N s (j + 1)))
      (actualConditions (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
        (alphaD N s (j + 1)) c))) := by
    refine ZInQ.Contrib.RC53Assist.ResidualFiniteness.galoisSelmer_residualCohomologyFinite C.K
      (N.S₀ s) (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
        (alphaD N s (j + 1))) hloc hglob hSfin ?_ _ ?_
    · obtain ⟨e, he⟩ := ZInQ.Contrib.RC53Assist.InnerLimitArith.card_mcoef_eq_two_pow
        (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaD N s (j + 1))
      intro v hv
      have he' : Nat.card (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (alphaD N s (j + 1))) = 2 ^ e := he
      rw [he', Nat.cast_pow, Nat.cast_ofNat] at hv
      exact h2 v (v.isPrime.mem_of_pow_mem e hv)
    · intro v
      change ResidualCohomologyFinite (urOutside (Set.Subset.refl (N.S₀ s)) A M₀ c v).U
      have heq : (urOutside (Set.Subset.refl (N.S₀ s)) A M₀ c v).U = (c v v.2).U := by
        simp only [urOutside, dite_eq_left v.2]
      rw [heq]
      exact fun m => dStd_finite N hloc hlcd o s j v m
  exact (Module.Finite.equiv_iff (residualHomologyEquiv _ n)).mp (hfinRes n)

include hc in
/-- **The residual ranks of the dual stage complex are those of the reference complex**
(tex 4385–4414). Kind: PROVED. -/
theorem resRk_d_eq (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (j : ℕ) (hSfin : (N.S₀ (j + 1)).Finite) (n : ℤ) :
    resRk (fun s => dCx N fc s) (j + 1) n =
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (Set.Subset.refl (N.S₀ (j + 1))) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (alphaD N (j + 1) (j + 1)) (fun v _ => dStd N o (j + 1) j v))) n) := by
  have hI := genCxResidualIso_d N o fc hc (j + 1)
    (Rk := fun s' n => Module.finrank (ResidueField (Acoef (s' - 1 + 1))) (residualCohomologyAt
        (selCx (actualSelData (Set.Subset.refl (N.S₀ (j + 1))) (stW (ℓ := ℓ) (C := C))
          (s' - 1 + 1) (alphaD N (j + 1) (s' - 1 + 1))
          (fun v _ => dStd N o (j + 1) (s' - 1) v))) n))
    (fun j' n => dRef_finite N o hloc hglob hlcd (j + 1) hSfin j' n)
    (fun j' n => rfl)
  refine (resRk_eq (fun s => dCx N fc s) (j + 1) n).trans ?_
  rw [dCx_eq N fc (j + 1)]
  exact hI.rank_eq (j + 1) n

/-- The residual ranks of the reference complex at the stage `j + 1`. Kind: definition. -/
def dRefRk (j : ℕ) (n : ℤ) : ℕ :=
  Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
    (selCx (actualSelData (Set.Subset.refl (N.S₀ (j + 1))) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (alphaD N (j + 1) (j + 1)) (fun v _ => dStd N o (j + 1) j v))) n)

/-- **The reference complexes have residual ranks bounded in terms of `|S₀ s|` only**
(tex 4478–4582), for `o ∈ {0, 1}`. Kind: PROVED from the prints. -/
theorem dRef_finrank_le (ho : o = 0 ∨ o = 1) (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) (α : 𝓞 C.K) (hα : IsQuadraticRadicand C.K D.kfin α)
    (hPk : (placesTwoN C.K ℓ).Finite) (s j : ℕ) (hSfin : (N.S₀ s).Finite) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (alphaD N s (j + 1)) (fun v _ => dStd N o s j v))) n) ≤
      2 * ((N.S₀ s).ncard + (ramifiedPrimes C.K D.kfin).card) + 8 * (N.S₀ s).ncard +
        10 * (N.S₀ s).ncard + ∑ w ∈ hPk.toFinset, pkTerm (Fam := F) (x := x) (C := C) w := by
  have hW : (stW (ℓ := ℓ) (C := C)) = cubicCurve (0 : C.K) (ℓ : C.K) (-3 * (ℓ : C.K)) :=
    stW_eq_cubic
  have hT : FullTorsion C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ (j + 1)) :=
    (N.full s).full (j + 1)
  have hM : FullTorsion C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ j) := (N.full s).full j
  have hE2 := nc_fullTorsion_two N s
  have hTC : IsTotallyComplex C.K := nc_totallyComplex N hk0
  have h2 : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ N.S₀ s := fun v hv =>
    ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
      (stW (ℓ := ℓ) (C := C)) v hv
  have hK2 : Module.finrank ℚ C.K = 2 := hα.1
  have hMb : Module.finrank (ZMod 2)
      (inflatedResidualModule (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C))) = 2 :=
    (torsTwoLinear (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) hE2).finrank_eq.trans
      ZInQ.Contrib.CloudB3RC53.RankCounts.finrank_zmod2_sq
  let b : Places C.K (N.S₀ s) → ℕ := fun v =>
    oldLocalRankMaximum (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) v +
      Module.finrank (ZMod 2)
        (inflatedResidualModule (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C))) +
      (if v.1 ∈ placesTwoN C.K ℓ then pkTerm (Fam := F) (x := x) (C := C) v.1 else 0)
  have hmain := ZInQ.Contrib.OneProof.CommonCoordinateLeaf.actualSelmer_finrank_le_of_places
    (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) j (alphaD N s (j + 1)) hT hM hE2
    h410 hlcd hloc hglob hTC hSfin h2 (fun v _ => dStd N o s j v) b n
    (fun v hv => by
      by_cases hP : v.1 ∈ placesTwoN C.K ℓ
      · have hr := standardOldAt_residual_bound (Set.Subset.refl (N.S₀ s))
          (stW (ℓ := ℓ) (C := C)) j (alphaD N s (j + 1)) hT hM hE2 v (dLabel N o s v)
          (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := F) (x := x) (C := C)) v.1)
          (2 ^ (j + 1)) (dIota N s j v) (dIota_smul N s j v) hloc hlcd n
        refine ⟨hr.1, hr.2.trans (le_of_eq ?_)⟩
        simp only [b, hP, ↓reduceIte]
        rfl
      · rcases ho with rfl | rfl
        · have hz := dStd_U_zero N s j v hP
          refine ⟨(standardOldAt_residual_bound (Set.Subset.refl (N.S₀ s))
            (stW (ℓ := ℓ) (C := C)) j (alphaD N s (j + 1)) hT hM hE2 v (dLabel N 0 s v)
            (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := F) (x := x) (C := C)) v.1)
            (2 ^ (j + 1)) (dIota N s j v) (dIota_smul N s j v) hloc hlcd n).1, ?_⟩
          rw [hz]
          change Module.finrank (ResidueField (Acoef (j + 1)))
            ((gcxBaseChange (ResidueField (Acoef (j + 1)))
              (zeroCx (Acoef (j + 1)))).toCC.homology n) ≤ _
          have := baseChange_homology_subsingleton_of_term (ResidueField (Acoef (j + 1)))
            (zeroCx (Acoef (j + 1))) n (inferInstanceAs (Subsingleton PUnit))
          rw [Module.finrank_zero_of_subsingleton]
          exact Nat.zero_le _
        · rw [dStd_U_full N s j v hP]
          have hr := fullAt_residual_bound (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) j
            (alphaD N s (j + 1)) hT hM hE2 v hloc hlcd n
          exact ⟨hr.1, hr.2.trans (by simp only [b]; omega)⟩)
    (fun v _ => by simp only [b]; omega)
  let _ : Fintype (Places C.K (N.S₀ s)) := hSfin.fintype
  have hG := fixedGlobalRankBound_le (Set.Subset.refl (N.S₀ s)) h410 h51 hW hE2 D.kfin α hα hTC
    hSfin h2
  have hL := fixedLocalRankBound_le (Set.Subset.refl (N.S₀ s)) h28 h23 hlcd hloc hK2 hW hE2 hSfin
  have hcard : Fintype.card (Places C.K (N.S₀ s)) = (N.S₀ s).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsplit : ∑ v : Places C.K (N.S₀ s), b v ≤
      ∑ _v : Places C.K (N.S₀ s), 10 +
        ∑ v : Places C.K (N.S₀ s), (if v.1 ∈ placesTwoN C.K ℓ then
          pkTerm (Fam := F) (x := x) (C := C) v.1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := oldLocalRankMaximum_le (Set.Subset.refl (N.S₀ s)) h28 h23 hlcd hK2 hW hE2 v
    simp only [b]
    omega
  have hPkSum : ∑ v : Places C.K (N.S₀ s), (if v.1 ∈ placesTwoN C.K ℓ then
      pkTerm (Fam := F) (x := x) (C := C) v.1 else 0) ≤
      ∑ w ∈ hPk.toFinset, pkTerm (Fam := F) (x := x) (C := C) w := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_image (f := fun w => pkTerm (Fam := F) (x := x) (C := C) w)
      (fun a _ b _ h => Subtype.ext h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact hPk.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
  have h10 : ∑ _v : Places C.K (N.S₀ s), (10 : ℕ) = 10 * (N.S₀ s).ncard := by
    rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_comm]
  omega

/-- **The reference complexes vanish outside degrees `[0, 3]`** (tex 4593–4597). Kind: PROVED
from the prints. -/
theorem dRef_range (h410 : MilneADT_I_4_10_totallyComplex) (hlcd : MilneLocalDimensionTwo)
    (hk0 : D.kfin < 0) (s j : ℕ) (hSfin : (N.S₀ s).Finite) (n : ℤ) (hn : n < 0 ∨ 3 < n) :
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (alphaD N s (j + 1)) (fun v _ => dStd N o s j v))) n) = 0 := by
  have hTC : IsTotallyComplex C.K := nc_totallyComplex N hk0
  have h2 : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ N.S₀ s := fun v hv =>
    ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
      (stW (ℓ := ℓ) (C := C)) v hv
  have : Finite (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (alphaD N s (j + 1))) :=
    inferInstanceAs (Finite (Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (alphaD N s (j + 1))))
  refine stageSelmer_residual_range C.K (N.S₀ s) (j + 1) _ h410 hlcd hTC hSfin h2 _
    (fun v => ?_) n hn
  have e : (actualConditions (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (alphaD N s (j + 1)) (fun v _ => dStd N o s j v)).U v =
      (urOutside (Set.Subset.refl (N.S₀ s)) (Acoef (j + 1))
        (Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaD N s (j + 1)))
        (fun v _ => dStd N o s j v) v).U := rfl
  rw [e]
  unfold urOutside
  split_ifs with hv
  · exact standardOldAt_amplitude C.K (N.S₀ s) (Acoef (j + 1)) _ v _ _ _ _ _
  · exact absurd v.2 hv

include hc in
/-- **The uniform residual bound for the dual stage complex** (tex 4453–4648). Kind: PROVED from
the prints. -/
theorem dResidualBound (ho : o = 0 ∨ o = 1) (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hS₁ : S₁.Finite)
    (hsub : ∀ s, N.S₀ s ⊆ S₁ ∪ placesOf C.K (Ψ.r s : ℤ)) :
    ∃ B : ℕ, ∀ s n, resRk (fun s => dCx N fc s) s n ≤ B := by
  obtain ⟨α, hα⟩ := nc_radicand N hk0
  have hK2 : Module.finrank ℚ C.K = 2 := hα.1
  have hPk := nc_twoN_finite Ψ
  let M := S₁.ncard + 2
  refine ⟨2 * (M + (ramifiedPrimes C.K D.kfin).card) + 8 * M + 10 * M +
    ∑ w ∈ hPk.toFinset, pkTerm (Fam := F) (x := x) (C := C) w, fun s n => ?_⟩
  cases s with
  | zero =>
    simp only [resRk, ↓reduceDIte]
    exact Nat.zero_le _
  | succ j =>
    obtain ⟨hcard, hSfin⟩ := ncard_S₀_le N hK2 hS₁ hsub (j + 1)
    rw [resRk_d_eq N o fc hc hloc hglob hlcd j hSfin n]
    have hb := dRef_finrank_le N o ho h410 h51 h28 h23 hlcd hloc hglob hk0 α hα hPk (j + 1) j
      hSfin n
    have : (N.S₀ (j + 1)).ncard ≤ M := hcard
    omega

include hc in
/-- **Retained models of one shape for the dual stage complexes** (tex 4391–4451, 4519–4575): from
free condition terms and the two counts of the reference complexes, at `U`-many stages of `G`.
Kind: PROVED from the prints and the family inputs. -/
theorem exists_d_models (ho : o = 0 ∨ o = 1) (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS₁ : S₁.Finite) (hsub : ∀ s, N.S₀ s ⊆ S₁ ∪ placesOf C.K (Ψ.r s : ℤ))
    (hsplit : MovingPrimesSplit Ψ) (G : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (hflat : ∀ s [NeZero s], (N.S₀ s).Finite → ∀ n, Module.Flat (StageRing s) ((dCx N fc s).X n))
    (hcount : ∀ j, (N.S₀ (j + 1)).Finite →
      dRefRk N o j 0 + dRefRk N o j 2 = dRefRk N o j 1 + dRefRk N o j 3 ∧
      2 * ({v : Places C.K (N.S₀ (j + 1)) | v.1 ∈ N.S₀ (j + 1) ∧
        v.1 ∉ placesTwoN C.K ℓ}.ncard : ℤ) ≤ (dRefRk N o j 1 : ℤ) - dRefRk N o j 0 + 2) :
    ∃ m : ℕ × ℕ × ℕ, ∀ᶠ s in (U : Filter ℕ), s ∈ G ∧
      Nonempty (SPF.RModel m.1 m.2.1 m.2.2 (dCx N fc s)) := by
  have hK2 : Module.finrank ℚ C.K = 2 := nc_finrank_eq_two N hk0
  have hSfin : ∀ s, (N.S₀ s).Finite := fun s => (ncard_S₀_le N hK2 hS₁ hsub s).2
  obtain ⟨B, hB⟩ := dResidualBound N o fc hc ho h410 h51 h28 h23 hlcd hloc hglob hk0 hS₁ hsub
  have heq : ∀ j n, resRk (fun s => dCx N fc s) (j + 1) n = dRefRk N o j n := fun j n =>
    resRk_d_eq N o fc hc hloc hglob hlcd j (hSfin (j + 1)) n
  have hfin : ∀ s [NeZero s], s ∈ G → ∀ m, Module.Finite (ResidueField (StageRing s))
      (residualCohomologyAt (dCx N fc s) m) := by
    intro s _ _ m
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
    have hI := genCxResidualIso_d N o fc hc (j + 1)
      (Rk := fun s' n => Module.finrank (ResidueField (Acoef (s' - 1 + 1))) (residualCohomologyAt
          (selCx (actualSelData (Set.Subset.refl (N.S₀ (j + 1))) (stW (ℓ := ℓ) (C := C))
            (s' - 1 + 1) (alphaD N (j + 1) (s' - 1 + 1))
            (fun v _ => dStd N o (j + 1) (s' - 1) v))) n))
      (fun j' n => dRef_finite N o hloc hglob hlcd (j + 1) (hSfin (j + 1)) j' n)
      (fun j' n => rfl)
    rw [dCx_eq N fc (j + 1)]
    exact hI.finite (j + 1) m
  have hout : ∀ s ∈ G, ∀ m, m < 0 ∨ 3 < m → resRk (fun s => dCx N fc s) s m = 0 := by
    intro s hs m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (hpos s hs)
    rw [Nat.zero_add, heq]
    exact dRef_range N o h410 hlcd hk0 (j + 1) j (hSfin (j + 1)) m hm
  have heul : ∀ᶠ s in (U : Filter ℕ), resRk (fun s => dCx N fc s) s 0 +
      resRk (fun s => dCx N fc s) s 2 =
      resRk (fun s => dCx N fc s) s 1 + resRk (fun s => dCx N fc s) s 3 := by
    refine Eventually.of_forall fun s => ?_
    cases s with
    | zero => simp only [resRk, ↓reduceDIte]
    | succ j =>
      rw [heq, heq, heq, heq]
      exact (hcount j (hSfin (j + 1))).1
  have hh : ∀ᶠ s in (U : Filter ℕ), resRk (fun s => dCx N fc s) s 0 <
      resRk (fun s => dCx N fc s) s 1 := by
    filter_upwards [hG] with s hs
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (hpos s hs)
    rw [Nat.zero_add, heq, heq]
    have h := (hcount j (hSfin (j + 1))).2
    have hf : (2 : ℤ) ≤ {v : Places C.K (N.S₀ (j + 1)) | v.1 ∈ N.S₀ (j + 1) ∧
        v.1 ∉ placesTwoN C.K ℓ}.ncard := by
      exact_mod_cast two_le_full_nc N hsplit (j + 1) (hSfin (j + 1))
    omega
  obtain ⟨m0, m1, m2, hst⟩ := exists_shaped_st0_of_bound (fun s => dCx N fc s) G U hpos hG
    (fun s _ _ n => hflat s (hSfin s) n) hfin (fun s _ n => hB s n) hout heul hh
    (fun _ => 0) (fun _ => map_zero _) (fun _ => 0) (fun _ => LinearMap.zero_comp _)
  refine ⟨(m0, m1, m2), ?_⟩
  filter_upwards [hst] with s hs
  obtain ⟨hsG, ⟨st⟩⟩ := hs
  exact ⟨hsG, ⟨⟨st.d0, st.d1, st.d2, st.h10, st.h21, st.R⟩⟩⟩

end Generic

end ZInQ.Contrib.OneProof.Ms7Mx.SPW

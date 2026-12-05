import ZInQKernel.Contrib.OneProof.Ms7Mx.SPF.Pin
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.TruncPrints
import ZInQKernel.Contrib.OneProof.RC.KummerMaps.KummerMilne
import ZInQKernel.Contrib.OneProof.Ms7Mx.MLDLevel.Uniform
import ZInQKernel.Contrib.RC53Assist.DerivedKummer.LocalDuality

/-!
# The truncated isotropy of the start pin's stage objects

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-local-kummer` (tex 3413–3456: the Kummer image is
isotropic, "finite isotropy"), the retained duality with Nekovář's isotropy homotopies into `τ≥2`
(tex 3705–3711, 3821–3833; Nekovář, *Selmer complexes*, 6.2.1.3, 6.3.1).

At the places above `2N` both stage conditions (`condKD` on `M(α⁻¹)`, `famConds0` on `M(α)`) are
Kummer conditions of the local twist `E^{h_x}`, concentrated in degrees `0, 1`; the cup product of
two degree-one elements is a coboundary, so the zero family is a `τ≥2` isotropy homotopy. Off
`2N` the orthogonal condition is zero.

* `milneLocalDualityPrint_of_sign` (PROVED): the tree's `MilneLocalDualityPrint` from the counted
  level-wise sign form (`MLDLevel.milneLocalDualityPrintLevelwise_of_sign`,
  `milneLocalDualityPrint_of_levelwise`);
* `finiteKummerCup_boundary` (PROVED from `MilneLocalDualityPrint`): over `K_v`, for any elliptic
  `B` and `m = 2^i`, the cup `κ_P ∪_{e_m} κ_Q` is a continuous coboundary (Milne's compatibility
  makes the local Tate pairing of Kummer classes zero, `kummer_finite_isotropy`; `H²(K_v, μ_m)` injects
  into `Br`, `compLocalTatePairing_eq_zero_iff`; the cocycle form, `compCup_mem_range_iff`);
* `kannPsiFlip_kummerCup_boundary` (PROVED): the same for the coefficient pairing `ψ₀ᵗ` of the Kummer
  maps (`kann_cup_range_transport`, `kann_cup_range_neg`);
* **`stageKummerCup_boundary`** (PROVED): at `v` above `2N`, the stage Weil cup of any element of
  the degree-one term of the dual Kummer condition with any element of that of `C_∅`'s Kummer
  condition is a coboundary (`kannCoef_iso` over the stage ring).

No trace, no print row: the only input is `MilneLocalDualityPrint`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (stageIdeal stageEquiv)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.RC53Assist.DerivedKummer (MilneLocalDualityPrint kummer_finite_isotropy)
open ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel
open scoped PowerSeries.WithPiTopology Classical

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-! ### Local duality from the counted sign form -/

/-- **The tree's `MilneLocalDualityPrint` from the counted level-wise sign form** (Milne, ADT,
I.3.4 with Remark I.3.5). PROVED. -/
theorem milneLocalDualityPrint_of_sign (h : MilneLocalDualityPrintLevelwiseSign) :
    MilneLocalDualityPrint :=
  milneLocalDualityPrint_of_levelwise (milneLocalDualityPrintLevelwise_of_sign h)

/-! ### Finite isotropy of the Kummer cocycles over `K_v` -/

/-- **The finite Kummer cup is a coboundary** (tex 3443–3448, "finite isotropy"): over the
completion `K_v`, for any elliptic curve `B` and `m = 2^i`, `κ_P ∪_{e_m} κ_Q` is a continuous
coboundary. PROVED from `MilneLocalDualityPrint`. -/
theorem finiteKummerCup_boundary (hM : MilneLocalDualityPrint) {K : Type} [Field K]
    [NumberField K] (v : HeightOneSpectrum (𝓞 K)) [DecidableEq (v.adicCompletion K)]
    (B : WeierstrassCurve (v.adicCompletion K)) [B.IsElliptic] (i : ℕ)
    (P Q : B.toAffine.Point) :
    contCup (compWeil (v.adicCompletion K) B (2 ^ i))
        (compWeil_continuous (v.adicCompletion K) B (2 ^ i)) 1 1 2 rfl
        (kummerCocycle (v.adicCompletion K) B (2 ^ i) P)
        (kummerCocycle (v.adicCompletion K) B (2 ^ i) Q) ∈
      LinearMap.range ((contCochains ℤ (Field.absoluteGaloisGroup (v.adicCompletion K))
        (MuAlg (v.adicCompletion K) (2 ^ i))).d 1 2).hom := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hm : IsUnit ((2 ^ i : ℕ) : v.adicCompletion K) :=
    isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (pow_ne_zero i two_ne_zero))
  obtain ⟨Dm⟩ := hM (v.adicCompletion K) B
  have hy := kummerCocycle_isCocycle (v.adicCompletion K) B (2 ^ i) Q
  have hcls := (compKummer_sub_mem_iff (v.adicCompletion K) B (2 ^ i) hm _ hy Q).1
    (by rw [sub_self]; exact zero_mem _)
  refine (compCup_mem_range_iff (v.adicCompletion K) B (2 ^ i) hm _ hy P).2 ?_
  rw [← hcls]
  exact (compLocalTatePairing_eq_zero_iff (v.adicCompletion K) (2 ^ i) B hm _ _).1
    (kummer_finite_isotropy B Dm (2 ^ i) hm P Q)

section Psi

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (W : WeierstrassCurve K) [W.IsElliptic] (i : ℕ) (s : KS K S₀) {h : K}
  (hs : s ^ 2 = algebraMap K (KS K S₀) h) (hs0 : s ≠ 0) (hFull : FullTorsion K S₀ W (2 ^ i))
  (v : Places K S) (hμ₀ : HasRootsOfUnity K S₀ (2 ^ i))

/-- **Finite isotropy for the flipped coefficient pairing `ψ₀ᵗ` of the Kummer maps**
(`ψ₀ = ℓ_v ∘ e^B`, `ψ₀ᵗ = −ψ₀`). PROVED from `MilneLocalDualityPrint`. -/
theorem kannPsiFlip_kummerCup_boundary (hM : MilneLocalDualityPrint)
    [DecidableEq (v.1.adicCompletion K)] [(localTwist W h v.1).IsElliptic]
    (P Q : (localTwist W h v.1).toAffine.Point) :
    contCup (kannPsi hS W i s hs hs0 hFull v hμ₀).flip
        (kann_contPair (kannPsi hS W i s hs hs0 hFull v hμ₀).flip) 1 1 2 rfl
        (kummerCocycle _ _ (2 ^ i) P) (kummerCocycle _ _ (2 ^ i) Q) ∈
      LinearMap.range (contD ℤ (Gloc K v.1)
        (ResMod (locMap K S v.1) (InflMod hS (Tate1 (ZMod (2 ^ i)) hμ₀))) 1) :=
  (kann_cup_range_neg _ _ (kannPsi_flip hS W i s hs hs0 hFull v hμ₀) _ _).2
    ((kann_cup_range_transport _ _ (kmilneF hS i v hμ₀) (kmilneF_smul hS i v hμ₀)
      (kannPsi_eq_kmilneF hS W i s hs hs0 hFull v hμ₀) _ _).2
      (finiteKummerCup_boundary hM v.1 (localTwist W h v.1) i P Q))

end Psi

/-! ### The stage Kummer conditions above `2N` -/

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

/-- **`C_∅`'s condition at a place** of the stage `s`, precision `s' + 1` (the per-place data of
`famConds0`). Kind: definition. -/
abbrev condE (s s' : ℕ) (v : Places C.K (N.S₀ s)) :
    CondAt C.K (N.S₀ s) (StageRing (s' + 1)) (famM0 N s (s' + 1)) v :=
  ⟨(famConds0 N s (s' + 1)).U v, (famConds0 N s (s' + 1)).i v⟩

/-- Above `2N`, `C_∅`'s condition is the Kummer condition of the local twist `E^{h_x}` in
`M(α)` (`famConds0` is `NormCochain.stageCondsK` at `placesTwoN`). PROVED. -/
theorem condE_eq (s s' : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ) :
    letI := acoefTop (s' + 1)
    haveI := acoefTop_discrete (s' + 1)
    haveI := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
      (ne_zero_of_sqrt (N.sh s) (N.hs s) (N.hs0 s)) v.1
    condE N s s' v = kummerAt v _ (2 ^ (s' + 1))
      (kummerIotaS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh s)
        (N.hs s) (N.hs0 s) (N.alphaF s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v)
      (kummerIotaS_smul (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1)
        (N.sh s) (N.hs s) (N.hs0 s) (N.alphaF s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v
        (ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (s' + 1) (N.sh s) (N.hs s)
          (N.hs0 s) (N.ξ s) (N.ψf s (s' + 1)) (N.hΨ s (s' + 1)) v.1 hP)) := by
  simp only [condE, famConds0, ZInQ.Contrib.CloudB3E2.NormCochain.stageCondsK,
    ZInQ.Contrib.CloudB3E2.NormCochain.condK]
  rw [dite_eq_left_of_eq_true]
  exact eq_true hP

/-- The Kummer coefficient map of the dual twist at `v` (that of `condKD`). Kind: definition. -/
abbrev stageIotaD (s s' : ℕ) (v : Places C.K (N.S₀ s)) :=
  kummerIotaS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh s)
    (N.hs s) (N.hs0 s) (alphaD N s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v

/-- The Kummer coefficient map of `M(α)` at `v` (that of `famConds0`). Kind: definition. -/
abbrev stageIotaE (s s' : ℕ) (v : Places C.K (N.S₀ s)) :=
  kummerIotaS (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh s)
    (N.hs s) (N.hs0 s) (N.alphaF s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v

/-- The stage Weil pairing on the `G_{K_v}`-modules at `v` (`betaD` restricted along `p_v`).
Kind: definition. -/
abbrev stageBetaV (s s' : ℕ) (v : Places C.K (N.S₀ s)) :=
  resPairing (StageRing (s' + 1)) (GKS C.K (N.S₀ s)) (betaD N s (s' + 1)) (locMap C.K (N.S₀ s) v.1)

/-- The stage Weil pairing at `v` is `G_{K_v}`-equivariant. PROVED. -/
theorem stageBetaV_smul (s s' : ℕ) (v : Places C.K (N.S₀ s)) (g : Gloc C.K v.1)
    (a : ResMod (locMap C.K (N.S₀ s) v.1) (famMD N s (s' + 1)))
    (b : ResMod (locMap C.K (N.S₀ s) v.1) (famM0 N s (s' + 1))) :
    stageBetaV N s s' v (g • a) (g • b) = g • stageBetaV N s s' v a b :=
  betaD_smul N s (s' + 1) (locMap C.K (N.S₀ s) v.1 g) a b

/-- **The coordinates of the stage Weil pairing** (`τ_k(β(ι' t, w)) = ψ₀ᵗ(t, π_k w)`, from
`kannTau_beta_right`). PROVED. -/
theorem stageTau_beta (s s' : ℕ) (v : Places C.K (N.S₀ s)) (k : Fin (kannPB (s' + 1)).dim)
    (t : TorsAlg (v.1.adicCompletion C.K) (localTwist ((Ecurve ℓ).baseChange C.K) (F.h x) v.1)
      (2 ^ (s' + 1)))
    (w : ResMod (locMap C.K (N.S₀ s) v.1) (famM0 N s (s' + 1))) :
    kannTau (Set.Subset.refl (N.S₀ s)) (s' + 1) v (hmu N s (s' + 1)) k
        (stageBetaV N s s' v (stageIotaD N s s' v t) w) =
      (kannPsi (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh s)
        (N.hs s) (N.hs0 s) (HasFullTwoTorsion.full (s' + 1)) v (hmu N s (s' + 1))).flip t
        (kannPi (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh s)
          (N.hs s) (N.hs0 s) (HasFullTwoTorsion.full (s' + 1)) v (N.alphaF s (s' + 1)) k w) :=
  kannTau_beta_right (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K)
    (s' + 1) (N.sh s) (N.hs s) (N.hs0 s) (HasFullTwoTorsion.full (s' + 1)) v
    (hmu N s (s' + 1)) (N.alphaF s (s' + 1)) k w t

/-- **The reconstruction of `A_{s'+1}(1)` over the stage ring** (`kannTau_recon`, with the basis
read through `stageEquiv`). PROVED. -/
theorem stage_recon (s s' : ℕ) (v : Places C.K (N.S₀ s))
    (w : ResMod (locMap C.K (N.S₀ s) v.1) (tateD N s (s' + 1))) :
    ∑ k, (stageEquiv (s' + 1)).symm ((kannPB (s' + 1)).basis k) •
      kannJ (Set.Subset.refl (N.S₀ s)) (s' + 1) v (hmu N s (s' + 1))
        (kannTau (Set.Subset.refl (N.S₀ s)) (s' + 1) v (hmu N s (s' + 1)) k w) = w := by
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    (kannTau_recon (Set.Subset.refl (N.S₀ s)) (s' + 1) v (hmu N s (s' + 1)) w)
  change ((stageEquiv (s' + 1)) ((stageEquiv (s' + 1)).symm ((kannPB (s' + 1)).basis k)) :
      Acoef (s' + 1)) •
    kannJ (Set.Subset.refl (N.S₀ s)) (s' + 1) v (hmu N s (s' + 1))
      (kannTau (Set.Subset.refl (N.S₀ s)) (s' + 1) v (hmu N s (s' + 1)) k w) = _
  rw [RingEquiv.apply_symm_apply]

/-- **The stage Kummer cup is a coboundary, cochain form** (tex 3443–3450): at a place `v` above
`2N`, for `u` in the degree-one term `kummerZ' ⊔ B¹` of the dual Kummer condition and `y` in that of
`C_∅`'s Kummer condition, `u ∪_{betaD} y` is a continuous coboundary. PROVED from
`MilneLocalDualityPrint` (`kannCoef_iso` over the stage ring, with `kannPsiFlip_kummerCup_boundary`). -/
theorem stageKummerCup_mem (hM : MilneLocalDualityPrint) (s s' : ℕ)
    (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ)
    [(localTwist ((Ecurve ℓ).baseChange C.K) (F.h x : C.K) v.1).IsElliptic]
    {u : contCochain (StageRing (s' + 1)) (Gloc C.K v.1)
      (ResMod (locMap C.K (N.S₀ s) v.1) (famMD N s (s' + 1))) 1}
    (hu : u ∈ kummerZ' (StageRing (s' + 1)) (stageIotaD N s s' v) ⊔
      contB1 (StageRing (s' + 1)) (Gloc C.K v.1)
        (ResMod (locMap C.K (N.S₀ s) v.1) (famMD N s (s' + 1))))
    {y : contCochain (StageRing (s' + 1)) (Gloc C.K v.1)
      (ResMod (locMap C.K (N.S₀ s) v.1) (famM0 N s (s' + 1))) 1}
    (hy : y ∈ kummerZ' (StageRing (s' + 1)) (stageIotaE N s s' v) ⊔
      contB1 (StageRing (s' + 1)) (Gloc C.K v.1)
        (ResMod (locMap C.K (N.S₀ s) v.1) (famM0 N s (s' + 1)))) :
    contCup (stageBetaV N s s' v) (kann_contPair (stageBetaV N s s' v)) 1 1 2 rfl u y ∈
      LinearMap.range (contD (StageRing (s' + 1)) (Gloc C.K v.1)
        (ResMod (locMap C.K (N.S₀ s) v.1) (tateD N s (s' + 1))) 1) := by
  let _ : TopologicalSpace (Acoef (s' + 1)) := acoefTop (s' + 1)
  have _ : DiscreteTopology (Acoef (s' + 1)) := acoefTop_discrete (s' + 1)
  have hq := ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (s' + 1) (N.sh s) (N.hs s)
    (N.hs0 s) (N.ξ s) (N.ψf s (s' + 1)) (N.hΨ s (s' + 1)) v.1 hP
  exact kannCoef_iso (A := StageRing (s' + 1)) (stageBetaV N s s' v)
    (kannPsi (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh s) (N.hs s)
      (N.hs0 s) (HasFullTwoTorsion.full (s' + 1)) v (hmu N s (s' + 1))).flip
    (stageIotaD N s s' v) (stageIotaE N s s' v)
    (fun k => (stageEquiv (s' + 1)).symm ((kannPB (s' + 1)).basis k))
    (fun P Q => kannPsiFlip_kummerCup_boundary (Set.Subset.refl (N.S₀ s))
      ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh s) (N.hs s) (N.hs0 s)
      (HasFullTwoTorsion.full (s' + 1)) v (hmu N s (s' + 1)) hM P Q)
    (stageBetaV_smul N s s' v)
    (kummerIotaS_smul (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh s)
      (N.hs s) (N.hs0 s) (alphaD N s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v
      (isLocallyQuadAt_charInv hq))
    (kummerIotaS_smul (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh s)
      (N.hs s) (N.hs0 s) (N.alphaF s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v hq)
    (kannPi (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh s) (N.hs s)
      (N.hs0 s) (HasFullTwoTorsion.full (s' + 1)) v (N.alphaF s (s' + 1)))
    (kannPi_smul (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1)
      (N.sh s) (N.hs s) (N.hs0 s) (HasFullTwoTorsion.full (s' + 1)) v (N.alphaF s (s' + 1)) hq)
    (fun k => (((kannPB (s' + 1)).basis.coord k 1).val : ℤ))
    (kannPi_iota (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1)
      (N.sh s) (N.hs s) (N.hs0 s) (HasFullTwoTorsion.full (s' + 1)) v (N.alphaF s (s' + 1)))
    (kannTau (Set.Subset.refl (N.S₀ s)) (s' + 1) v (hmu N s (s' + 1))) (stageTau_beta N s s' v)
    (kannJ (Set.Subset.refl (N.S₀ s)) (s' + 1) v (hmu N s (s' + 1)))
    (kannJ_smul (Set.Subset.refl (N.S₀ s)) (s' + 1) v (hmu N s (s' + 1)))
    (stage_recon N s s' v) hu hy

/-- The local Weil pairing of the stage `s`, precision `s' + 1`, at a place `v` (the per-place cup
product of `pairD`). Kind: definition. -/
abbrev stageLocalPair (s s' : ℕ) (v : Places C.K (N.S₀ s)) :=
  localPair (StageRing (s' + 1)) (GKS C.K (N.S₀ s)) (fun v : Places C.K (N.S₀ s) => Gloc C.K v.1)
    (fun v => locMap C.K (N.S₀ s) v.1) (betaD N s (s' + 1)) (betaD_smul N s (s' + 1))
    (betaD_continuous N s (s' + 1)) v

/-- Above `2N`, the orthogonal condition is the Kummer condition of the dual twist (`condPair`).
PROVED. -/
theorem condD_eq (s s' : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ) :
    condD N s s' v = condKD N s s' v hP := by
  simp only [condD, condPair]
  rw [dite_eq_left_of_eq_true]
  exact eq_true hP

/-- Off `2N`, the orthogonal condition is zero (`condPair`). PROVED. -/
theorem condD_eq_zero (s s' : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∉ placesTwoN C.K ℓ) :
    condD N s s' v = zeroAt C.K (N.S₀ s) (StageRing (s' + 1)) (famMD N s (s' + 1)) v := by
  simp only [condD, condPair]
  rw [dite_eq_right_of_eq_false]
  exact eq_false hP

omit [(Ecurve ℓ).IsElliptic] in
/-- A condition equal to the zero condition maps to zero. PROVED. -/
theorem zeroAt_f_of_eq (s s' : ℕ) (v : Places C.K (N.S₀ s))
    (cD : CondAt C.K (N.S₀ s) (StageRing (s' + 1)) (famMD N s (s' + 1)) v)
    (hD : cD = zeroAt C.K (N.S₀ s) (StageRing (s' + 1)) (famMD N s (s' + 1)) v)
    (i : ℤ) (u : cD.U.X i) : cD.i.f i i rfl u = 0 := by
  subst hD
  rfl

/-- **`C_∅`'s Kummer condition at a place above `2N`** (that of `famConds0`, written as `condKD`
is for the dual twist). Kind: definition. -/
def condKE (s s' : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ) :
    CondAt C.K (N.S₀ s) (StageRing (s' + 1)) (famM0 N s (s' + 1)) v :=
  letI := acoefTop (s' + 1)
  haveI := acoefTop_discrete (s' + 1)
  haveI := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ne_zero_of_sqrt (N.sh s) (N.hs s) (N.hs0 s)) v.1
  kummerAt v _ (2 ^ (s' + 1)) (stageIotaE N s s' v)
    (kummerIotaS_smul (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1)
      (N.sh s) (N.hs s) (N.hs0 s) (N.alphaF s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v
      (ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (s' + 1) (N.sh s) (N.hs s)
        (N.hs0 s) (N.ξ s) (N.ψf s (s' + 1)) (N.hΨ s (s' + 1)) v.1 hP))

/-- Above `2N`, `C_∅`'s condition is `condKE`. PROVED. -/
theorem condE_eq_condKE (s s' : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ) :
    condE N s s' v = condKE N s s' v hP :=
  condE_eq N s s' v hP

/-- The dual Kummer condition is concentrated in degrees `0, 1`. PROVED. -/
theorem condKD_vanishes (s s' : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ) :
    HeegnerCohomology.VanishesOutside (condKD N s s' v hP).U (fun i => i = 0 ∨ i = 1) := by
  let _ : TopologicalSpace (Acoef (s' + 1)) := acoefTop (s' + 1)
  have _ : DiscreteTopology (Acoef (s' + 1)) := acoefTop_discrete (s' + 1)
  have := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ne_zero_of_sqrt (N.sh s) (N.hs s) (N.hs0 s)) v.1
  have hc := orth_kummerAt_concentrated (R := StageRing (s' + 1)) v
    (localTwist ((Ecurve ℓ).baseChange C.K) (F.h x : C.K) v.1) (2 ^ (s' + 1))
    (stageIotaD N s s' v)
    (kummerIotaS_smul (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh s)
      (N.hs s) (N.hs0 s) (alphaD N s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v
      (isLocallyQuadAt_charInv (ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (s' + 1)
        (N.sh s) (N.hs s) (N.hs0 s) (N.ξ s) (N.ψf s (s' + 1)) (N.hΨ s (s' + 1)) v.1 hP)))
  exact fun i hi => hc i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h))

/-- `C_∅`'s Kummer condition is concentrated in degrees `0, 1`. PROVED. -/
theorem condKE_vanishes (s s' : ℕ) (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ) :
    HeegnerCohomology.VanishesOutside (condKE N s s' v hP).U (fun i => i = 0 ∨ i = 1) := by
  let _ : TopologicalSpace (Acoef (s' + 1)) := acoefTop (s' + 1)
  have _ : DiscreteTopology (Acoef (s' + 1)) := acoefTop_discrete (s' + 1)
  have := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ne_zero_of_sqrt (N.sh s) (N.hs s) (N.hs0 s)) v.1
  have hc := orth_kummerAt_concentrated (R := StageRing (s' + 1)) v
    (localTwist ((Ecurve ℓ).baseChange C.K) (F.h x : C.K) v.1) (2 ^ (s' + 1))
    (stageIotaE N s s' v)
    (kummerIotaS_smul (Set.Subset.refl (N.S₀ s)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh s)
      (N.hs s) (N.hs0 s) (N.alphaF s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v
      (ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (s' + 1)
        (N.sh s) (N.hs s) (N.hs0 s) (N.ξ s) (N.ψf s (s' + 1)) (N.hΨ s (s' + 1)) v.1 hP))
  exact fun i hi => hc i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h))

/-- **`stageKummerCup_boundary`: the stage Kummer cup is a coboundary, condition form** (tex
3443–3450): at `v` above `2N`, for `u` in degree one of the dual Kummer condition and `y` in degree
one of `C_∅`'s, the local Weil cup `u ∪ y` lies in `d(C¹)` of the local complex of `A_{s'+1}(1)`.
PROVED from `MilneLocalDualityPrint` (`stageKummerCup_mem`). -/
theorem stageKummerCup_boundary (hM : MilneLocalDualityPrint) (s s' : ℕ)
    (v : Places C.K (N.S₀ s)) (hP : v.1 ∈ placesTwoN C.K ℓ)
    (u : (condKD N s s' v hP).U.X 1) (y : (condKE N s s' v hP).U.X 1) :
    (stageLocalPair N s s' v).P 1 1 2 rfl ((condKD N s s' v hP).i.f 1 1 rfl u)
        ((condKE N s s' v hP).i.f 1 1 rfl y) ∈
      LinearMap.range ((localCx (StageRing (s' + 1)) (GKS C.K (N.S₀ s))
        (fun v : Places C.K (N.S₀ s) => Gloc C.K v.1) (fun v => locMap C.K (N.S₀ s) v.1)
        (tateD N s (s' + 1)) v).d 1 2 rfl) := by
  have := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ne_zero_of_sqrt (N.sh s) (N.hs s) (N.hs0 s)) v.1
  change ↥(kummerZ' (StageRing (s' + 1)) (stageIotaD N s s' v) ⊔
      contB1 (StageRing (s' + 1)) (Gloc C.K v.1)
        (ResMod (locMap C.K (N.S₀ s) v.1) (famMD N s (s' + 1)))) at u
  change ↥(kummerZ' (StageRing (s' + 1)) (stageIotaE N s s' v) ⊔
      contB1 (StageRing (s' + 1)) (Gloc C.K v.1)
        (ResMod (locMap C.K (N.S₀ s) v.1) (famM0 N s (s' + 1)))) at y
  obtain ⟨z, hz⟩ := stageKummerCup_mem N hM s s' v hP u.2 y.2
  exact ⟨z, hz⟩

/-- **The zero family is a `τ≥2` isotropy homotopy at `v` above `2N`** (Kummer × Kummer, tex
3443–3450; Nekovář 6.2.1.3): both conditions are concentrated in degrees `0, 1`, and the
`(1, 1)` cup products are coboundaries (`stageKummerCup_boundary`). PROVED from
`MilneLocalDualityPrint`. -/
def stageLocalTrunc_twoN (hM : MilneLocalDualityPrint) (s s' : ℕ) (v : Places C.K (N.S₀ s))
    (hP : v.1 ∈ placesTwoN C.K ℓ)
    (cD : CondAt C.K (N.S₀ s) (StageRing (s' + 1)) (famMD N s (s' + 1)) v)
    (hD : cD = condKD N s s' v hP)
    (cE : CondAt C.K (N.S₀ s) (StageRing (s' + 1)) (famM0 N s (s' + 1)) v)
    (hE : cE = condKE N s s' v hP) :
    Duality.LocalTruncIsotropy cD.i cE.i (stageLocalPair N s s' v) := by
  subst hD hE
  refine Duality.ofTruncZero (Duality.pair_eq_zero_of_11 (Duality.truncBounds_of
    (condKD_vanishes N s s' v hP) (condKE_vanishes N s s' v hP)) _ fun u y => ?_)
  obtain ⟨z, hz⟩ := stageKummerCup_boundary N hM s s' v hP u y
  change (SwitchInputs.truncSub (localCx (StageRing (s' + 1)) (GKS C.K (N.S₀ s))
      (fun v : Places C.K (N.S₀ s) => Gloc C.K v.1) (fun v => locMap C.K (N.S₀ s) v.1)
      (tateD N s (s' + 1)) v) 2).mkQ
    ((stageLocalPair N s s' v).P 1 1 2 rfl ((condKD N s s' v hP).i.f 1 1 rfl u)
      ((condKE N s s' v hP).i.f 1 1 rfl y)) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, SwitchInputs.truncSub_of_eq _ rfl]
  exact ⟨z, hz⟩

end Stage

/-! ### Zero conditions -/

section Zero

universe u

variable {S : Type u} [CommRing S] {U U' L L' E : GCx S} {ι : GHom U L} {ι' : GHom U' L'}
  {P : GPair L L' E}

/-- **The zero family is a `τ≥2` isotropy homotopy when the first condition maps to zero** (the
orthogonal condition off `2N`, the strict condition at the zero ring). PROVED. -/
def localTrunc_of_left_zero (h0 : ∀ (i : ℤ) (u : U.X i), ι.f i i rfl u = 0) :
    Duality.LocalTruncIsotropy ι ι' P :=
  Duality.ofTruncZero fun i j k h u v => by
    change (SwitchInputs.truncSub E k).mkQ (P.P i j k h (ι.f i i rfl u) (ι'.f j j rfl v)) = 0
    rw [h0 i u, LinearMap.map_zero₂, map_zero]

end Zero

/-! ### The truncated isotropy data of the stage pin -/

section Assembly

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

/-- **Nekovář's isotropy homotopies at a place of the presentation** (all zero): zero off `2N`
and at the zero ring (`localTrunc_of_left_zero`), Kummer × Kummer above `2N`
(`stageLocalTrunc_twoN`); there are no chain places. PROVED from `MilneLocalDualityPrint`. -/
def stageLocal (hM : MilneLocalDualityPrint) (s : ℕ)
    (w : Places C.K (N.S₀ s) ⊕ (Empty × Bool)) :
    Duality.LocalTruncIsotropy ((presCondD N s).i w) ((condsE N s).i w)
      (localPair (StageRing s) (GKS C.K (N.S₀ s)) (presGv C.K (N.S₀ s) (N.S₀ s) (placeE N s))
        (presLoc C.K (N.S₀ s) (N.S₀ s) (placeE N s)) (betaD N s s) (betaD_smul N s s)
        (betaD_continuous N s s) w) :=
  match s, w with
  | _, Sum.inr j => j.1.elim
  | 0, Sum.inl _ => localTrunc_of_left_zero fun _ _ => rfl
  | s' + 1, Sum.inl v =>
    if hP : v.1 ∈ placesTwoN C.K ℓ then
      stageLocalTrunc_twoN N hM (s' + 1) s' v hP (condD N (s' + 1) s' v)
        (condD_eq N (s' + 1) s' v hP) (condE N (s' + 1) s' v)
        (condE_eq_condKE N (s' + 1) s' v hP)
    else
      localTrunc_of_left_zero fun i u =>
        zeroAt_f_of_eq N (s' + 1) s' v (condD N (s' + 1) s' v) (condD_eq_zero N (s' + 1) s' v hP) i u

/-- **The truncated isotropy data of the stage `s`** (`StagePin.I`'s type in SPF ed2): Nekovář's
`τ≥2` isotropy homotopies, all zero, assembled place by place (`TruncIsotropyData.ofLocal`).
Only input: the counted `B.milneLocalDuality` (level-wise sign form). Kind: definition (PROVED
fields). -/
def stageIsotropy (hML : MilneLocalDualityPrintLevelwiseSign) (s : ℕ) :
    TruncIsotropyData (StageRing s) (GKS C.K (N.S₀ s))
      (presGv C.K (N.S₀ s) (N.S₀ s) (placeE N s)) (presLoc C.K (N.S₀ s) (N.S₀ s) (placeE N s))
      (betaD N s s) (betaD_smul N s s) (betaD_continuous N s s) (presCondD N s) (condsE N s) :=
  TruncIsotropyData.ofLocal (stageLocal N (milneLocalDualityPrint_of_sign hML) s)

/-- **Non-vacuity of the isotropy field of `StagePin N s` at every stage**, in particular at
`s = 1` (`F₂`, `E[2]`, `β = e₂`), where the untruncated `IsotropyData` is empty. PROVED from the
counted `B.milneLocalDuality`. -/
theorem stageIsotropy_nonempty (hML : MilneLocalDualityPrintLevelwiseSign) (s : ℕ) :
    Nonempty (TruncIsotropyData (StageRing s) (GKS C.K (N.S₀ s))
      (presGv C.K (N.S₀ s) (N.S₀ s) (placeE N s)) (presLoc C.K (N.S₀ s) (N.S₀ s) (placeE N s))
      (betaD N s s) (betaD_smul N s s) (betaD_continuous N s s) (presCondD N s) (condsE N s)) :=
  ⟨stageIsotropy N hML s⟩

end Assembly

end ZInQ.Contrib.OneProof.Ms7Mx.SPW

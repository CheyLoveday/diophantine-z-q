import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.LocInvNC

/-!
# Non-vacuity (rule 7) of the a3-ii types, and the conditional witness NV2

* `A3ii.nv_localContraction_zero`, `A3ii.nv_locPlaceU`, `A3ii.nv_locPlaceT` (PROVED): the
  localized place data are inhabited at a concrete stage (the zero contraction at the stage `1`);
* `A3ii.idFrame`, `A3ii.nv_locInv` (PROVED): `LocInv` is inhabited at every prime `P` for a frame
  whose comparison is the identity (`δ = 1`);
* `pairAdj_noChain` (in `PinLimNC`, PROVED) inhabits `PairAdj` at the no-chain frame for **every**
  family of stage objects;
* **`nv2_startPin0F`** (PROVED, conditional): the faithful start pin with its C3 tie at the
  headline's no-chain data, from the counted inputs of `Ms7Mx.E9.exists_cx0_st0`, the old-place data
  (`dat`, `datU`, `datT`: lane S2-OP), the `selD`/`selT` models (`hDT`: lane a3-i-R1), the
  conjugation transport and the stage classes (`τ`, `z`: lanes a2 / G-E) and the stage objects
  (`st`: lane a1).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Filter
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (stageIdeal ulim)
open ZInQ.Contrib.OneProof.Ms7E9
open ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (PinFrame noChainFrame StartPin0F)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

namespace A3ii

/-- The zero local contraction (scalar `0`). Definition. -/
def nv_localContraction_zero {k : Type} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (M : Type) [AddCommGroup M]
    [Module k M] [TopologicalSpace M] [DistribMulAction G M] [SMulCommClass G k M]
    [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M] :
    LocalContraction G M (0 : k) where
  h1 := 0
  hd0 m := by rw [LinearMap.zero_apply, zero_smul]
  hd1 f _ := by rw [LinearMap.zero_apply, map_zero, zero_smul]

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

omit [(Ecurve ℓ).IsElliptic] in
theorem mk_two_stage_one : Ideal.Quotient.mk (stageIdeal (0 + 1)) (2 : Lambda) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ZInQ.Manuscript.RC.Limits.stageIdeal, zero_add, pow_one]
  exact Ideal.subset_span (Set.mem_insert _ _)

omit [(Ecurve ℓ).IsElliptic] in
/-- **`LocPlaceU` is inhabited** at every place of the stage `1` (zero contraction, scalar
`0 = mk(2)`). PROVED. -/
theorem nv_locPlaceU (v : Places C.K (N.S₀ (0 + 1))) : Nonempty (LocPlaceU N 0 v) :=
  ⟨{ δ := 0, LC := nv_localContraction_zero _ _, a := 1, e := 0, ha := by norm_num,
     he := Nat.zero_le 2, w := 1, hw := isUnit_one,
     hd := by rw [pow_one, pow_zero, mul_one, mul_one, mk_two_stage_one] }⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- **`LocPlaceT` is inhabited** at every place of the stage `1` for every `b ≥ 1` (zero
contraction, scalar `0 = mk(2)`, central value `2¹ · 1`). PROVED. -/
theorem nv_locPlaceT {b : ℕ} (hb : 1 ≤ b) (v : Places C.K (N.S₀ (0 + 1))) :
    Nonempty (LocPlaceT N b 0 v) :=
  ⟨{ δ := 0, LC := nv_localContraction_zero _ _, d := 2, hd := (mk_two_stage_one).symm, k := 1,
     hk := hb, u := 1, hcc := by rw [map_ofNat, pow_one, Units.val_one, mul_one] }⟩

end A3ii

/-- **A frame with the identity comparison** (`T = D`, `j = id`), for the non-vacuity of
`LocInv`. Definition. -/
def A3ii.idFrame (Fr : PinFrame) : PinFrame where
  E := Fr.E
  D := Fr.D
  T := Fr.D
  j s := idGHom (selCx (Fr.D s))
  Obj := Fr.Obj
  pair := Fr.pair

/-- **`LocInv` is inhabited** at every proper prime for the identity comparison (`δ = 1`,
`k¹ = id`, `H = 0`). PROVED. -/
theorem A3ii.nv_locInv (Fr : PinFrame) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    (G : Set ℕ) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) (P : Ideal Lambda) [P.IsPrime] :
    Nonempty (LocInv (A3ii.idFrame Fr) U G P) :=
  ⟨{ δ := fun _ _ => 1
     k1 := fun _ _ => LinearMap.id
     H := fun _ _ => 0
     hP2 := fun _ _ _ hz => hz
     hP4 := fun s _ z _ => by
       rw [LinearMap.zero_apply, map_zero, one_smul]
       exact sub_self _
     hδ := by
       rw [A3ii.ulimS_eq_ulim U hU G _ (fun _ => 1) (fun s _ => (map_one _).symm) hG,
         ZInQ.Manuscript.RC.Limits.ulim_const]
       exact (Ideal.ne_top_iff_one P).mp (Ideal.IsPrime.ne_top inferInstance) }⟩

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun in
/-- **NV2, conditional: the faithful start pin with its C3 tie at the no-chain data**
(tex 3705–3722, 3837–3866, 3843–3848). From the counted inputs of `Ms7Mx.E9.exists_cx0_st0`
(`h410 … hsplit`, `h2`), the old-place data (`dat`; `datU`, `datT` with a uniform `b`), the
`selD`/`selT` models (`hDT`), the conjugation transport `τ` with stage cycles `z`, and the stage
objects `st`: `∃ P : StartPin0F I, P.C3Tie τ z`. PROVED. -/
theorem nv2_startPin0F (I : @ZInQ.Contrib.OneProof.Ms7Mx.E9.NoChainInputs ℓ C D F x G)
    (h410 : RankCounts.MilneADT_I_4_10_totallyComplex)
    (h51 : RankCounts.MilneADT_I_5_1_totallyComplex) (h28 : Limits.MilneADT_I_2_8)
    (h23 : Limits.MilneADT_I_2_3_trivial)
    (hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo)
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness) (hk0 : D.kfin < 0)
    (h2 : Module.finrank ℚ C.K = 2)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hS₁ : S₁.Finite)
    (hsub : ∀ s, (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I).S₀ s ⊆
      S₁ ∪ placesOf C.K (G.toFamily.r s : ℤ))
    (hsplit : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape.MovingPrimesSplit G.toFamily)
    (τ : ∀ s, GHom (selCx (selE (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s))
      (selCx (selT (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s)))
    (z : ∀ s, ↑((cx0 (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s).X 1))
    (hz : ∀ s, (cx0 (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s).d 1 2 rfl (z s) = 0)
    (dat : ∀ s' (v : Places C.K ((ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I).S₀ (s' + 1))),
      v.1 ∉ placesTwoN C.K ℓ → ActiveData (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s' v ⊕
        MovingData (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s' v)
    (hDT : ∃ mY mZ : ℕ × ℕ × ℕ, ∀ᶠ s in (ZInQ.Contrib.OneProof.GenuineSelmerW.famU : Filter ℕ),
      Nonempty (RModel mY.1 mY.2.1 mY.2.2
        (selCx (selD (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s))) ∧
      Nonempty (RModel mZ.1 mZ.2.1 mZ.2.2
        (selCx (selT (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s))))
    (st : ∀ s, StagePin (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s)
    (datU : ∀ s' (v : Places C.K ((ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I).S₀ (s' + 1))),
      v.1 ∉ placesTwoN C.K ℓ → LocPlaceU (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s' v)
    (b : ℕ)
    (datT : ∀ s' (v : Places C.K ((ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I).S₀ (s' + 1))),
      v.1 ∉ placesTwoN C.K ℓ → LocPlaceT (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) b s' v) :
    ∃ P : StartPin0F I, P.C3Tie τ z := by
  have hc : ∀ s, (selCx (selT (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s)).d 1 2 rfl
      ((τ s).f 1 1 rfl (z s)) = 0 := fun s => by
    rw [← (τ s).comm 1 2 1 2 rfl rfl rfl rfl (z s), hz s, map_zero]
  obtain ⟨J⟩ := exists_pinJ_of_oldData _ h410 h51 h28 h23 hlcd hloc hglob hk0 h2 hS₁ hsub hsplit
    ZInQ.Contrib.OneProof.GenuineSelmerW.famU ZInQ.Contrib.OneProof.GenuineSelmerW.famU_le
    (fun s => (τ s).f 1 1 rfl (z s)) hc dat hDT
  have hfin := ZInQ.Contrib.OneProof.Ms7Mx.E9.ncard_S₀_le
    (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) h2 hS₁ hsub
  let _ : ∀ s, Fintype (Places C.K ((ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I).S₀ s)) :=
    fun s => (hfin s).2.fintype
  refine exists_startPin0F_tied I τ z hz J st (fun P _ hP hne =>
    A3ii.locInv_noChain ZInQ.Contrib.OneProof.GenuineSelmerW.famU_le J.G J.hG (S₁.ncard + 2)
      (fun s' => ?_) datU b datT P hP hne)
  refine le_trans (le_of_eq ?_) (hfin (s' + 1)).1
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end ZInQ.Contrib.OneProof.Ms7Mx.SPW

import ZInQKernel.Contrib.OneProof.Ms2AppFLocal.Model
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2AppFLocal_InertiaNebentypus

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2AppFLocal.Model` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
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
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.Ms2AppFLocal

open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenExpansion
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.EvenAuxFaithful
open O12 O12Local BlocksPerU ThetaCoeff Matrix
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField
open ZInQ.Manuscript.RC.AppFRealization ZInQ.Manuscript.RC.MsAppFLocal
section Row

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W C τ}
variable {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevelNC P b)
  (evenBlockSeriesNC P hS i b)}
variable [NeZero (movingLevelNC P U)]
variable (D : PlacedCuspLists A (evenBlockLevel_dvdNC (P := P)) v)
variable (hU : ∀ q ∈ U, (evenTypes W.S hS.1).Good q)
variable (hB : IsMovingCharacterNC P U (A none).χ)
variable (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacterNC P i j.val (A (some j)).χ)
variable {q : ℕ} (hq : q ∈ U)
include hU hq hB hJ in
/-- **The `q`-part of the nebentypus is ramified** (PROVED): a unit that is one modulo the
complementary level and a quadratic nonresidue modulo `q`. -/
theorem ramified_witnessNC [Fact q.Prime] (s : RowSourcesNC A) (hs : q ∣ s.val.level) :
    letI : NeZero s.val.level := ⟨s.val.level_ne⟩
    ∃ u : (ZMod s.val.level)ˣ, ((u : ZMod s.val.level).cast : ZMod (s.val.level / q)) = 1 ∧
      s.val.newform.χ u ≠ 1 := by
  classical
  let : NeZero s.val.level := ⟨s.val.level_ne⟩
  obtain ⟨hsplit, hcop⟩ := moving_splitNC hU hq (P := P) (hS := hS)
  set M' := movingLevelNC P (U.erase q)
  have hp := (hU q hq).1
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; exact (hU q hq).ne_two)
  obtain ⟨n, hnq, hnM⟩ := Nat.chineseRemainder hcop (a : ZMod q).val 1
  have hnZ : (n : ZMod q) = (a : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (a : ZMod q), ZMod.natCast_eq_natCast_iff']
    exact hnq
  have hnp : n.Coprime q := (ZMod.isUnit_iff_coprime _ _).mp (hnZ.symm ▸ a.isUnit)
  have hnM' : n.Coprime M' := by rw [Nat.Coprime, hnM.gcd_eq, Nat.gcd_one_left]
  have hn : n.Coprime (movingLevelNC P U) := by rw [hsplit]; exact hnp.mul_right hnM'
  have hval := source_char_quadraticNC hU hB hJ hq s hs hn hnM
  rw [hnZ, ha] at hval
  obtain ⟨M, hM, -⟩ := tested_sourceLevel_exponent_oneNC hU hq s hs
  have hdiv : s.val.level / q ∣ M' := by
    have h1 : q * M ∣ q * M' := hM ▸ hsplit ▸ cuspSource_dvd _ s
    rw [hM, Nat.mul_div_cancel_left _ hp.pos]
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos h1
  refine ⟨ZMod.unitOfCoprime n (hn.of_dvd_right (cuspSource_dvd _ s)), ?_, ?_⟩
  · rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast (Nat.div_dvd_of_dvd hs), ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.of_dvd hdiv hnM
  · intro h1
    have h1' : (s.val.char (ZMod.unitOfCoprime n (hn.of_dvd_right (cuspSource_dvd _ s))) : ℂ)
        = 1 := by
      change ((s.val.newform.χ _ : ℂˣ) : ℂ) = 1
      rw [h1, Units.val_one]
    rw [h1'] at hval
    norm_num at hval

variable (hLi : OldNewIndependenceWeightTwo) (htwo : (2 : 𝓞 F) ∈ v.asIdeal)
variable (hJoint : EvenDensity.BridgeB.CarayolThmAJointDet)
include hU hq hB hJ in
/-- **The ramified principal-series inputs at a tested prime, on the attachments of the joint
leaf** (PROVED from `CarayolThmAJointDet`, `MiyakeThm4617` and `CasselmanOldspacePS`). -/
theorem ramifiedPrincipalInputsAt_of_jointNC [Fact q.Prime] (hMiy : MiyakeThm4617)
    (hOld : CasselmanOldspacePS) (Qp : LocalPair q) (r : (FixedField D.w)ˣ)
    (hr : D.κ (r : FixedField D.w) = (Real.sqrt (q : ℝ) : ℂ)) :
    D.RamifiedPrincipalInputsAtNC hLi (attachmentsOfJoint (T := evenTypes W.S hS.1) D hLi htwo hJoint)
      (localWeilReciprocity Qp) (halfModulusOfRoot q r) := by
  intro s hs
  let : NeZero s.val.level := ⟨s.val.level_ne⟩
  have hp := (hU q hq).1
  have hq2 := (hU q hq).ne_two
  have hsq : (r : FixedField D.w) ^ 2 = (q : FixedField D.w) := D.κ.injective (by
    rw [map_pow, hr, map_natCast]
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q))
  have hs' : q ∣ s.val.level := hs
  obtain ⟨M, hM, hcop⟩ := tested_sourceLevel_exponent_oneNC hU hq s hs'
  have hq2N : ¬ q ^ 2 ∣ s.val.level := by
    rw [hM, pow_two]
    intro h
    have h' := Nat.dvd_of_mul_dvd_mul_left hp.pos h
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop h')
  obtain ⟨⟨a, ha, hline⟩, hdetf⟩ := attachmentsOfJoint_clauses (T := evenTypes W.S hS.1) D hLi htwo hJoint s q hp hq2 hs'
    hq2N (ramified_witnessNC hU hB hJ hq s hs')
  have hdet := hdetf (quadOnInertia_of_testedNC hU hB hJ hq s hs')
  have ha0 : a ≠ 0 := by
    intro h0
    apply source_coeff_ne_zeroNC hU hB hJ hq hMiy s hs'
    rw [← ha, h0, map_zero]
  obtain ⟨μ₂, hμ₂c, hμ₂u, ⟨hcomp⟩⟩ := carayolPrincipal_of_line hq2 Qp (localWeilReciprocity Qp)
    (localWeilReciprocity_residue Qp) _ ha0 hline hdet r
  set μ₁ : LocalCharacter q (FixedField D.w) :=
    unramChar (p := q) (Units.mk0 (a / r) (div_ne_zero ha0 r.ne_zero)) with hμ₁
  set half : LocalCharacter q (FixedField D.w) := halfModulusOfRoot q r with hhalf
  have hhalf0 : charTrivialAt q half 0 := halfModulusOfRoot_units q r
  let ν₁ : LocalCharacter q (FixedField D.w) := μ₁ * half
  let ν₂ : LocalCharacter q (FixedField D.w) := μ₂ * half⁻¹
  have hμ₁0 : charTrivialAt q μ₁ 0 := (unramChar_conductor _).1
  have hν₁ : charTrivialAt q ν₁ 0 := fun u hu => by
    simp only [ν₁, MonoidHom.mul_apply, hμ₁0 u hu, hhalf0 u hu, mul_one]
  have hν₂u : ∀ u hu, (ν₂ u : FixedField D.w) =
      (quadraticChar (ZMod q) (localUnitResidue u hu) : FixedField D.w) := fun u hu => by
    simp only [ν₂, MonoidHom.mul_apply, MonoidHom.inv_apply, hhalf0 u ⟨hu, Or.inl rfl⟩, inv_one,
      mul_one, hμ₂u u hu]
  have hν₂ : charConductor q ν₂ 1 := charConductor_of_localUnitResidue hq2 ν₂ hν₂u
  have hcentral : centralAction q (indAction ν₁ ν₂) (ν₁ * ν₂) := indAction_central ν₁ ν₂
  have hχu : ∀ u hu, ((ν₁ * ν₂) u : FixedField D.w) =
      (quadraticChar (ZMod q) (localUnitResidue u hu) : FixedField D.w) := fun u hu => by
    rw [MonoidHom.mul_apply, Units.val_mul, hν₁ u ⟨hu, Or.inl rfl⟩, Units.val_one, one_mul,
      hν₂u u hu]
  have hχc : charConductor q (ν₁ * ν₂) 1 := charConductor_of_localUnitResidue hq2 _ hχu
  have hlev : hasLevel q (indAction ν₁ ν₂) 1 :=
    ⟨newvec hν₁ hν₂, newvec_fixed hν₁ hν₂, newvec_ne_zero hν₁ hν₂⟩
  have hrep : repConductor q (indAction ν₁ ν₂) 1 :=
    ⟨hlev, fun n hn h => hχc.2 n hn (central_trivial_of_level q _ _ hcentral h)⟩
  let J : LocalPrincipalAction half :=
    { V := indSpace q (FixedField D.w) ν₁ ν₂
      π := indAction ν₁ ν₂
      χ := ν₁ * ν₂
      v := newvec hν₁ hν₂
      v_fixed := newvec_fixed hν₁ hν₂
      v_ne_zero := newvec_ne_zero hν₁ hν₂
      central := hcentral
      μ₁ := μ₁
      μ₂ := μ₂
      unramified := by rw [hμ₁]; exact unramChar_conductor _
      ramified := hμ₂c
      induced := modelOfEq half μ₁ μ₂ (fun _ => by simp only [ν₁, MonoidHom.mul_apply,
          Units.val_mul]) (fun _ => by simp only [ν₂, MonoidHom.mul_apply, MonoidHom.inv_apply,
          Units.val_mul, Units.val_inv_eq_inv_val])
      oldspace := hOld q (FixedField D.w) D.κ ν₁ ν₂ hν₁ hν₂ 1 hrep
      interchange := interchange hν₁ hν₂ half hhalf0 (halfModulusOfRoot_uniformizer q r hsq) }
  refine ⟨J, ?_, ⟨hcomp⟩, fun _ => ?_⟩
  · intro u hu n hn hnM hnZ
    rw [source_char_quadraticNC hU hB hJ hq s hs' hn hnM, hnZ]
    change D.κ (((ν₁ * ν₂) u : (FixedField D.w)ˣ) : FixedField D.w) = _
    rw [hχu u hu, map_intCast]
  · obtain ⟨ev, hev1, hinv⟩ := exists_whittaker_functional hν₁ hν₂ D.κ
    refine ⟨ev, hev1, hinv, (whittaker_diagonal hν₁ hν₂ D.κ ev hev1 hinv).trans ?_⟩
    have hhu : (half (uniformizer q) : FixedField D.w) = (r : FixedField D.w)⁻¹ := by
      simp [hhalf, halfModulusOfRoot, uniformizer]
    have hr0 : (r : FixedField D.w) ≠ 0 := r.ne_zero
    have hval : (ν₁ (uniformizer q) : FixedField D.w) = a / (q : FixedField D.w) := by
      simp only [ν₁, MonoidHom.mul_apply, Units.val_mul, hhu, hμ₁, unramChar_uniformizer,
        Units.val_mk0]
      rw [← hsq]
      field_simp
    rw [hval, map_div₀, ha, map_natCast]

end Row

end ZInQ.Manuscript.RC.Ms2AppFLocal

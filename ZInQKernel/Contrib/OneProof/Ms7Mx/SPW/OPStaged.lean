import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPDatU
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.LocInvChain

/-!
# S2-OP (staged adapter, S2-chain-loc line): `datU` at chain addresses

Manuscript `diophantine_zq.tex`, tex 3756–3763, at a chain address: the old places of the staged
support `P.S₀ (s'+1)` outside `P.Pk = placesTwoN` are active or moving exactly as at a no-chain
address (the staged `S₀` is the text support), and the same inertia contractions apply to the
staged dual module `famMDS P` over `G_{K, P.S}`.

* `famMDS_smul_eq`, `famMDS_scalar_eq`, `alphaDS_eq`, `famMDS_two_pow`, `famMDS_smul_of_fixT`:
  the staged action read on `CoefMod` (as for `famMD`);
* `activeUS`, `movingUS`: a3-ii's `LocPlaceUS` at an active / moving place;
* **`datUS`**: `∀ s' v, v.1 ∉ P.Pk → LocPlaceUS P s' v`, from S2-OP's `DatInputs` and the
  description of the staged support `hS₀P`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (stageEquiv stageIdeal stageMap Lambda)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Local (IsIwasawaTriple)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.OneProof.Ms4Address (pinnedSupport exists_sqrt_pinned)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (alphaDS famMDS)
open ZInQ.Contrib.OneProof.Ms7Mx.SPW (LocPlaceUS stX)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] ZInQ.Contrib.OneProof.Ms7Mx.SlotView.alphaDS_isOpenKer
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSModule
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSSMulComm
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSContinuousConstSMul
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSFree

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F x Ψ)

/-! ### The staged dual module -/

omit [(Ecurve ℓ).IsElliptic] in
theorem famMDS_smul_eq (s : ℕ) (v : Places C.K (P.S₀ s)) (σ : Gloc C.K v.1)
    (m : ResMod (locMap C.K (P.S s) v.1) (famMDS P s s)) :
    σ • m = @HSMul.hSMul (GKS C.K (P.S₀ s))
      (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaDS P s s))
      (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaDS P s s)) _
      (locMap C.K (P.S₀ s) v.1 σ) m := by
  have h : σ • m = @HSMul.hSMul (GKS C.K (P.S₀ s))
      (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaDS P s s))
      (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaDS P s s)) _
      (inflMap C.K (P.hS s) (locMap C.K (P.S s) v.1 σ)) m := rfl
  rw [h, locMap_compat]

omit [(Ecurve ℓ).IsElliptic] in
theorem famMDS_scalar_eq (s : ℕ) (v : Places C.K (P.S₀ s)) (c : StageRing s)
    (m : ResMod (locMap C.K (P.S s) v.1) (famMDS P s s)) :
    c • m = (stageEquiv s c) •
      (show Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaDS P s s) from m) := rfl

omit [(Ecurve ℓ).IsElliptic] in
theorem alphaDS_eq (s : ℕ) (g : GKS C.K (P.S₀ s)) :
    alphaDS P s s g =
      (intUnitsTo (Acoef s) (quadChar (P.sh s) (P.hs s) (P.hs0 s) g) * expU s (P.ξ s g))⁻¹ := by
  rw [← P.hψf s]
  rfl

omit [(Ecurve ℓ).IsElliptic] in
theorem famMDS_two_pow (s : ℕ) (v : Places C.K (P.S₀ s))
    (m : ResMod (locMap C.K (P.S s) v.1) (famMDS P s s)) : (2 ^ s) • m = 0 := by
  have h0 : ((2 ^ s : ℕ) : StageRing s) = 0 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← map_ofNat (Ideal.Quotient.mk (stageIdeal s)), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  rw [← Nat.cast_smul_eq_nsmul (StageRing s), h0]
  exact zero_smul (StageRing s) m

section Staged

variable {s' : ℕ} {v : Places C.K (P.S₀ (s' + 1))}

omit [(Ecurve ℓ).IsElliptic] in
theorem famMDS_smul_of_fixT (g : Gloc C.K v.1)
    (hT : ∀ Q : TorsS C.K (P.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (s' + 1) : ℕ) : ℤ),
      locMap C.K (P.S₀ (s' + 1)) v.1 g • Q = Q)
    (m : ResMod (locMap C.K (P.S (s' + 1)) v.1) (famMDS P (s' + 1) (s' + 1))) :
    g • m = (stageEquiv (s' + 1)).symm
      (alphaDS P (s' + 1) (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 g) : Acoef (s' + 1)) • m := by
  rw [famMDS_smul_eq, famMDS_scalar_eq, RingEquiv.apply_symm_apply]
  exact coefMod_smul_of_fix _ _ _ _ hT _

theorem inertia_fixes_torsS' {S' : Set (HeightOneSpectrum (𝓞 C.K))}
    [HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)] (hvS' : v.1 ∉ S') (g : Gloc C.K v.1)
    (hg : g ∈ TauCeti.inertiaSubgroup (v.1.adicCompletion C.K))
    (Q : TorsS C.K (P.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (s' + 1) : ℕ) : ℤ)) :
    locMap C.K (P.S₀ (s' + 1)) v.1 g • Q = Q :=
  ZInQ.Contrib.RC53Assist.StrictSymmFull.LocalContractions.torsion_fixed_outside_coefficient_support
    ((Ecurve ℓ).baseChange C.K) (2 ^ (s' + 1))
    (HasFullTwoTorsion.full (K := C.K) (S := S') (W := (Ecurve ℓ).baseChange C.K) (s' + 1))
    v.1 hvS' g hg Q

omit [(Ecurve ℓ).IsElliptic] in
theorem xiS_locMap (g : Gloc C.K v.1) :
    P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 g) =
      Ψ.ψ (s' + 1) (locMap C.K (Ψ.Sr (s' + 1)) v.1 g) := by
  show Ψ.ψ (s' + 1) (inflMap C.K (P.hSr (s' + 1)) (locMap C.K (P.S₀ (s' + 1)) v.1 g)) = _
  rw [locMap_compat]

omit [(Ecurve ℓ).IsElliptic] in
theorem quadCharS_proP_one {φ σ : Gloc C.K v.1} {Pw : Subgroup (Gloc C.K v.1)}
    (hT : IsIwasawaTriple C.K v.1 φ σ Pw) (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal) :
    ∀ g ∈ Pw, quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1))
      (locMap C.K (P.S₀ (s' + 1)) v.1 g) = 1 :=
  map_eq_one_of_proP ((quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1))).comp
      (locMap C.K (P.S₀ (s' + 1)) v.1).toMonoidHom)
    ((IsOpenKer.isOpen_ker (α := quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1)))).preimage
      (locMap C.K (P.S₀ (s' + 1)) v.1).continuous)
    hT.proP (coprime_ringChar_two_pow h2 1) (fun h => by rw [pow_one]; exact Int.units_sq h)

omit [(Ecurve ℓ).IsElliptic] in
theorem xiS_proP_one {φ σ : Gloc C.K v.1} {Pw : Subgroup (Gloc C.K v.1)}
    (hT : IsIwasawaTriple C.K v.1 φ σ Pw) (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal) :
    ∀ g ∈ Pw, P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 g) = 1 :=
  map_eq_one_of_proP ((P.ξ (s' + 1)).comp (locMap C.K (P.S₀ (s' + 1)) v.1).toMonoidHom)
    (((Ψ.ψ_open (s' + 1)).preimage (inflMap C.K (P.hSr (s' + 1))).continuous).preimage
      (locMap C.K (P.S₀ (s' + 1)) v.1).continuous)
    hT.proP (coprime_ringChar_two_pow h2 (2 * (s' + 1))) (fun h => by
      rw [← ofAdd_toAdd h, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero])

theorem proP_trivialS {φ σ : Gloc C.K v.1} {Pw : Subgroup (Gloc C.K v.1)}
    (hT : IsIwasawaTriple C.K v.1 φ σ Pw) (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal)
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} [HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)]
    (hvS' : v.1 ∉ S') (g : Gloc C.K v.1) (hg : g ∈ Pw)
    (m : ResMod (locMap C.K (P.S (s' + 1)) v.1) (famMDS P (s' + 1) (s' + 1))) : g • m = m := by
  rw [famMDS_smul_of_fixT P g (inertia_fixes_torsS' P hvS' g (hT.le_inertia hg)) m]
  have hα : (alphaDS P (s' + 1) (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 g) : Acoef (s' + 1)) =
      1 := by
    rw [alphaDS_eq, quadCharS_proP_one P hT h2 g hg, xiS_proP_one P hT h2 g hg, map_one, map_one,
      one_mul, inv_one, Units.val_one]
  rw [hα, map_one, one_smul]

/-- **The active place off `(t)`** (staged): `σ` acts by `−1`; scalar `4`. -/
noncomputable def activeUS {φ σ : Gloc C.K v.1} {Pw : Subgroup (Gloc C.K v.1)}
    (hT : IsIwasawaTriple C.K v.1 φ σ Pw) (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal)
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} [HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)]
    (hvS' : v.1 ∉ S') (hvSr : v.1 ∉ Ψ.Sr (s' + 1))
    (hχσ : quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1))
      (locMap C.K (P.S₀ (s' + 1)) v.1 σ) = -1) :
    LocPlaceUS P s' v where
  δ := (-1 - 1) ^ 2
  LC := inertiaContraction φ σ (TauCeti.inertiaSubgroup (v.1.adicCompletion C.K)) Pw _
    (iwasawa_closure_frob_sup_inertia hT) hT.le_inertia (iwasawa_inertia_le_closure hT)
    (iwasawa_rel_odd hT h2).1
    (iwasawa_ev1_eq_zero_on_wild hT h2 (fun g hg m => proP_trivialS P hT h2 hvS' g hg m) (s' + 1)
      (famMDS_two_pow P (s' + 1) v))
    (-1) (fun m => by
      rw [famMDS_smul_of_fixT P σ (inertia_fixes_torsS' P hvS' σ hT.mem_inertia) m]
      have hα : (alphaDS P (s' + 1) (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ) :
          Acoef (s' + 1)) = -1 := by
        rw [alphaDS_eq, hχσ, show P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ) = 1 from
          ZInQ.Contrib.RC53Assist.StrictSymmFull.LocalContractions.inflated_character_inertia_one
            (P.hSr (s' + 1)) (Ψ.ψ (s' + 1)) v.1 hvSr σ hT.mem_inertia, map_one, mul_one,
          intUnitsTo, Units.coe_map_inv]
        simp
      rw [hα, map_neg, map_one])
    1 isUnit_one
    (by linear_combination Odd.neg_one_pow (α := StageRing (s' + 1)) (iwasawa_rel_odd hT h2).2)
  a := 2
  e := 0
  ha := le_refl 2
  he := Nat.zero_le 2
  w := 1
  hw := isUnit_one
  hd := by
    rw [pow_zero, mul_one, mul_one, map_pow, map_ofNat]
    ring

/-- The staged moving scalar `c = α^{-1}(σ)`. -/
abbrev movCS (σ : Gloc C.K v.1) : StageRing (s' + 1) :=
  (stageEquiv (s' + 1)).symm
    (alphaDS P (s' + 1) (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ) : Acoef (s' + 1))

omit [(Ecurve ℓ).IsElliptic] in
theorem movCS_geom_unit (σ : Gloc C.K v.1)
    (hodd : Odd (Multiplicative.toAdd (P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ))).val)
    {q : ℕ} (hq : Odd q) : IsUnit (∑ i ∈ Finset.range q, movCS P σ ^ i) := by
  obtain ⟨u, hu⟩ := moving_scalar_mod_two s'
    (quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1)) (locMap C.K (P.S₀ (s' + 1)) v.1 σ))
    _ hodd
  rw [← isUnit_map_iff (stageEquiv (s' + 1)), map_sum]
  simp only [map_pow, movCS, RingEquiv.apply_symm_apply, alphaDS_eq]
  apply geom_unit (tA (s' + 1)) (isNilpotent_two_A _) (isNilpotent_tA _) _ hq
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hu
  rw [Ideal.mem_span_pair]
  exact ⟨k, ↑u, by linear_combination (-1 : Acoef (s' + 1)) * hk⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- **MovingDataP (staged)**: `c − 1 = mk (X · w)` with `w ∈ Λ` a unit, when `χ_{h_x}(σ) = 1`. -/
theorem movCS_hcX (σ : Gloc C.K v.1)
    (hodd : Odd (Multiplicative.toAdd (P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ))).val)
    (hχ : quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1))
      (locMap C.K (P.S₀ (s' + 1)) v.1 σ) = 1) :
    ∃ w : Lambda, IsUnit w ∧
      movCS P σ - 1 = Ideal.Quotient.mk (stageIdeal (s' + 1)) (PowerSeries.X * w) := by
  have hW : IsUnit ((1 + PowerSeries.X : Lambda) ^
      (Multiplicative.toAdd (P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ))).val) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_pow, map_add, map_one,
      PowerSeries.constantCoeff_X, add_zero, one_pow]
    exact isUnit_one
  have hG : IsUnit (∑ i ∈ Finset.range
      (Multiplicative.toAdd (P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ))).val,
        (1 + PowerSeries.X : Lambda) ^ i) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sum]
    simp only [map_pow, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ZInQ.Manuscript.RC.Wiring.isUnit_natCast_zTwo hodd
  have hWG : ((hW.unit : Lambdaˣ) : Lambda) - 1 = PowerSeries.X * ∑ i ∈ Finset.range
      (Multiplicative.toAdd (P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ))).val,
        (1 + PowerSeries.X : Lambda) ^ i := by
    rw [IsUnit.unit_spec, ← mul_geom_sum, add_sub_cancel_left]
  obtain ⟨g', hg', hinv⟩ := inv_sub_one_of PowerSeries.X hW.unit hG hWG
  refine ⟨g', hg', ?_⟩
  rw [← hinv, map_sub, map_one]
  congr 1
  apply (stageEquiv (s' + 1)).injective
  have hE : Units.map (stageMap (s' + 1)).toMonoidHom hW.unit =
      expU (s' + 1) (P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ)) := by
    ext
    rw [Units.coe_map, IsUnit.unit_spec]
    change stageMap (s' + 1) ((1 + PowerSeries.X) ^ _) =
      ((onePlusT (s' + 1) ^ _ : (Acoef (s' + 1))ˣ) : Acoef (s' + 1))
    rw [map_pow, map_add, map_one, Units.val_pow_eq_pow_val, onePlusT_coe, stageMap_X]
  rw [movCS, RingEquiv.apply_symm_apply, ZInQ.Manuscript.RC.Limits.stageEquiv_mk, alphaDS_eq, hχ,
    map_one, one_mul, ← hE, ← map_inv, Units.coe_map]
  rfl

/-- **The moving place off `(t)`** (staged): the inertia contraction with `c − 1 = X · w`
exactly; scalar `X² w²`. -/
noncomputable def movingUS {φ σ : Gloc C.K v.1} {Pw : Subgroup (Gloc C.K v.1)}
    (hT : IsIwasawaTriple C.K v.1 φ σ Pw) (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal)
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} [HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)]
    (hvS' : v.1 ∉ S')
    (hodd : Odd (Multiplicative.toAdd (P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ))).val)
    (hχ : quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1))
      (locMap C.K (P.S₀ (s' + 1)) v.1 σ) = 1) :
    LocPlaceUS P s' v where
  δ := (movCS P σ - 1) ^ 2
  LC := inertiaContraction φ σ (TauCeti.inertiaSubgroup (v.1.adicCompletion C.K)) Pw _
    (iwasawa_closure_frob_sup_inertia hT) hT.le_inertia (iwasawa_inertia_le_closure hT)
    (iwasawa_rel_odd hT h2).1
    (iwasawa_ev1_eq_zero_on_wild hT h2 (fun g hg m => proP_trivialS P hT h2 hvS' g hg m) (s' + 1)
      (famMDS_two_pow P (s' + 1) v))
    (movCS P σ) (famMDS_smul_of_fixT P σ (inertia_fixes_torsS' P hvS' σ hT.mem_inertia))
    (∑ i ∈ Finset.range _, movCS P σ ^ i) (movCS_geom_unit P σ hodd (iwasawa_rel_odd hT h2).2)
    (mul_geom_sum _ _).symm
  a := 0
  e := 2
  ha := Nat.zero_le 2
  he := le_refl 2
  w := (movCS_hcX P σ hodd hχ).choose ^ 2
  hw := (movCS_hcX P σ hodd hχ).choose_spec.1.pow 2
  hd := by
    have h := (movCS_hcX P σ hodd hχ).choose_spec.2
    conv_lhs => rw [h]
    rw [← map_pow, pow_zero, one_mul]
    ring_nf

end Staged

/-! ### `datU` at chain addresses -/

variable {P}

omit [(Ecurve ℓ).IsElliptic] in
/-- **M1 + the tame sign (staged): `χ_{h_x}(σ) = −1` at an active place.** -/
theorem active_chiS {S : Finset ℕ} {k : ℤ} (hF : F.Admissible S k)
    (hsplit : ∀ q ∈ F.Q, (Ψ.orient q).asIdeal * (Ψ.orientBar q).asIdeal =
      Ideal.span {((q : ℤ) : 𝓞 C.K)})
    {s' : ℕ} (v : Places C.K (P.S₀ (s' + 1))) {q : ℕ} (hq : q ∈ F.Q) (hlam : F.lam q x = 1)
    (hv : v.1 = Ψ.orient q ∨ v.1 = Ψ.orientBar q)
    {φ σ : Gloc C.K v.1} {Pw : Subgroup (Gloc C.K v.1)} (hT : IsIwasawaTriple C.K v.1 φ σ Pw)
    (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal) :
    quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1))
      (locMap C.K (P.S₀ (s' + 1)) v.1 σ) = -1 := by
  have hh : ((F.h x : ℤ) : C.K) ≠ 0 := by exact_mod_cast Family.h_ne_zero hF x
  have hh0 : algebraMap C.K (v.1.adicCompletion C.K) ((F.h x : ℤ) : C.K) ≠ 0 :=
    (map_ne_zero _).mpr hh
  have hval : (TauCeti.normalizedValuation (v.1.adicCompletion C.K)
      (Units.mk0 (algebraMap C.K (v.1.adicCompletion C.K) ((F.h x : ℤ) : C.K)) hh0)).toAdd = 1 := by
    rcases hv with hv | hv
    · exact toAdd_normalizedValuation_h hF x hq hlam (w := Ψ.orientBar q)
        (by rw [hv]; exact hsplit q hq) (by rw [hv]; exact orient_ne_orientBar Ψ hq) hh0
    · exact toAdd_normalizedValuation_h hF x hq hlam (w := Ψ.orient q)
        (by rw [hv, mul_comm]; exact hsplit q hq)
        (by rw [hv]; exact (orient_ne_orientBar Ψ hq).symm) hh0
  have hodd2 := (coprime_ringChar_two_pow h2 1).symm
  rw [pow_one] at hodd2
  obtain ⟨σ₀, hσ₀, h1⟩ :=
    ZInQ.Contrib.RC53Assist.StrictSymmFull.LocalContractions.exists_actual_primitive_inertia
      (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1)) v hodd2 hh0 hval
  exact iwasawa_sign_tame hT h2 ((quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1))).comp
      (locMap C.K (P.S₀ (s' + 1)) v.1).toMonoidHom)
    ((IsOpenKer.isOpen_ker (α := quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1)))).preimage
      (locMap C.K (P.S₀ (s' + 1)) v.1).continuous) hσ₀ h1

omit [(Ecurve ℓ).IsElliptic] in
/-- The Iwasawa triple at an old place of the staged support. -/
theorem exists_tripleS (I : DatInputs (C := C) (x := x) (Ψ := Ψ)) {s' : ℕ}
    (v : Places C.K (P.S₀ (s' + 1))) (h2N : v.1 ∉ placesTwoN C.K ℓ) :
    ZInQ.Manuscript.RC.Local.IwasawaGeneratorsAt C.K v.1 :=
  I.hI C.K v.1 (two_not_mem_of_not_twoN h2N)

open Classical in
/-- **a3-ii's staged `datU`**: the old-place contraction off `(t)` at every old place of the
staged support outside `P.Pk`, given S2-OP's `DatInputs` and the description `hS₀P` of the staged
support (the text support). -/
noncomputable def datUS (I : DatInputs (C := C) (x := x) (Ψ := Ψ))
    (hS₀P : ∀ s, P.S₀ s = placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ Ψ.Sr s) (s' : ℕ)
    (v : Places C.K (P.S₀ (s' + 1))) (hPk : v.1 ∉ P.Pk) : LocPlaceUS P s' v :=
  haveI := I.full'
  have h2N : v.1 ∉ placesTwoN C.K ℓ := by rw [← P.hPk]; exact hPk
  have h2 := two_not_mem_of_not_twoN h2N
  have hvS' : v.1 ∉ I.S' := fun h => h2N (I.hS' h)
  have hT := (exists_tripleS I v h2N).choose_spec.choose_spec.choose_spec
  if hA : ∃ q ∈ F.Q, F.lam q x = 1 ∧ (v.1 = Ψ.orient q ∨ v.1 = Ψ.orientBar q) then
    activeUS P hT h2 hvS'
      (by
        obtain ⟨q, hq, hlam, hv⟩ := hA
        exact I.hdisj (s' + 1) v.1 (active_mem_placesOf I.hsplit hq hlam hv))
      (by
        obtain ⟨q, hq, hlam, hv⟩ := hA
        exact active_chiS I.hF I.hsplit v hq hlam hv hT h2)
  else
    have hmov : v.1 ∈ placesOf C.K (Ψ.r (s' + 1) : ℤ) :=
      (oldPlace_cases x Ψ I.hsplit (I.hex (s' + 1)) (hS₀P (s' + 1)) v.2 h2N).resolve_left hA
    movingUS P hT h2 hvS'
      (by
        rw [xiS_locMap P]
        exact psi_odd_moving' Ψ (by omega) I.hdeg (I.Cc (s' + 1)) (I.hκ (s' + 1))
          (I.hconj (s' + 1)) hmov hT h2)
      (quadChar_eq_one_of_unram
        (show pinnedSupport ℓ (F.h x) ∅ ⊆ P.S₀ (s' + 1) by
          show placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ ∅ ⊆ _
          rw [hS₀P (s' + 1)]
          exact Set.union_subset_union_right _ (Set.empty_subset _))
        _ _ _
        (exists_sqrt_pinned (ℓ := ℓ) (Family.h_ne_zero I.hF x) ∅).choose
        (exists_sqrt_pinned (ℓ := ℓ) (Family.h_ne_zero I.hF x) ∅).choose_spec.1
        (by
          show v.1 ∉ placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ ∅
          simp only [Set.union_empty, Set.mem_union, not_or]
          exact ⟨h2N, fun hh => I.hdisj (s' + 1) v.1 hh (by rw [I.hex]; exact hmov)⟩)
        _ hT.mem_inertia)

end ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPStaged

/-!
# S2-OP (staged old-place data, S2-OP-chain line): `datS` for a3-iii's chain start pin

Manuscript `diophantine_zq.tex`, tex 3729–3779, at a chain address: at every old place of the
staged support outside `P.Pk`, the Frobenius contraction (active places, scalar `β²` with
`β ≡ X² · unit (mod 2)`) or the inertia contraction (moving places, scalar `(c − 1)²` with
`c − 1 ≡ X · unit (mod 2)`) on the staged dual module `famMDS P`, packaged as a3-iii's `OldPlaceS`.

* `famMDS_charpoly`, `act_beta_mod_twoS`: Cayley–Hamilton for `φ` on `famMDS` and `β ≡ X² u (mod 2)`;
* `activeOS`, `movingOS`: `OldPlaceS` at an active / moving place;
* **`datS`**: `∀ s' v, v.1 ∉ P.Pk → OldPlaceS P s' v` (a3-iii's `OP`);
* **`datS_e_le`**, **`sum_eAtS_datS_lt`**: `e ≤ 4` and `∑ v, eAtS (datS …) v < 4 K + 1` (a3-iii's
  `B`, `hB`) from a uniform card bound `K`.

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
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms4Address (pinnedSupport exists_sqrt_pinned)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (alphaDS famMDS)
open ZInQ.Contrib.OneProof.Ms7Mx.SPW (OldPlaceS eAtS stX)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] ZInQ.Contrib.OneProof.Ms7Mx.SlotView.alphaDS_isOpenKer
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSModule
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSSMulComm
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSContinuousConstSMul
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSFree

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F x Ψ)

section Staged

variable {s' : ℕ} {v : Places C.K (P.S₀ (s' + 1))}

variable (s') in
/-- The torsion coordinates of the staged support. -/
noncomputable def torsES : TorsS C.K (P.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K)
      ((2 ^ (s' + 1) : ℕ) : ℤ) ≃+ ZMod (2 ^ (s' + 1)) × ZMod (2 ^ (s' + 1)) :=
  (torsS_addEquiv_prod ((Ecurve ℓ).baseChange C.K) ((P.full (s' + 1)).full (s' + 1))).some

/-- The action of `g` on the staged torsion. -/
abbrev torsActS (g : GKS C.K (P.S₀ (s' + 1))) :
    TorsS C.K (P.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (s' + 1) : ℕ) : ℤ) →+
      TorsS C.K (P.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (s' + 1) : ℕ) : ℤ) :=
  DistribSMul.toAddMonoidHom _ g

/-- `φ` in `G_{K, S₀}` as it acts on `famMDS` (definitionally). -/
abbrev gS (φ : Gloc C.K v.1) : GKS C.K (P.S₀ (s' + 1)) :=
  inflMap C.K (P.hS (s' + 1)) (locMap C.K (P.S (s' + 1)) v.1 φ)

/-- `φ` on the staged dual module, as a stage-linear map. -/
abbrev actFS (φ : Gloc C.K v.1) :
    ResMod (locMap C.K (P.S (s' + 1)) v.1) (famMDS P (s' + 1) (s' + 1)) →ₗ[StageRing (s' + 1)]
      ResMod (locMap C.K (P.S (s' + 1)) v.1) (famMDS P (s' + 1) (s' + 1)) :=
  DistribSMul.toLinearMap (StageRing (s' + 1)) _ φ

abbrev actTS (φ : Gloc C.K v.1) : StageRing (s' + 1) :=
  (stageEquiv (s' + 1)).symm ((alphaDS P (s' + 1) (s' + 1) (gS P φ) : Acoef (s' + 1)) *
    (chA (torsES P s') (torsActS P (gS P φ)) : Acoef (s' + 1)))

abbrev actNS (φ : Gloc C.K v.1) : StageRing (s' + 1) :=
  (stageEquiv (s' + 1)).symm ((alphaDS P (s' + 1) (s' + 1) (gS P φ) : Acoef (s' + 1)) ^ 2 *
    (chD (torsES P s') (torsActS P (gS P φ)) : Acoef (s' + 1)))

/-- **Cayley–Hamilton for `φ` on the staged dual module.** -/
theorem famMDS_charpoly (φ : Gloc C.K v.1)
    (m : ResMod (locMap C.K (P.S (s' + 1)) v.1) (famMDS P (s' + 1) (s' + 1))) :
    actFS P φ (actFS P φ m) - actTS P φ • actFS P φ m + actNS P φ • m = 0 := by
  have hCH := exists_charpoly_two (torsES P s') (torsActS P (gS P φ))
  rw [famMDS_scalar_eq, famMDS_scalar_eq, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  exact coefMod_charpoly (Acoef (s' + 1)) (alphaDS P (s' + 1) (s' + 1))
    (TorsS C.K (P.S₀ (s' + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (s' + 1) : ℕ) : ℤ))
    (gS P φ) _ _ hCH m

/-- The unit `u₀` with `1 + α^{-1}(φ) ≡ X u₀ (mod 2)`. -/
noncomputable def actU₀S (φ : Gloc C.K v.1)
    (hξφ : P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd 1 ∨
      P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd (-1)) :
    (Acoef (s' + 1))ˣ :=
  Classical.choose (one_add_alpha_mod_two s'
    (quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1)) (locMap C.K (P.S₀ (s' + 1)) v.1 φ))
    _ hξφ)

omit [(Ecurve ℓ).IsElliptic] in
theorem actU₀S_spec (φ : Gloc C.K v.1)
    (hξφ : P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd 1 ∨
      P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd (-1)) :
    1 + (alphaDS P (s' + 1) (s' + 1) (gS P φ) : Acoef (s' + 1)) - tA (s' + 1) * ↑(actU₀S P φ hξφ) ∈
      Ideal.span {(2 : Acoef (s' + 1))} := by
  rw [gS, locMap_compat, alphaDS_eq]
  exact Classical.choose_spec (one_add_alpha_mod_two s'
    (quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1)) (locMap C.K (P.S₀ (s' + 1)) v.1 φ))
    _ hξφ)

/-- **`β ≡ X² u₀² (mod 2)`** for `β = 1 − t + n` (staged). -/
theorem act_beta_mod_twoS (φ : Gloc C.K v.1)
    (hξφ : P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd 1 ∨
      P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd (-1)) :
    1 - actTS P φ + actNS P φ - stX (s' + 1) ^ 2 *
      ↑(Units.map (stageEquiv (s' + 1)).symm.toMonoidHom (actU₀S P φ hξφ ^ 2)) ∈
        Ideal.span {(2 : StageRing (s' + 1))} := by
  apply mem_two_of_stageEquiv
  have hpar := charpoly_two_parity (N := 2 ^ (s' + 1)) (dvd_pow_self 2 (by omega)) (torsES P s')
    (torsActS P (gS P φ)) (torsS_smul_sub_two ℓ s' ((P.full (s' + 1)).full (s' + 1)) (gS P φ))
  have h := beta_mod_two (alphaDS P (s' + 1) (s' + 1) (gS P φ) : Acoef (s' + 1)) (tA (s' + 1))
    (actU₀S P φ hξφ : Acoef (s' + 1)) _ _ hpar.1 hpar.2 (actU₀S_spec P φ hξφ)
  convert h using 1
  simp only [actTS, actNS, map_sub, map_add, map_one, map_mul, map_pow, RingEquiv.apply_symm_apply,
    stageEquiv_stX, Units.coe_map, Units.val_pow_eq_pow_val]
  have hu : stageEquiv (s' + 1) ((stageEquiv (s' + 1)).symm.toMonoidHom
      (actU₀S P φ hξφ : Acoef (s' + 1))) = (actU₀S P φ hξφ : Acoef (s' + 1)) :=
    RingEquiv.apply_symm_apply _ _
  rw [hu]

/-- At an active place `σ` acts by `−1` on the staged dual module. -/
theorem active_sigma_negS {σ : Gloc C.K v.1}
    (hσI : σ ∈ TauCeti.inertiaSubgroup (v.1.adicCompletion C.K))
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} [HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)]
    (hvS' : v.1 ∉ S') (hvSr : v.1 ∉ Ψ.Sr (s' + 1))
    (hχσ : quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1))
      (locMap C.K (P.S₀ (s' + 1)) v.1 σ) = -1)
    (m : ResMod (locMap C.K (P.S (s' + 1)) v.1) (famMDS P (s' + 1) (s' + 1))) : σ • m = -m := by
  rw [famMDS_smul_of_fixT P σ (inertia_fixes_torsS' P hvS' σ hσI) m]
  have hα : (alphaDS P (s' + 1) (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ) : Acoef (s' + 1)) =
      -1 := by
    rw [alphaDS_eq, hχσ, show P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ) = 1 from
      ZInQ.Contrib.RC53Assist.StrictSymmFull.LocalContractions.inflated_character_inertia_one
        (P.hSr (s' + 1)) (Ψ.ψ (s' + 1)) v.1 hvSr σ hσI, map_one, mul_one, intUnitsTo,
      Units.coe_map_inv]
    simp
  rw [hα, map_neg, map_one, neg_one_smul]

/-- **`OldPlaceS` at an active place**: the Frobenius contraction, scalar `β²`, `e = 4`. -/
noncomputable def activeOS {φ σ : Gloc C.K v.1} {Pw : Subgroup (Gloc C.K v.1)}
    (hT : IsIwasawaTriple C.K v.1 φ σ Pw) (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal)
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} [HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)]
    (hvS' : v.1 ∉ S') (hvSr : v.1 ∉ Ψ.Sr (s' + 1))
    (hχσ : quadChar (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1))
      (locMap C.K (P.S₀ (s' + 1)) v.1 σ) = -1)
    (hξφ : P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd 1 ∨
      P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd (-1)) :
    OldPlaceS P s' v where
  e := 4
  δ := (1 - actTS P φ + actNS P φ) ^ 2
  u := Units.map (stageEquiv (s' + 1)).symm.toMonoidHom (actU₀S P φ hξφ ^ 2) ^ 2
  hδ := by
    have : (1 - actTS P φ + actNS P φ) ^ 2 - stX (s' + 1) ^ 4 *
        ↑(Units.map (stageEquiv (s' + 1)).symm.toMonoidHom (actU₀S P φ hξφ ^ 2) ^ 2) =
        (1 - actTS P φ + actNS P φ - stX (s' + 1) ^ 2 *
          ↑(Units.map (stageEquiv (s' + 1)).symm.toMonoidHom (actU₀S P φ hξφ ^ 2))) *
        (1 - actTS P φ + actNS P φ + stX (s' + 1) ^ 2 *
          ↑(Units.map (stageEquiv (s' + 1)).symm.toMonoidHom (actU₀S P φ hξφ ^ 2))) := by
      rw [Units.val_pow_eq_pow_val (Units.map _ _)]
      ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (act_beta_mod_twoS P φ hξφ)
  LC := frobContraction φ σ (TauCeti.inertiaSubgroup (v.1.adicCompletion C.K)) Pw _
    (iwasawa_rel_odd hT h2).2 (iwasawa_closure_frob_sup_inertia hT) hT.le_inertia
    (iwasawa_inertia_le_closure hT) (iwasawa_rel_odd hT h2).1
    (active_sigma_negS P hT.mem_inertia hvS' hvSr hχσ)
    (iwasawa_ev1_eq_zero_on_wild hT h2 (fun g hg m => proP_trivialS P hT h2 hvS' g hg m) (s' + 1)
      (famMDS_two_pow P (s' + 1) v))
    (adj (actFS P φ) (actTS P φ)) (1 - actTS P φ + actNS P φ)
    (adj_spec_left (actFS P φ) (actTS P φ) (actNS P φ) (famMDS_charpoly P φ))
    (adj_spec_right (actFS P φ) (actTS P φ) (actNS P φ) (famMDS_charpoly P φ))

omit [(Ecurve ℓ).IsElliptic] in
theorem movCS_mod_two (σ : Gloc C.K v.1)
    (hodd : Odd (Multiplicative.toAdd (P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ))).val) :
    ∃ u : (Acoef (s' + 1))ˣ, stageEquiv (s' + 1) (movCS P σ) - 1 - tA (s' + 1) * ↑u ∈
      Ideal.span {(2 : Acoef (s' + 1))} := by
  rw [movCS, RingEquiv.apply_symm_apply, alphaDS_eq]
  exact moving_scalar_mod_two s' _ _ hodd

/-- The unit in `c − 1 ≡ X u (mod 2)` (staged). -/
noncomputable def movUS (σ : Gloc C.K v.1)
    (hodd : Odd (Multiplicative.toAdd (P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ))).val) :
    (StageRing (s' + 1))ˣ :=
  Units.map (stageEquiv (s' + 1)).symm.toMonoidHom (Classical.choose (movCS_mod_two P σ hodd))

omit [(Ecurve ℓ).IsElliptic] in
theorem movCS_hc1 (σ : Gloc C.K v.1)
    (hodd : Odd (Multiplicative.toAdd (P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ))).val) :
    movCS P σ - 1 - stX (s' + 1) * ↑(movUS P σ hodd) ∈ Ideal.span {(2 : StageRing (s' + 1))} := by
  apply mem_two_of_stageEquiv
  have hu : stageEquiv (s' + 1) ((stageEquiv (s' + 1)).symm.toMonoidHom
      ((Classical.choose (movCS_mod_two P σ hodd) : (Acoef (s' + 1))ˣ) : Acoef (s' + 1))) =
        ((Classical.choose (movCS_mod_two P σ hodd) : (Acoef (s' + 1))ˣ) : Acoef (s' + 1)) :=
    RingEquiv.apply_symm_apply _ _
  simp only [movUS, map_sub, map_one, map_mul, stageEquiv_stX, Units.coe_map]
  rw [hu]
  exact Classical.choose_spec (movCS_mod_two P σ hodd)

/-- **`OldPlaceS` at a moving place**: the inertia contraction, scalar `(c − 1)²`, `e = 2`. -/
noncomputable def movingOS {φ σ : Gloc C.K v.1} {Pw : Subgroup (Gloc C.K v.1)}
    (hT : IsIwasawaTriple C.K v.1 φ σ Pw) (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal)
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} [HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)]
    (hvS' : v.1 ∉ S')
    (hodd : Odd (Multiplicative.toAdd (P.ξ (s' + 1) (locMap C.K (P.S₀ (s' + 1)) v.1 σ))).val) :
    OldPlaceS P s' v where
  e := 2
  δ := (movCS P σ - 1) ^ 2
  u := movUS P σ hodd ^ 2
  hδ := by
    have : (movCS P σ - 1) ^ 2 - stX (s' + 1) ^ 2 * ↑(movUS P σ hodd ^ 2) =
        (movCS P σ - 1 - stX (s' + 1) * ↑(movUS P σ hodd)) *
          (movCS P σ - 1 + stX (s' + 1) * ↑(movUS P σ hodd)) := by
      rw [Units.val_pow_eq_pow_val]
      ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (movCS_hc1 P σ hodd)
  LC := inertiaContraction φ σ (TauCeti.inertiaSubgroup (v.1.adicCompletion C.K)) Pw _
    (iwasawa_closure_frob_sup_inertia hT) hT.le_inertia (iwasawa_inertia_le_closure hT)
    (iwasawa_rel_odd hT h2).1
    (iwasawa_ev1_eq_zero_on_wild hT h2 (fun g hg m => proP_trivialS P hT h2 hvS' g hg m) (s' + 1)
      (famMDS_two_pow P (s' + 1) v))
    (movCS P σ) (famMDS_smul_of_fixT P σ (inertia_fixes_torsS' P hvS' σ hT.mem_inertia))
    (∑ i ∈ Finset.range _, movCS P σ ^ i) (movCS_geom_unit P σ hodd (iwasawa_rel_odd hT h2).2)
    (mul_geom_sum _ _).symm

end Staged

/-! ### `datS` and the order bound -/

variable {P}

open Classical in
/-- **a3-iii's staged old-place data `OP`**: at every old place of the staged support outside
`P.Pk`, the active or moving `OldPlaceS`, from S2-OP's `DatInputs` and the text support `hS₀P`. -/
noncomputable def datS (I : DatInputs (C := C) (x := x) (Ψ := Ψ))
    (hS₀P : ∀ s, P.S₀ s = placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ Ψ.Sr s) (s' : ℕ)
    (v : Places C.K (P.S₀ (s' + 1))) (hPk : v.1 ∉ P.Pk) : OldPlaceS P s' v :=
  haveI := I.full'
  have h2N : v.1 ∉ placesTwoN C.K ℓ := by rw [← P.hPk]; exact hPk
  have h2 := two_not_mem_of_not_twoN h2N
  have hvS' : v.1 ∉ I.S' := fun h => h2N (I.hS' h)
  have hT := (exists_tripleS I v h2N).choose_spec.choose_spec.choose_spec
  if hA : ∃ q ∈ F.Q, F.lam q x = 1 ∧ (v.1 = Ψ.orient q ∨ v.1 = Ψ.orientBar q) then
    activeOS P hT h2 hvS'
      (by
        obtain ⟨q, hq, hlam, hv⟩ := hA
        exact I.hdisj (s' + 1) v.1 (active_mem_placesOf I.hsplit hq hlam hv))
      (by
        obtain ⟨q, hq, hlam, hv⟩ := hA
        exact active_chiS I.hF I.hsplit v hq hlam hv hT h2)
      (by
        obtain ⟨q, hq, -, hv⟩ := hA
        rw [xiS_locMap P]
        exact psi_orient Ψ (s' + 1) hq hv _ hT.frob)
  else
    movingOS P hT h2 hvS' (by
      rw [xiS_locMap P]
      exact psi_odd_moving' Ψ (by omega) I.hdeg (I.Cc (s' + 1)) (I.hκ (s' + 1))
        (I.hconj (s' + 1))
        ((oldPlace_cases x Ψ I.hsplit (I.hex (s' + 1)) (hS₀P (s' + 1)) v.2 h2N).resolve_left hA)
        hT h2)

/-- Every old-place order of `datS` is at most `4`. -/
theorem datS_e_le (I : DatInputs (C := C) (x := x) (Ψ := Ψ))
    (hS₀P : ∀ s, P.S₀ s = placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ Ψ.Sr s) (s' : ℕ)
    (v : Places C.K (P.S₀ (s' + 1))) (hPk : v.1 ∉ P.Pk) : (datS I hS₀P s' v hPk).e ≤ 4 := by
  unfold datS
  split_ifs
  · exact Nat.le_refl 4
  · exact (by decide : 2 ≤ 4)

/-- **a3-iii's `B`, `hB`**: `∑ v, eAtS (datS …) v < 4 K + 1` from a uniform card bound `K`. -/
theorem sum_eAtS_datS_lt (I : DatInputs (C := C) (x := x) (Ψ := Ψ))
    (hS₀P : ∀ s, P.S₀ s = placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ Ψ.Sr s)
    [∀ s, Fintype (Places C.K (P.S₀ s))] (K : ℕ)
    (hK : ∀ s', Fintype.card (Places C.K (P.S₀ (s' + 1))) ≤ K) (s' : ℕ) :
    ∑ v, eAtS (datS I hS₀P s') v < 4 * K + 1 := by
  have hle : ∑ v, eAtS (datS I hS₀P s') v ≤ ∑ _v : Places C.K (P.S₀ (s' + 1)), 4 :=
    Finset.sum_le_sum fun v _ => by
      unfold eAtS
      split_ifs with h
      · omega
      · exact datS_e_le I hS₀P s' v h
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  have := hK s'
  omega

end ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

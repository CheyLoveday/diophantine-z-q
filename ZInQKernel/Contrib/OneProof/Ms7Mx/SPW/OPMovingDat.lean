import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPDat
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPMoving

/-!
# S2-OP: a3-i's `MovingData` at a moving place, and MovingDataP

Manuscript `diophantine_zq.tex`, tex 3756–3779: at a moving place `v ∣ r_s`, inertia fixes
`E[2^s]`, so `σ` acts on `M(α^{-1})` by the scalar `c = α^{-1}(σ) = χ_{h_x}(σ) (1 + t)^{-ψ_s(σ)}`;
`ψ_s(σ)` is odd (M2), so `c − 1 ≡ t · unit (mod 2)` and `Σ_{i<q} c^i` is a unit. When
`χ_{h_x}(σ) = 1` (`√h_x` is unramified at `v ∤ 2 h_x`), `c − 1 = t · unit` exactly.

* `isNilpotent_two_A`, `isNilpotent_tA`, `moving_scalar`, `moving_scalar_mod_two`;
* `quadChar_eq_one_of_unram`: `χ_h` is trivial on inertia at a place where `√h` is unramified;
* **`movingData`**: the datum, from an Iwasawa triple at `v`, the oddness of `ψ_s(σ)` (M2), and
  full `2`-power torsion over a support avoiding `v`;
* **`movingData_hcX`** (MovingDataP): `c − 1 = mk (X · w)` with `w ∈ Λ` a unit, when
  `χ_{h_x}(σ) = 1`.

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
open ZInQ.Contrib.OneProof.Ms7Mx.SPW.A3i
open ZInQ.Contrib.OneProof.Ms7Mx.SPW (MovingData stX)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-! ### The moving scalar in `A_s` -/

theorem isNilpotent_two_A (s : ℕ) : IsNilpotent (2 : Acoef s) := by
  refine ⟨s, ?_⟩
  have h : ((2 ^ s : ℕ) : ZMod (2 ^ s)) = 0 := ZMod.natCast_self _
  have h' := congrArg (algebraMap (ZMod (2 ^ s)) (Acoef s)) h
  rw [map_natCast, map_zero] at h'
  exact_mod_cast h'

theorem isNilpotent_tA (s : ℕ) : IsNilpotent (tA s) :=
  ⟨s, by rw [tA, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _⟩

/-- `(ε (1 + t)^e)^{-1} = ε^{-1} (1 + t g)` with `g` a unit, for `e` odd. -/
theorem moving_scalar (s' : ℕ) (ε : ℤˣ) (e : Multiplicative (ZMod (2 ^ (2 * (s' + 1)))))
    (he : Odd (Multiplicative.toAdd e).val) :
    ∃ g : Acoef (s' + 1), IsUnit g ∧
      (((intUnitsTo (Acoef (s' + 1)) ε * expU (s' + 1) e)⁻¹ : (Acoef (s' + 1))ˣ) :
        Acoef (s' + 1)) = (((ε⁻¹ : ℤˣ) : ℤ) : Acoef (s' + 1)) * (1 + tA (s' + 1) * g) := by
  obtain ⟨g, hg, hW⟩ := one_add_pow_sub_one (tA (s' + 1)) (isNilpotent_two_A _) (isNilpotent_tA _) he
  have hWc : ((expU (s' + 1) e : (Acoef (s' + 1))ˣ) : Acoef (s' + 1)) - 1 = tA (s' + 1) * g := by
    change (((onePlusT (s' + 1) ^ (Multiplicative.toAdd e).val : (Acoef (s' + 1))ˣ)) :
      Acoef (s' + 1)) - 1 = _
    rw [Units.val_pow_eq_pow_val, onePlusT_coe, hW]
  obtain ⟨g', hg', hinv⟩ := inv_sub_one_of (tA (s' + 1)) (expU (s' + 1) e) hg hWc
  refine ⟨g', hg', ?_⟩
  have h2 : (((expU (s' + 1) e)⁻¹ : (Acoef (s' + 1))ˣ) : Acoef (s' + 1)) =
      1 + tA (s' + 1) * g' := by
    rw [← hinv]; ring
  rw [mul_inv_rev, Units.val_mul, h2, mul_comm, ← map_inv]
  simp [intUnitsTo]

/-- `c − 1 ≡ t u (mod 2)` for the moving scalar. -/
theorem moving_scalar_mod_two (s' : ℕ) (ε : ℤˣ) (e : Multiplicative (ZMod (2 ^ (2 * (s' + 1)))))
    (he : Odd (Multiplicative.toAdd e).val) :
    ∃ u : (Acoef (s' + 1))ˣ,
      (((intUnitsTo (Acoef (s' + 1)) ε * expU (s' + 1) e)⁻¹ : (Acoef (s' + 1))ˣ) :
        Acoef (s' + 1)) - 1 - tA (s' + 1) * ↑u ∈ Ideal.span {(2 : Acoef (s' + 1))} := by
  obtain ⟨g, hg, hc⟩ := moving_scalar s' ε e he
  rw [hc]
  rcases Int.units_eq_one_or ε⁻¹ with h | h
  · refine ⟨hg.unit, ?_⟩
    rw [h, IsUnit.unit_spec]
    convert Ideal.zero_mem _ using 1
    push_cast; ring
  · refine ⟨hg.neg.unit, ?_⟩
    rw [h, IsUnit.unit_spec, Ideal.mem_span_singleton]
    exact ⟨-1, by push_cast; ring⟩

/-! ### `χ_h` on inertia where `√h` is unramified -/

/-- **`χ_h(σ) = 1` for `σ` in inertia at `v`**, when `√h` already lies in `K_{S''}` with
`v ∉ S'' ⊆ S₀`. -/
theorem quadChar_eq_one_of_unram {K : Type} [Field K] [NumberField K]
    {S₀ S'' : Set (HeightOneSpectrum (𝓞 K))} (hS : S'' ⊆ S₀) {h : K} (sh : KS K S₀)
    (hs : sh ^ 2 = algebraMap K (KS K S₀) h) (hs0 : sh ≠ 0) (s'' : KS K S'')
    (hs'' : s'' ^ 2 = algebraMap K (KS K S'') h) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S'')
    (σ : Gloc K v) (hσ : σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion K)) :
    quadChar sh hs hs0 (locMap K S₀ v σ) = 1 := by
  obtain ⟨τ, hτ⟩ := ZInQ.Contrib.CloudB3RC53.RankCounts.resAbs_surjective K S₀ (locMap K S₀ v σ)
  have h1 : inflMap K hS (locMap K S₀ v σ) = 1 :=
    ZInQ.Contrib.RC53Assist.StrictSymmFull.LocalContractions.inflated_character_inertia_one hS
      (MonoidHom.id _) v hv σ hσ
  have h2 : τ (s'' : AlgebraicClosure K) = s'' := by
    have := ZInQ.Contrib.CloudB3E2.NormCochain.inflMap_apply_of_resAbs hS (locMap K S₀ v σ) τ hτ s''
    rw [h1] at this
    rw [← this, galS_one]
  have h3 : (sh : AlgebraicClosure K) ^ 2 = (s'' : AlgebraicClosure K) ^ 2 := by
    have a := congrArg (fun z : KS K S₀ => (z : AlgebraicClosure K)) hs
    have b := congrArg (fun z : KS K S'' => (z : AlgebraicClosure K)) hs''
    simp only [IntermediateField.coe_pow] at a b
    rw [a, b, ← IntermediateField.algebraMap_apply, ← IntermediateField.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have h4 : τ (sh : AlgebraicClosure K) = sh := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with e | e
    · rw [e, h2]
    · rw [e, map_neg, h2]
  have h5 : galS K S₀ (locMap K S₀ v σ) sh = sh := by
    apply Subtype.ext
    have := ZInQ.Contrib.CloudB3E2.NormCochain.inflMap_apply_of_resAbs (subset_refl S₀)
      (locMap K S₀ v σ) τ hτ sh
    rw [ZInQ.Manuscript.RC.Wiring.StageSupport.inflMap_refl_apply] at this
    rw [this, h4]
  have h6 := quadChar_spec sh hs hs0 (locMap K S₀ v σ)
  rw [h5] at h6
  rcases Int.units_eq_one_or (quadChar sh hs hs0 (locMap K S₀ v σ)) with e | e
  · exact e
  · exfalso
    rw [e, Units.val_neg, Units.val_one, neg_one_zsmul] at h6
    exact neg_ne_self_of_ne_zero sh hs0 h6.symm

/-! ### The moving datum -/

section MovingDatum

open TauCeti ValuativeRel

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)
  {s' : ℕ} {v : Places C.K (N.S₀ (s' + 1))}

omit [(Ecurve ℓ).IsElliptic] in
/-- `χ_{h_x}` is trivial on the wild group `P` of an Iwasawa triple at `v ∤ 2`. -/
theorem quadChar_proP_one {φ σ : Gloc C.K v.1} {P : Subgroup (Gloc C.K v.1)}
    (hT : IsIwasawaTriple C.K v.1 φ σ P) (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal) :
    ∀ g ∈ P, quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1))
      (locMap C.K (N.S₀ (s' + 1)) v.1 g) = 1 :=
  map_eq_one_of_proP ((quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1))).comp
      (locMap C.K (N.S₀ (s' + 1)) v.1).toMonoidHom)
    ((IsOpenKer.isOpen_ker (α := quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1)))).preimage
      (locMap C.K (N.S₀ (s' + 1)) v.1).continuous)
    hT.proP (coprime_ringChar_two_pow h2 1) (fun h => by rw [pow_one]; exact Int.units_sq h)

omit [(Ecurve ℓ).IsElliptic] in
/-- The moving exponent is trivial on the wild group `P` of an Iwasawa triple at `v ∤ 2`. -/
theorem xi_proP_one {φ σ : Gloc C.K v.1} {P : Subgroup (Gloc C.K v.1)}
    (hT : IsIwasawaTriple C.K v.1 φ σ P) (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal) :
    ∀ g ∈ P, N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 g) = 1 :=
  map_eq_one_of_proP ((N.ξ (s' + 1)).comp (locMap C.K (N.S₀ (s' + 1)) v.1).toMonoidHom)
    (((Ψ.ψ_open (s' + 1)).preimage (inflMap C.K (N.hSr (s' + 1))).continuous).preimage
      (locMap C.K (N.S₀ (s' + 1)) v.1).continuous)
    hT.proP (coprime_ringChar_two_pow h2 (2 * (s' + 1))) (fun h => by
      rw [← ofAdd_toAdd h, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero])

/-- The wild group acts trivially on the dual module at a place where `E[2^∞]` is unramified. -/
theorem proP_trivial {φ σ : Gloc C.K v.1} {P : Subgroup (Gloc C.K v.1)}
    (hT : IsIwasawaTriple C.K v.1 φ σ P) (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal)
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} [HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)]
    (hvS' : v.1 ∉ S') (g : Gloc C.K v.1) (hg : g ∈ P)
    (m : ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1))) : g • m = m := by
  rw [famMD_smul_of_fixT N g (inertia_fixes_torsS N hvS' g (hT.le_inertia hg)) m]
  have hα : (alphaD N (s' + 1) (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 g) : Acoef (s' + 1)) =
      1 := by
    rw [alphaD_eq, quadChar_proP_one N hT h2 g hg, xi_proP_one N hT h2 g hg, map_one, map_one,
      one_mul, inv_one, Units.val_one]
  rw [hα, map_one, one_smul]

/-- The moving scalar `c = α^{-1}(σ)` in the stage ring. -/
abbrev movC (σ : Gloc C.K v.1) : StageRing (s' + 1) :=
  (stageEquiv (s' + 1)).symm
    (alphaD N (s' + 1) (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 σ) : Acoef (s' + 1))

omit [(Ecurve ℓ).IsElliptic] in
theorem movC_mod_two (σ : Gloc C.K v.1)
    (hodd : Odd (Multiplicative.toAdd (N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 σ))).val) :
    ∃ u : (Acoef (s' + 1))ˣ, stageEquiv (s' + 1) (movC N σ) - 1 - tA (s' + 1) * ↑u ∈
      Ideal.span {(2 : Acoef (s' + 1))} := by
  rw [movC, RingEquiv.apply_symm_apply, alphaD_eq]
  exact moving_scalar_mod_two s' _ _ hodd

/-- The unit in `c − 1 ≡ t u (mod 2)`. -/
noncomputable def movU (σ : Gloc C.K v.1)
    (hodd : Odd (Multiplicative.toAdd (N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 σ))).val) :
    (StageRing (s' + 1))ˣ :=
  Units.map (stageEquiv (s' + 1)).symm.toMonoidHom (Classical.choose (movC_mod_two N σ hodd))

omit [(Ecurve ℓ).IsElliptic] in
theorem movC_hc1 (σ : Gloc C.K v.1)
    (hodd : Odd (Multiplicative.toAdd (N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 σ))).val) :
    movC N σ - 1 - stX (s' + 1) * ↑(movU N σ hodd) ∈ Ideal.span {(2 : StageRing (s' + 1))} := by
  apply mem_two_of_stageEquiv
  have hu : stageEquiv (s' + 1) ((stageEquiv (s' + 1)).symm.toMonoidHom
      ((Classical.choose (movC_mod_two N σ hodd) : (Acoef (s' + 1))ˣ) : Acoef (s' + 1))) =
        ((Classical.choose (movC_mod_two N σ hodd) : (Acoef (s' + 1))ˣ) : Acoef (s' + 1)) :=
    RingEquiv.apply_symm_apply _ _
  simp only [movU, map_sub, map_one, map_mul, stageEquiv_stX, Units.coe_map]
  rw [hu]
  exact Classical.choose_spec (movC_mod_two N σ hodd)

omit [(Ecurve ℓ).IsElliptic] in
/-- `Σ_{i<q} c^i` is a unit for `q` odd. -/
theorem movC_geom_unit (σ : Gloc C.K v.1)
    (hodd : Odd (Multiplicative.toAdd (N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 σ))).val)
    {q : ℕ} (hq : Odd q) : IsUnit (∑ i ∈ Finset.range q, movC N σ ^ i) := by
  obtain ⟨u, hu⟩ := movC_mod_two N σ hodd
  rw [← isUnit_map_iff (stageEquiv (s' + 1)), map_sum]
  simp only [map_pow]
  apply geom_unit (tA (s' + 1)) (isNilpotent_two_A _) (isNilpotent_tA _) _ hq
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hu
  rw [Ideal.mem_span_pair]
  exact ⟨k, ↑u, by linear_combination (-1 : Acoef (s' + 1)) * hk⟩

/-- **a3-i's `MovingData` at a moving place.** Inputs: an Iwasawa triple `(φ, σ, P)` at `v ∤ 2`;
`ψ_s(σ)` odd (M2, `psi_odd_moving`); full `2`-power torsion over a support `S' ∌ v`. -/
noncomputable def movingData {φ σ : Gloc C.K v.1} {P : Subgroup (Gloc C.K v.1)}
    (hT : IsIwasawaTriple C.K v.1 φ σ P) (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal)
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} [HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)]
    (hvS' : v.1 ∉ S')
    (hodd : Odd (Multiplicative.toAdd (N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 σ))).val) :
    MovingData N s' v where
  φ := φ
  σ := σ
  I := TauCeti.inertiaSubgroup (v.1.adicCompletion C.K)
  P := P
  q := Nat.card 𝓀[v.1.adicCompletion C.K]
  hgen := iwasawa_closure_frob_sup_inertia hT
  hPI := hT.le_inertia
  hI := iwasawa_inertia_le_closure hT
  hrel := (iwasawa_rel_odd hT h2).1
  hP := iwasawa_ev1_eq_zero_on_wild hT h2 (fun g hg m => proP_trivial N hT h2 hvS' g hg m) (s' + 1)
    (famMD_two_pow N (s' + 1) v)
  c := movC N σ
  hc := famMD_smul_of_fixT N σ (inertia_fixes_torsS N hvS' σ hT.mem_inertia)
  w := ∑ i ∈ Finset.range (Nat.card 𝓀[v.1.adicCompletion C.K]), movC N σ ^ i
  hw := movC_geom_unit N σ hodd (iwasawa_rel_odd hT h2).2
  hcq := (mul_geom_sum _ _).symm
  u := movU N σ hodd
  hc1 := movC_hc1 N σ hodd

/-- `X ↦ t` under the stage map. -/
theorem stageMap_X (s : ℕ) : stageMap s PowerSeries.X = tA s := by
  rw [← ZInQ.Manuscript.RC.Limits.stageEquiv_mk]
  exact stageEquiv_stX s

omit [(Ecurve ℓ).IsElliptic] in
/-- **MovingDataP: `c − 1 = mk (X · w)` exactly, with `w ∈ Λ` a unit**, when `χ_{h_x}(σ) = 1`
(`c = (1 + t)^{-ψ_s(σ)}`, `ψ_s(σ)` odd). -/
theorem movingData_hcX (σ : Gloc C.K v.1)
    (hodd : Odd (Multiplicative.toAdd (N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 σ))).val)
    (hχ : quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1))
      (locMap C.K (N.S₀ (s' + 1)) v.1 σ) = 1) :
    ∃ w : Lambda, IsUnit w ∧
      movC N σ - 1 = Ideal.Quotient.mk (stageIdeal (s' + 1)) (PowerSeries.X * w) := by
  have hW : IsUnit ((1 + PowerSeries.X : Lambda) ^
      (Multiplicative.toAdd (N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 σ))).val) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_pow, map_add, map_one,
      PowerSeries.constantCoeff_X, add_zero, one_pow]
    exact isUnit_one
  have hG : IsUnit (∑ i ∈ Finset.range
      (Multiplicative.toAdd (N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 σ))).val,
        (1 + PowerSeries.X : Lambda) ^ i) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sum]
    simp only [map_pow, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ZInQ.Manuscript.RC.Wiring.isUnit_natCast_zTwo hodd
  have hWG : ((hW.unit : Lambdaˣ) : Lambda) - 1 = PowerSeries.X * ∑ i ∈ Finset.range
      (Multiplicative.toAdd (N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 σ))).val,
        (1 + PowerSeries.X : Lambda) ^ i := by
    rw [IsUnit.unit_spec, ← mul_geom_sum, add_sub_cancel_left]
  obtain ⟨g', hg', hinv⟩ := inv_sub_one_of PowerSeries.X hW.unit hG hWG
  refine ⟨g', hg', ?_⟩
  rw [← hinv, map_sub, map_one]
  congr 1
  apply (stageEquiv (s' + 1)).injective
  have hE : Units.map (stageMap (s' + 1)).toMonoidHom hW.unit =
      expU (s' + 1) (N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 σ)) := by
    ext
    rw [Units.coe_map, IsUnit.unit_spec]
    change stageMap (s' + 1) ((1 + PowerSeries.X) ^ _) =
      ((onePlusT (s' + 1) ^ _ : (Acoef (s' + 1))ˣ) : Acoef (s' + 1))
    rw [map_pow, map_add, map_one, Units.val_pow_eq_pow_val, onePlusT_coe, stageMap_X]
  rw [movC, RingEquiv.apply_symm_apply, ZInQ.Manuscript.RC.Limits.stageEquiv_mk, alphaD_eq, hχ,
    map_one, one_mul, ← hE, ← map_inv, Units.coe_map]
  rfl

end MovingDatum

end ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

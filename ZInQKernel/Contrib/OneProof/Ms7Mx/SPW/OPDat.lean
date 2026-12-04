import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPActive

/-!
# S2-OP: a3-i's `ActiveData` at an active place, and ActiveDataP

Manuscript `diophantine_zq.tex`, tex 3729–3735: at an active place `v` (above `q ∈ Q` with
`λ_q(x) = 1`), for an Iwasawa triple `(φ, σ, P)`, `σ` acts on `M(α^{-1})` by `−1`
(`χ_{h_x}(σ) = −1`, `ψ_s` unramified, inertia trivial on `E[2^s]`), cocycles vanish on `P`, and
`B' = (t − 1) − φ` is an adjugate of `φ − 1` with constant `β = det(c ρ_E(φ) − 1) ≡ X² · unit
(mod 2)` (`ρ_E(φ) ≡ 1 (mod 2)`, `c = α^{-1}(φ) = ±(1 + t)^{∓1}`).

* `onePlusT_one_mod_two`: `1 + α^{-1}(φ) ≡ X · unit (mod 2)` when `ψ_s(φ) = ±1`;
* **`activeData`**: the datum, frame-independent in its inputs (an Iwasawa triple, the signs, a
  support with full `2`-power torsion avoiding `v`, `v ∉ Sr(s)`);
* **`activeData_σ`** (ActiveDataP): `σ` acts by `−1`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (stageEquiv stageIdeal)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Local (IsIwasawaTriple)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms7Mx.SPW.A3i
open ZInQ.Contrib.OneProof.Ms7Mx.SPW (ActiveData stX)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- The class of `X` in `A_s`. -/
abbrev tA (s : ℕ) : Acoef s := Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ s}) Polynomial.X

theorem onePlusT_coe (s : ℕ) : ((onePlusT s : (Acoef s)ˣ) : Acoef s) = 1 + tA s := rfl

/-- `expU` at the generator. -/
theorem expU_ofAdd_one (s' : ℕ) : expU (s' + 1) (Multiplicative.ofAdd 1) = onePlusT (s' + 1) := by
  have : Fact (1 < 2 ^ (2 * (s' + 1))) := ⟨Nat.one_lt_two_pow (by omega)⟩
  change onePlusT (s' + 1) ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod _))).val = _
  rw [toAdd_ofAdd, ZMod.val_one, pow_one]

/-- `1 + c ≡ X · u₀ (mod 2)` for `c = (ε · (1 + t)^{±1})^{-1}`. -/
theorem one_add_alpha_mod_two (s' : ℕ) (ε : ℤˣ) (e : Multiplicative (ZMod (2 ^ (2 * (s' + 1)))))
    (he : e = Multiplicative.ofAdd 1 ∨ e = Multiplicative.ofAdd (-1)) :
    ∃ u₀ : (Acoef (s' + 1))ˣ,
      1 + (((intUnitsTo (Acoef (s' + 1)) ε * expU (s' + 1) e)⁻¹ : (Acoef (s' + 1))ˣ) :
        Acoef (s' + 1)) - tA (s' + 1) * ↑u₀ ∈ Ideal.span {(2 : Acoef (s' + 1))} := by
  rcases he with rfl | rfl
  · refine ⟨(onePlusT (s' + 1))⁻¹, ?_⟩
    rw [expU_ofAdd_one, mul_inv_rev, Units.val_mul, ← map_inv, mul_comm]
    exact one_add_mod_two_neg (tA (s' + 1)) (onePlusT (s' + 1)) (onePlusT_coe _) ε⁻¹
  · refine ⟨1, ?_⟩
    rw [ofAdd_neg, map_inv, expU_ofAdd_one, mul_inv_rev, inv_inv,
      Units.val_mul, ← map_inv, mul_comm, onePlusT_coe, Units.val_one]
    exact one_add_mod_two_pos (tA (s' + 1)) ε⁻¹

/-! ### The active datum -/

section ActiveDatum

open TauCeti ValuativeRel

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)
  {s' : ℕ} {v : Places C.K (N.S₀ (s' + 1))}

/-- `φ` acting on the dual module, as a stage-linear map. -/
abbrev actF (φ : Gloc C.K v.1) :
    ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1)) →ₗ[StageRing (s' + 1)]
      ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1)) :=
  DistribSMul.toLinearMap (StageRing (s' + 1)) _ φ

/-- The image of `φ` in `G_{K,S₀}` acting on `famMD` (definitionally). -/
abbrev gφ (φ : Gloc C.K v.1) : GKS C.K (N.S₀ (s' + 1)) :=
  inflMap C.K (Set.Subset.refl _) (locMap C.K (N.S₀ (s' + 1)) v.1 φ)

/-- The trace scalar `t = α^{-1}(φ) a`. -/
abbrev actT (φ : Gloc C.K v.1) : StageRing (s' + 1) :=
  (stageEquiv (s' + 1)).symm ((alphaD N (s' + 1) (s' + 1) (gφ N φ) : Acoef (s' + 1)) *
    (chA (torsE N s') (torsAct N (gφ N φ)) : Acoef (s' + 1)))

/-- The norm scalar `n = α^{-1}(φ)² d`. -/
abbrev actN (φ : Gloc C.K v.1) : StageRing (s' + 1) :=
  (stageEquiv (s' + 1)).symm ((alphaD N (s' + 1) (s' + 1) (gφ N φ) : Acoef (s' + 1)) ^ 2 *
    (chD (torsE N s') (torsAct N (gφ N φ)) : Acoef (s' + 1)))

theorem actF_charpoly (φ : Gloc C.K v.1)
    (m : ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1))) :
    actF N φ (actF N φ m) - actT N φ • actF N φ m + actN N φ • m = 0 :=
  famMD_charpoly N φ m

/-- The unit `u₀` with `1 + α^{-1}(φ) ≡ X u₀ (mod 2)`. -/
noncomputable def actU₀ (φ : Gloc C.K v.1)
    (hξφ : N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd 1 ∨
      N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd (-1)) :
    (Acoef (s' + 1))ˣ :=
  Classical.choose (one_add_alpha_mod_two s'
    (quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1)) (locMap C.K (N.S₀ (s' + 1)) v.1 φ))
    _ hξφ)

omit [(Ecurve ℓ).IsElliptic] in
theorem actU₀_spec (φ : Gloc C.K v.1)
    (hξφ : N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd 1 ∨
      N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd (-1)) :
    1 + (alphaD N (s' + 1) (s' + 1) (gφ N φ) : Acoef (s' + 1)) - tA (s' + 1) * ↑(actU₀ N φ hξφ) ∈
      Ideal.span {(2 : Acoef (s' + 1))} := by
  rw [gφ, locMap_compat, alphaD_eq]
  exact Classical.choose_spec (one_add_alpha_mod_two s'
    (quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1)) (locMap C.K (N.S₀ (s' + 1)) v.1 φ))
    _ hξφ)

/-- **`β ≡ X² u₀² (mod 2)`** for `β = 1 − t + n`. -/
theorem act_beta_mod_two (φ : Gloc C.K v.1)
    (hξφ : N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd 1 ∨
      N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd (-1)) :
    1 - actT N φ + actN N φ - stX (s' + 1) ^ 2 *
      ↑(Units.map (stageEquiv (s' + 1)).symm.toMonoidHom (actU₀ N φ hξφ ^ 2)) ∈
        Ideal.span {(2 : StageRing (s' + 1))} := by
  apply mem_two_of_stageEquiv
  have hpar := charpoly_two_parity (N := 2 ^ (s' + 1)) (dvd_pow_self 2 (by omega)) (torsE N s')
    (torsAct N (gφ N φ)) (torsS_smul_sub_two ℓ s'
      (HasFullTwoTorsion.full (K := C.K) (S := N.S₀ (s' + 1)) (W := (Ecurve ℓ).baseChange C.K)
        (s' + 1)) (gφ N φ))
  have h := beta_mod_two (alphaD N (s' + 1) (s' + 1) (gφ N φ) : Acoef (s' + 1)) (tA (s' + 1))
    (actU₀ N φ hξφ : Acoef (s' + 1)) _ _ hpar.1 hpar.2 (actU₀_spec N φ hξφ)
  convert h using 1
  simp only [actT, actN, map_sub, map_add, map_one, map_mul, map_pow, RingEquiv.apply_symm_apply,
    stageEquiv_stX, Units.coe_map, Units.val_pow_eq_pow_val]
  have hu : stageEquiv (s' + 1) ((stageEquiv (s' + 1)).symm.toMonoidHom
      (actU₀ N φ hξφ : Acoef (s' + 1))) = (actU₀ N φ hξφ : Acoef (s' + 1)) :=
    RingEquiv.apply_symm_apply _ _
  rw [hu]

/-- **ActiveDataP: `σ` acts by `−1`** on the dual module at an active place, when
`χ_{h_x}(σ) = −1`, `σ` is in inertia, `v ∉ Sr(s)` and `E[2^∞]` is unramified at `v`. -/
theorem active_sigma_neg {σ : Gloc C.K v.1}
    (hσI : σ ∈ TauCeti.inertiaSubgroup (v.1.adicCompletion C.K))
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} [HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)]
    (hvS' : v.1 ∉ S') (hvSr : v.1 ∉ Ψ.Sr (s' + 1))
    (hχσ : quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1))
      (locMap C.K (N.S₀ (s' + 1)) v.1 σ) = -1)
    (m : ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1))) :
    σ • m = -m := by
  rw [famMD_smul_of_fixT N σ (inertia_fixes_torsS N hvS' σ hσI) m]
  have hα : (alphaD N (s' + 1) (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 σ) : Acoef (s' + 1)) =
      -1 := by
    rw [alphaD_eq, hχσ, xi_inertia_one N hvSr σ hσI, map_one, mul_one, intUnitsTo,
      Units.coe_map_inv]
    simp
  rw [hα, map_neg, map_one, neg_one_smul]

/-- An inertia element with `χ_{h_x}(g) = 1` acts trivially at a place outside `Sr(s)` where
`E[2^∞]` is unramified. -/
theorem inertia_trivial_of_chi {g : Gloc C.K v.1}
    (hgI : g ∈ TauCeti.inertiaSubgroup (v.1.adicCompletion C.K))
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} [HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)]
    (hvS' : v.1 ∉ S') (hvSr : v.1 ∉ Ψ.Sr (s' + 1))
    (hχ : quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1))
      (locMap C.K (N.S₀ (s' + 1)) v.1 g) = 1)
    (m : ResMod (locMap C.K (N.S₀ (s' + 1)) v.1) (famMD N (s' + 1) (s' + 1))) :
    g • m = m := by
  rw [famMD_smul_of_fixT N g (inertia_fixes_torsS N hvS' g hgI) m]
  have hα : (alphaD N (s' + 1) (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 g) : Acoef (s' + 1)) =
      1 := by
    rw [alphaD_eq, hχ, xi_inertia_one N hvSr g hgI, map_one, map_one, one_mul, inv_one,
      Units.val_one]
  rw [hα, map_one, one_smul]

/-- **a3-i's `ActiveData` at an active place.** Inputs: an Iwasawa triple `(φ, σ, P)` at `v ∤ 2`;
`χ_{h_x}(σ) = −1` (M1 route) and `χ_{h_x} = 1` on `P`; `ψ_s(φ) = ±1` (orientation); full
`2`-power torsion over a support `S' ∌ v`; `v ∉ Sr(s)`. -/
noncomputable def activeData {φ σ : Gloc C.K v.1} {P : Subgroup (Gloc C.K v.1)}
    (hT : IsIwasawaTriple C.K v.1 φ σ P) (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal)
    {S' : Set (HeightOneSpectrum (𝓞 C.K))} [HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)]
    (hvS' : v.1 ∉ S') (hvSr : v.1 ∉ Ψ.Sr (s' + 1))
    (hχσ : quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1))
      (locMap C.K (N.S₀ (s' + 1)) v.1 σ) = -1)
    (hχP : ∀ g ∈ P, quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1))
      (locMap C.K (N.S₀ (s' + 1)) v.1 g) = 1)
    (hξφ : N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd 1 ∨
      N.ξ (s' + 1) (locMap C.K (N.S₀ (s' + 1)) v.1 φ) = Multiplicative.ofAdd (-1)) :
    ActiveData N s' v where
  φ := φ
  σ := σ
  I := TauCeti.inertiaSubgroup (v.1.adicCompletion C.K)
  P := P
  q := Nat.card 𝓀[v.1.adicCompletion C.K]
  hq := (iwasawa_rel_odd hT h2).2
  hgen := iwasawa_closure_frob_sup_inertia hT
  hPI := hT.le_inertia
  hI := iwasawa_inertia_le_closure hT
  hrel := (iwasawa_rel_odd hT h2).1
  hσ := active_sigma_neg N hT.mem_inertia hvS' hvSr hχσ
  hP := iwasawa_ev1_eq_zero_on_wild hT h2
    (fun g hg m => inertia_trivial_of_chi N (hT.le_inertia hg) hvS' hvSr (hχP g hg) m) (s' + 1)
    (famMD_two_pow N (s' + 1) v)
  B' := adj (actF N φ) (actT N φ)
  β := 1 - actT N φ + actN N φ
  hB1 := adj_spec_left (actF N φ) (actT N φ) (actN N φ) (actF_charpoly N φ)
  hB2 := adj_spec_right (actF N φ) (actT N φ) (actN N φ) (actF_charpoly N φ)
  u := Units.map (stageEquiv (s' + 1)).symm.toMonoidHom (actU₀ N φ hξφ ^ 2)
  hβ := act_beta_mod_two N φ hξφ

end ActiveDatum

end ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

import ZInQKernel.Contrib.OneProof.Ms7Mx.CarayolE.Rep
import ZInQKernel.Contrib.OneProof.Ms7E15.Frob
import ZInQKernel.Contrib.OneProof.Ms7E14.CarayolGeom
import ZInQKernel.OneProof.H.TailT
import ZInQKernel.Contrib.OneProof.DSThm965Weak

/-!
# The inertia-determinant clause for the DDT representation

For the representation `rhoL` of `CarayolE.Rep` (Darmon–Diamond–Taylor Thm 3.1, pulled back to
`GL₂(K_{f,λ})`) this file proves `BridgeB.InertiaDetClause`: for `p ≠ ℓ`, every place `v ∣ p` and
every `σ` in the inertia group at `v`, `det ρ_λ(σ) = χ(cyc_N(σ))`.

Route (DDT (a) only):
* `chi_mem`: the character values `χ(u)` lie in `K_f` (Dirichlet's theorem on primes in progressions
  and `BridgeA.chiF`, which gives `χ(p) ∈ K_f` for primes `p ∤ N`);
* `cycN N : G_ℚ →* (ZMod N)ˣ`, the mod-`N` cyclotomic character of `ℚ̄`; it is locally constant;
* `det_ddtRep`: `det ρ(g) = ε_ℓ(g) · χ(cyc_N(g))` for every `g ∈ G_ℚ`, where `ε_ℓ` is the
  `ℓ`-adic cyclotomic character (`HodgeSplit.G0Galois.cycQ`). Both sides are continuous and agree on
  every arithmetic Frobenius at a prime `p ∤ Nℓ` (DDT (a): `det = p·ψ(p)`), so they agree on `G_ℚ`
  (Chebotarev density, `Ms7E15.eq_univ_of_closed_frob`);
* on inertia at `p ≠ ℓ` the factor `ε_ℓ` is trivial (`DS965Weak.cycQ_inertia`).

`carayolThmAJointDet_of_ddt_of_ramLine` assembles `BridgeB.CarayolThmAJointDet` for `rhoL` from the
three clauses, the ram-line clause being its one remaining hypothesis.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CarayolE

open PkgI4 IsDedekindDomain NumberField Polynomial
open ZInQ.Contrib.OneProof.Ms7Mx.E25
open ZInQ.Manuscript.PoleS12.HRankTwist.Local (DDTThm31ae)
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA (chiF natCast_mul_chiF)

attribute [local instance] algL finiteDimensional_adicCompletion

/-! ## The mod-`N` cyclotomic character of `ℚ̄` -/

section Cyc

theorem natCard_rootsOfUnity_qbar (n : ℕ) [NeZero n] : Nat.card (rootsOfUnity n Qbar) = n :=
  HasEnoughRootsOfUnity.natCard_rootsOfUnity Qbar n

/-- The mod-`n` cyclotomic character `G_ℚ → (ℤ/n)ˣ`. -/
def cycN (n : ℕ) [NeZero n] : GQ →* (ZMod n)ˣ :=
  (modularCyclotomicCharacter Qbar (natCard_rootsOfUnity_qbar n)).comp
    (MulSemiringAction.toRingAut GQ Qbar)

theorem apply_eq_pow_cycN (n : ℕ) [NeZero n] (g : GQ) {ζ : Qbar} (hζ : ζ ^ n = 1) :
    g ζ = ζ ^ (((cycN n g : (ZMod n)ˣ) : ZMod n)).val := by
  have hu : IsUnit ζ := IsUnit.of_pow_eq_one hζ (NeZero.ne n)
  have ht : hu.unit ∈ rootsOfUnity n Qbar := by
    rw [mem_rootsOfUnity]
    exact Units.ext (by simpa using hζ)
  exact modularCyclotomicCharacter.spec Qbar (natCard_rootsOfUnity_qbar n)
    (MulSemiringAction.toRingAut GQ Qbar g) ht

theorem cycN_eq_of_apply_eq (n : ℕ) [NeZero n] {ζ : Qbar} (hζ : IsPrimitiveRoot ζ n)
    {g g' : GQ} (h : g ζ = g' ζ) : cycN n g = cycN n g' := by
  have h1 := apply_eq_pow_cycN n g hζ.pow_eq_one
  have h2 := apply_eq_pow_cycN n g' hζ.pow_eq_one
  have hval := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h1.symm.trans (h.trans h2))
  exact Units.ext (ZMod.val_injective n hval)

theorem isLocallyConstant_cycN (n : ℕ) [NeZero n] : IsLocallyConstant (cycN n) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar n
  have hint : IsIntegral ℚ ζ := Algebra.IsIntegral.isIntegral ζ
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hint
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨(fun h : GQ => g⁻¹ * h) ⁻¹' ((IntermediateField.adjoin ℚ {ζ}).fixingSubgroup : Set GQ),
    (IntermediateField.fixingSubgroup_isOpen _).preimage (continuous_const.mul continuous_id),
    ?_, ?_⟩
  · show g⁻¹ * g ∈ (IntermediateField.adjoin ℚ {ζ}).fixingSubgroup
    rw [inv_mul_cancel]
    exact one_mem _
  · intro h hh
    apply cycN_eq_of_apply_eq n hζ
    have hfix : (g⁻¹ * h) ζ = ζ :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh ζ
        (IntermediateField.mem_adjoin_simple_self ℚ ζ)
    rw [AlgEquiv.mul_apply] at hfix
    have := congrArg g hfix
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this

/-- At an arithmetic Frobenius over `p ∤ n`, `cyc_n = p`. -/
theorem cycN_frob (n : ℕ) [NeZero n] {τ : GQ} {v : ValuationSubring Qbar} {p : ℕ} (hp : p.Prime)
    (hpn : ¬ p ∣ n) (hv : PkgI4.LiesOver v p) (hτ : PkgI4.IsArithFrob τ v p) :
    ((cycN n τ : (ZMod n)ˣ) : ZMod n) = p :=
  ZInQ.Contrib.HodgeSplit.modCyc_arithFrob hp hpn hv hτ

end Cyc

/-! ## Character values in `K_f` -/

section Chi

variable {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)

/-- `χ(p) = chiF f p` in `ℂ` for primes `p ∤ N`. -/
theorem coe_chiF {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) :
    ((chiF f p : DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) : ℂ) =
      ((f.χ (ZMod.unitOfCoprime p hpN) : ℂˣ) : ℂ) := by
  have h := natCast_mul_chiF f hp hpN
  have hq0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine mul_left_cancel₀ hq0 ?_
  rw [← h]
  norm_cast

/-- **Character values lie in `K_f`.** -/
theorem chi_mem (u : (ZMod N)ˣ) :
    ((f.χ u : ℂˣ) : ℂ) ∈ DSCoeffExt.coeffField (f.toCuspForm : CF N 2) := by
  obtain ⟨q, hqN, hq, hqu⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := N) u.isUnit N
  have hcop : q.Coprime N := (Nat.Prime.coprime_iff_not_dvd hq).2 fun h =>
    absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h) (by omega)
  have hunit : ZMod.unitOfCoprime q hcop = u :=
    Units.ext (by rw [ZMod.coe_unitOfCoprime]; exact hqu)
  rw [← hunit, ← coe_chiF f hq hcop]
  exact (chiF f q).2

/-- `χ(u)` as an element of `K_f`. -/
def chiVal (u : (ZMod N)ˣ) : DSCoeffExt.coeffField (f.toCuspForm : CF N 2) :=
  ⟨_, chi_mem f u⟩

theorem coe_chiVal (u : (ZMod N)ˣ) :
    ((chiVal f u : DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) : ℂ) = ((f.χ u : ℂˣ) : ℂ) :=
  rfl

theorem chiF_eq_chiVal {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) :
    (chiF f p : DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) =
      chiVal f (ZMod.unitOfCoprime p hpN) :=
  Subtype.ext (coe_chiF f hp hpN)

end Chi

/-! ## `det ρ = ε_ℓ · χ(cyc_N)` and the inertia clause -/

section Det

variable {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)
  [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))]
  (ℓ : ℕ) [Fact ℓ.Prime]
  (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))))
  [lam.asIdeal.LiesOver (vQ ℓ).asIdeal]

/-- `u ↦ j(χ(u)) ∈ ℚ̄_ℓ`. -/
def chiL (u : (ZMod N)ˣ) : PadicAlgCl ℓ :=
  embL ℓ lam (algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
    (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) (chiVal f u))

/-- **`det ρ(g) = ε_ℓ(g) · χ(cyc_N(g))` on all of `G_ℚ`.** -/
theorem det_ddtRep (hD : DDTThm31ae) (g : GQ) :
    ((ddtRep f ℓ lam hD).mat g).det =
      ((ZInQ.Contrib.HodgeSplit.G0Galois.cycQ ℓ g : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) *
        chiL f ℓ lam (cycN N g) := by
  have hC : IsClosed {g : GQ | ((ddtRep f ℓ lam hD).mat g).det =
      ((ZInQ.Contrib.HodgeSplit.G0Galois.cycQ ℓ g : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) *
        chiL f ℓ lam (cycN N g)} := by
    refine isClosed_eq ?_ ?_
    · exact (Units.continuous_val.comp (ddtRep f ℓ lam hD).continuous_toHom).matrix_det
    · exact (Units.continuous_val.comp (ZInQ.Contrib.HodgeSplit.continuous_cycQ ℓ)).mul
        ((isLocallyConstant_cycN N).comp (chiL f ℓ lam)).continuous
  refine ZInQ.Contrib.OneProof.Ms7E15.eq_univ_of_closed_frob _ hC ((N * ℓ).primeFactors)
    (fun p v τ hp hpS hv hτ => ?_) g
  have hNℓ : N * ℓ ≠ 0 := mul_ne_zero (NeZero.ne N) (Fact.out : ℓ.Prime).ne_zero
  have hpNℓ : ¬ p ∣ N * ℓ := fun h => hpS (Nat.mem_primeFactors.2 ⟨hp, h, hNℓ⟩)
  have hpN : ¬ p ∣ N := fun h => hpNℓ (dvd_mul_of_dvd_left h ℓ)
  have hpℓ : p ≠ ℓ := fun h => hpNℓ (h ▸ dvd_mul_left p N)
  have hcop : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp).2 hpN
  obtain ⟨-, hfr⟩ := ddtRep_good f ℓ lam hD p hp hpNℓ
  have htd := trace_det_of_charpoly' _ _ _ (hfr v τ hv hτ)
  have hcycQ : ((ZInQ.Contrib.HodgeSplit.G0Galois.cycQ ℓ τ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) =
      (p : PadicAlgCl ℓ) :=
    ZInQ.Contrib.HodgeSplit.cycQ_arithFrob hp hpℓ hv hτ
  have hcyc : cycN N τ = ZMod.unitOfCoprime p hcop :=
    Units.ext ((cycN_frob N hp hpN hv hτ).trans (ZMod.coe_unitOfCoprime p hcop).symm)
  show ((ddtRep f ℓ lam hD).mat τ).det =
    ((ZInQ.Contrib.HodgeSplit.G0Galois.cycQ ℓ τ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) *
      chiL f ℓ lam (cycN N τ)
  rw [htd.2, hcycQ, hcyc, iotaL_beta f ℓ lam hp hcop, chiF_eq_chiVal f hp hcop, map_mul,
    map_natCast, map_mul, map_natCast]
  rfl

/-- On inertia at `p ≠ ℓ`: `det ρ_λ(σ) = χ(cyc_N(σ))`. -/
theorem det_rhoL_of_mem_inertia (hD : DDTThm31ae) {p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ)
    {v : ValuationSubring Qbar} (hv : PkgI4.LiesOver v p)
    {σ : ValuationSubring.decompositionSubgroup ℚ v} (hσ : σ ∈ ValuationSubring.inertiaSubgroup ℚ v) :
    ((rhoL f ℓ lam hD (σ : GQ) : GL (Fin 2) (lam.adicCompletion
      (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))) :
        Matrix (Fin 2) (Fin 2) (lam.adicCompletion
          (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))).det =
      algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
        (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))
          (chiVal f (cycN N (σ : GQ))) := by
  apply embL_injective ℓ lam
  have h1 := det_ddtRep f ℓ lam hD (σ : GQ)
  have h2 : ((ZInQ.Contrib.HodgeSplit.G0Galois.cycQ ℓ (σ : GQ) : (PadicAlgCl ℓ)ˣ) :
      PadicAlgCl ℓ) = 1 :=
    congrArg Units.val (DS965Weak.cycQ_inertia (ℓ := ℓ) hp hpℓ hv hσ)
  rw [embL_det_rhoL, h1, h2, one_mul]
  rfl

/-- **The inertia-determinant clause** `BridgeB.InertiaDetClause` for `rhoL`. -/
theorem inertiaDetClause_rhoL (hD : DDTThm31ae) :
    ZInQ.Manuscript.RC.EvenDensity.BridgeB.InertiaDetClause f ℓ lam (rhoL f ℓ lam hD) := by
  intro p hp hpℓ v hv σ hσ
  exact ⟨chiVal f (cycN N (σ : GQ)), rfl, det_rhoL_of_mem_inertia f ℓ lam hD hp hpℓ hv hσ⟩

end Det

/-! ## Assembly, with the ram-line clause as the remaining hypothesis -/

section Assembly

/-- `BridgeB.CarayolThmAJointDet` from `DDTThm31ae`, given the ram-line clause for `rhoL`. -/
theorem carayolThmAJointDet_of_ddt_of_ramLine (hD : DDTThm31ae)
    (hRL : ∀ (N : ℕ) [NeZero N] (f : HeckeRing.GL2.Newform N 2)
      [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))] (ℓ : ℕ) [Fact ℓ.Prime]
      (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))))
      [lam.asIdeal.LiesOver (vQ ℓ).asIdeal],
      ZInQ.Manuscript.RC.EvenDensity.BridgeB.RamLineClause f ℓ lam (rhoL f ℓ lam hD)) :
    ZInQ.Manuscript.RC.EvenDensity.BridgeB.CarayolThmAJointDet := by
  intro N _ f _ ℓ _ lam hl
  have := liesOver_of_mem ℓ lam hl
  exact ⟨rhoL f ℓ lam hD, continuous_rhoL f ℓ lam hD, detClause_rhoL f ℓ lam hD,
    hRL N f ℓ lam, inertiaDetClause_rhoL f ℓ lam hD⟩

/-- The `carayolE` form (`Ms7E14.CarayolThmAJointDetE`), through `Ms7E14.carayolThmAJointDetE_of_jointDet`. -/
theorem carayolThmAJointDetE_of_ddt_of_ramLine (hD : DDTThm31ae)
    (hRL : ∀ (N : ℕ) [NeZero N] (f : HeckeRing.GL2.Newform N 2)
      [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))] (ℓ : ℕ) [Fact ℓ.Prime]
      (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))))
      [lam.asIdeal.LiesOver (vQ ℓ).asIdeal],
      ZInQ.Manuscript.RC.EvenDensity.BridgeB.RamLineClause f ℓ lam (rhoL f ℓ lam hD)) :
    ZInQ.Contrib.OneProof.Ms7E14.CarayolThmAJointDetE :=
  ZInQ.Contrib.OneProof.Ms7E14.carayolThmAJointDetE_of_jointDet
    (carayolThmAJointDet_of_ddt_of_ramLine hD hRL)

end Assembly

end ZInQ.Contrib.OneProof.Ms7Mx.CarayolE

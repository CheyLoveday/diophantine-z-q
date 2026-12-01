import ZInQKernel.Contrib.OneProof.K16KatoTwistBij
import ZInQKernel.Contrib.OneProof.K16KatoH2Torsion

/-!
# The twist step at the use site: Kato (12.4.2) at `T₂E_ℓ(χ_x)` from the leaf at `κ⁻¹ · ρ`

* `two_mem_span_sub_one`: in a domain, a `2`-power root of unity `η ≠ 1` has `2 ∈ (η − 1)`;
* `katoKappa_eq_one_of_fix`: `κ(σ) = 1` if `σ` fixes every `2`-power root of unity;
* `katoKappa_eq_one_of_inertia`: `κ` is trivial on inertia at every odd prime;
* `katoTwInvRep ρ = κ⁻¹ · ρ`; `katoGlobalTHyp_twInv`: Kato's hypotheses pass from `ρ` to `κ⁻¹ · ρ`
  (finiteness unchanged; continuity by `katoTw_continuous_smul`; unramified outside `S ∪ {2}`);
* **`katoNAProp1242_of_twInv`** (PROVED): `KatoNAProp1242 M T (κ⁻¹ · ρ) → KatoNAProp1242 M T ρ`;
* **`ellConeMj_equiv_of_twInv`** (PROVED): `ellConeMj_equiv` with its leaf hypothesis taken at
  `T′ = (T₂E_ℓ, κ⁻¹ · ρ_{E_ℓ}(χ_x))` instead of `(T₂E_ℓ, ρ_{E_ℓ}(χ_x))`; likewise
  `ellConeMj_free_of_twInv`, `ellConeMj_finite_of_twInv`, `ellConeMj_finrank_of_twInv`.

**The only assumption on `T′`** is the leaf `KatoNAProp1242 M T′`, i.e. Kato's Theorem 12.4 (2)
for `𝐇^q(T′)`. By `KatoNewformRep.ofDS` (`V(g) ≅ ℚ₂ ⊗ T₂E'` with `ρ = κ⁻¹ · ρ_{E'}`, `E'` the
quadratic twist `E_ℓ^{χ_x}`), `T′` is a Galois-stable lattice in `V_{ℚ₂}(g)` for the newform `g`,
so the leaf is used inside Kato's printed scope. All other inputs are proved.

Local instances: `katoNAAlgOfCyc`, `katoNAAlgLamOfCyc` (as in `AppEE9MjFree`), in the last section.
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular

/-- In a domain, a `2`-power root of unity `η ≠ 1` has `2 ∈ (η − 1)`. -/
theorem two_mem_span_sub_one {R : Type*} [CommRing R] [IsDomain R] :
    ∀ (n : ℕ) (η : R), η ^ 2 ^ n = 1 → η ≠ 1 → (2 : R) ∈ Ideal.span {η - 1} := by
  intro n
  induction n with
  | zero =>
    intro η h hne
    rw [pow_zero, pow_one] at h
    exact absurd h hne
  | succ n ih =>
    intro η h hne
    by_cases h2 : η ^ 2 = 1
    · have h3 : (η - 1) * (η + 1) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd (sub_eq_zero.mp h4) hne
      · have : (2 : R) = (η - 1) * (-1) := by linear_combination h4
        rw [this]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · have h5 : (η ^ 2) ^ 2 ^ n = 1 := by rw [← pow_mul, ← pow_succ']; exact h
      have h6 := ih (η ^ 2) h5 h2
      have h7 : Ideal.span {η ^ 2 - 1} ≤ Ideal.span {η - 1} := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        have : η ^ 2 - 1 = (η - 1) * (η + 1) := by ring
        rw [this]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      exact h7 h6

/-- `κ(σ) = 1` if `σ` fixes every `2`-power root of unity. -/
theorem katoKappa_eq_one_of_fix (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (h : ∀ (n : ℕ) (t : katoGTOmega), t ^ 2 ^ n = 1 → σ t = t) : katoKappa σ = 1 := by
  apply Units.ext
  rw [Units.val_one]
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [map_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (ZMod (2 ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  have h1 : 1 < 2 ^ n := Nat.one_lt_two_pow hn.ne'
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot katoGTOmega (2 ^ n)
  have hs := cyclotomicCharacter.spec (L := katoGTOmega) 2 (n := n)
    (MulSemiringAction.toRingAut (katoGTOmega ≃ₐ[ℚ] katoGTOmega) katoGTOmega σ) ζ hζ.pow_eq_one
  have hf : σ ζ = ζ := h n ζ hζ.pow_eq_one
  change σ ζ = ζ ^ ((PadicInt.toZModPow n) ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2])).val at hs
  rw [hf] at hs
  have hv : ((PadicInt.toZModPow n) ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2])).val = 1 := by
    refine hζ.pow_inj (ZMod.val_lt _) h1 ?_
    rw [← hs, pow_one]
  exact (ZMod.val_eq_one h1 _).mp hv

/-- **`κ` is trivial on inertia at odd primes.** -/
theorem katoKappa_eq_one_of_inertia (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (P : Ideal (integralClosure ℤ katoGTOmega))
    (hPp : Ideal.comap (algebraMap ℤ (integralClosure ℤ katoGTOmega)) P = Ideal.span {(p : ℤ)})
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (hσ : ∀ (y : integralClosure ℤ katoGTOmega) (hy : σ y ∈ integralClosure ℤ katoGTOmega),
      (⟨σ y, hy⟩ : integralClosure ℤ katoGTOmega) - y ∈ P) :
    katoKappa σ = 1 := by
  refine katoKappa_eq_one_of_fix σ fun n t ht1 => ?_
  have hm : 0 < 2 ^ n := pow_pos two_pos n
  have ht : t ∈ integralClosure ℤ katoGTOmega :=
    IsIntegral.of_pow hm (by rw [ht1]; exact isIntegral_one)
  have hst1 : (σ t) ^ 2 ^ n = 1 := by rw [← map_pow, ht1, map_one]
  have hst : σ t ∈ integralClosure ℤ katoGTOmega :=
    IsIntegral.of_pow hm (by rw [hst1]; exact isIntegral_one)
  set u : integralClosure ℤ katoGTOmega := ⟨t, ht⟩ with hu
  set v : integralClosure ℤ katoGTOmega := ⟨σ t, hst⟩ with hv
  have hu1 : u ^ 2 ^ n = 1 := Subtype.ext (by simp [hu, ht1])
  have hv1 : v ^ 2 ^ n = 1 := Subtype.ext (by simp [hv, hst1])
  have huu : u * u ^ (2 ^ n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hm, hu1]
  set η := v * u ^ (2 ^ n - 1) with hη
  have hη1 : η ^ 2 ^ n = 1 := by
    rw [hη, mul_pow, hv1, one_mul, ← pow_mul, mul_comm, pow_mul, hu1, one_pow]
  have hηP : η - 1 ∈ P := by
    have : η - 1 = (v - u) * u ^ (2 ^ n - 1) := by
      rw [hη, sub_mul, huu]
    rw [this]
    exact P.mul_mem_right _ (hσ u hst)
  by_cases hne : η = 1
  · have hne0 : u ^ (2 ^ n - 1) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at huu
      exact zero_ne_one huu
    have : v = u := mul_right_cancel₀ hne0 (by rw [← hη, hne, huu])
    exact congrArg Subtype.val this
  · exfalso
    have h2P : (2 : integralClosure ℤ katoGTOmega) ∈ P := by
      have h2 := two_mem_span_sub_one n η hη1 hne
      exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hηP)) h2
    have h2c : (2 : ℤ) ∈ Ideal.comap (algebraMap ℤ (integralClosure ℤ katoGTOmega)) P := by
      rw [Ideal.mem_comap, map_ofNat]
      exact h2P
    rw [hPp, Ideal.mem_span_singleton] at h2c
    have : p ∣ 2 := by exact_mod_cast h2c
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)

/-- `κ⁻¹ · ρ`. -/
def katoTwInvRep {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) :
    (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T) where
  toFun σ := (((katoKappa σ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • ρ σ
  map_one' := by rw [map_one, map_one, inv_one, Units.val_one, one_smul]
  map_mul' σ τ := by
    rw [map_mul, map_mul, mul_inv, Units.val_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    ext t
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_smul]
    rw [mul_comm]

theorem katoTwInvRep_apply {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoTwInvRep ρ σ = (((katoKappa σ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • ρ σ := rfl

/-- **Kato's hypotheses pass from `ρ` to `κ⁻¹ · ρ`** (PROVED). -/
theorem katoGlobalTHyp_twInv {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    {ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)}
    (h : KatoGlobalTHyp katoGTOmega T ρ) : KatoGlobalTHyp katoGTOmega T (katoTwInvRep ρ) := by
  refine ⟨h.fg, katoTw_continuous_smul h.cont katoKappa⁻¹ katoKappaInv_open fun σ => rfl, ?_⟩
  obtain ⟨S, hS⟩ := h.unram
  refine ⟨insert 2 S, fun p hp hpS P hP hPp σ hσ => ?_⟩
  have hp2 : p ≠ 2 := fun h2 => hpS (h2 ▸ Finset.mem_insert_self 2 S)
  have h1 := hS p hp (fun h' => hpS (Finset.mem_insert_of_mem h')) P hP hPp σ hσ
  have hk := katoKappa_eq_one_of_inertia p hp hp2 P hPp σ (fun y _ => hσ y)
  rw [katoTwInvRep_apply, h1, hk, inv_one, Units.val_one, one_smul]

/-- **The leaf at `κ⁻¹ · ρ` gives the leaf at `ρ`** (PROVED). -/
theorem katoNAProp1242_of_twInv (M : ℕ) [NeZero M] (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
    (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (h : KatoNAProp1242 M T (katoTwInvRep ρ)) : KatoNAProp1242 M T ρ :=
  katoNAProp1242_of_twist M T (katoTwInvRep ρ) ρ (fun σ => by
    rw [katoTwInvRep_apply, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul])
    h katoGlobalTHyp_twInv

end ZInQ.Contrib.K16KatoTwist

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.K16Shapiro ZInQ.Contrib.K16KatoTwist

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

/-- **`Mj ≅ A_𝔭` from the leaf at `T′ = (T₂E_ℓ, κ⁻¹ · ρ_{E_ℓ}(χ_x))`** (PROVED): `ellConeMj_equiv`
with its leaf hypothesis taken inside Kato's printed scope (see the module docstring). -/
theorem ellConeMj_equiv_of_twInv {N₀ : ℕ} (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ) (ellBadSet ℓ))
    (h24 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoTwInvRep (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)))) :
    Nonempty ((katoK16EllConeData ℓ hℓ fam x 𝔭).Mj ≃ₗ[Localization.AtPrime 𝔭]
      Localization.AtPrime 𝔭) := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  exact ellConeMj_equiv ℓ hℓ fam x 𝔭 hM (katoNAProp1242_of_twInv _ _ _ h24)

theorem ellConeMj_free_of_twInv {N₀ : ℕ} (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ) (ellBadSet ℓ))
    (h24 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoTwInvRep (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)))) :
    Module.Free (Localization.AtPrime 𝔭) (katoK16EllConeData ℓ hℓ fam x 𝔭).Mj := by
  obtain ⟨e⟩ := ellConeMj_equiv_of_twInv ℓ hℓ fam x 𝔭 hM h24
  exact Module.Free.of_equiv e.symm

theorem ellConeMj_finite_of_twInv {N₀ : ℕ} (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ) (ellBadSet ℓ))
    (h24 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoTwInvRep (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)))) :
    Module.Finite (Localization.AtPrime 𝔭) (katoK16EllConeData ℓ hℓ fam x 𝔭).Mj := by
  obtain ⟨e⟩ := ellConeMj_equiv_of_twInv ℓ hℓ fam x 𝔭 hM h24
  exact Module.Finite.equiv e.symm

theorem ellConeMj_finrank_of_twInv {N₀ : ℕ} (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ) (ellBadSet ℓ))
    (h24 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoTwInvRep (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)))) :
    Module.finrank (Localization.AtPrime 𝔭) (katoK16EllConeData ℓ hℓ fam x 𝔭).Mj = 1 := by
  obtain ⟨e⟩ := ellConeMj_equiv_of_twInv ℓ hℓ fam x 𝔭 hM h24
  rw [e.finrank_eq, Module.finrank_self]

end ZInQ.Manuscript.RC.KatoSupport

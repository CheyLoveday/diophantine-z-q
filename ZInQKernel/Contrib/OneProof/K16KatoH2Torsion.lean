import ZInQKernel.Contrib.OneProof.K16KatoTwistH
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoRankTate
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoTateHyp
import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistTate
import Mathlib.Tactic.Module

/-! # `KatoH2Torsion` for `T₂E(χ)` from Kato's Theorem 12.4 (1) and modularity of `E^{(h)}`

Let `E/ℚ` have `a₁ = a₃ = 0`, `s ∈ ℚ̄` with `s² = h ∈ ℚ^×`, `χ = quadChar s` and
`E' = E^{(h)} = qtwist E h`. Given the composite leaf `KatoModularWith E' (Kato124One M)` (modularity
of `E'` in Kato's normalisation `V_{ℚ₂}(f) ≅ V₂E'(−1)`, and Kato's Theorem 12.4 (1) for the
lattices of `V_{ℚ₂}(f)`):

1. `KatoLattice.ofTate W` (PROVED): `e(1 ⊗ T₂E')` is a `Gal(ℚ̄/ℚ)`-stable lattice of `W.V`, and
   `t ↦ e(1 ⊗ t)` is an equivariant isomorphism from `(T₂E', κ⁻¹ρ_{E'})` onto it;
2. so 12.4 (1) gives `KatoH2Torsion` for `T₂E'(−1) = (T₂E', κ⁻¹ ρ_{E'})`;
3. the cyclotomic twist (`katoTw_h2Torsion`, PROVED natively) gives it for `T₂E' = (T₂E', ρ_{E'})`;
4. `ellTateQtwistEquiv` (bundle 3, `T₂E ≅ T₂E'` with `χ(σ) ρ_E(σ) ↦ ρ_{E'}(σ)`) transports it to
   `T₂E(χ) = (T₂E, katoRTTwistRep E χ)`: **`katoH2Torsion_quadTwist`**.

Generic tools (PROVED): `katoTw_continuous_smul` (continuity of `u · ρ` for a character `u` whose
reductions have open kernels), `katoKappa_open`, `katoTw_isTorsion_of_equiv` (Kato's objects for
equivariantly isomorphic `ℤ₂`-modules are isomorphic).

The two witnesses used in the whole development (a `KatoNewformRep` of `E_ℓ` for the zeta-system
lanes, and one of `E_ℓ^{(h)}` here) are not required to agree: each is a separate application of
the universal modularity statement, and only properties of the same modules `𝐇^q(T₂E(χ))` are
derived from them.

Local instances: the module fields of `KatoNewformRep` (`acg`, `modQ`, `modZ`, `tower`, `fin`).
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open CategoryTheory
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit
  ZInQ.Contrib.K16KatoModular ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.CloudB3RC53
open scoped TensorProduct Pointwise

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

/-! ## Continuity -/

/-- **Twisting by a character with open congruence kernels preserves Kato's continuity.** -/
theorem katoTw_continuous_smul {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    {ρ ρu : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)} (hρ : KatoContinuous T ρ)
    (u : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤ_[2]ˣ)
    (hu : ∀ n, IsOpen {σ | PadicInt.toZModPow n ((u σ : ℤ_[2]ˣ) : ℤ_[2]) = 1})
    (hρu : ∀ σ, ρu σ = ((u σ : ℤ_[2]ˣ) : ℤ_[2]) • ρ σ) : KatoContinuous T ρu := by
  intro n t
  rw [isOpen_iff_forall_mem_open]
  rintro σ₀ ⟨w₀, hw₀⟩
  set V : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega) :=
    {τ | ∃ w : T, ρ τ t - t = (2 ^ n : ℤ_[2]) • w} with hVdef
  set U : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega) :=
    {τ | PadicInt.toZModPow n ((u τ : ℤ_[2]ˣ) : ℤ_[2]) = 1} with hUdef
  have h1 : (1 : katoGTOmega ≃ₐ[ℚ] katoGTOmega) ∈ V ∩ U := by
    refine ⟨⟨0, ?_⟩, ?_⟩
    · rw [map_one, Module.End.one_apply, sub_self, smul_zero]
    · change PadicInt.toZModPow n ((u 1 : ℤ_[2]ˣ) : ℤ_[2]) = 1
      rw [map_one, Units.val_one, map_one]
  refine ⟨σ₀ • (V ∩ U), ?_, ((hρ n t).inter (hu n)).leftCoset σ₀,
    Set.mem_smul_set.mpr ⟨1, h1, mul_one σ₀⟩⟩
  rintro σ hσ
  obtain ⟨τ, ⟨⟨w, hw⟩, hτU⟩, rfl⟩ := Set.mem_smul_set.mp hσ
  have hτ : ((u τ : ℤ_[2]ˣ) : ℤ_[2]) - 1 ∈
      RingHom.ker (PadicInt.toZModPow n : ℤ_[2] →+* ZMod (2 ^ n)) := by
    rw [RingHom.mem_ker, map_sub, map_one]
    exact sub_eq_zero.mpr hτU
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at hτ
  obtain ⟨c, hc⟩ := hτ
  have hc' : ((u τ : ℤ_[2]ˣ) : ℤ_[2]) = 1 + c * 2 ^ n := by
    rw [show (c * 2 ^ n : ℤ_[2]) = c * ((2 : ℕ) : ℤ_[2]) ^ n by norm_num, hc]
    ring
  have hw' : ρ τ t = t + (2 ^ n : ℤ_[2]) • w := by rw [← hw]; abel
  have hu0 : ρu σ₀ t = ((u σ₀ : ℤ_[2]ˣ) : ℤ_[2]) • ρ σ₀ t := by rw [hρu]; rfl
  have hw₀' : ((u σ₀ : ℤ_[2]ˣ) : ℤ_[2]) • ρ σ₀ t = t + (2 ^ n : ℤ_[2]) • w₀ := by
    rw [← hu0, ← hw₀]
    abel
  refine ⟨w₀ + c • (t + (2 ^ n : ℤ_[2]) • w₀) + ((u σ₀ : ℤ_[2]ˣ) : ℤ_[2]) • ρ σ₀ w +
      (c * 2 ^ n * ((u σ₀ : ℤ_[2]ˣ) : ℤ_[2])) • ρ σ₀ w, ?_⟩
  have hu1 : ρu (σ₀ * τ) t = (((u σ₀ : ℤ_[2]ˣ) : ℤ_[2]) * ((u τ : ℤ_[2]ˣ) : ℤ_[2])) •
      ρ σ₀ (ρ τ t) := by
    rw [hρu, map_mul, map_mul, Units.val_mul]
    rfl
  change ρu (σ₀ * τ) t - t = _
  rw [hu1, hw', map_add, map_smul, hc']
  linear_combination (norm := module) (1 + c * 2 ^ n) • hw₀'

/-- **The congruence kernels of `κ` are open.** -/
theorem katoKappa_open (n : ℕ) :
    IsOpen {σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega |
      PadicInt.toZModPow n ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) = 1} := by
  have e : {σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega |
      PadicInt.toZModPow n ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) = 1} =
      katoGBQ n ⁻¹' {x | ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right n 2)) (ZMod (2 ^ n))
        (deltaCChi n x : ZMod (2 ^ (n + 2))) = 1} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [katoTw_chi_kappa, ← RingHom.comp_apply,
      PadicInt.zmod_cast_comp_toZModPow n (n + 2) (Nat.le_add_right n 2)]
  rw [e]
  exact (isOpen_discrete _).preimage (katoGBQ_continuous n)

/-- The same for `κ⁻¹`. -/
theorem katoKappaInv_open (n : ℕ) :
    IsOpen {σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega |
      PadicInt.toZModPow n (((katoKappa⁻¹ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤ_[2]ˣ) σ :
        ℤ_[2]ˣ) : ℤ_[2]) = 1} := by
  have e : {σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega |
      PadicInt.toZModPow n (((katoKappa⁻¹ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤ_[2]ˣ) σ :
        ℤ_[2]ˣ) : ℤ_[2]) = 1} = {σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega |
      PadicInt.toZModPow n ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) = 1} := by
    ext σ
    change PadicInt.toZModPow n (((katoKappa σ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = 1 ↔
      PadicInt.toZModPow n ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) = 1
    have h := congrArg (PadicInt.toZModPow n) (congrArg Units.val (inv_mul_cancel (katoKappa σ)))
    rw [Units.val_mul, map_mul, Units.val_one, map_one] at h
    constructor
    · intro h1
      rw [h1, one_mul] at h
      exact h
    · intro h1
      rw [h1, mul_one] at h
      exact h
  rw [e]
  exact katoKappa_open n

/-! ## Equivariant isomorphisms -/

/-- **Kato's objects of equivariantly isomorphic `ℤ₂`-modules are isomorphic**, so torsion
transfers. -/
theorem katoTw_isTorsion_of_equiv (M : ℕ) [NeZero M] (q : ℕ) {T T' : Type} [AddCommGroup T]
    [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
    (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
    (ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T'))
    (hc : KatoContinuous T ρ) (hc' : KatoContinuous T' ρ') (φ : T ≃ₗ[ℤ_[2]] T')
    (hφ : ∀ σ t, φ (ρ σ t) = ρ' σ (φ t))
    (h : Module.IsTorsion KatoLam (katoNATH M T ρ hc q)) :
    Module.IsTorsion KatoLam (katoNATH M T' ρ' hc' q) := by
  have hmap : ∀ m, Submodule.map (φ.symm : T' →ₗ[ℤ_[2]] T) (katoNATPow T' m) = katoNATPow T m := by
    intro m
    rw [katoNATPow, katoNATPow, Submodule.map_pointwise_smul, Submodule.map_top,
      LinearEquiv.range]
  let eL : ∀ m, katoNATLevel T' ρ' m ≃+ katoNATLevel T ρ m := fun m =>
    (Submodule.Quotient.equiv (katoNATPow T' m) (katoNATPow T m) φ.symm (hmap m)).toAddEquiv
  have heL : ∀ m (t : T'), eL m (katoNATMk T' ρ' m t) = katoNATMk T ρ m (φ.symm t) :=
    fun m t => rfl
  let e : ∀ m, katoNATA T' ρ' hc' m ≅ katoNATA T ρ hc m := fun m =>
    katoNADiscIso (eL m) fun g x => by
      obtain ⟨t, rfl⟩ := katoNATMk_surjective T' ρ' m x
      change eL m (katoNATMk T' ρ' m (ρ' g t)) = katoNATMk T ρ m (ρ g (φ.symm t))
      rw [heL]
      congr 1
      apply φ.injective
      rw [LinearEquiv.apply_symm_apply, hφ, LinearEquiv.apply_symm_apply]
  have he : ∀ m, (e (m + 1)).hom ≫ katoNATτ T ρ hc m = katoNATτ T' ρ' hc' m ≫ (e m).hom := by
    intro m
    ext x
    obtain ⟨t, rfl⟩ := katoNATMk_surjective T' ρ' (m + 1) x
    rfl
  let E := katoNAHModLamEquivOfTower M q (katoNATA_tors T' ρ' hc') (katoNATA_tors T ρ hc) e he
  exact katoTw_isTorsion_of_semilinear (RingEquiv.refl KatoLam) E E.injective (map_zero E)
    (fun r x => E.map_smul r x) h

/-! ## The lattice `e(1 ⊗ T₂E')` -/

section Lattice

variable {E' : WeierstrassCurve ℚ} (W : KatoNewformRep E')

/-- `t ↦ e(1 ⊗ t)`, `T₂E' → V`. -/
def katoTwTateMap : ellTate E' katoGTOmega →ₗ[ℤ_[2]] W.V :=
  (W.e.toLinearMap.restrictScalars ℤ_[2]).comp
    (TensorProduct.mk ℤ_[2] ℚ_[2] (ellTate E' katoGTOmega) 1)

theorem katoTwTateMap_apply (t : ellTate E' katoGTOmega) : katoTwTateMap W t = W.e (1 ⊗ₜ t) :=
  rfl

theorem katoTwTateMap_injective [E'.IsElliptic] : Function.Injective (katoTwTateMap W) := by
  have h1 : Function.Injective (Algebra.linearMap ℤ_[2] ℚ_[2]) := by
    intro x y hxy
    exact Subtype.ext hxy
  have h2 := Module.Flat.rTensor_preserves_injective_linearMap (M := ellTate E' katoGTOmega)
    (Algebra.linearMap ℤ_[2] ℚ_[2]) h1
  intro x y hxy
  rw [katoTwTateMap_apply, katoTwTateMap_apply] at hxy
  have hxy' : (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] x = (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] y := W.e.injective hxy
  have h3 : LinearMap.rTensor (ellTate E' katoGTOmega) (Algebra.linearMap ℤ_[2] ℚ_[2])
      ((TensorProduct.lid ℤ_[2] (ellTate E' katoGTOmega)).symm x) =
      LinearMap.rTensor (ellTate E' katoGTOmega) (Algebra.linearMap ℤ_[2] ℚ_[2])
      ((TensorProduct.lid ℤ_[2] (ellTate E' katoGTOmega)).symm y) := by
    simp only [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, Algebra.linearMap_apply,
      map_one]
    exact hxy'
  exact (TensorProduct.lid ℤ_[2] (ellTate E' katoGTOmega)).symm.injective (h2 h3)

theorem katoTw_smul_one (c : ℤ_[2]) : (c : ℚ_[2]) • (1 : ℚ_[2]) = c • (1 : ℚ_[2]) := by
  rw [smul_eq_mul, mul_one, Algebra.smul_def, mul_one]
  rfl

/-- `W.ρ(σ) e(1 ⊗ t) = e(1 ⊗ κ(σ)⁻¹ ρ_{E'}(σ) t)`. -/
theorem katoTwTateMap_rho (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (t : ellTate E' katoGTOmega) :
    W.ρ σ (katoTwTateMap W t) =
      katoTwTateMap W ((((katoKappa σ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • ellTateRep E' katoGTOmega σ t) := by
  rw [katoTwTateMap_apply, katoTwTateMap_apply, W.equivariant, ← map_smul,
    TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, katoTw_smul_one]

/-- **`e(1 ⊗ T₂E')` as a `Gal(ℚ̄/ℚ)`-stable lattice of `W.V`.** -/
def KatoLattice.ofTate [E'.IsElliptic] : KatoLattice W where
  L := LinearMap.range (katoTwTateMap W)
  fg := by
    rw [LinearMap.range_eq_map]
    exact Submodule.FG.map _ (Module.Finite.fg_top)
  span_eq := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨x, rfl⟩ := W.e.surjective v
    have hx : x ∈ Submodule.span ℚ_[2] {y | ∃ t, (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] t = y} := by
      have htop := TensorProduct.span_tmul_eq_top ℤ_[2] ℚ_[2] (ellTate E' katoGTOmega)
      have hle : Submodule.span ℤ_[2] {t | ∃ (a : ℚ_[2]) (b : ellTate E' katoGTOmega), a ⊗ₜ b = t} ≤
          (Submodule.span ℚ_[2] {y | ∃ t, (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] t = y}).restrictScalars ℤ_[2] := by
        rw [Submodule.span_le]
        rintro _ ⟨a, b, rfl⟩
        have : a ⊗ₜ[ℤ_[2]] b = a • ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] b) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [SetLike.mem_coe, Submodule.restrictScalars_mem, this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
      rw [htop] at hle
      exact hle (Submodule.mem_top (x := x))
    have hmap := Submodule.mem_map_of_mem (f := W.e.toLinearMap) hx
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨y, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  stable σ v hv := by
    obtain ⟨t, rfl⟩ := hv
    exact ⟨_, (katoTwTateMap_rho W σ t).symm⟩

/-- `T₂E' ≅ e(1 ⊗ T₂E')`. -/
def katoTwTateEquiv [E'.IsElliptic] : ellTate E' katoGTOmega ≃ₗ[ℤ_[2]] (KatoLattice.ofTate W).L :=
  LinearEquiv.ofInjective (katoTwTateMap W) (katoTwTateMap_injective W)

/-- `κ⁻¹ ρ_{E'}` on `T₂E'`: Kato's `(T₂E')(−1)`. -/
def katoTwMinusRep (E' : WeierstrassCurve ℚ) :
    (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (ellTate E' katoGTOmega →ₗ[ℤ_[2]] ellTate E' katoGTOmega)
    where
  toFun σ := (((katoKappa σ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • (ellTateRep E' katoGTOmega σ).toLinearMap
  map_one' := by
    rw [map_one, inv_one, Units.val_one, one_smul, map_one]
    rfl
  map_mul' σ τ := by
    rw [map_mul, mul_inv, Units.val_mul, map_mul, smul_mul_smul_comm]
    rfl

theorem katoTwTateEquiv_rho [E'.IsElliptic] (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (t : ellTate E' katoGTOmega) :
    katoTwTateEquiv W (katoTwMinusRep E' σ t) = (KatoLattice.ofTate W).rep σ (katoTwTateEquiv W t) := by
  apply Subtype.ext
  change katoTwTateMap W ((((katoKappa σ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • ellTateRep E' katoGTOmega σ t) =
    W.ρ σ (katoTwTateMap W t)
  rw [katoTwTateMap_rho]

end Lattice

/-! ## The main theorem -/

variable (M : ℕ) [NeZero M]

/-- **`KatoH2Torsion` for `T₂E'` from Kato 12.4 (1) for the newform of `E'`.** -/
theorem katoH2Torsion_tate (E' : WeierstrassCurve ℚ) [E'.IsElliptic]
    (hmod : KatoModularWith E' (Kato124One M))
    (hc : KatoContinuous (ellTate E' katoGTOmega) (ellTateTwistRep E' katoGTOmega 1)) :
    KatoH2Torsion (katoNATH M (ellTate E' katoGTOmega) (ellTateTwistRep E' katoGTOmega 1) hc) := by
  obtain ⟨W, hW⟩ := hmod
  -- continuity of `κ⁻¹ ρ_{E'}`
  have hc₀ : KatoContinuous (ellTate E' katoGTOmega) (katoTwMinusRep E') :=
    katoTw_continuous_smul hc katoKappa⁻¹ katoKappaInv_open (fun σ => LinearMap.ext fun t => by
      change (((katoKappa σ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • ellTateRep E' katoGTOmega σ t =
        (((katoKappa⁻¹ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤ_[2]ˣ) σ : ℤ_[2]ˣ) : ℤ_[2]) •
          ((((1 : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) σ : ℤˣ) : ℤ) : ℤ_[2]) •
            ellTateRep E' katoGTOmega σ t
      rw [MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul, MonoidHom.inv_apply])
  -- continuity on the lattice
  have hcL : KatoContinuous (KatoLattice.ofTate W).L (KatoLattice.ofTate W).rep := by
    intro n l
    obtain ⟨t, rfl⟩ := (katoTwTateEquiv W).surjective l
    convert hc₀ n t using 1
    ext σ
    change (∃ _, _) ↔ (∃ _, _)
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨(katoTwTateEquiv W).symm u, (katoTwTateEquiv W).injective ?_⟩
      rw [map_sub, katoTwTateEquiv_rho, map_smul, LinearEquiv.apply_symm_apply, hu]
    · rintro ⟨u, hu⟩
      refine ⟨katoTwTateEquiv W u, ?_⟩
      rw [← katoTwTateEquiv_rho, ← map_sub, hu, map_smul]
  have h1 := hW (KatoLattice.ofTate W) hcL
  -- back to `(T₂E', κ⁻¹ ρ_{E'})`
  have h2 : KatoH2Torsion (katoNATH M (ellTate E' katoGTOmega) (katoTwMinusRep E') hc₀) :=
    katoTw_isTorsion_of_equiv M 2 (KatoLattice.ofTate W).rep (katoTwMinusRep E') hcL hc₀
      (katoTwTateEquiv W).symm (fun σ l => by
        obtain ⟨t, rfl⟩ := (katoTwTateEquiv W).surjective l
        rw [← katoTwTateEquiv_rho, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply])
      h1
  -- the cyclotomic twist
  exact katoTw_h2Torsion M (ellTate E' katoGTOmega) (katoTwMinusRep E')
    (ellTateTwistRep E' katoGTOmega 1) (fun σ => LinearMap.ext fun t => by
      change ((((1 : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) σ : ℤˣ) : ℤ) : ℤ_[2]) •
          ellTateRep E' katoGTOmega σ t =
        ((katoKappa σ : ℤ_[2]ˣ) : ℤ_[2]) • ((((katoKappa σ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) •
          ellTateRep E' katoGTOmega σ t)
      rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul,
        MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul]) hc₀ hc h2

/-- **`KatoH2Torsion` for `T₂E(χ)`, `χ = quadChar s`, `s² = h`** (Kato's Theorem 12.4 (1) for the
newform of `E^{(h)}`, through modularity, the cyclotomic twist and `T₂E(χ) ≅ T₂E^{(h)}`). -/
theorem katoH2Torsion_quadTwist (E : WeierstrassCurve ℚ) (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0)
    {h : ℚ} (s : katoGTOmega) (hs : s ^ 2 = (h : katoGTOmega)) (hs0 : s ≠ 0)
    [(qtwist E h).IsElliptic]
    (hmod : KatoModularWith (qtwist E h) (Kato124One M))
    (hc : KatoContinuous (ellTate E katoGTOmega) (katoRTTwistRep E (quadChar s hs hs0))) :
    KatoH2Torsion (katoNATH M (ellTate E katoGTOmega) (katoRTTwistRep E (quadChar s hs hs0)) hc) := by
  have hc1 : KatoContinuous (ellTate (qtwist E h) katoGTOmega)
      (ellTateTwistRep (qtwist E h) katoGTOmega 1) :=
    katoContinuous_ellTateTwistRep (qtwist E h) katoGTOmega 1 (by
      rw [MonoidHom.ker_one]
      exact isOpen_univ)
  have h1 := katoH2Torsion_tate M (qtwist E h) hmod hc1
  refine katoTw_isTorsion_of_equiv M 2 (ellTateTwistRep (qtwist E h) katoGTOmega 1)
    (katoRTTwistRep E (quadChar s hs hs0)) hc1 hc (ellTateQtwistEquiv E ha₁ ha₃ s hs hs0).symm
    (fun σ t => ?_) h1
  apply (ellTateQtwistEquiv E ha₁ ha₃ s hs hs0).injective
  rw [LinearEquiv.apply_symm_apply, katoRTTwistRep_apply, ellTateQtwistEquiv_rep_padic,
    LinearEquiv.apply_symm_apply, ellTateTwistRep_apply, MonoidHom.one_apply, Units.val_one,
    Int.cast_one, one_smul]

end ZInQ.Contrib.K16KatoTwist

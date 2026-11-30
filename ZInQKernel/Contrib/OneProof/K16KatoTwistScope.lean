import ZInQKernel.Contrib.OneProof.K16KatoTwistUse
import ZInQKernel.Contrib.OneProof.K16KatoZetaBase
import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistTate

/-!
# The scope of the twisted leaf: Kato's 12.4(2) at the twist curve's own lattice

The twist step uses Kato's 12.4(2) leaf at `T′ = (T₂E_ℓ, κ⁻¹ · ρ_{E_ℓ}(χ_x))` (`katoNAProp1242_of_twInv`,
`ellConeMj_equiv_of_twInv`). This file moves the leaf to the quadratic twist curve `E^h := qtwist E_ℓ h`,
`h = fam.h x`, at its own lattice `(T₂E^h, κ⁻¹ · ρ_{E^h})`, which is the lattice of a newform representation of `E^h`.

* `katoGlobalTHyp_of_equiv`, `katoNATHEquivOfEquiv`, `kato1242_of_addEquiv`, **`katoNAProp1242_of_equiv`**
  (PROVED): Kato's hypotheses, the Iwasawa cohomology `𝐇^q` (a `Λ`-linear isomorphism, from `katoNATHMap` along
  `e` and `e⁻¹`) and the leaf `KatoNAProp1242` are invariant under a Galois-equivariant `ℤ₂`-linear isomorphism of
  lattices `e : (T, ρ) ≅ (T′, ρ′)`.
* `ellTwTateEquiv` (a definition), `ellTwTateEquiv_twInv` (PROVED): the Tate-module isomorphism
  `ellTateQtwistEquiv : T₂E_ℓ ≅ T₂E^h` at the square root `familySqrt` of `h` (levelwise the scaling of the
  twisted torsion isomorphisms) intertwines `κ⁻¹ · χ_x · ρ_{E_ℓ}` with `κ⁻¹ · ρ_{E^h}`; `χ_x = familyChar` is by
  definition the quadratic character of `familySqrt`.
* `katoNAProp1242_twInv_of_twCurve`, **`ellConeMj_equiv_of_twCurve`** (+ `_free`, `_finite`, `_finrank`) (PROVED):
  the use site with the leaf taken at `(T₂E^h, κ⁻¹ · ρ_{E^h})`.
* **`katoNewformRep_lattice`** (PROVED): for ANY newform representation `R : KatoNewformRep E′`, the map
  `t ↦ R.e (1 ⊗ t)` intertwines `κ⁻¹ · ρ_{E′}` on `T₂E′` with `R.ρ`, i.e. `(T₂E′, κ⁻¹ · ρ_{E′})` is a Galois-stable
  lattice in `R.V`. At `E′ = E^h` this is the scope of the leaf: the only reading it needs is that `E^h` has a
  newform representation (the modularity reading for the twist curve), no new reading.
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open CategoryTheory ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre

section Transport

variable {T T' : Type} [AddCommGroup T] [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
  {ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)}
  {ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')}
  (e : T ≃ₗ[ℤ_[2]] T') (he : ∀ σ t, e (ρ σ t) = ρ' σ (e t))

include he in
/-- The inverse of an equivariant isomorphism is equivariant (PROVED). -/
theorem equivariant_symm (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (t : T') : e.symm (ρ' σ t) = ρ σ (e.symm t) :=
  e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])

include he in
/-- Continuity passes along an equivariant isomorphism (PROVED). -/
theorem katoContinuous_of_equiv (hc' : KatoContinuous T' ρ') : KatoContinuous T ρ := by
  intro n t
  convert hc' n (e t) using 1
  ext σ
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨e u, by rw [← he, ← map_sub, hu]; simp⟩
  · rintro ⟨u, hu⟩
    refine ⟨e.symm u, e.injective ?_⟩
    rw [map_sub, he, hu]
    simp

include he in
/-- Unramifiedness almost everywhere passes along an equivariant isomorphism (PROVED). -/
theorem katoUnram_of_equiv (hu : KatoUnramAlmostAll katoGTOmega T' ρ') :
    KatoUnramAlmostAll katoGTOmega T ρ := by
  obtain ⟨S, hS⟩ := hu
  refine ⟨S, fun p hp hpS P hP hPp σ hσ => ?_⟩
  have h1 := hS p hp hpS P hP hPp σ hσ
  ext t
  apply e.injective
  rw [he, h1]
  rfl

include he in
/-- **Kato's hypotheses pass along an equivariant isomorphism** (PROVED). -/
theorem katoGlobalTHyp_of_equiv (h : KatoGlobalTHyp katoGTOmega T' ρ') : KatoGlobalTHyp katoGTOmega T ρ :=
  have := h.fg
  ⟨Module.Finite.equiv e.symm, katoContinuous_of_equiv e he h.cont, katoUnram_of_equiv e he h.unram⟩

/-- The identity is equivariant. -/
theorem katoEquivariant_id (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) :
    KatoEquivariant (LinearMap.id : T →ₗ[ℤ_[2]] T) ρ ρ :=
  ⟨fun _ _ => rfl⟩

variable (M : ℕ) [NeZero M]

/-- **`𝐇^q` of the identity is the identity** (PROVED). -/
theorem katoNATHMap_id (hc : KatoContinuous T ρ) (q : ℕ) (y : katoNATH M T ρ hc q) :
    katoNATHMap M hc hc (katoEquivariant_id ρ) q y = y := by
  have hid : ∀ m, katoNATAHom hc hc (katoEquivariant_id ρ) m = 𝟙 _ := by
    intro m
    apply DiscMod.hom_ext
    intro z
    obtain ⟨w, rfl⟩ := katoNATMk_surjective T ρ m z
    rfl
  change (katoNAHModMap M q _ _ _).hom y = y
  apply Subtype.ext
  funext n m
  change (katoKOKatoMap M q n ((katoKOSheaf M).map (katoNATAHom hc hc (katoEquivariant_id ρ) m))).hom _ = _
  rw [hid m]
  simp only [katoKOKatoMap, CategoryTheory.Functor.map_id]
  rfl

/-- **The `Λ`-linear isomorphism of Iwasawa cohomologies** induced by an equivariant isomorphism of lattices
(a definition: `𝐇^q(e)`, with inverse `𝐇^q(e⁻¹)`). -/
def katoNATHEquivOfEquiv (hc : KatoContinuous T ρ) (hc' : KatoContinuous T' ρ') (q : ℕ) :
    katoNATH M T ρ hc q ≃ₗ[fullIwasawaRing] katoNATH M T' ρ' hc' q :=
  LinearEquiv.ofLinearMap (katoNATHMap M hc hc' (φ := (e : T →ₗ[ℤ_[2]] T')) ⟨he⟩ q)
    (katoNATHMap M hc' hc (φ := (e.symm : T' →ₗ[ℤ_[2]] T)) ⟨equivariant_symm e he⟩ q)
    (LinearMap.ext fun y => by
      change katoNATHMap M hc hc' _ q (katoNATHMap M hc' hc _ q y) = y
      rw [← katoNATHMap_comp, katoNATHMap_congr M hc' hc' _ (katoEquivariant_id ρ') (by ext t; simp),
        katoNATHMap_id])
    (LinearMap.ext fun y => by
      change katoNATHMap M hc' hc _ q (katoNATHMap M hc hc' _ q y) = y
      rw [← katoNATHMap_comp, katoNATHMap_congr M hc hc _ (katoEquivariant_id ρ) (by ext t; simp),
        katoNATHMap_id])

/-- **`Kato1242` is invariant under a `Λ`-linear isomorphism in degree one** (PROVED). -/
theorem kato1242_of_addEquiv {H H' : ℕ → Type} [∀ q, AddCommGroup (H q)] [∀ q, Module KatoLam (H q)]
    [∀ q, AddCommGroup (H' q)] [∀ q, Module KatoLam (H' q)] (G : H 1 ≃+ H' 1)
    (hG : ∀ (r : KatoLam) y, G (r • y) = r • G y) (h : Kato1242 H') : Kato1242 H := by
  have := h.torsionFree
  obtain ⟨e'⟩ := h.rationalFree
  exact ⟨isTorsionFree_of_semilinear (RingEquiv.refl KatoLam) G hG,
    rationalFree_of_semilinear 2 (RingEquiv.refl KatoLam) rfl G hG e'⟩

include he in
/-- **The leaf is invariant under an equivariant isomorphism of lattices** (PROVED). -/
theorem katoNAProp1242_of_equiv (h : KatoNAProp1242 M T' ρ') : KatoNAProp1242 M T ρ := by
  intro hT
  have hT' : KatoGlobalTHyp katoGTOmega T' ρ' := katoGlobalTHyp_of_equiv e.symm (equivariant_symm e he) hT
  exact kato1242_of_addEquiv (katoNATHEquivOfEquiv e he M hT.cont hT'.cont 1).toAddEquiv
    (fun r y => (katoNATHEquivOfEquiv e he M hT.cont hT'.cont 1).map_smul (katoFullEquiv r) y) (h hT')

end Transport

section Twist

open ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.PoleRC ZInQ.Contrib.K16CoeffSheaf

variable {N₀ : ℕ} (ℓ : ℕ) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)

/-- **The quadratic twist curve** `E^h = qtwist E_ℓ h`, `h = fam.h x` (an abbreviation). -/
abbrev ellTwCurve : WeierstrassCurve ℚ := qtwist (Ecurve ℓ) ((fam.h x : ℤ) : ℚ)

/-- **The Tate-module isomorphism `T₂E_ℓ ≅ T₂E^h`** at the square root `familySqrt` of `h` (a definition). -/
def ellTwTateEquiv : ellTate (Ecurve ℓ) Qb ≃ₗ[ℤ_[2]] ellTate (ellTwCurve ℓ fam x) Qb :=
  ellTateQtwistEquiv (Ecurve ℓ) curve_a₁ curve_a₃ (familySqrt Qb fam x) (familySqrt_sq Qb fam x)
    (familySqrt_ne_zero Qb fam x)

/-- **It intertwines `κ⁻¹ · χ_x · ρ_{E_ℓ}` with `κ⁻¹ · ρ_{E^h}`** (PROVED). -/
theorem ellTwTateEquiv_twInv (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (t : ellTate (Ecurve ℓ) Qb) :
    ellTwTateEquiv ℓ fam x (katoTwInvRep (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) σ t) =
      katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1) σ (ellTwTateEquiv ℓ fam x t) := by
  rw [katoTwInvRep_apply, katoTwInvRep_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearEquiv.map_smul, katoRTTwistRep_apply, katoRTTwistRep_apply, MonoidHom.one_apply, Units.val_one,
    Int.cast_one, one_smul]
  congr 1
  exact ellTateQtwistEquiv_rep_padic (Ecurve ℓ) curve_a₁ curve_a₃ (familySqrt Qb fam x)
    (familySqrt_sq Qb fam x) (familySqrt_ne_zero Qb fam x) σ t

/-- **The leaf at the twist curve's own lattice gives the leaf at `T′`** (PROVED). -/
theorem katoNAProp1242_twInv_of_twCurve (M : ℕ) [NeZero M]
    (h : KatoNAProp1242 M (ellTate (ellTwCurve ℓ fam x) Qb)
      (katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1))) :
    KatoNAProp1242 M (ellTate (Ecurve ℓ) Qb)
      (katoTwInvRep (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x))) :=
  katoNAProp1242_of_equiv (ellTwTateEquiv ℓ fam x) (ellTwTateEquiv_twInv ℓ fam x) M h

end Twist

section Scope

open ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower

/-- **The leaf's lattice is a Galois-stable lattice in any newform representation** (PROVED): for
`R : KatoNewformRep E′`, `t ↦ R.e (1 ⊗ t)` intertwines `κ⁻¹ · ρ_{E′}` on `T₂E′` with `R.ρ`. -/
theorem katoNewformRep_lattice {E' : WeierstrassCurve ℚ} (R : KatoNewformRep E')
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (t : ellTate E' katoGTOmega) :
    R.ρ σ (R.e (1 ⊗ₜ t)) = R.e (1 ⊗ₜ (katoTwInvRep (katoRTTwistRep E' 1) σ t)) := by
  have key : ∀ (c : ℤ_[2]) (z : TensorProduct ℤ_[2] ℚ_[2] (ellTate E' katoGTOmega)),
      R.e (c • z) = (c : ℚ_[2]) • R.e z := by
    intro c z
    rw [← algebraMap_smul ℚ_[2] c z, LinearEquiv.map_smul]
    rfl
  rw [R.equivariant, katoTwInvRep_apply, LinearMap.smul_apply, katoRTTwistRep_apply, MonoidHom.one_apply,
    Units.val_one, Int.cast_one, one_smul, TensorProduct.tmul_smul, key]

end Scope

end ZInQ.Contrib.K16KatoTwist

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16CoeffSheaf

/-- **`Mj ≅ A_𝔭` from the leaf at the twist curve's own lattice `(T₂E^h, κ⁻¹ · ρ_{E^h})`** (PROVED). -/
theorem ellConeMj_equiv_of_twCurve {N₀ : ℕ} (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ) (ellBadSet ℓ))
    (h24 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1))) :
    Nonempty ((katoK16EllConeData ℓ hℓ fam x 𝔭).Mj ≃ₗ[Localization.AtPrime 𝔭]
      Localization.AtPrime 𝔭) := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  exact ellConeMj_equiv_of_twInv ℓ hℓ fam x 𝔭 hM (katoNAProp1242_twInv_of_twCurve ℓ fam x _ h24)

theorem ellConeMj_free_of_twCurve {N₀ : ℕ} (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ) (ellBadSet ℓ))
    (h24 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1))) :
    Module.Free (Localization.AtPrime 𝔭) (katoK16EllConeData ℓ hℓ fam x 𝔭).Mj := by
  obtain ⟨e⟩ := ellConeMj_equiv_of_twCurve ℓ hℓ fam x 𝔭 hM h24
  exact Module.Free.of_equiv e.symm

theorem ellConeMj_finite_of_twCurve {N₀ : ℕ} (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ) (ellBadSet ℓ))
    (h24 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1))) :
    Module.Finite (Localization.AtPrime 𝔭) (katoK16EllConeData ℓ hℓ fam x 𝔭).Mj := by
  obtain ⟨e⟩ := ellConeMj_equiv_of_twCurve ℓ hℓ fam x 𝔭 hM h24
  exact Module.Finite.equiv e.symm

theorem ellConeMj_finrank_of_twCurve {N₀ : ℕ} (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ) (ellBadSet ℓ))
    (h24 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1))) :
    Module.finrank (Localization.AtPrime 𝔭) (katoK16EllConeData ℓ hℓ fam x 𝔭).Mj = 1 := by
  obtain ⟨e⟩ := ellConeMj_equiv_of_twCurve ℓ hℓ fam x 𝔭 hM h24
  rw [e.finrank_eq, Module.finrank_self]

end ZInQ.Manuscript.RC.KatoSupport

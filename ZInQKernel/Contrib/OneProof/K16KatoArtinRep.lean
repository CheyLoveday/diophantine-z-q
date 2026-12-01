import ZInQKernel.Contrib.OneProof.K16KatoArtinDdRInst

/-!
# The Artin factor `ℚ₂[(ℤ/n)ˣ]` as a topological `G_{ℚ₂}`-representation

`katoArtinRep m : TopRep ℚ_[2] (GK 2 ⊥)`, for every `m : ℕ` at Kato's level `n = Nat.toPNat' m`: the group
algebra `W = ℚ₂[(ℤ/n)ˣ]` (`ZInQ.Contrib.PAdicHodge.ArtinDdR.W`), with `σ ∈ G_{ℚ₂}` acting by `[κ σ]⁻¹`
(`κ = katoArtinKappa m`, the convention of `ArtinDdR.rhoA` and `katoShapRho`), and the topology induced by the
coefficient map `W ≃ ((ℤ/n)ˣ → ℚ₂)` (the unique Hausdorff vector-space topology of a finite-dimensional space).

Results (PROVED):

* `katoArtinRep_ρ_apply`: `ρ σ x = [κ σ]⁻¹ x`;
* `katoArtinRep_t2Space`, `katoArtinRep_finiteDimensional`;
* **`katoArtinRep_isContAct`**: the action map `G_{ℚ₂} × W → W` is jointly continuous (the action factors
  through `κ`, whose kernel is open: `katoArtinKappa_isOpen_ker`, from `isOpen_ker_katoCycD` and
  `katoLCIota_continuous`);
* `katoArtinRep_mulG_equivariant`, `katoArtinRep_mulG_continuous`: the coefficient action `[g]` is a
  continuous `G_{ℚ₂}`-equivariant endomorphism.

Local instances: the topology `katoArtinTop` and its properties (`katoArtinTop_*`), in this file only.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.PAdicHodge.ArtinDdR

section ArtinRep

variable (m : ℕ)

/-- The coefficient map `ℚ₂[(ℤ/n)ˣ] ≃ ((ℤ/n)ˣ → ℚ₂)`. -/
def katoArtinCoeff :
    W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ) ≃ₗ[ℚ_[2]] ((ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ → ℚ_[2]) :=
  (MonoidAlgebra.coeffLinearEquiv ℚ_[2]).trans (Finsupp.linearEquivFunOnFinite ℚ_[2] ℚ_[2] _)

/-- The topology of `ℚ₂[(ℤ/n)ˣ]`: induced by the coefficient map. -/
@[instance_reducible] def katoArtinTop : TopologicalSpace (W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ)) :=
  TopologicalSpace.induced (katoArtinCoeff m) inferInstance

attribute [local instance] katoArtinTop

theorem katoArtinTop_isEmbedding : Topology.IsEmbedding (katoArtinCoeff m) :=
  (katoArtinCoeff m).injective.isEmbedding_induced

theorem katoArtinTop_t2 : T2Space (W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ)) :=
  (katoArtinTop_isEmbedding m).t2Space

theorem katoArtinTop_addGroup : IsTopologicalAddGroup (W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ)) :=
  isTopologicalAddGroup_induced (katoArtinCoeff m)

theorem katoArtinTop_smul : ContinuousSMul ℚ_[2] (W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ)) :=
  continuousSMul_induced (katoArtinCoeff m)

attribute [local instance] katoArtinTop_t2 katoArtinTop_addGroup katoArtinTop_smul

theorem katoArtin_mulG_continuous (g : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    Continuous (mulG ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ) g) :=
  LinearMap.continuous_of_finiteDimensional _

/-- `[a]` as a continuous linear map. -/
def katoArtinMulL (a : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ) →L[ℚ_[2]] W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ) :=
  ⟨mulG ℚ_[2] _ a, katoArtin_mulG_continuous m a⟩

theorem katoArtinMulL_apply (a : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) (x : W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ)) :
    katoArtinMulL m a x = mulG ℚ_[2] _ a x :=
  rfl

theorem katoArtinMulL_mul (a b : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    katoArtinMulL m (a * b) = katoArtinMulL m a * katoArtinMulL m b := by
  refine ContinuousLinearMap.ext fun x => ?_
  change mulG ℚ_[2] _ (a * b) x = mulG ℚ_[2] _ a (mulG ℚ_[2] _ b x)
  simp only [mulG, LinearMap.mulLeft_apply, map_mul, mul_assoc]

theorem katoArtinMulL_one : katoArtinMulL m 1 = 1 := by
  refine ContinuousLinearMap.ext fun x => ?_
  change mulG ℚ_[2] _ 1 x = x
  simp only [mulG, LinearMap.mulLeft_apply, map_one, one_mul]

/-- `σ ↦ [κ σ]⁻¹`. -/
def katoArtinRho :
    GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)) →*
      (W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ) →L[ℚ_[2]] W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ)) where
  toFun σ := katoArtinMulL m (katoArtinKappa m σ)⁻¹
  map_one' := by rw [map_one, inv_one, katoArtinMulL_one]
  map_mul' σ τ := by rw [map_mul, mul_inv, katoArtinMulL_mul]

/-- **The Artin factor `ℚ₂[(ℤ/n)ˣ]`** as a topological representation of `G_{ℚ₂}` (a `def`, so that instance
search finds its topology through the `TopRep` fields). -/
def katoArtinRep : TopRep.{0} ℚ_[2] (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))) :=
  TopRep.of (ContRepresentation.ofMonoidHom (katoArtinRho m))

theorem katoArtinRep_ρ_apply (σ : GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)))
    (x : katoArtinRep m) :
    (katoArtinRep m).ρ σ x = mulG ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ) (katoArtinKappa m σ)⁻¹ x :=
  rfl

theorem katoArtinRep_t2Space : T2Space (katoArtinRep m) :=
  katoArtinTop_t2 m

theorem katoArtinRep_finiteDimensional : FiniteDimensional ℚ_[2] (katoArtinRep m) :=
  inferInstanceAs (FiniteDimensional ℚ_[2] (W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ)))

/-- The kernel of `κ` is open in `G_{ℚ₂}`. -/
theorem katoArtinKappa_isOpen_ker :
    IsOpen ((katoArtinKappa m).ker : Set (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)))) := by
  have hc : Continuous fun σ : GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)) =>
      katoLCIota (σ : ZInQ.Contrib.G9.PkgI4.GQp 2) :=
    katoLCIota_continuous.comp continuous_subtype_val
  exact (isOpen_ker_katoCycD ((Nat.toPNat' m : ℕ+) : ℕ)).preimage hc

/-- **The action is jointly continuous** (PROVED). -/
theorem katoArtinRep_isContAct : IsContAct (katoArtinRep m) := by
  rw [IsContAct, continuous_iff_continuousAt]
  rintro ⟨σ₀, v₀⟩
  have hU : IsOpen {σ : GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)) |
      katoArtinKappa m σ = katoArtinKappa m σ₀} := by
    have e : {σ : GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)) | katoArtinKappa m σ = katoArtinKappa m σ₀} =
        (fun σ => σ₀⁻¹ * σ) ⁻¹' ((katoArtinKappa m).ker : Set _) := by
      ext σ
      change katoArtinKappa m σ = katoArtinKappa m σ₀ ↔ katoArtinKappa m (σ₀⁻¹ * σ) = 1
      rw [map_mul, map_inv]
      exact ⟨fun h => by rw [h, inv_mul_cancel], fun h => (inv_mul_eq_one.mp h).symm⟩
    rw [e]
    exact (katoArtinKappa_isOpen_ker m).preimage (continuous_const.mul continuous_id)
  have hcont : Continuous fun x : GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)) × katoArtinRep m =>
      (katoArtinRep m).ρ σ₀ x.2 :=
    ((katoArtinRep m).ρ σ₀).continuous.comp continuous_snd
  refine hcont.continuousAt.congr ?_
  filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨rfl, Set.mem_univ _⟩] with x hx
  have hρ : (katoArtinRep m).ρ x.1 = (katoArtinRep m).ρ σ₀ := by
    change katoArtinMulL m (katoArtinKappa m x.1)⁻¹ = katoArtinMulL m (katoArtinKappa m σ₀)⁻¹
    rw [hx.1]
  change (katoArtinRep m).ρ σ₀ x.2 = (katoArtinRep m).ρ x.1 x.2
  rw [hρ]

/-- The coefficient actions commute (the group is commutative). -/
theorem katoArtin_mulG_comm (g a : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) (x : W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ)) :
    mulG ℚ_[2] _ g (mulG ℚ_[2] _ a x) = mulG ℚ_[2] _ a (mulG ℚ_[2] _ g x) := by
  simp only [mulG, LinearMap.mulLeft_apply, ← mul_assoc, ← map_mul, mul_comm g]

/-- `[g]` commutes with the `G_{ℚ₂}`-action (PROVED); in the form of `DdR.map`'s hypothesis
`∀ σ x, f (ρ σ x) = ρ σ (f x)` for `f = [g]`. -/
theorem katoArtinRep_mulG_equivariant (g : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)
    (σ : GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))) (x : katoArtinRep m) :
    mulG ℚ_[2] _ g ((katoArtinRep m).ρ σ x) = (katoArtinRep m).ρ σ (mulG ℚ_[2] _ g x) :=
  katoArtin_mulG_comm m g _ x

/-- `[g]` is continuous on `katoArtinRep m` (PROVED). -/
theorem katoArtinRep_mulG_continuous (g : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    Continuous (mulG ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ) g : katoArtinRep m → katoArtinRep m) :=
  katoArtin_mulG_continuous m g

end ArtinRep

end ZInQ.Manuscript.RC.KatoSupport

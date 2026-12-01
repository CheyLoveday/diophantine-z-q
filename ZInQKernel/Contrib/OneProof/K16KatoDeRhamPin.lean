import ZInQKernel.Contrib.OneProof.K16KatoChiPin
import ZInQKernel.Contrib.OneProof.K16KatoCodPieces

/-!
# Transport of `IsDeRham` along equivariant isomorphisms, and the pin as an isomorphism

* `katoDdREquivOfEquiv`, **`katoIsDeRham_iff_of_equiv`** (PROVED): an equivariant `ℚ₂`-linear isomorphism
  `V ≃ W` of finite-dimensional representations gives `D_dR(V) ≃ D_dR(W)`, so `IsDeRham V ↔ IsDeRham W`.
* `katoTateIncl_injective_gen`, `katoVf1TwistTatePin_surjective`, `katoVf1TwistTatePin_injective` (PROVED);
  `katoVf1TwistTateEquiv` (the pin as an isomorphism).
* `katoVf1TwistOneEquiv L D : katoVf1 L ≃ₗ katoVf1Twist L D 1` (identity, equivariant).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular
open scoped TensorProduct

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

section Generic

variable {V W : TopRep.{0} ℚ_[2] (GK 2 ⊥)}

/-- **An equivariant isomorphism induces `D_dR(V) ≃ₗ D_dR(W)`** (PROVED). -/
def katoDdREquivOfEquiv (e : V ≃ₗ[ℚ_[2]] W) (he : ∀ g v, e (V.ρ g v) = W.ρ g (e v)) : DdR V ≃ₗ[ℚ_[2]] DdR W :=
  LinearEquiv.ofLinearMap (DdR.map e.toLinearMap he) (DdR.map e.symm.toLinearMap (katoEquiv_symm_equivariant e he))
    (LinearMap.ext fun _ => Subtype.ext (katoTensorMap_symm_apply e _))
    (LinearMap.ext fun _ => Subtype.ext (katoTensorMap_symm_apply e.symm _))

/-- **`IsDeRham` is invariant under equivariant isomorphisms** (PROVED). -/
theorem katoIsDeRham_iff_of_equiv [FiniteDimensional ℚ_[2] V] [FiniteDimensional ℚ_[2] W] (e : V ≃ₗ[ℚ_[2]] W)
    (he : ∀ g v, e (V.ρ g v) = W.ρ g (e v)) : IsDeRham V ↔ IsDeRham W := by
  unfold IsDeRham
  rw [(katoDdREquivOfEquiv e he).finrank_eq, e.finrank_eq]

end Generic

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'}

/-- `katoVf1 L ≃ katoVf1Twist L D 1` (the identity of `ℚ₂ ⊗ L`). -/
def katoVf1TwistOneEquiv (L : KatoLattice W) (D : ℕ) [NeZero D] :
    katoVf1 L ≃ₗ[ℚ_[2]] katoVf1Twist L D 1 :=
  LinearEquiv.refl _ _

theorem katoVf1TwistOneEquiv_equivariant (L : KatoLattice W) (D : ℕ) [NeZero D] :
    ∀ g v, katoVf1TwistOneEquiv L D ((katoVf1 L).ρ g v) =
      (katoVf1Twist L D 1).ρ g (katoVf1TwistOneEquiv L D v) := by
  intro g v
  obtain ⟨v, rfl⟩ := (katoVf1Carrier L).symm.surjective v
  induction v using TensorProduct.inductionOn with
  | tmul q l =>
    change q ⊗ₜ katoL1Rep W L (katoLCIota (katoRGofGK g)) l = q ⊗ₜ katoL1RepTw L D 1 (katoLCIota (katoRGofGK g)) l
    rw [katoL1RepTw_apply, MonoidHom.one_apply, Units.val_one, one_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

variable [E'.IsElliptic]

theorem katoTateIncl_injective_gen (L : KatoLattice W) (cE : ℕ)
    (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W) : Function.Injective (katoTateIncl L cE idx) := by
  intro v w h
  have h2 := congrArg (katoTateMap W) h
  rw [katoTateMap_katoTateIncl, katoTateMap_katoTateIncl] at h2
  apply Subtype.ext
  have h3 : ((2 : ℤ_[2]) ^ cE : ℤ_[2]) • ((v : W.V) - (w : W.V)) = 0 := by rw [smul_sub, h2, sub_self]
  rw [← algebraMap_smul ℚ_[2]] at h3
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[2] ℚ_[2])).2 (pow_ne_zero _ two_ne_zero))
  · exact sub_eq_zero.1 h4

/-- The carrier of `katoVf1Twist L D ψ` (by definition). -/
def katoVf1TwistCarrier (L : KatoLattice W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) :
    katoVf1Twist L D ψ ≃ₗ[ℚ_[2]] ℚ_[2] ⊗[ℤ_[2]] L.L :=
  LinearEquiv.refl _ _

/-- The carrier of `katoTateTwV E' χ` (by definition). -/
def katoTateTwVCarrier (E' : WeierstrassCurve ℚ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) :
    katoTateTwV E' χ ≃ₗ[ℚ_[2]] ℚ_[2] ⊗[ℤ_[2]] ZInQ.Manuscript.RC.Even.ellTate E' katoGTOmega :=
  LinearEquiv.refl _ _

theorem katoVf1TwistTatePin_tmul (L : KatoLattice W) (cE : ℕ)
    (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ)
    (q : ℚ_[2]) (l : L.L) :
    katoTateTwVCarrier E' _ (katoVf1TwistTatePin L cE idx D ψ ((katoVf1TwistCarrier L D ψ).symm (q ⊗ₜ l))) =
      q ⊗ₜ katoTateIncl L cE idx l :=
  rfl

/-- **The pin is surjective** (PROVED): every `t ∈ T₂E′` has a nonzero multiple in `ι(L)`. -/
theorem katoVf1TwistTatePin_surjective (L : KatoLattice W) (cE : ℕ)
    (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) :
    Function.Surjective (katoVf1TwistTatePin L cE idx D ψ) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro y -
  obtain ⟨y, rfl⟩ := (katoTateTwVCarrier E' (ψ.comp (katoCycD D))).symm.surjective y
  induction y using TensorProduct.inductionOn with
  | tmul q t =>
    obtain ⟨s, hs, hsv⟩ := L.exists_smul_mem (katoTateMap W t)
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    have hι : katoTateIncl L cE idx ⟨s • katoTateMap W t, hsv⟩ = ((2 : ℤ_[2]) ^ cE * s) • t := by
      apply katoTateMap_injective W
      rw [katoTateMap_katoTateIncl, map_smul, mul_smul]
    have hc : algebraMap ℤ_[2] ℚ_[2] ((2 : ℤ_[2]) ^ cE * s) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[2] ℚ_[2])).2 (mul_ne_zero (pow_ne_zero _ two_ne_zero) hs0)
    refine ⟨(katoVf1TwistCarrier L D ψ).symm
      ((q * (algebraMap ℤ_[2] ℚ_[2] ((2 : ℤ_[2]) ^ cE * s))⁻¹) ⊗ₜ ⟨s • katoTateMap W t, hsv⟩), ?_⟩
    apply (katoTateTwVCarrier E' (ψ.comp (katoCycD D))).injective
    rw [katoVf1TwistTatePin_tmul, hι, TensorProduct.tmul_smul, LinearEquiv.apply_symm_apply,
      TensorProduct.smul_tmul', Algebra.smul_def, mul_comm (algebraMap ℤ_[2] ℚ_[2] _) _, mul_assoc,
      inv_mul_cancel₀ hc, mul_one]
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem katoVf1TwistTatePin_injective (L : KatoLattice W) (cE : ℕ)
    (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) :
    Function.Injective (katoVf1TwistTatePin L cE idx D ψ) := by
  have : Module.Flat ℤ_[2] ℚ_[2] := IsLocalization.flat ℚ_[2] (nonZeroDivisors ℤ_[2])
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[2]) (katoTateIncl L cE idx)
    (katoTateIncl_injective_gen L cE idx)
  exact h

/-- **The pin as an isomorphism** `U_χ ≃ ℚ₂ ⊗ T₂E′(χ)`. -/
def katoVf1TwistTateEquiv (L : KatoLattice W) (cE : ℕ)
    (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ) :
    katoVf1Twist L D ψ ≃ₗ[ℚ_[2]] katoTateTwV E' (ψ.comp (katoCycD D)) :=
  LinearEquiv.ofBijective (katoVf1TwistTatePin L cE idx D ψ)
    ⟨katoVf1TwistTatePin_injective L cE idx D ψ, katoVf1TwistTatePin_surjective L cE idx D ψ⟩

theorem katoVf1TwistTateEquiv_apply (L : KatoLattice W) (cE : ℕ)
    (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W) (D : ℕ) [NeZero D] (ψ : (ZMod D)ˣ →* ℤˣ)
    (x : katoVf1Twist L D ψ) : katoVf1TwistTateEquiv L cE idx D ψ x = katoVf1TwistTatePin L cE idx D ψ x :=
  rfl

end ZInQ.Manuscript.RC.KatoSupport

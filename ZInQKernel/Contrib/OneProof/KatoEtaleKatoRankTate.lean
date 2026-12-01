import ZInQKernel.Contrib.OneProof.KatoEtaleConeKato
import ZInQKernel.Contrib.OneProof.RC.Even.K16TateConj
import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateLevelsTwist

/-! # Kato's `rank_{ℤ₂} T(χ)⁻` for the curves `W_a`

`Kato1222 H rkTminus` (`KatoEtaleKatoLiterature`) carries `rank_{ℤ₂}(T⁻)` as a natural-number
parameter, and the cone statements `katoCKCone_global` / `katoCKCone_global_of_prop`
(`KatoEtaleConeKato`) use it with the literal value `1`. Here the parameter is written as the rank
it stands for and proved to be `1` for `E = W_a = ellWa a`, `T = T₂(W_a)` (`ellTate`):

* `katoRTTwistRep E χ : Gal(Qb/ℚ) →* End_{ℤ₂}(T₂E)`, `σ ↦ χ(σ) · ρ(σ)`: the representation `T(χ)`;
* `katoRTRankMinus a χ = finrank_{ℤ₂} ker(1 + ρ_χ(c))`, `c = qbConj` (the part of `T(χ)` on which
  complex conjugation acts by `−1`); `katoRT_rankMinus_eq_one : katoRTRankMinus a χ = 1` from
  `finrank_ker_one_add_twist_conj_eq_one`;
* the bridge to the glue's coefficients: `katoRTLevelEquiv : T₂E ⧸ 2ⁿT₂E ≃+ (concA E χ hχ n).V`
  (`ellTateLevelEquivTwist`), Galois equivariant for `ρ_χ` on the left and the action of
  `concA E χ hχ n` on the right (`katoRTLevelEquiv_equivariant`), compatible with the transitions
  `concτA` (`katoRT_concτA_proj`); so the glue's `A_n = concA E χ hχ n` is `T(χ)/2ⁿ` for
  `T(χ) = (ellTate E Qb, katoRTTwistRep E χ)`;
* `katoRTCone_global`, `katoRTCone_global_of_prop`: the cone statements with (12.2.2) stated for
  `rkTminus = katoRTRankMinus a χ` (and, in the literal form, for the pair `(T₂(W_a), ρ_χ)`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct Pointwise

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro

section Rep

variable (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)

/-- **`T(χ)`**: the representation `σ ↦ χ(σ) · ρ(σ)` of `Gal(Qb/ℚ)` on `T₂E`. -/
def katoRTTwistRep : Gal(Qb/ℚ) →* (ellTate E Qb →ₗ[ℤ_[2]] ellTate E Qb) where
  toFun σ := (((χ σ : ℤˣ) : ℤ) : ℤ_[2]) • (ellTateRep E Qb σ).toLinearMap
  map_one' := by
    rw [map_one, map_one, Units.val_one, Int.cast_one, one_smul]
    rfl
  map_mul' σ τ := by
    rw [map_mul, map_mul, Units.val_mul, Int.cast_mul, smul_mul_smul_comm]
    rfl

theorem katoRTTwistRep_apply (σ : Gal(Qb/ℚ)) (t : ellTate E Qb) :
    katoRTTwistRep E χ σ t = (((χ σ : ℤˣ) : ℤ) : ℤ_[2]) • ellTateRep E Qb σ t :=
  rfl

/-- `rank_{ℤ₂} T(χ)⁻ = finrank_{ℤ₂} ker(1 + ρ_χ(c))`, `c = qbConj`. -/
abbrev katoRTRankMinus : ℕ :=
  Module.finrank ℤ_[2] (LinearMap.ker (1 + katoRTTwistRep E χ qbConj))

/-- **`rank_{ℤ₂} T(χ)⁻ = 1`** for `W_a` (`a ≠ 0`). -/
theorem katoRT_rankMinus_eq_one {a : ℚ} (ha : a ≠ 0) : katoRTRankMinus (ellWa a) χ = 1 := by
  have := ellWa_isElliptic ha
  exact finrank_ker_one_add_twist_conj_eq_one χ

/-- Kato (12.2.2) with `rkTminus = rank T(χ)⁻` is Kato (12.2.2) with `rkTminus = 1`. -/
theorem katoRT_kato1222 {a : ℚ} (ha : a ≠ 0) (H : ℕ → Type) [∀ q, AddCommGroup (H q)]
    [∀ q, Module KatoLam (H q)] (h22 : Kato1222 H (katoRTRankMinus (ellWa a) χ)) : Kato1222 H 1 := by
  rw [← katoRT_rankMinus_eq_one χ ha]
  exact h22

/-- The literal form: `KatoProp1222 … (rank T(χ)⁻)` is `KatoProp1222 … 1`. -/
theorem katoRT_prop1222 {a : ℚ} (ha : a ≠ 0) (Ω₀ : Type) [Field Ω₀] [Algebra ℚ Ω₀] (Tχ : Type)
    [AddCommGroup Tχ] [Module ℤ_[2] Tχ] (ρ : (Ω₀ ≃ₐ[ℚ] Ω₀) →* (Tχ →ₗ[ℤ_[2]] Tχ)) (H : ℕ → Type)
    [∀ q, AddCommGroup (H q)] [∀ q, Module KatoLam (H q)]
    (h22 : KatoProp1222 Ω₀ Tχ ρ H (katoRTRankMinus (ellWa a) χ)) : KatoProp1222 Ω₀ Tχ ρ H 1 := by
  rw [← katoRT_rankMinus_eq_one χ ha]
  exact h22

end Rep

section Bridge

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- **The glue's `A_n` is `T(χ)/2ⁿ`**: `T₂E ⧸ 2ⁿT₂E ≃+ concA E χ hχ n` (`ellTateLevelEquivTwist`). -/
def katoRTLevelEquiv (n : ℕ) :
    (ellTate E Qb ⧸ ((2 : ℤ_[2]) ^ n • ⊤ : Submodule ℤ_[2] (ellTate E Qb))) ≃+
      (concA E χ hχ n).obj.V :=
  ellTateLevelEquivTwist E Qb n χ

/-- **Equivariance**: `ρ_χ(σ)` on `T₂E ⧸ 2ⁿ` is the action of `σ` on `concA E χ hχ n`. -/
theorem katoRTLevelEquiv_equivariant (n : ℕ) (σ : Gal(Qb/ℚ)) (t : ellTate E Qb) :
    katoRTLevelEquiv E χ hχ n (Submodule.Quotient.mk (katoRTTwistRep E χ σ t)) =
      ((concA E χ hχ n).obj.ρ σ).asHom.hom (katoRTLevelEquiv E χ hχ n (Submodule.Quotient.mk t)) := by
  rw [katoRTTwistRep_apply, Int.cast_smul_eq_zsmul]
  exact ellTateLevelEquivTwist_mk_twist E Qb n χ σ t

/-- **Transitions**: `concτA` (`P ↦ 2P`) on the projections of `T₂E`. -/
theorem katoRT_concτA_proj (n : ℕ) (t : ellTate E Qb) :
    (concτA E χ hχ n).hom.hom.hom (katoRTLevelEquiv E χ hχ (n + 1) (Submodule.Quotient.mk t)) =
      katoRTLevelEquiv E χ hχ n (Submodule.Quotient.mk t) :=
  ellTorsionTwistTransition_ellTateProjTwist E Qb n χ t

end Bridge

section ConeData

open IsLocalRing ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.TwoAdicCohomology

variable {M : ℕ} [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

variable {Ω : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing ℚ v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  {Ω' : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict ℚ v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict ℚ v (Ω v)) (FractionRing (katoOddPlaceStrict ℚ v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)]
  (T : oddClosedSupport ℚ M → Type) [∀ v, AddCommGroup (T v)] [∀ v, Module ℤ_[2] (T v)]
  [∀ v, Module.Free ℤ_[2] (T v)] [∀ v, Module.Finite ℤ_[2] (T v)]
  [∀ v, DistribMulAction (katoOddPlaceD ℚ v (Ω v) (Ω' v)) (T v)]
  [∀ v, SMulCommClass (katoOddPlaceD ℚ v (Ω v) (Ω' v)) ℤ_[2] (T v)]
  (N : ∀ v, ℕ → DiscMod (katoOddPlaceD ℚ v (Ω v) (Ω' v)))
  (πN : ∀ v n, N v (n + 1) ⟶ N v n)
  (red : ∀ v k, T v →+ (N v k).obj.V)
  (hr : ∀ v k, IsLevelReduction (G := katoOddPlaceI ℚ v (Ω v) (Ω' v)) k (red v k))
  (hπr : ∀ v k t, (πN v k).hom.hom.hom (red v (k + 1) t) = red v k t)
  (hred : ∀ v k t, red v k (k16PlaceFrobLift ℚ v (Ω v) (Ω' v) • t) =
    ((N v k).obj.ρ (k16PlaceFrobLift ℚ v (Ω v) (Ω' v))).asHom.hom (red v k t))
  (ρT : ∀ v, katoOddPlaceD ℚ v (Ω v) (Ω' v) →* AddMonoid.End (T v))
  (hcont : ∀ v, IsTwoAdicContinuous (ρT v))
  (hρ : ∀ v (g : katoOddPlaceD ℚ v (Ω v) (Ω' v)) (t : T v), g • t = ρT v g t)
variable (Pmod : ∀ v, ℕ → DiscMod (katoOddPlaceD ℚ v (Ω v) (Ω' v) ⧸ katoOddPlaceI ℚ v (Ω v) (Ω' v)))
  (πPmod : ∀ v n, Pmod v (n + 1) ⟶ Pmod v n)
  (ePmod : ∀ v n, (Pmod v n).obj.V ≃+ cycLevel n)
  (γ : ∀ v n, katoOddPlaceD ℚ v (Ω v) (Ω' v) ⧸ katoOddPlaceI ℚ v (Ω v) (Ω' v) → CycGroup n)
  (hdeck : ∀ v n, IsModDeckAction (Pmod v n) (ePmod v n) (γ v n))
  (hcPmod : ∀ v n p, ePmod v n ((πPmod v n).hom.hom.hom p) = cycTransition n (ePmod v (n + 1) p))
variable (hNtors : ∀ v n (m : (N v n).obj.V), 2 ^ n • m = 0)

variable (rmulMod : ∀ v n, CycGroup n → (Pmod v n ⟶ Pmod v n))
    (hrmulMod : ∀ v n g p, ePmod v n ((rmulMod v n g).hom.hom.hom p) =
      ePmod v n p * MonoidAlgebra.single g 1)
    (hPmod : ∀ v n (p : (Pmod v n).obj.V), ePmod v n (((Pmod v n).obj.ρ
        (k16PlaceFrobLift ℚ v (Ω v) (Ω' v) :
          katoOddPlaceD ℚ v (Ω v) (Ω' v) ⧸ katoOddPlaceI ℚ v (Ω v) (Ω' v))).asHom.hom p) =
      seqRingLimProj cycTransition n (((cycFrobUnit (katoK16PlaceQ ℚ v)
          (katoK16PlaceQ_odd ℚ v (Ω v) (Ω' v)))⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        ePmod v n p)
    (ιs : ∀ v n, (katoGapANFunctor ℚ v (Ω v) (Ω' v)).obj (concX (M := M) E χ hχ n) ≅
      levelTwist (katoOddPlaceI ℚ v (Ω v) (Ω' v)) (Pmod v n) (N v n))
    (hτ : ∀ v n, (katoGapANFunctor ℚ v (Ω v) (Ω' v)).map
        (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n) ≫
          (ιs v n).hom =
      (ιs v (n + 1)).hom ≫ levelTwistMap (katoOddPlaceI ℚ v (Ω v) (Ω' v)) (πN v n) (πPmod v n))
    (hg : ∀ v n g, (katoGapANFunctor ℚ v (Ω v) (Ω' v)).map
        (coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n
          (MonoidAlgebra.single g 1)).asHom ≫
        (ιs v n).hom =
      (ιs v n).hom ≫ tensMapRight (N v n)
        ((inflationFunctor (katoOddPlaceI ℚ v (Ω v) (Ω' v))).map (rmulMod v n g)))
    (hNfin : ∀ v n,
      Finite ((katoGapANFunctor ℚ v (Ω v) (Ω' v)).obj (concX (M := M) E χ hχ n)).obj.V)
    (hrk : ∀ v, Module.finrank ℤ_[2] (T v) = 2)
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R))

variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra cycIwasawaRing K]
  [IsScalarTower cycIwasawaRing R K] [IsFractionRing cycIwasawaRing K]

include K in
/-- **The cone statement with `rank_{ℤ₂} T(χ)⁻` written out**: for `E = W_a` (`a ≠ 0`), Kato (12.2.1),
(12.2.2) with `rkTminus = finrank ker(1 + ρ_χ(c))` and `KatoH2Torsion` give `rank_R C.Mj = 1`,
finiteness of `C.Mj`, `C.H2j`, and torsion of `C.H2j`. -/
theorem katoRTCone_global {a : ℚ} (hE : E = ellWa a) (ha : a ≠ 0)
    (h21 : Kato1221 (katoCKH M E χ hχ)) (h22 : Kato1222 (katoCKH M E χ hχ) (katoRTRankMinus E χ))
    (htor : KatoH2Torsion (katoCKH M E χ hχ)) :
    Module.finrank R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj = 1 ∧ Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj ∧
      Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j ∧ Module.IsTorsion R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j := by
  have h1 : katoRTRankMinus E χ = 1 := hE ▸ katoRT_rankMinus_eq_one χ ha
  rw [h1] at h22
  exact katoCKCone_global E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 K h21 h22 htor

include K in
/-- **The literal form with `T(χ) = (T₂E, ρ_χ)`**: Kato's (12.2.1), (12.2.2) as implications from his
hypotheses on `T(χ)`, for the pair `(ellTate E Qb, katoRTTwistRep E χ)` and with
`rkTminus = finrank ker(1 + ρ_χ(c))`, for `E = W_a` (`a ≠ 0`). -/
theorem katoRTCone_global_of_prop {a : ℚ} (hE : E = ellWa a) (ha : a ≠ 0)
    (hP21 : KatoProp1221 Qb (ellTate E Qb) (katoRTTwistRep E χ) (katoCKH M E χ hχ))
    (hP22 : KatoProp1222 Qb (ellTate E Qb) (katoRTTwistRep E χ) (katoCKH M E χ hχ)
      (katoRTRankMinus E χ))
    (hT : KatoGlobalTHyp Qb (ellTate E Qb) (katoRTTwistRep E χ))
    (htor : KatoH2Torsion (katoCKH M E χ hχ)) :
    Module.finrank R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj = 1 ∧ Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).Mj ∧
      Module.Finite R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j ∧ Module.IsTorsion R (katoGLCone E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2).H2j := by
  have h1 : katoRTRankMinus E χ = 1 := hE ▸ katoRT_rankMinus_eq_one χ ha
  rw [h1] at hP22
  exact katoCKCone_global_of_prop E χ hχ T N πN red hr hπr hred ρT hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hNfin hrk R hR h2 K Qb (ellTate E Qb) (katoRTTwistRep E χ) hP21 hP22 hT htor

end ConeData

end ZInQ.Manuscript.RC.KatoSupport

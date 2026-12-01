import ZInQKernel.Contrib.OneProof.K16IwasawaGlueMod

/-! # The local cone maps of `katoK16ConeDataMod` and their determinants

For the cone data `C := katoK16ConeDataMod …` (and so for `katoK16ConeDataConc` and
`katoK16EllConeData`, which are instances of it), at every deleted odd place `q`:

* `katoK16ConeDataMod_W` / `katoK16ConeDataMod_φ` (by `rfl`): `C.W q = R ⊗ (Λ ⊗ W̄_q)` and
  `C.φ q = (cycCone (badFreeFr W_q FrW_q) σ_q).baseChange R`, where `W_q = katoK16CurveW`
  (`= T^{N'} ⧸ (F − 1)`), `FrW_q = katoK16ModFrW` (`q⁻¹ • F̄r`, L4's `badFrobW`) and
  `σ_q = cycFrobUnit q`, `q = #κ(v)`; that is, `C.φ q = 1 − σ_q⁻¹ F̄r` on `R ⊗ W̄_q`;
* `katoK16ConeDataMod_det`: `det (C.φ q) = algebraMap Λ R (badConeDet W_q FrW_q σ_q)`;
* `katoK16ConeDataMod_det_ne_zero`: `det (C.φ q) ≠ 0` (all places, in particular the old bad
  ones);
* `katoEulerFactor a c q hq = 1 − (a c q⁻¹) σ_q⁻¹ + q⁻¹ σ_q⁻²` in `Λ` (tex (K9)).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Any

/-- **`det (C.φ q) ≠ 0`** for every cone datum over a domain (from the injectivity `C.hφ`). -/
theorem katoK16ConeData_det_ne_zero {R : Type} [CommRing R] [IsDomain R] (C : K16ConeData R)
    (q : C.ι) : LinearMap.det (C.φ q) ≠ 0 := by
  let := C.acgW q
  let := C.modW q
  have := C.freeW q
  have := C.finW q
  exact (ZInQ.Manuscript.RC.K16Shapiro.injective_iff_det_ne_zero _).mp (C.hφ q)

end Any

section Euler

/-- **The Euler factor** `E_q(χ) = 1 − (a c q⁻¹) σ_q⁻¹ + q⁻¹ σ_q⁻²` in `Λ` (tex (K9), lines
7013–7019; Kato, Astérisque 295, 13.1, pp. 224–225: `P_q(X) = det(1 − Fr_q X | Tχ)` evaluated at
`q⁻¹ σ_q⁻¹`, which for `charpoly(Fr₀ | T) = X² − a X + q` and `c² = 1` is this element). Here
`σ_q = cycFrobUnit q` (`κ(Frob_q)`, arithmetic normalization), `q⁻¹ = qinvZ2 q ∈ ℤ₂` (`q` odd),
`a = a_q`, `c = χ` at the Frobenius element, and the scalars act through
`instAlgebraPadicIntCycIwasawaRing`. Open obligation: the identification (E.1) via Kato 8.12
must produce this same element. -/
def katoEulerFactor (a : ℤ) (c : ℤ_[2]) (q : ℕ) (hq : Odd q) : cycIwasawaRing :=
  1 - algebraMap ℤ_[2] cycIwasawaRing (((a : ℤ) : ℤ_[2]) * c * qinvZ2 q hq) *
      (((cycFrobUnit (q : ℤ) (by exact_mod_cast hq.natCast))⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) +
    algebraMap ℤ_[2] cycIwasawaRing (qinvZ2 q hq) *
      (((cycFrobUnit (q : ℤ) (by exact_mod_cast hq.natCast))⁻¹ : cycIwasawaRingˣ) :
        cycIwasawaRing) ^ 2

end Euler

section Mod

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]
  {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n}
  {act : ∀ n, cycLevel n →+* End (X n)}

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

variable {Ω : oddClosedSupport K M → Type} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing K v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  {Ω' : oddClosedSupport K M → Type} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing K v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict K v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict K v (Ω v)) (FractionRing (katoOddPlaceStrict K v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)]
  (T : oddClosedSupport K M → Type) [∀ v, AddCommGroup (T v)] [∀ v, Module ℤ_[2] (T v)]
  [∀ v, Module.Free ℤ_[2] (T v)] [∀ v, Module.Finite ℤ_[2] (T v)]
  [∀ v, DistribMulAction (katoOddPlaceD K v (Ω v) (Ω' v)) (T v)]
  [∀ v, SMulCommClass (katoOddPlaceD K v (Ω v) (Ω' v)) ℤ_[2] (T v)]
  (N : ∀ v, ℕ → DiscMod (katoOddPlaceD K v (Ω v) (Ω' v)))
  (πN : ∀ v n, N v (n + 1) ⟶ N v n)
  (red : ∀ v k, T v →+ (N v k).obj.V)
  (hr : ∀ v k, IsLevelReduction (G := katoOddPlaceI K v (Ω v) (Ω' v)) k (red v k))
  (hπr : ∀ v k t, (πN v k).hom.hom.hom (red v (k + 1) t) = red v k t)
  (hred : ∀ v k t, red v k (k16PlaceFrobLift K v (Ω v) (Ω' v) • t) =
    ((N v k).obj.ρ (k16PlaceFrobLift K v (Ω v) (Ω' v))).asHom.hom (red v k t))
  (ρT : ∀ v, katoOddPlaceD K v (Ω v) (Ω' v) →* AddMonoid.End (T v))
  (hcont : ∀ v, IsTwoAdicContinuous (ρT v))
  (hρ : ∀ v (g : katoOddPlaceD K v (Ω v) (Ω' v)) (t : T v), g • t = ρT v g t)

variable (Pmod : ∀ v, ℕ → DiscMod (katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v)))
  (πPmod : ∀ v n, Pmod v (n + 1) ⟶ Pmod v n)
  (ePmod : ∀ v n, (Pmod v n).obj.V ≃+ cycLevel n)
  (γ : ∀ v n, katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v) → CycGroup n)
  (hdeck : ∀ v n, IsModDeckAction (Pmod v n) (ePmod v n) (γ v n))
  (hcPmod : ∀ v n p, ePmod v n ((πPmod v n).hom.hom.hom p) = cycTransition n (ePmod v (n + 1) p))

variable (hNtors : ∀ v n (m : (N v n).obj.V), 2 ^ n • m = 0)

variable (rmulMod : ∀ v n, CycGroup n → (Pmod v n ⟶ Pmod v n))
  (hrmulMod : ∀ v n g p, ePmod v n ((rmulMod v n g).hom.hom.hom p) =
    ePmod v n p * MonoidAlgebra.single g 1)
  (hPmod : ∀ v n (p : (Pmod v n).obj.V), ePmod v n (((Pmod v n).obj.ρ
      (k16PlaceFrobLift K v (Ω v) (Ω' v) :
        katoOddPlaceD K v (Ω v) (Ω' v) ⧸ katoOddPlaceI K v (Ω v) (Ω' v))).asHom.hom p) =
    seqRingLimProj cycTransition n (((cycFrobUnit (katoK16PlaceQ K v)
        (katoK16PlaceQ_odd K v (Ω v) (Ω' v)))⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
      ePmod v n p)
  (ιs : ∀ v n, (katoGapANFunctor K v (Ω v) (Ω' v)).obj (X n) ≅
    levelTwist (katoOddPlaceI K v (Ω v) (Ω' v)) (Pmod v n) (N v n))
  (hτ : ∀ v n, (katoGapANFunctor K v (Ω v) (Ω' v)).map (τ n) ≫ (ιs v n).hom =
    (ιs v (n + 1)).hom ≫ levelTwistMap (katoOddPlaceI K v (Ω v) (Ω' v)) (πN v n) (πPmod v n))
  (hg : ∀ v n g, (katoGapANFunctor K v (Ω v) (Ω' v)).map (act n (MonoidAlgebra.single g 1)).asHom ≫
      (ιs v n).hom =
    (ιs v n).hom ≫ tensMapRight (N v n)
      ((inflationFunctor (katoOddPlaceI K v (Ω v) (Ω' v))).map (rmulMod v n g)))
  (hc : IsCompatAction cycTransition X τ act)
  (htors : ∀ n, ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 (X n) = 0)
  (hNfin : ∀ v n, Finite ((katoGapANFunctor K v (Ω v) (Ω' v)).obj (X n)).obj.V)
  (hrk : ∀ v, Module.finrank ℤ_[2] (T v) = 2)
  (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
  (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R))

/-- `W̄_q` and `σ_q` of the cone at `q`. -/
abbrev katoK16ModFr (q : oddClosedSupport K M) :=
  badFreeFr (katoK16CurveW (Ω := Ω) (Ω' := Ω') T q) (katoK16ModFrW T N red hr q)

/-- `σ_q = cycFrobUnit q`, `q = #κ(v)`. -/
abbrev katoK16ModSigma (q : oddClosedSupport K M) : cycIwasawaRingˣ :=
  cycFrobUnit (katoK16PlaceQ K q) (katoK16PlaceQ_odd K q (Ω q) (Ω' q))

/-- **The module of the cone at `q`** (by `rfl`): `R ⊗ (Λ ⊗ W̄_q)`. -/
theorem katoK16ConeDataMod_W
    (q : (katoK16ConeDataMod (X := X) (τ := τ) (act := act) T N πN red hr hπr hred ρT hcont hρ Pmod
      πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hc htors hNfin hrk R hR
      h2).ι) :
    (katoK16ConeDataMod (X := X) (τ := τ) (act := act) T N πN red hr hπr hred ρT hcont hρ Pmod
      πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hc htors hNfin hrk R hR
      h2).W q =
      TensorProduct cycIwasawaRing R
        (TensorProduct ℤ_[2] cycIwasawaRing (badFree (katoK16CurveW (Ω := Ω) (Ω' := Ω') T q))) :=
  rfl

/-- **The cone map at `q`** (by `rfl`): `C.φ q = (1 − σ_q⁻¹ F̄r_q)` base-changed to `R`. -/
theorem katoK16ConeDataMod_φ
    (q : (katoK16ConeDataMod (X := X) (τ := τ) (act := act) T N πN red hr hπr hred ρT hcont hρ Pmod
      πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hc htors hNfin hrk R hR
      h2).ι) :
    HEq ((katoK16ConeDataMod (X := X) (τ := τ) (act := act) T N πN red hr hπr hred ρT hcont hρ Pmod
      πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hc htors hNfin hrk R hR
      h2).φ q)
      ((cycCone (katoK16ModFr T N red hr q) (katoK16ModSigma (Ω := Ω) (Ω' := Ω') q)).baseChange R) :=
  HEq.rfl

/-- **`det (C.φ q) = algebraMap Λ R (badConeDet W_q FrW_q σ_q)`.** -/
theorem katoK16ConeDataMod_det
    (q : (katoK16ConeDataMod (X := X) (τ := τ) (act := act) T N πN red hr hπr hred ρT hcont hρ Pmod
      πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hc htors hNfin hrk R hR
      h2).ι) :
    LinearMap.det ((katoK16ConeDataMod (X := X) (τ := τ) (act := act) T N πN red hr hπr hred ρT
      hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hc htors
      hNfin hrk R hR h2).φ q) =
      algebraMap cycIwasawaRing R
        (badConeDet (katoK16CurveW (Ω := Ω) (Ω' := Ω') T q) (katoK16ModFrW T N red hr q)
          (katoK16ModSigma (Ω := Ω) (Ω' := Ω') q)) :=
  haveI := katoK16CurveW_finite (Ω := Ω) (Ω' := Ω') T q
  LinearMap.det_baseChange
    (cycCone (katoK16ModFr T N red hr q) (katoK16ModSigma (Ω := Ω) (Ω' := Ω') q))

/-- **`det (C.φ q) ≠ 0`** at every deleted odd place. -/
theorem katoK16ConeDataMod_det_ne_zero
    (q : (katoK16ConeDataMod (X := X) (τ := τ) (act := act) T N πN red hr hπr hred ρT hcont hρ Pmod
      πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hc htors hNfin hrk R hR
      h2).ι) :
    LinearMap.det ((katoK16ConeDataMod (X := X) (τ := τ) (act := act) T N πN red hr hπr hred ρT
      hcont hρ Pmod πPmod ePmod γ hdeck hcPmod hNtors rmulMod hrmulMod hPmod ιs hτ hg hc htors
      hNfin hrk R hR h2).φ q) ≠ 0 :=
  katoK16ConeData_det_ne_zero _ q

end Mod

end ZInQ.Manuscript.RC.KatoSupport

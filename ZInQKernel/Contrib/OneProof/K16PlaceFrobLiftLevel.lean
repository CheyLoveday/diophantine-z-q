import ZInQKernel.Contrib.OneProof.K16PlaceFrobLift
import ZInQKernel.Contrib.OneProof.K16LocalConeLevelCoh
import ZInQKernel.Contrib.OneProof.K16CycProjBridge
import ZInQKernel.Contrib.OneProof.K16LocalConeGalois

/-!
# The level and rational K16 local-cone statements at the odd place, tame relation discharged

Setting of `K16PlaceFrobLift`: `D = katoOddPlaceD`, `I = katoOddPlaceI`, `q = #κ`,
`N' = k16PlaceN'`, `F = k16PlaceF`, `Φ ∈ D` any lift of `katoOddPlaceFrob`.

* `k16Place_compactSpace`, `k16Place_t2Space`, `k16Place_totallyDisconnectedSpace`: `D` is a
  profinite group (used as local instances below);
* `k16Place_q_odd`: `q` is odd (from `frobLift_q_odd`);
* `k16Place_levelCohEquiv_frob_inv`: `levelCohEquiv_frob_inv` at the odd place with
  `hq = k16Place_hq` and the tame relation `k16Place_htame`;
* `k16Place_levelCycEquiv_frob_sub`, `k16Place_levelCycEquiv_frob_sub_deck`: the same for
  `levelCycEquiv_frob_sub` and `levelCycEquiv_frob_sub_deck` (oddness of `q` discharged);
* `k16Place_frobCocycle_compat_I`: Frobenius on `H¹(I_v, M)` (trivial action) is `q⁻¹ Fr_M`;
  `k16Place_contH1PullEquiv_frob`: the `H¹` transport carries `conjInv I_v Φ` to `frobConj Φ`;
* `k16Place_galois_inactive_rational`: `galois_inactive_rational` at the odd place (field
  level, inertia `Gal(Ω'/Kˢʰ)`), all hypotheses on the Frobenius lift discharged.
-/

universe u w x y

noncomputable section

attribute [local instance] IsSepClosure.sep_closed

namespace ZInQ.Contrib.K16LocalCone

open IsLocalRing StrictHenselizationGalois ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.TwoAdicCohomology ZInQ.Contrib.TwoAdicInertia CategoryTheory
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TwistedCoefficients ZInQ.Manuscript.RC.IwasawaLimit
  Polynomial ZInQ.Contrib.DiscreteTensor

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- `D_v` is compact. -/
theorem k16Place_compactSpace : CompactSpace (katoOddPlaceD K v Ω Ω') :=
  compactSpace_decomp (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'

omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- `D_v` is Hausdorff. -/
theorem k16Place_t2Space : T2Space (katoOddPlaceD K v Ω Ω') :=
  have _hsc : IsSepClosure (FractionRing (katoOddPlaceLocalRing K v)) Ω' :=
    isSepClosure (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceLocalRing K v))
      (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  have : Algebra.IsIntegral (FractionRing (katoOddPlaceLocalRing K v)) Ω' :=
    ⟨Algebra.IsSeparable.isIntegral _⟩
  have : T2Space Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)) := krullTopology_t2
  inferInstance

omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- `D_v` is totally disconnected. -/
theorem k16Place_totallyDisconnectedSpace : TotallyDisconnectedSpace (katoOddPlaceD K v Ω Ω') :=
  have _hsc : IsSepClosure (FractionRing (katoOddPlaceLocalRing K v)) Ω' :=
    isSepClosure (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceLocalRing K v))
      (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  have : Algebra.IsIntegral (FractionRing (katoOddPlaceLocalRing K v)) Ω' :=
    ⟨Algebra.IsSeparable.isIntegral _⟩
  inferInstance

attribute [local instance] k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

include Ω Ω' in
/-- `#κ` is odd. -/
theorem k16Place_q_odd : Odd (Nat.card (ResidueField (katoOddPlaceLocalRing K v))) :=
  frobLift_q_odd (k16PlaceIVD K v Ω Ω')
    ((k16PlaceFrobLift K v Ω Ω' : katoOddPlaceD K v Ω Ω') :
      Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) _
    (k16Place_hres K v Ω Ω' _ (k16PlaceFrobLift_mk K v Ω Ω'))

/-- **`levelCohEquiv_frob_inv` at the K16 odd place**: for a lift `Φ` of `katoOddPlaceFrob`,
`e(Φ · x) = ((qinv • Fr_N) ⊗ s)(e x)` with the explicit `N'`, `F` of `k16Place_hq`. -/
theorem k16Place_levelCohEquiv_frob_inv (P : DiscMod (katoOddPlaceD K v Ω Ω' ⧸
      katoOddPlaceI K v Ω Ω')) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
    (N : DiscMod (katoOddPlaceD K v Ω Ω'))
    (htriv : ∀ (g : katoOddPlaceI K v Ω Ω') (m : N.obj.V), g • m = m) (hN : IsTwoPrimary N.obj.V)
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (qinv : ℕ)
    (hqinv : ∀ n : N.obj.V, (qinv * Nat.card (ResidueField (katoOddPlaceLocalRing K v))) • n = n)
    (z : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (levelTwist (katoOddPlaceI K v Ω Ω') P N)).obj.V) :
    levelCohEquiv (katoOddPlaceI K v Ω Ω') P (k16Place_hq K v Ω Ω') N htriv hN
        (((subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (levelTwist (katoOddPlaceI K v Ω Ω') P N)).obj.ρ
          (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom z) =
      TensorProduct.map (qinv • rhoL N.obj Φ)
        (rhoL P.obj (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω'))
        (levelCohEquiv (katoOddPlaceI K v Ω Ω') P (k16Place_hq K v Ω Ω') N htriv hN z) :=
  levelCohEquiv_frob_inv (katoOddPlaceI K v Ω Ω') P (k16Place_hq K v Ω Ω') N htriv hN Φ _ qinv
    (k16Place_htame K v Ω Ω' Φ hΦ) hqinv z

/-- **`levelCycEquiv_frob_sub` at the K16 odd place.** -/
theorem k16Place_levelCycEquiv_frob_sub (P : DiscMod (katoOddPlaceD K v Ω Ω' ⧸
      katoOddPlaceI K v Ω Ω')) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
    {ι : Type} [Fintype ι] (n : ℕ) {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
    (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)
    (N : DiscMod (katoOddPlaceD K v Ω Ω'))
    (htriv : ∀ (g : katoOddPlaceI K v Ω Ω') (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (qinv : ℕ)
    (hqinv : ∀ m : N.obj.V, (qinv * Nat.card (ResidueField (katoOddPlaceLocalRing K v))) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : katoOddPlaceD K v Ω Ω' ⧸
        katoOddPlaceI K v Ω Ω')).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (z : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (levelTwist (katoOddPlaceI K v Ω Ω') P N)).obj.V) :
    levelCycEquiv (katoOddPlaceI K v Ω Ω') P n (k16Place_hq K v Ω Ω') N htriv eN eP
        (((subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (levelTwist (katoOddPlaceI K v Ω Ω') P N)).obj.ρ
          (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom z - z) =
      -cycConeN b Fr σ n
        (levelCycEquiv (katoOddPlaceI K v Ω Ω') P n (k16Place_hq K v Ω Ω') N htriv eN eP z) :=
  levelCycEquiv_frob_sub (katoOddPlaceI K v Ω Ω') P n b Fr σ (k16Place_hq K v Ω Ω') N htriv eN eP
    Φ _ qinv (k16Place_htame K v Ω Ω' Φ hΦ) hqinv hFr hP z

/-- **`levelCycEquiv_frob_sub_deck` at the K16 odd place**: the oddness of `q = #κ` and the
tame relation are discharged. -/
theorem k16Place_levelCycEquiv_frob_sub_deck (P : DiscMod (katoOddPlaceD K v Ω Ω' ⧸
      katoOddPlaceI K v Ω Ω')) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
    {ι : Type} [Fintype ι] (n : ℕ) {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
    (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W)
    (N : DiscMod (katoOddPlaceD K v Ω Ω'))
    (htriv : ∀ (g : katoOddPlaceI K v Ω Ω') (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (qinv : ℕ)
    (hqinv : ∀ m : N.obj.V, (qinv * Nat.card (ResidueField (katoOddPlaceLocalRing K v))) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (χ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω' →* (ZMod (2 ^ (n + 2)))ˣ)
    (hPdeck : ∀ g y, eP ((P.obj.ρ g).asHom.hom (eP.symm y)) = deckActInt n χ g y)
    (hχΦ : (χ (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') : ZMod (2 ^ (n + 2))) =
      Nat.card (ResidueField (katoOddPlaceLocalRing K v)))
    (z : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (levelTwist (katoOddPlaceI K v Ω Ω') P N)).obj.V) :
    levelCycEquiv (katoOddPlaceI K v Ω Ω') P n (k16Place_hq K v Ω Ω') N htriv eN eP
        (((subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (levelTwist (katoOddPlaceI K v Ω Ω') P N)).obj.ρ
          (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom z - z) =
      -cycConeN b Fr (cycFrobUnit (Nat.card (ResidueField (katoOddPlaceLocalRing K v)) : ℤ)
          ((Int.odd_coe_nat _).2 (k16Place_q_odd K v Ω Ω'))) n
        (levelCycEquiv (katoOddPlaceI K v Ω Ω') P n (k16Place_hq K v Ω Ω') N htriv eN eP z) :=
  levelCycEquiv_frob_sub_deck (katoOddPlaceI K v Ω Ω') P n b Fr (k16Place_hq K v Ω Ω') N htriv
    eN eP Φ _ qinv _ (k16Place_htame K v Ω Ω' Φ hΦ) hqinv hFr χ hPdeck hχΦ z

/-- **`galois_inactive_rational` at the K16 odd place** (field level, inertia `Gal(Ω'/Kˢʰ)`),
with `q = #κ` and every hypothesis on the Frobenius lift `Φ` discharged. -/
theorem k16Place_galois_inactive_rational (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    {T : Type w} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
    [hact : ∀ n, DistribMulAction Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω))
      (levelQ (maximalIdeal ℤ_[2]) T n)]
    (htriv : ∀ n (g : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)))
      (m : levelQ (maximalIdeal ℤ_[2]) T n), g • m = m)
    (b : Module.Basis (Fin 2) ℤ_[2] T) (Fr₀ : T →ₗ[ℤ_[2]] T) (a : ℤ_[2])
    (hchar : Fr₀.charpoly = X ^ 2 - C a * X +
      C ((Nat.card (ResidueField (katoOddPlaceLocalRing K v)) : ℕ) : ℤ_[2]))
    (χq qinv : ℤ_[2]) (hχ : χq ^ 2 = 1)
    (hqinv : ((Nat.card (ResidueField (katoOddPlaceLocalRing K v)) : ℕ) : ℤ_[2]) * qinv = 1)
    {K' : Type x} [CommRing K'] [Algebra ℤ_[2] K'] {Γ : Type y} [CommGroup Γ] (σ : Γ) :
    haveI : Algebra.IsIntegral (FractionRing (katoOddPlaceStrict K v Ω)) Ω' :=
      ⟨Algebra.IsSeparable.isIntegral _⟩
    ∃ (F : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)))
      (hq : HasTwoAdicFrobenius (k16PlaceKummerN K v Ω Ω') F),
      (∀ z : seqLim (A := h1Level Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)) T)
          (h1TransLin htriv),
        ∃ hmem : (fun n => frobH1 htriv
            (frobConj (Φ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
              (k16Place_hΦK K v Ω Ω' Φ))
            (frobConj_continuous _ (k16Place_hΦK K v Ω Ω' Φ)) (χq • Fr₀) n (z.1 n)) ∈
            seqLim (A := h1Level Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)) T)
              (h1TransLin htriv),
          tateH1Equiv hq htriv b ⟨_, hmem⟩ = ((χq * qinv) • Fr₀) (tateH1Equiv hq htriv b z)) ∧
      LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ (1 : K') •
          ((χq * qinv) • Fr₀).baseChange (MonoidAlgebra K' Γ)) =
        1 - MonoidAlgebra.single σ⁻¹ (algebraMap ℤ_[2] K' (a * χq * qinv)) +
          MonoidAlgebra.single (σ⁻¹ ^ 2) (algebraMap ℤ_[2] K' qinv) ∧
      LinearMap.det (1 - MonoidAlgebra.single σ⁻¹ (1 : K') •
          ((χq * qinv) • Fr₀).baseChange (MonoidAlgebra K' Γ)) =
        eulerFactorL4 (revCharPoly (algebraMap ℤ_[2] K' (a * χq))
          (algebraMap ℤ_[2] K' (Nat.card (ResidueField (katoOddPlaceLocalRing K v)) : ℕ)))
          (algebraMap ℤ_[2] K' qinv) σ :=
  galois_inactive_rational (k16PlaceIVD K v Ω Ω') _ (k16Place_hΦK K v Ω Ω' Φ)
    (k16Place_hϖ K v Ω Ω' Φ) _ (k16Place_hres K v Ω Ω' Φ hΦ) htriv b Fr₀ a hchar χq qinv hχ
    hqinv σ

/-- **Frobenius on `H¹(I_v, M)` at the K16 place** (`frobCocycle_compat` on Mathlib's inertia
subgroup with `ψ = conjInv I_v Φ`, the explicit `N'`, `F`, and the tame relation discharged):
`q • (Φ · f)(F) = Fr_M (f F)`. -/
theorem k16Place_frobCocycle_compat_I (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    {A : Type u} [AddCommGroup A] [DistribMulAction (katoOddPlaceI K v Ω Ω') A]
    (htriv : ∀ (g : katoOddPlaceI K v Ω Ω') (m : A), g • m = m) (hA : IsTwoPrimary A)
    (FrM : A →+ A) (f : contCocycles1 (katoOddPlaceI K v Ω Ω') A) :
    Nat.card (ResidueField (katoOddPlaceLocalRing K v)) •
        evalAt (k16PlaceF K v Ω Ω') (frobCocycle htriv (conjInv (katoOddPlaceI K v Ω Ω') Φ)
          (continuous_conjInv _ Φ) FrM f) =
      FrM (evalAt (k16PlaceF K v Ω Ω') f) :=
  frobCocycle_compat (k16Place_hq K v Ω Ω') htriv hA _ _ FrM _ (k16Place_htame K v Ω Ω' Φ hΦ) f

/-- **The `H¹` transport intertwines the two Frobenius actions**: pulling back along
`Gal(Ω'/Kˢʰ) ≃ₜ* I_v` carries `frobCocycle (conjInv I_v Φ)` to `frobCocycle (frobConj Φ)`. -/
theorem k16Place_contH1PullEquiv_frob (Φ : katoOddPlaceD K v Ω Ω')
    {A : Type u} [AddCommGroup A] [DistribMulAction (katoOddPlaceI K v Ω Ω') A]
    [DistribMulAction Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)) A]
    (htrivI : ∀ (g : katoOddPlaceI K v Ω Ω') (m : A), g • m = m)
    (htrivG : ∀ (g : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω))) (m : A), g • m = m)
    (FrM : A →+ A) (f : contCocycles1 (katoOddPlaceI K v Ω Ω') A) :
    haveI : Algebra.IsIntegral (FractionRing (katoOddPlaceStrict K v Ω)) Ω' :=
      ⟨Algebra.IsSeparable.isIntegral _⟩
    contH1PullEquiv (katoOddPlaceInertiaEquivI K v Ω Ω') (fun g m => by rw [htrivI, htrivG])
        (QuotientAddGroup.mk (frobCocycle htrivI (conjInv (katoOddPlaceI K v Ω Ω') Φ)
          (continuous_conjInv _ Φ) FrM f)) =
      QuotientAddGroup.mk (frobCocycle htrivG
        (frobConj (Φ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
          (k16Place_hΦK K v Ω Ω' Φ)) (frobConj_continuous _ (k16Place_hΦK K v Ω Ω' Φ)) FrM
        (contCocycles1Pull (katoOddPlaceInertiaEquivI K v Ω Ω')
          (fun g m => by rw [htrivI, htrivG]) f)) :=
  contH1PullEquiv_frobCocycle _ _ htrivG htrivI _ _ _ _ (k16Place_conjInv_eq K v Ω Ω' Φ) FrM f

end ZInQ.Contrib.K16LocalCone

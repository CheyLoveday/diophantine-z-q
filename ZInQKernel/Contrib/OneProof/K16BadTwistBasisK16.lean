import ZInQKernel.Contrib.OneProof.K16BadTwistBasis
import ZInQKernel.Contrib.OneProof.K16BadTwistBasisGeom
import ZInQKernel.Contrib.OneProof.K16PlaceInvLift
import ZInQKernel.Contrib.OneProof.K16DeletedPlaceSpecialActive

/-!
# The single-basis wrapper of `badTwistApproxT` at the K16 place, and the active place

Setting of `K16PlaceInvLift` (universe `0`): `D = katoOddPlaceD`, `I = katoOddPlaceI`,
`N' = k16PlaceN'`, `F = k16PlaceF`, `q = #κ` (`κ` the residue field of `R`).

## A2: the wrapper at the K16 place
For `T` with a finite `ℤ₂`-basis `b`, a `D`-action commuting with `ℤ₂` and agreeing with the
`2`-adically continuous `ρT`, and a lift `Φ ∈ D` of `katoOddPlaceFrob` (`hΦ`):

* **`k16Place_badTwistApprox`**: `badTwistApproxBasis` with `hq = k16Place_hq`,
  `hψN = k16Place_conjInv_mem_N'`, `q = Nat.card κ`, `hodd = k16Place_q_odd`,
  `htame = k16Place_htame Φ hΦ`; remaining data: the `P`-side (`P`, `πP`, `eP`, `σ`, `hP`, `hcP`);
* `k16Place_badTwistKerApprox`, `k16Place_badTwistCokApprox`: kernel and cokernel forms;
* `k16Place_badTwistKerLam`, `k16Place_badTwistCokLam`: the `Λ`-linear kernel and cokernel maps.

## Active place (`K16DeletedPlaceSpecialActive` at `F = k16PlaceF`, `N = k16PlaceN'`)
With `hFα` discharged by `k16Place_F_moves_sqrt`: `k16Place_active_F_neg`,
`k16Place_active_two_smul`, `k16Place_active_badFree_eq_zero`, `k16Place_active_torsExp_le_one`,
**`k16Place_active_badConeDet`** (`= 1`), and `k16Place_active_invNSub_eq_top` (with
`k16Place_hq`).

Local instances: `D` compact, Hausdorff, totally disconnected, and the two algebra instances of the
base files.
-/

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory IsLocalRing ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.TwistedCoefficients
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.ProcyclicCohomology

variable (K : Type) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

attribute [local instance] k16Place_compactSpace k16Place_t2Space
  k16Place_totallyDisconnectedSpace

section Wrapper

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
  (ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T) (hT : IsTwoAdicContinuous ρT)
  [DistribMulAction (katoOddPlaceD K v Ω Ω') T] [SMulCommClass (katoOddPlaceD K v Ω Ω') ℤ_[2] T]
  (hρ : ∀ (g : katoOddPlaceD K v Ω Ω') (t : T), g • t = ρT g t)
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T)
  (P : ℕ → DiscMod (katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω'))
  [∀ k, Module.Free ℤ (P k).obj.V] [∀ k, Module.Finite ℤ (P k).obj.V] [Module.Finite ℤ_[2] T]

/-- **A2: the single-basis wrapper at the K16 place**: `badTwistApproxBasis` at
`D = katoOddPlaceD`, `I = katoOddPlaceI`, `N' = k16PlaceN'`, `F = k16PlaceF`, `q = #κ`, for a
lift `Φ` of `katoOddPlaceFrob`. -/
def k16Place_badTwistApprox (πP : ∀ k, P (k + 1) ⟶ P k)
    (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k)) (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (σ : cycIwasawaRingˣ)
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ
        (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p)) :=
  badTwistApproxBasis (katoOddPlaceI K v Ω Ω') ρT hT hρ b P (k16Place_hq K v Ω Ω') πP eP Φ
    (k16Place_conjInv_mem_N' K v Ω Ω' Φ) _ (k16Place_q_odd K v Ω Ω')
    (k16Place_htame K v Ω Ω' Φ hΦ) σ hP hcP

/-- Kernel form of `k16Place_badTwistApprox`. -/
def k16Place_badTwistKerApprox (πP : ∀ k, P (k + 1) ⟶ P k)
    (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k)) (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (σ : cycIwasawaRingˣ)
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ
        (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p)) :=
  badTwistKerApproxBasis (katoOddPlaceI K v Ω Ω') ρT hT hρ b P (k16Place_hq K v Ω Ω') πP eP Φ
    (k16Place_conjInv_mem_N' K v Ω Ω' Φ) _ (k16Place_q_odd K v Ω Ω')
    (k16Place_htame K v Ω Ω' Φ hΦ) σ hP hcP

/-- Cokernel form of `k16Place_badTwistApprox`. -/
def k16Place_badTwistCokApprox (πP : ∀ k, P (k + 1) ⟶ P k)
    (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k)) (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (σ : cycIwasawaRingˣ)
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ
        (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p)) :=
  badTwistCokApproxBasis (katoOddPlaceI K v Ω Ω') ρT hT hρ b P (k16Place_hq K v Ω Ω') πP eP Φ
    (k16Place_conjInv_mem_N' K v Ω Ω' Φ) _ (k16Place_q_odd K v Ω Ω')
    (k16Place_htame K v Ω Ω' Φ hΦ) σ hP hcP

/-- The `Λ`-linear kernel map at the K16 place. -/
def k16Place_badTwistKerLam (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k))
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (rmul : ∀ k, CycGroup k → (P k ⟶ P k))
    (hrmul : ∀ k g p, eP k ((rmul k g).hom.hom.hom p) = eP k p * MonoidAlgebra.single g 1)
    [∀ k, Module cycIwasawaRing
      (badTwistMod (katoOddPlaceI K v Ω Ω') P (fun k => tateLevel ρT hT k) k)]
    (hsmul : ∀ k (l : cycIwasawaRing)
      (x : badTwistMod (katoOddPlaceI K v Ω Ω') P (fun k => tateLevel ρT hT k) k),
      l • x = levelLamSmul (katoOddPlaceI K v Ω Ω') (P k) k (tateLevel ρT hT k) (rmul k) l x)
    (σ : cycIwasawaRingˣ)
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ
        (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p)) (k : ℕ) :=
  badTwistKerLamBasis (katoOddPlaceI K v Ω Ω') ρT hT hρ b P (k16Place_hq K v Ω Ω') eP Φ rmul
    hrmul hsmul (k16Place_conjInv_mem_N' K v Ω Ω' Φ) _ (k16Place_q_odd K v Ω Ω')
    (k16Place_htame K v Ω Ω' Φ hΦ) σ hP k

/-- The `Λ`-linear cokernel map at the K16 place. -/
def k16Place_badTwistCokLam (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k))
    (Φ : katoOddPlaceD K v Ω Ω')
    (hΦ : (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') = katoOddPlaceFrob K v Ω Ω')
    (rmul : ∀ k, CycGroup k → (P k ⟶ P k))
    (hrmul : ∀ k g p, eP k ((rmul k g).hom.hom.hom p) = eP k p * MonoidAlgebra.single g 1)
    [∀ k, Module cycIwasawaRing
      (badTwistMod (katoOddPlaceI K v Ω Ω') P (fun k => tateLevel ρT hT k) k)]
    (hsmul : ∀ k (l : cycIwasawaRing)
      (x : badTwistMod (katoOddPlaceI K v Ω Ω') P (fun k => tateLevel ρT hT k) k),
      l • x = levelLamSmul (katoOddPlaceI K v Ω Ω') (P k) k (tateLevel ρT hT k) (rmul k) l x)
    (σ : cycIwasawaRingˣ)
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ
        (Φ : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω')).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p)) (k : ℕ) :=
  badTwistCokLamBasis (katoOddPlaceI K v Ω Ω') ρT hT hρ b P (k16Place_hq K v Ω Ω') eP Φ rmul
    hrmul hsmul (k16Place_conjInv_mem_N' K v Ω Ω' Φ) _ (k16Place_q_odd K v Ω Ω')
    (k16Place_htame K v Ω Ω' Φ hΦ) σ hP k

end Wrapper

section Active

variable {K v Ω Ω'}

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  {ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T} {Fr₀ : T →ₗ[ℤ_[2]] T} {a : ℤ} {q : ℕ}
  {Φ : katoOddPlaceD K v Ω Ω'} {good active : Prop} {ε : katoOddPlaceD K v Ω Ω' →* ℤˣ}

/-- **`k16PlaceF` acts by `-1`** on `T(ε)` at a good active place (`hFα` discharged). -/
theorem k16Place_active_F_neg (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hg : good) (ha : active) [DistribMulAction (katoOddPlaceI K v Ω Ω') T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((ε (g : katoOddPlaceD K v Ω Ω') : ℤˣ) : ℤ) • ρT g t) :
    ∀ t : T, k16PlaceF K v Ω Ω' • t = -t :=
  h.active_F_neg hg ha hact _ (k16Place_F_moves_sqrt K v Ω Ω')

/-- **`2` kills `W = invNSub N' T ⧸ frobRangeSub N' F T`** at a good active place. -/
theorem k16Place_active_two_smul (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hg : good) (ha : active) [DistribMulAction (katoOddPlaceI K v Ω Ω') T]
    [SMulCommClass (katoOddPlaceI K v Ω Ω') ℤ_[2] T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((ε (g : katoOddPlaceD K v Ω Ω') : ℤˣ) : ℤ) • ρT g t)
    (w : invNSub (k16PlaceN' K v Ω Ω') T ⧸
      frobRangeSub (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') T) : (2 : ℤ_[2]) • w = 0 :=
  h.active_two_smul hg ha hact _ _ (k16Place_F_moves_sqrt K v Ω Ω') w

/-- **`W̄ = 0`** at a good active place. -/
theorem k16Place_active_badFree_eq_zero
    (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hg : good) (ha : active) [DistribMulAction (katoOddPlaceI K v Ω Ω') T]
    [SMulCommClass (katoOddPlaceI K v Ω Ω') ℤ_[2] T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((ε (g : katoOddPlaceD K v Ω Ω') : ℤˣ) : ℤ) • ρT g t)
    (x : badFree (invNSub (k16PlaceN' K v Ω Ω') T ⧸
      frobRangeSub (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') T)) : x = 0 :=
  h.active_badFree_eq_zero hg ha hact _ _ (k16Place_F_moves_sqrt K v Ω Ω') x

/-- **`torsExp W ≤ 1`** at a good active place. -/
theorem k16Place_active_torsExp_le_one
    (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hg : good) (ha : active) [DistribMulAction (katoOddPlaceI K v Ω Ω') T]
    [SMulCommClass (katoOddPlaceI K v Ω Ω') ℤ_[2] T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((ε (g : katoOddPlaceD K v Ω Ω') : ℤˣ) : ℤ) • ρT g t) :
    torsExp (invNSub (k16PlaceN' K v Ω Ω') T ⧸
      frobRangeSub (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') T) ≤ 1 :=
  h.active_torsExp_le_one hg ha hact _ _ (k16Place_F_moves_sqrt K v Ω Ω')

/-- **The local factor is `1`** at a good active place, for every Frobenius `FrW` on `W` (e.g.
`basisFrobW`) and every twist `σ`. -/
theorem k16Place_active_badConeDet (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hg : good) (ha : active) [DistribMulAction (katoOddPlaceI K v Ω Ω') T]
    [SMulCommClass (katoOddPlaceI K v Ω Ω') ℤ_[2] T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((ε (g : katoOddPlaceD K v Ω Ω') : ℤˣ) : ℤ) • ρT g t)
    (FrW : (invNSub (k16PlaceN' K v Ω Ω') T ⧸
        frobRangeSub (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') T) →ₗ[ℤ_[2]]
      (invNSub (k16PlaceN' K v Ω Ω') T ⧸
        frobRangeSub (k16PlaceN' K v Ω Ω') (k16PlaceF K v Ω Ω') T))
    (σ : cycIwasawaRingˣ) : badConeDet _ FrW σ = 1 :=
  h.active_badConeDet hg ha hact _ _ (k16Place_F_moves_sqrt K v Ω Ω') FrW σ

/-- **`T^{N'} = T`** at a good active place, with `N' = k16PlaceN'`, `F = k16PlaceF`. -/
theorem k16Place_active_invNSub_eq_top
    (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hg : good) (ha : active) [DistribMulAction (katoOddPlaceI K v Ω Ω') T]
    [SMulCommClass (katoOddPlaceI K v Ω Ω') ℤ_[2] T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((ε (g : katoOddPlaceD K v Ω Ω') : ℤˣ) : ℤ) • ρT g t) :
    invNSub (k16PlaceN' K v Ω Ω') T = ⊤ :=
  h.active_invNSub_eq_top hg ha hact _ _ (k16Place_hq K v Ω Ω')

end Active

end ZInQ.Contrib.K16LocalCone

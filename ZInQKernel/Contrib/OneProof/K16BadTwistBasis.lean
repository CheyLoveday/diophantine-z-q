import ZInQKernel.Contrib.OneProof.K16BadPlaceFrobTLevel
import ZInQKernel.Contrib.OneProof.K16PlaceInvLiftLevels
import ZInQKernel.Contrib.OneProof.K16BadPlaceApproxLamLin

/-!
# K16 bad places: the single-basis wrapper of `badTwistApproxT`

Setting: `D` a profinite group (compact, Hausdorff, totally disconnected topological group),
`I ⊴ D`, `N' ≤ I`, `F ∈ I` with `HasTwoAdicFrobenius N' F`, and `T` a `ℤ₂`-module with a finite
basis `b`, carrying a `D`-action commuting with `ℤ₂` that agrees with
`ρT : D →* AddMonoid.End T` (`hρ`), with `IsTwoAdicContinuous ρT`.

We instantiate `badTwistApproxT` with the tower of levels `N k = tateLevel ρT hT k = T/2ᵏT`,
`πN = tateRed ρT hT`, `red k = k16TateRed ρT hT k` (the quotient maps) and the Frobenius lift
`FrT = frobTOfAction Φ` (`t ↦ Φ • t`). All of `hr`, `hdisc`, `h2`, `hlift`, `hπr`, `hT`
(`2`-adic discreteness), `hFr` and `hred` are discharged:

* `basisTwoAdicDiscrete`: `IsTwoAdicDiscrete I T` (from `isTwoAdicDiscrete_of_basis`);
* `basisFrob_hred`: `red k (Φ • t) = ρ_{N k}(Φ) (red k t)`;
* `basisH1 k`: the level identification `badLevelCohZ2Equiv` for `N k`;
* `basisFrobW`: the `ℤ₂`-linear Frobenius `badFrobW` on `W = invNSub N' T ⧸ frobRangeSub N' F T`;
* `basisH1_hFrob`, `basisH1_hh1`: the hypotheses `hFrob` and `hh1` of `badTwistApprox`;
* **`badTwistApproxBasis`**: the approximate cone identification (`ApproxConeIso`) from
  `(W(N k ⊗ P k), W(πN ⊗ πP), Φ - 1)` to `(cycConeLevel, cycConeTrans, cycConeN)`, with
  `badTwistApproxBasis_eq` (it is `badTwistApproxT` with the data above);
* `badTwistKerApproxBasis`, `badTwistCokApproxBasis`: the kernel and cokernel forms
  (`badTwistKerApprox`, `badTwistCokApprox`);
* `badTwistKerLamBasis`, `badTwistCokLamBasis`: the `Λ`-linear kernel and cokernel maps
  (`badTwistKerLam`, `badTwistCokLam`) for this tower.

Remaining hypotheses: `hq`, `hψN : ∀ m ∈ N', conjInv I Φ m ∈ N'`, `q` with `Odd q`, the tame
relation `htame`, and the `P`-side data (`P`, `πP`, `eP`, `σ`, `hP`, `hcP`).
-/

noncomputable section

open CategoryTheory Limits ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.TwoAdicCohomology ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Contrib.K16LocalCone

section Basis

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  {N' : Subgroup I} {F : I}
  {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [DistribMulAction D T] [SMulCommClass D ℤ_[2] T]
  (ρT : D →* AddMonoid.End T) (hT : IsTwoAdicContinuous ρT)
  (hρ : ∀ (g : D) (t : T), g • t = ρT g t)
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T)

omit [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] in
include hρ in
/-- **`hred`** for `FrT = frobTOfAction Φ`: reduction modulo `2ᵏ` carries `t ↦ Φ • t` to the
action of `Φ` on `T/2ᵏT`. -/
theorem basisFrob_hred (Φ : D) (k : ℕ) (t : T) :
    k16TateRed ρT hT k (frobTOfAction (T := T) Φ t) =
      ((tateLevel ρT hT k).obj.ρ Φ).asHom.hom (k16TateRed ρT hT k t) := by
  change ((Φ • t : T) : T ⧸ twoPowSub T k) = ((ρT Φ t : T) : T ⧸ twoPowSub T k)
  rw [hρ]

include hT hρ b

omit [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] [I.Normal]
  [SMulCommClass D ℤ_[2] T] [Fintype ι] in
/-- **`2`-adic discreteness** of `T` for the action of `I`, from the basis and the discrete
levels `T/2ᵏT`. -/
theorem basisTwoAdicDiscrete : IsTwoAdicDiscrete I T :=
  isTwoAdicDiscrete_of_basis b (fun k => (tateLevel ρT hT k).obj.V) (k16TateRed ρT hT)
    (fun k => k16TateRed_isLevelReduction ρT hT hρ I k)
    (fun k => k16Tate_isDiscreteAction I (tateLevel ρT hT k))

/-- The level identification `subgroupCoh I 1 (T/2ᵏT) ≃+ W ⧸ 2ᵏW` of the tower. -/
def basisH1 (hq : HasTwoAdicFrobenius N' F) (k : ℕ) :
    (subgroupCoh I 1 (tateLevel ρT hT k)).obj.V ≃+
      (invNSub N' T ⧸ frobRangeSub N' F T) ⧸ pw (invNSub N' T ⧸ frobRangeSub N' F T) k :=
  badLevelCohZ2Equiv I hq (tateLevel ρT hT k) (k16TateRed_isLevelReduction ρT hT hρ I k)
    (k16Tate_isDiscreteAction I (tateLevel ρT hT k)) (k16Tate_two_torsion_free b)
    (k16Tate_invLift_red ρT hT hρ hq b k)

/-- The `ℤ₂`-linear Frobenius `badFrobW` on `W` for `FrT = frobTOfAction Φ`. -/
def basisFrobW (hq : HasTwoAdicFrobenius N' F) (Φ : D) (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N')
    (q : ℕ) (hodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U) :
    (invNSub N' T ⧸ frobRangeSub N' F T) →ₗ[ℤ_[2]] (invNSub N' T ⧸ frobRangeSub N' F T) :=
  badFrobW I hq (basisTwoAdicDiscrete I ρT hT hρ b) Φ hψN q hodd htame (frobTOfAction Φ)
    (frobTOfAction_equivariant I Φ)

/-- **`hFrob`** of `badTwistApprox` for the tower `basisH1` and `basisFrobW`. -/
theorem basisH1_hFrob (hq : HasTwoAdicFrobenius N' F) (Φ : D)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ) (hodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U) :
    ∀ k (w : (subgroupCoh I 1 (tateLevel ρT hT k)).obj.V),
      basisH1 I ρT hT hρ b hq k
          (((subgroupCoh I 1 (tateLevel ρT hT k)).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
        pwEndo (basisFrobW I ρT hT hρ b hq Φ hψN q hodd htame).toAddMonoidHom k
          (basisH1 I ρT hT hρ b hq k w) :=
  badLevelCohZ2Equiv_hFrob I hq (fun k => tateLevel ρT hT k) (k16TateRed ρT hT)
    (fun k => k16TateRed_isLevelReduction ρT hT hρ I k)
    (fun k => k16Tate_isDiscreteAction I (tateLevel ρT hT k)) (k16Tate_two_torsion_free b)
    (fun k => k16Tate_invLift_red ρT hT hρ hq b k) (basisTwoAdicDiscrete I ρT hT hρ b) Φ hψN q
    hodd htame (frobTOfAction Φ) (frobTOfAction_equivariant I Φ) (basisFrob_hred ρT hT hρ Φ)

/-- **`hh1`** of `badTwistApprox` for the tower `basisH1` (transitions `tateRed`). -/
theorem basisH1_hh1 (hq : HasTwoAdicFrobenius N' F) :
    ∀ k w, basisH1 I ρT hT hρ b hq k
        (((subgroupCohFunctor I 1).map (tateRed ρT hT k)).hom.hom.hom w) =
      pwTrans _ k (basisH1 I ρT hT hρ b hq (k + 1) w) :=
  badLevelCohZ2Equiv_hh1 I hq (fun k => tateLevel ρT hT k) (tateRed ρT hT) (k16TateRed ρT hT)
    (fun k => k16TateRed_isLevelReduction ρT hT hρ I k)
    (fun k => k16Tate_isDiscreteAction I (tateLevel ρT hT k)) (k16Tate_two_torsion_free b)
    (fun k => k16Tate_invLift_red ρT hT hρ hq b k) (fun _ _ => rfl)

variable (P : ℕ → DiscMod (D ⧸ I)) [∀ k, Module.Free ℤ (P k).obj.V]
  [∀ k, Module.Finite ℤ (P k).obj.V] [Module.Finite ℤ_[2] T]

/-- **The single-basis wrapper of `badTwistApproxT`**: levels `T/2ᵏT`, reductions the quotient
maps, Frobenius lift `t ↦ Φ • t`; the hypotheses `hr`, `hdisc`, `h2`, `hlift`, `hπr`, `hT`,
`hFr`, `hred` are discharged. -/
def badTwistApproxBasis (hq : HasTwoAdicFrobenius N' F) (πP : ∀ k, P (k + 1) ⟶ P k)
    (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k)) (Φ : D)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ) (hodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (σ : cycIwasawaRingˣ)
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p)) :=
  badTwistApprox I P (fun k => tateLevel ρT hT k) (tateRed ρT hT) πP
    (invNSub N' T ⧸ frobRangeSub N' F T) (basisH1 I ρT hT hρ b hq) eP Φ
    (basisFrobW I ρT hT hρ b hq Φ hψN q hodd htame) σ
    (basisH1_hFrob I ρT hT hρ b hq Φ hψN q hodd htame) hP (basisH1_hh1 I ρT hT hρ b hq) hcP

/-- `badTwistApproxBasis` is `badTwistApproxT` with `N k = T/2ᵏT`, `πN = tateRed`,
`red = k16TateRed`, `FrT = frobTOfAction Φ`. -/
theorem badTwistApproxBasis_eq (hq : HasTwoAdicFrobenius N' F) (πP : ∀ k, P (k + 1) ⟶ P k)
    (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k)) (Φ : D)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ) (hodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (σ : cycIwasawaRingˣ)
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p)) :
    badTwistApproxBasis I ρT hT hρ b P hq πP eP Φ hψN q hodd htame σ hP hcP =
      badTwistApproxT I P hq (fun k => tateLevel ρT hT k) (tateRed ρT hT) πP (k16TateRed ρT hT)
        (fun k => k16TateRed_isLevelReduction ρT hT hρ I k)
        (fun k => k16Tate_isDiscreteAction I (tateLevel ρT hT k)) (k16Tate_two_torsion_free b)
        (fun k => k16Tate_invLift_red ρT hT hρ hq b k) (fun _ _ => rfl) eP
        (basisTwoAdicDiscrete I ρT hT hρ b) Φ hψN q hodd htame (frobTOfAction Φ)
        (frobTOfAction_equivariant I Φ) (basisFrob_hred ρT hT hρ Φ) σ hP hcP :=
  rfl

/-- **Kernels**: `badTwistKerApprox` for the single-basis tower. -/
def badTwistKerApproxBasis (hq : HasTwoAdicFrobenius N' F) (πP : ∀ k, P (k + 1) ⟶ P k)
    (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k)) (Φ : D)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ) (hodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (σ : cycIwasawaRingˣ)
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p)) :=
  badTwistKerApprox I P (fun k => tateLevel ρT hT k) (tateRed ρT hT) πP
    (invNSub N' T ⧸ frobRangeSub N' F T) (basisH1 I ρT hT hρ b hq) eP Φ
    (basisFrobW I ρT hT hρ b hq Φ hψN q hodd htame) σ
    (basisH1_hFrob I ρT hT hρ b hq Φ hψN q hodd htame) hP (basisH1_hh1 I ρT hT hρ b hq) hcP

/-- **Cokernels**: `badTwistCokApprox` for the single-basis tower. -/
def badTwistCokApproxBasis (hq : HasTwoAdicFrobenius N' F) (πP : ∀ k, P (k + 1) ⟶ P k)
    (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k)) (Φ : D)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ) (hodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (σ : cycIwasawaRingˣ)
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p))
    (hcP : ∀ k p, eP k ((πP k).hom.hom.hom p) = intGroupReduction k (eP (k + 1) p)) :=
  badTwistCokApprox I P (fun k => tateLevel ρT hT k) (tateRed ρT hT) πP
    (invNSub N' T ⧸ frobRangeSub N' F T) (basisH1 I ρT hT hρ b hq) eP Φ
    (basisFrobW I ρT hT hρ b hq Φ hψN q hodd htame) σ
    (basisH1_hFrob I ρT hT hρ b hq Φ hψN q hodd htame) hP (basisH1_hh1 I ρT hT hρ b hq) hcP

/-- **`Λ`-linear kernel map** `ker (Φ - 1) →ₗ[Λ] ker cycConeN` for the single-basis tower. -/
def badTwistKerLamBasis (hq : HasTwoAdicFrobenius N' F)
    (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k)) (Φ : D)
    (rmul : ∀ k, CycGroup k → (P k ⟶ P k))
    (hrmul : ∀ k g p, eP k ((rmul k g).hom.hom.hom p) = eP k p * MonoidAlgebra.single g 1)
    [∀ k, Module cycIwasawaRing (badTwistMod I P (fun k => tateLevel ρT hT k) k)]
    (hsmul : ∀ k (l : cycIwasawaRing) (x : badTwistMod I P (fun k => tateLevel ρT hT k) k),
      l • x = levelLamSmul I (P k) k (tateLevel ρT hT k) (rmul k) l x)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ) (hodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (σ : cycIwasawaRingˣ)
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p)) (k : ℕ) :=
  badTwistKerLam I P (fun k => tateLevel ρT hT k) (invNSub N' T ⧸ frobRangeSub N' F T)
    (basisH1 I ρT hT hρ b hq) eP Φ rmul hrmul hsmul
    (basisFrobW I ρT hT hρ b hq Φ hψN q hodd htame) σ
    (basisH1_hFrob I ρT hT hρ b hq Φ hψN q hodd htame) hP k

/-- **`Λ`-linear cokernel map** `coker (Φ - 1) →ₗ[Λ] cokFam cycConeN` for the single-basis
tower. -/
def badTwistCokLamBasis (hq : HasTwoAdicFrobenius N' F)
    (eP : ∀ k, (P k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k)) (Φ : D)
    (rmul : ∀ k, CycGroup k → (P k ⟶ P k))
    (hrmul : ∀ k g p, eP k ((rmul k g).hom.hom.hom p) = eP k p * MonoidAlgebra.single g 1)
    [∀ k, Module cycIwasawaRing (badTwistMod I P (fun k => tateLevel ρT hT k) k)]
    (hsmul : ∀ k (l : cycIwasawaRing) (x : badTwistMod I P (fun k => tateLevel ρT hT k) k),
      l • x = levelLamSmul I (P k) k (tateLevel ρT hT k) (rmul k) l x)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ) (hodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (σ : cycIwasawaRingˣ)
    (hP : ∀ k (p : (P k).obj.V), intToLevel k (eP k (((P k).obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel k (eP k p)) (k : ℕ) :=
  badTwistCokLam I P (fun k => tateLevel ρT hT k) (invNSub N' T ⧸ frobRangeSub N' F T)
    (basisH1 I ρT hT hρ b hq) eP Φ rmul hrmul hsmul
    (basisFrobW I ρT hT hρ b hq Φ hψN q hodd htame) σ
    (basisH1_hFrob I ρT hT hρ b hq Φ hψN q hodd htame) hP k

end Basis

end ZInQ.Contrib.K16LocalCone

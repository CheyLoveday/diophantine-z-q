import ZInQKernel.Contrib.OneProof.K16PCoeffModCyc
import ZInQKernel.Contrib.OneProof.K16BadPlaceFrobTLevel

/-!
# P-coefficients modulo `2ⁿ` at old bad primes: the towers

The base tree's `badTwistApprox` and `badTwistApproxT` need a family of coefficients `P k` free
over `ℤ`, with `eP k : P k ≃+ ℤ[Γ_k]`, `hP` (through `intToLevel`) and `hcP` (`intGroupReduction`).
Here the coefficients are `P_mod k` with `ePmod k : P_mod k ≃+ ℤ/2ᵏ[Γ_k] = cycLevel k`, the inverse
deck action through `γ k` (`IsModDeckAction`), reductions `πPmod k` with
`hcPmod : ePmod k (πPmod p) = cycTransition k (ePmod (k + 1) p)`, and the Frobenius hypothesis
`hPmod : ePmod k (Φ • p) = proj_k σ⁻¹ * ePmod k p`. The tower objects are the base tree's
`badTwistMod I P_mod N`, `badTwistTrans`, `badTwistFrobSub` (which need no freeness).

## Deck families
* `pcoeffMod_cycTransition_single_one`, `pcoeffDeckGamma_reduction`: `γ k = (Γ_{k+1} → Γ_k) ∘ γ (k+1)`,
  derived from `hcPmod` and the equivariance of `πPmod`.
* `deckIntLiftRed`: the reduction `ℤ[Γ_{k+1}] ⟶ ℤ[Γ_k]` of integral deck lifts, and
  `deckIntLiftRed_comm`: the square with `deckIntToMod`.

## Towers
* `badTwistModEquiv k : badTwistMod I P_mod N k ≃ₗ[ℤ] badTwistMod I P_int N k`, compatible with
  the transitions (`badTwistModEquiv_trans`) and with `Φ - 1` (`badTwistModEquiv_frobSub`).
* **`badTwistApproxMod`**: an `ApproxConeIso` over `ℤ` from
  `(badTwistMod I P_mod N, badTwistTrans, badTwistFrobSub)` to
  `(cycConeLevel, cycConeTransZ, cycConeNZ (badFreeBasis W) (badFreeFr W FrW) σ)`, unit `-1`,
  exponents `torsExp W`, `0`; `badTwistKerApproxMod`, `badTwistCokApproxMod`.
* **`badTwistApproxTMod`**: the same for the concrete tower `h1 k = badLevelCohZ2Equiv` and
  `FrW = badFrobW` (as `badTwistApproxT`).
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit

section DeckFamily

theorem pcoeffMod_cycTransition_single_one (k : ℕ) (a : CycGroup (k + 1)) :
    cycTransition k (MonoidAlgebra.single a 1) = MonoidAlgebra.single (cycGroupReduction k a) 1 := by
  simp only [cycTransition, RingHom.coe_comp, Function.comp_apply, MonoidAlgebra.mapRingHom_single,
    map_one, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

theorem pcoeffMod_intGroupReduction_single_one (k : ℕ) (a : CycGroup (k + 1)) :
    intGroupReduction k (MonoidAlgebra.single a 1) =
      MonoidAlgebra.single (cycGroupReduction k a) 1 := by
  simp only [intGroupReduction, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

variable {G : Type u} [Group G] [TopologicalSpace G] {k : ℕ}
  {P P' : DiscMod G} {e : P.obj.V ≃+ cycLevel k} {e' : P'.obj.V ≃+ cycLevel (k + 1)}
  {γ : G → CycGroup k} {γ' : G → CycGroup (k + 1)}

/-- **Compatibility of the deck characters**, derived from a reduction `πP : P' ⟶ P` that is
`cycTransition` in coordinates: `γ g = (γ' g mod 2ᵏ)`. -/
theorem pcoeffDeckGamma_reduction [IsTopologicalGroup G] (hdeck : IsModDeckAction P e γ)
    (hdeck' : IsModDeckAction P' e' γ') (πP : P' ⟶ P)
    (hcP : ∀ p, e (πP.hom.hom.hom p) = cycTransition k (e' p)) (g : G) :
    γ g = cycGroupReduction k (γ' g) := by
  have h1 : e (πP.hom.hom.hom ((P'.obj.ρ g).asHom.hom (e'.symm 1))) =
      MonoidAlgebra.single (cycGroupReduction k (γ' g))⁻¹ 1 := by
    rw [hcP, isModDeckAction_one_elt hdeck', pcoeffMod_cycTransition_single_one, map_inv]
  have h2 : e (πP.hom.hom.hom ((P'.obj.ρ g).asHom.hom (e'.symm 1))) =
      MonoidAlgebra.single (γ g)⁻¹ 1 := by
    rw [hom_ρ_apply πP.hom g, isModDeckAction_apply hdeck, hcP, AddEquiv.apply_symm_apply,
      map_one, mul_one]
  exact pcoeffMod_single_inv_one_injective k (h2.symm.trans h1)

variable [IsTopologicalGroup G]

/-- The reduction `ℤ[Γ_{k+1}] → ℤ[Γ_k]` on `ULift`. -/
def deckIntRedHom (k : ℕ) :
    ULift.{u} (MonoidAlgebra ℤ (CycGroup (k + 1))) →+ ULift.{u} (MonoidAlgebra ℤ (CycGroup k)) :=
  (AddEquiv.ulift.symm : MonoidAlgebra ℤ (CycGroup k) ≃+ ULift.{u} _).toAddMonoidHom.comp
    ((intGroupReduction k).toAddMonoidHom.comp
      (AddEquiv.ulift : ULift.{u} (MonoidAlgebra ℤ (CycGroup (k + 1))) ≃+ _).toAddMonoidHom)

/-- **The reduction of integral deck lifts** `ℤ[Γ_{k+1}] ⟶ ℤ[Γ_k]` (a morphism of discrete
`G`-modules when the deck characters are compatible). -/
def deckIntLiftRed (hdeck : IsModDeckAction P e γ) (hdeck' : IsModDeckAction P' e' γ')
    (hred : ∀ g, γ g = cycGroupReduction k (γ' g)) :
    deckIntLift (k + 1) (pcoeffDeckGamma hdeck') (isOpen_ker_pcoeffDeckGamma hdeck') ⟶
      deckIntLift k (pcoeffDeckGamma hdeck) (isOpen_ker_pcoeffDeckGamma hdeck) :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (deckIntRedHom k)
      comm := fun g => AddCommGrpCat.ext fun (x : ULift.{u} (MonoidAlgebra ℤ (CycGroup (k + 1)))) => by
        apply ULift.ext
        change intGroupReduction k (MonoidAlgebra.single (γ' g)⁻¹ 1 * x.down) =
          MonoidAlgebra.single (γ g)⁻¹ 1 * intGroupReduction k x.down
        rw [map_mul, pcoeffMod_intGroupReduction_single_one, map_inv, hred] }

theorem deckIntLiftRed_apply (hdeck : IsModDeckAction P e γ) (hdeck' : IsModDeckAction P' e' γ')
    (hred : ∀ g, γ g = cycGroupReduction k (γ' g)) (x : ULift.{u} (MonoidAlgebra ℤ (CycGroup (k + 1)))) :
    deckIntLiftEquiv k _ (isOpen_ker_pcoeffDeckGamma hdeck)
        ((deckIntLiftRed hdeck hdeck' hred).hom.hom.hom x) =
      intGroupReduction k (deckIntLiftEquiv (k + 1) _ (isOpen_ker_pcoeffDeckGamma hdeck') x) := rfl

/-- **The square** `ℤ[Γ_{k+1}] → ℤ[Γ_k] → P` = `ℤ[Γ_{k+1}] → P' → P`. -/
theorem deckIntLiftRed_comm (hdeck : IsModDeckAction P e γ) (hdeck' : IsModDeckAction P' e' γ')
    (hred : ∀ g, γ g = cycGroupReduction k (γ' g)) (πP : P' ⟶ P)
    (hcP : ∀ p, e (πP.hom.hom.hom p) = cycTransition k (e' p)) :
    deckIntLiftRed hdeck hdeck' hred ≫ deckIntToMod hdeck = deckIntToMod hdeck' ≫ πP := by
  apply DiscMod.hom_ext
  intro (x : ULift.{u} (MonoidAlgebra ℤ (CycGroup (k + 1))))
  apply e.injective
  change e (e.symm (intToLevel k (intGroupReduction k x.down))) =
    e (πP.hom.hom.hom (e'.symm (intToLevel (k + 1) x.down)))
  rw [AddEquiv.apply_symm_apply, hcP, AddEquiv.apply_symm_apply]
  exact (cycTransition_intToLevel k x.down).symm

end DeckFamily

section Tower

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D)
  [I.Normal]
  (Pmod : ℕ → DiscMod (D ⧸ I)) (N : ℕ → DiscMod D) (πN : ∀ k, N (k + 1) ⟶ N k)
  (πPmod : ∀ k, Pmod (k + 1) ⟶ Pmod k)
  (ePmod : ∀ k, (Pmod k).obj.V ≃+ cycLevel k) (γ : ∀ k, D ⧸ I → CycGroup k)
  (hdeck : ∀ k, IsModDeckAction (Pmod k) (ePmod k) (γ k))
  (hcPmod : ∀ k p, ePmod k ((πPmod k).hom.hom.hom p) = cycTransition k (ePmod (k + 1) p))

/-- The family of integral deck lifts. -/
abbrev deckLiftFam (k : ℕ) : DiscMod (D ⧸ I) :=
  deckIntLift k (pcoeffDeckGamma (hdeck k)) (isOpen_ker_pcoeffDeckGamma (hdeck k))

/-- The reductions of the integral deck lifts. -/
def deckLiftFamRed (k : ℕ) : deckLiftFam I Pmod ePmod γ hdeck (k + 1) ⟶ deckLiftFam I Pmod ePmod γ hdeck k :=
  deckIntLiftRed (hdeck k) (hdeck (k + 1))
    (pcoeffDeckGamma_reduction (hdeck k) (hdeck (k + 1)) (πPmod k) (hcPmod k))

theorem deckLiftFam_free (k : ℕ) : Module.Free ℤ (deckLiftFam I Pmod ePmod γ hdeck k).obj.V :=
  deckIntLift_free k _ _

theorem deckLiftFam_finite (k : ℕ) : Module.Finite ℤ (deckLiftFam I Pmod ePmod γ hdeck k).obj.V :=
  deckIntLift_finite k _ _

/-- The coordinates of the integral lifts. -/
abbrev deckLiftFamEquiv (k : ℕ) :
    (deckLiftFam I Pmod ePmod γ hdeck k).obj.V ≃+ MonoidAlgebra ℤ (CycGroup k) :=
  deckIntLiftEquiv k _ (isOpen_ker_pcoeffDeckGamma (hdeck k))

theorem deckLiftFam_hcP (k : ℕ) (p : (deckLiftFam I Pmod ePmod γ hdeck (k + 1)).obj.V) :
    deckLiftFamEquiv I Pmod ePmod γ hdeck k
        ((deckLiftFamRed I Pmod πPmod ePmod γ hdeck hcPmod k).hom.hom.hom p) =
      intGroupReduction k (deckLiftFamEquiv I Pmod ePmod γ hdeck (k + 1) p) := rfl

theorem deckLiftFam_hf (k : ℕ) :
    IsPCoeffReduction I k (deckLiftFamEquiv I Pmod ePmod γ hdeck k) (ePmod k)
      (deckIntToMod (hdeck k)) :=
  fun p => deckIntToMod_apply (hdeck k) p

variable (hN : ∀ k (m : (N k).obj.V), 2 ^ k • m = 0)

/-- **The level equivalences** `W(N k ⊗ P_mod k) ≃ W(N k ⊗ P_int k)`. -/
def badTwistModEquiv (k : ℕ) :
    badTwistMod I Pmod N k ≃ₗ[ℤ] badTwistMod I (deckLiftFam I Pmod ePmod γ hdeck) N k :=
  (levelCohModEquiv I (deckIntToMod (hdeck k)) (deckLiftFam_hf I Pmod ePmod γ hdeck k) (N k)
    (hN k)).symm.toIntLinearEquiv

theorem badTwistModEquiv_trans (k : ℕ) (x : badTwistMod I Pmod N (k + 1)) :
    badTwistModEquiv I Pmod N ePmod γ hdeck hN k (badTwistTrans I Pmod N πN πPmod k x) =
      badTwistTrans I (deckLiftFam I Pmod ePmod γ hdeck) N πN
        (deckLiftFamRed I Pmod πPmod ePmod γ hdeck hcPmod) k
        (badTwistModEquiv I Pmod N ePmod γ hdeck hN (k + 1) x) :=
  levelCohModEquiv_symm_trans I (deckIntToMod (hdeck k)) (deckIntToMod (hdeck (k + 1)))
    (deckLiftFam_hf I Pmod ePmod γ hdeck k) (deckLiftFam_hf I Pmod ePmod γ hdeck (k + 1)) (πN k)
    (deckLiftFamRed I Pmod πPmod ePmod γ hdeck hcPmod k) (πPmod k)
    (deckIntLiftRed_comm (hdeck k) (hdeck (k + 1)) _ (πPmod k) (hcPmod k)) (hN k) (hN (k + 1)) x

theorem badTwistModEquiv_frobSub (Φ : D) (k : ℕ) (x : badTwistMod I Pmod N k) :
    badTwistModEquiv I Pmod N ePmod γ hdeck hN k (badTwistFrobSub I Pmod N Φ k x) =
      badTwistFrobSub I (deckLiftFam I Pmod ePmod γ hdeck) N Φ k
        (badTwistModEquiv I Pmod N ePmod γ hdeck hN k x) := by
  rw [badTwistFrobSub_apply, badTwistFrobSub_apply]
  change (levelCohModEquiv I (deckIntToMod (hdeck k)) (deckLiftFam_hf I Pmod ePmod γ hdeck k) (N k)
    (hN k)).symm (_ - x) = _
  rw [map_sub, levelCohModEquiv_symm_ρ]
  rfl

variable (W : Type) [AddCommGroup W] [Module ℤ_[2] W] [Module.Finite ℤ_[2] W]
  (h1 : ∀ k, (subgroupCoh I 1 (N k)).obj.V ≃+ W ⧸ pw W k) (Φ : D)

/-- **The twisted tower with coefficients mod `2ᵏ`** (old bad prime): an approximate
identification over `ℤ` from `(W(N k ⊗ P_mod k), W(πN ⊗ πP_mod), Φ - 1)` to
`(cycConeLevel, cycConeTrans, cycConeN)` of the free quotient, unit `-1`, exponents `torsExp W`,
`0`. Hypotheses in mod form: `hPmod`, `hcPmod`, the deck hypothesis `hdeck`. -/
def badTwistApproxMod (FrW : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)
    (hFrob : ∀ k (w : (subgroupCoh I 1 (N k)).obj.V),
      h1 k (((subgroupCoh I 1 (N k)).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
        pwEndo FrW.toAddMonoidHom k (h1 k w))
    (hPmod : ∀ k (p : (Pmod k).obj.V), ePmod k (((Pmod k).obj.ρ (Φ : D ⧸ I)).asHom.hom p) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * ePmod k p)
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w)) :
    ApproxConeIso (O := ℤ) (A := badTwistMod I Pmod N) (B := cycConeLevel (badFreeIdx W))
      (badTwistTrans I Pmod N πN πPmod) (cycConeTransZ (badFreeIdx W)) (badTwistFrobSub I Pmod N Φ)
      (cycConeNZ (badFreeBasis W) (badFreeFr W FrW) σ) (-1) (torsExp W) 0 :=
  haveI := deckLiftFam_free I Pmod ePmod γ hdeck
  haveI := deckLiftFam_finite I Pmod ePmod γ hdeck
  (badTwistApprox I (deckLiftFam I Pmod ePmod γ hdeck) N πN
    (deckLiftFamRed I Pmod πPmod ePmod γ hdeck hcPmod) W h1
    (deckLiftFamEquiv I Pmod ePmod γ hdeck) Φ FrW σ hFrob
    (fun k p => pcoeffMod_hP I k (deckLiftFam_hf I Pmod ePmod γ hdeck k) _ _ (hPmod k) p) hh1
    (deckLiftFam_hcP I Pmod πPmod ePmod γ hdeck hcPmod)).pcoeffModPrecomp
    (badTwistModEquiv I Pmod N ePmod γ hdeck hN)
    (badTwistModEquiv_trans I Pmod N πN πPmod ePmod γ hdeck hcPmod hN)
    (badTwistModEquiv_frobSub I Pmod N ePmod γ hdeck hN Φ)

/-- **Kernels of `Φ - 1` versus kernels of `cycConeN`, coefficients mod `2ᵏ`.** -/
def badTwistKerApproxMod (FrW : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)
    (hFrob : ∀ k (w : (subgroupCoh I 1 (N k)).obj.V),
      h1 k (((subgroupCoh I 1 (N k)).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
        pwEndo FrW.toAddMonoidHom k (h1 k w))
    (hPmod : ∀ k (p : (Pmod k).obj.V), ePmod k (((Pmod k).obj.ρ (Φ : D ⧸ I)).asHom.hom p) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * ePmod k p)
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w)) :
    ApproxLevelIso (O := ℤ) (A := fun k => LinearMap.ker (badTwistFrobSub I Pmod N Φ k))
      (B := fun k => LinearMap.ker (cycConeNZ (badFreeBasis W) (badFreeFr W FrW) σ k))
      (kerTrans (badTwistTrans I Pmod N πN πPmod) (badTwistFrobSub I Pmod N Φ)
        (badTwistFrobSub_isSeqHom I Pmod N πN πPmod Φ))
      (kerTrans (cycConeTransZ (badFreeIdx W)) (cycConeNZ (badFreeBasis W) (badFreeFr W FrW) σ)
        (cycConeNZ_isSeqHom (badFreeBasis W) (badFreeFr W FrW) σ)) (torsExp W) (torsExp W) :=
  ((badTwistApproxMod I Pmod N πN πPmod ePmod γ hdeck hcPmod hN W h1 Φ FrW σ hFrob hPmod
    hh1).kerApprox (badTwistFrobSub_isSeqHom I Pmod N πN πPmod Φ)
    (cycConeNZ_isSeqHom (badFreeBasis W) (badFreeFr W FrW) σ)).mono le_rfl (Nat.add_zero _).le

/-- **Cokernels of `Φ - 1` versus cokernels of `cycConeN`, coefficients mod `2ᵏ`.** -/
def badTwistCokApproxMod (FrW : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)
    (hFrob : ∀ k (w : (subgroupCoh I 1 (N k)).obj.V),
      h1 k (((subgroupCoh I 1 (N k)).obj.ρ (Φ : D ⧸ I)).asHom.hom w) =
        pwEndo FrW.toAddMonoidHom k (h1 k w))
    (hPmod : ∀ k (p : (Pmod k).obj.V), ePmod k (((Pmod k).obj.ρ (Φ : D ⧸ I)).asHom.hom p) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * ePmod k p)
    (hh1 : ∀ k w, h1 k (((subgroupCohFunctor I 1).map (πN k)).hom.hom.hom w) =
      pwTrans W k (h1 (k + 1) w)) :
    ApproxLevelIso (O := ℤ) (A := cokFam (badTwistFrobSub I Pmod N Φ))
      (B := cokFam (cycConeNZ (badFreeBasis W) (badFreeFr W FrW) σ))
      (cokTrans (badTwistTrans I Pmod N πN πPmod) (badTwistFrobSub I Pmod N Φ)
        (badTwistFrobSub_isSeqHom I Pmod N πN πPmod Φ))
      (cokTrans (cycConeTransZ (badFreeIdx W)) (cycConeNZ (badFreeBasis W) (badFreeFr W FrW) σ)
        (cycConeNZ_isSeqHom (badFreeBasis W) (badFreeFr W FrW) σ)) (torsExp W) 0 :=
  ((badTwistApproxMod I Pmod N πN πPmod ePmod γ hdeck hcPmod hN W h1 Φ FrW σ hFrob hPmod
    hh1).cokApprox (badTwistFrobSub_isSeqHom I Pmod N πN πPmod Φ)
    (cycConeNZ_isSeqHom (badFreeBasis W) (badFreeFr W FrW) σ)).mono (Nat.add_zero _).le le_rfl

end Tower

section TowerT

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  {N' : Subgroup I} {F : I} {T : Type} [AddCommGroup T] [DistribMulAction I T]
  [Module ℤ_[2] T] [SMulCommClass I ℤ_[2] T] [Module.Finite ℤ_[2] T]
  (Pmod : ℕ → DiscMod (D ⧸ I))

/-- **`badTwistApproxT` with coefficients mod `2ᵏ`**: the concrete tower `h1 k = badLevelCohZ2Equiv`,
`FrW = badFrobW`, with the coefficient hypotheses in mod form (`ePmod`, `hdeck`, `hcPmod`,
`hPmod`). `N k` is killed by `2ᵏ` by `IsLevelReduction`. -/
def badTwistApproxTMod (hq : HasTwoAdicFrobenius N' F) (N : ℕ → DiscMod D)
    (πN : ∀ k, N (k + 1) ⟶ N k) (πPmod : ∀ k, Pmod (k + 1) ⟶ Pmod k) (red : ∀ k, T →+ (N k).obj.V)
    (hr : ∀ k, IsLevelReduction (G := I) k (red k))
    (hdisc : ∀ k, IsDiscreteAction I (N k).obj.V) (h2 : ∀ t : T, 2 • t = 0 → t = 0)
    (hlift : ∀ k, InvLift N' (red k))
    (hπr : ∀ k t, (πN k).hom.hom.hom (red (k + 1) t) = red k t)
    (ePmod : ∀ k, (Pmod k).obj.V ≃+ cycLevel k) (γ : ∀ k, D ⧸ I → CycGroup k)
    (hdeck : ∀ k, IsModDeckAction (Pmod k) (ePmod k) (γ k))
    (hcPmod : ∀ k p, ePmod k ((πPmod k).hom.hom.hom p) = cycTransition k (ePmod (k + 1) p))
    (hT : IsTwoAdicDiscrete I T) (Φ : D)
    (hψN : ∀ m ∈ N', conjInv I Φ m ∈ N') (q : ℕ) (hodd : Odd q)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (FrT : T →ₗ[ℤ_[2]] T) (hFr : ∀ (g : I) (t : T), FrT (conjInv I Φ g • t) = g • FrT t)
    (hred : ∀ k t, red k (FrT t) = ((N k).obj.ρ Φ).asHom.hom (red k t))
    (σ : cycIwasawaRingˣ)
    (hPmod : ∀ k (p : (Pmod k).obj.V), ePmod k (((Pmod k).obj.ρ (Φ : D ⧸ I)).asHom.hom p) =
      seqRingLimProj cycTransition k ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * ePmod k p) :
    ApproxConeIso (O := ℤ) (A := badTwistMod I Pmod N)
      (B := cycConeLevel (badFreeIdx (invNSub N' T ⧸ frobRangeSub N' F T)))
      (badTwistTrans I Pmod N πN πPmod)
      (cycConeTransZ (badFreeIdx (invNSub N' T ⧸ frobRangeSub N' F T)))
      (badTwistFrobSub I Pmod N Φ)
      (cycConeNZ (badFreeBasis (invNSub N' T ⧸ frobRangeSub N' F T))
        (badFreeFr (invNSub N' T ⧸ frobRangeSub N' F T)
          (badFrobW I hq hT Φ hψN q hodd htame FrT hFr)) σ)
      (-1) (torsExp (invNSub N' T ⧸ frobRangeSub N' F T)) 0 :=
  haveI := deckLiftFam_free I Pmod ePmod γ hdeck
  haveI := deckLiftFam_finite I Pmod ePmod γ hdeck
  (badTwistApproxT I (deckLiftFam I Pmod ePmod γ hdeck) hq N πN
    (deckLiftFamRed I Pmod πPmod ePmod γ hdeck hcPmod) red hr hdisc h2 hlift hπr
    (deckLiftFamEquiv I Pmod ePmod γ hdeck) hT Φ hψN q hodd htame FrT hFr hred σ
    (fun k p => pcoeffMod_hP I k (deckLiftFam_hf I Pmod ePmod γ hdeck k) _ _ (hPmod k) p)
    (deckLiftFam_hcP I Pmod πPmod ePmod γ hdeck hcPmod)).pcoeffModPrecomp
    (badTwistModEquiv I Pmod N ePmod γ hdeck (fun k => (hr k).two_pow_nsmul))
    (badTwistModEquiv_trans I Pmod N πN πPmod ePmod γ hdeck hcPmod
      (fun k => (hr k).two_pow_nsmul))
    (badTwistModEquiv_frobSub I Pmod N ePmod γ hdeck (fun k => (hr k).two_pow_nsmul) Φ)

end TowerT

end ZInQ.Contrib.K16LocalCone

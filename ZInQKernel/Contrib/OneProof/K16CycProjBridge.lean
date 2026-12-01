import ZInQKernel.Contrib.OneProof.RC.Even.CycProjection
import ZInQKernel.Contrib.OneProof.K16LocalConeLevelCyc

/-!
# K16 lane L4, edition 4: the coefficient Galois structure through `cycProjHom`

The integration lane's `cycProjHom n : (ℤ/2ⁿ⁺²)^× →* Γ_n` (file `CycProjection`, imported
unchanged) projects a cyclotomic character value to `Γ_n ≅ (ℤ/2ⁿ⁺²)^×/{±1} ≅ ⟨5⟩`. For any group
`G` with a cyclotomic character `χ : G →* (ℤ/2ⁿ⁺²)^×` (for the Galois group of a field, Mathlib's
`IsPrimitiveRoot.autToPow`), the inverse deck action of `G` on `P_n = ℤ/2ⁿ[Γ_n]` (tex 6842–6843)
is `g • x = [γ g]⁻¹ x` with `γ = cycProjHom n ∘ χ` (`deckGamma`, `deckAct`, integral form
`deckActInt`).

* `cycProj_isCycProj`: `cycProj n u` satisfies `IsCycProj n u` (the bridge).
* `deckAct_isInverseDeckAction`, `deckActInt_isIntInverseDeckAction` (by `rfl`),
  `deckGamma_isCycProj` (the hypothesis `hγ`), `deckAct_mul`, `deckAct_one` (a genuine action).
* `deckGamma_eq_cycFrob`: if `χ Φ = q` then `γ Φ = cycFrob q n`.
* `deckAct_frob`: for the Galois group of a field and `Φ ζ = ζ^q` on a primitive `2ⁿ⁺²`-th root of
  unity, `Φ` acts on `P_n` by the level image of `σ_q⁻¹ = (cycFrobUnit q)⁻¹`; `deckAct_frobLift`
  for the Frobenius lift of `K16TameRelation`.
* `levelCycEquiv_frob_sub_deck`: the level identification `Φ − 1 ↦ −cycConeN b Fr σ_q n` with
  `IsIntInverseDeckAction` and `hγ` discharged, for `P` the deck module of `χ` (`hPdeck`).

The abstract forms (`frob_acts_on_Pn`, `levelCycEquiv_frob_sub_cycFrobUnit` with the named
hypotheses) are unchanged.
-/

universe u v w

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.TwoAdicInertia ZInQ.Manuscript.RC.IwasawaLimit

/-- **The bridge**: `cycProj n u` is the image of `u` in `Γ_n` in the sense of `IsCycProj`. -/
theorem cycProj_isCycProj (n : ℕ) (u : (ZMod (2 ^ (n + 2)))ˣ) :
    IsCycProj n (u : ZMod (2 ^ (n + 2))) (ZInQ.Manuscript.RC.Even.cycProj n u) :=
  ZInQ.Manuscript.RC.Even.cycProj_spec n u

section Deck

variable {G : Type w} [Group G] (n : ℕ) (χ : G →* (ZMod (2 ^ (n + 2)))ˣ)

/-- `γ = cycProjHom n ∘ χ : G →* Γ_n`. -/
def deckGamma : G →* CycGroup n := (ZInQ.Manuscript.RC.Even.cycProjHom n).comp χ

/-- The inverse deck action on `P_n = ℤ/2ⁿ[Γ_n]`. -/
def deckAct (g : G) (x : cycLevel n) : cycLevel n :=
  MonoidAlgebra.single (deckGamma n χ g)⁻¹ 1 * x

/-- The inverse deck action on `ℤ[Γ_n]`. -/
def deckActInt (g : G) (x : MonoidAlgebra ℤ (CycGroup n)) : MonoidAlgebra ℤ (CycGroup n) :=
  MonoidAlgebra.single (deckGamma n χ g)⁻¹ 1 * x

theorem deckAct_isInverseDeckAction : IsInverseDeckAction n (deckAct n χ) (deckGamma n χ) :=
  fun _ _ => rfl

theorem deckActInt_isIntInverseDeckAction :
    IsIntInverseDeckAction n (deckActInt n χ) (deckGamma n χ) :=
  fun _ _ => rfl

theorem deckGamma_isCycProj (g : G) :
    IsCycProj n (χ g : ZMod (2 ^ (n + 2))) (deckGamma n χ g) :=
  cycProj_isCycProj n (χ g)

theorem deckAct_one (x : cycLevel n) : deckAct n χ 1 x = x := by
  rw [deckAct, map_one, inv_one, ← MonoidAlgebra.one_def, one_mul]

theorem deckAct_mul (g h : G) (x : cycLevel n) :
    deckAct n χ (g * h) x = deckAct n χ g (deckAct n χ h x) := by
  simp only [deckAct, map_mul, mul_inv_rev, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
  rw [mul_comm (deckGamma n χ h)⁻¹]

theorem deckActInt_one (x : MonoidAlgebra ℤ (CycGroup n)) : deckActInt n χ 1 x = x := by
  rw [deckActInt, map_one, inv_one, ← MonoidAlgebra.one_def, one_mul]

theorem deckActInt_mul (g h : G) (x : MonoidAlgebra ℤ (CycGroup n)) :
    deckActInt n χ (g * h) x = deckActInt n χ g (deckActInt n χ h x) := by
  simp only [deckActInt, map_mul, mul_inv_rev, ← mul_assoc, MonoidAlgebra.single_mul_single,
    mul_one]
  rw [mul_comm (deckGamma n χ h)⁻¹]

/-- If `χ Φ = q`, then `γ Φ = cycFrob q n`. -/
theorem deckGamma_eq_cycFrob (Φ : G) (q : ℕ) (hq : Odd (q : ℤ))
    (hχ : (χ Φ : ZMod (2 ^ (n + 2))) = q) :
    deckGamma n χ Φ = ZInQ.Manuscript.RC.Even.cycFrob (q : ℤ) hq n := by
  have h1 := deckGamma_isCycProj n χ Φ
  rw [hχ] at h1
  have h2 := cycFrob_isCycProj (q : ℤ) hq n
  rw [Int.cast_natCast] at h2
  exact isCycProj_unique h1 h2

end Deck

section Field

variable {Ω : Type u} [Field Ω] {R : Type v} [CommRing R] [Algebra R Ω] {ζ : Ω} {n : ℕ}
  (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2)))

/-- **The Frobenius acts on `P_n` by `σ_q⁻¹`**, with the concrete Galois structure. -/
theorem deckAct_frob (Φ : Ω ≃ₐ[R] Ω) (q : ℕ) (hq : Odd (q : ℤ)) (hΦ : Φ ζ = ζ ^ q)
    (x : cycLevel n) :
    deckAct n (hζ.autToPow R) Φ x = seqRingLimProj cycTransition n
      (((cycFrobUnit (q : ℤ) hq)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * x :=
  frob_acts_on_Pn_cycFrobUnit hζ _ _ (deckAct_isInverseDeckAction n (hζ.autToPow R))
    (deckGamma_isCycProj n (hζ.autToPow R)) Φ q hq hΦ x

theorem deckGamma_frob (Φ : Ω ≃ₐ[R] Ω) (q : ℕ) (hq : Odd (q : ℤ)) (hΦ : Φ ζ = ζ ^ q) :
    deckGamma n (hζ.autToPow R) Φ = ZInQ.Manuscript.RC.Even.cycFrob (q : ℤ) hq n :=
  deckGamma_eq_cycFrob n (hζ.autToPow R) Φ q hq (autToPow_eq_of_pow hζ Φ q hΦ)

end Field

section FrobLift

attribute [local instance] IsSepClosure.sep_closed

variable {K₀ : Type u} {K : Type v} {Ω : Type w} [Field K₀] [Field K] [Field Ω]
  [Algebra K₀ Ω] [Algebra K Ω] [IsSepClosure K Ω] {O : ValuationSubring Ω} {ϖ : K}

/-- The Frobenius lift of `K16TameRelation` acts on `P_n` (concrete Galois structure) by the
level image of `σ_q⁻¹`. -/
theorem deckAct_frobLift (h : InertiaValuationData K Ω O ϖ) (Φ : Ω ≃ₐ[K₀] Ω) (q : ℕ)
    (hres : ∀ y ∈ O, O.valuation (Φ y - y ^ q) < 1) (n : ℕ) (x : cycLevel n) :
    deckAct n ((Frobenius.isPrimitiveRoot_zeta h.two_ne_zero (n + 2)).autToPow K₀) Φ x =
      seqRingLimProj cycTransition n
        (((cycFrobUnit (q : ℤ) (by exact_mod_cast frobLift_q_odd h Φ q hres))⁻¹ :
          cycIwasawaRingˣ) : cycIwasawaRing) * x :=
  deckAct_frob _ Φ q _ (frobLift_zeta h Φ q hres (n + 2)) x

end FrobLift

section Level

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  (P : DiscMod (D ⧸ I)) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
  {ι : Type} [Fintype ι] (n : ℕ)
  {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
  (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W)

/-- **The level identification with the concrete coefficient Galois structure**: if `P ≅ ℤ[Γ_n]`
is the deck module of a cyclotomic character `χ` of `D ⧸ I` (`hPdeck`) and `χ Φ = q`, then
`Φ − 1 ↦ −cycConeN b Fr σ_q n` (the named hypotheses `IsIntInverseDeckAction`, `hγ` of
`levelCycEquiv_frob_sub_cycFrobUnit` are discharged). -/
theorem levelCycEquiv_frob_sub_deck {N' : Subgroup I} {F : I}
    (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (Φ : D) (q qinv : ℕ) (hqodd : Odd (q : ℤ))
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (χ : D ⧸ I →* (ZMod (2 ^ (n + 2)))ˣ)
    (hPdeck : ∀ g y, eP ((P.obj.ρ g).asHom.hom (eP.symm y)) = deckActInt n χ g y)
    (hχΦ : (χ (Φ : D ⧸ I) : ZMod (2 ^ (n + 2))) = q)
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycEquiv I P n hq N htriv eN eP
        (((subgroupCoh I 1 (levelTwist I P N)).obj.ρ (Φ : D ⧸ I)).asHom.hom x - x) =
      -cycConeN b Fr (cycFrobUnit (q : ℤ) hqodd) n (levelCycEquiv I P n hq N htriv eN eP x) :=
  levelCycEquiv_frob_sub_cycFrobUnit I P n b Fr hq N htriv eN eP Φ q qinv hqodd htame hqinv hFr
    (deckGamma n χ) (fun g y => hPdeck g y)
    (deckGamma_eq_cycFrob n χ (Φ : D ⧸ I) q hqodd hχΦ) x

end Level

end ZInQ.Contrib.K16LocalCone

import ZInQKernel.Contrib.OneProof.AppEK1.CentralTwistTwo
import ZInQKernel.Contrib.OneProof.RC.LambdaCoef.FullTorsionGood

/-!
# The central identification at two, and `CentralComparisonGlue`

The central clause R2 of Kato's reciprocity law on the retained classes (`KatoRecipCentral`)
quantifies over every identification `ι` (`CentralComparison`) of the central coefficients
`ℤ[Γ_2](χ_x κ⁻¹) ⊗ E(ℚ_S)[2^i] = E[2^i](χ_h)` with the `2`-power torsion `B_τ(ℚ̄₂)[2^i]` of the
local twist `B_τ = qtwist E r_τ` over `ℚ₂`, equivariantly along `locMap : G_{ℚ₂} → G_{ℚ,S}` and
compatibly with the precision maps (manuscript `diophantine_zq.tex`, App. E, paragraph 6,
tex 7108–7204: `loc₂` is restriction to the decomposition group at `2` followed by this
identification). This file builds `ι` and discharges `CentralComparisonGlue`.

## The construction (`centralIdent`)

1. **Collapse of `Γ_2`.** `Γ_2 = (ℤ/4)ˣ/{±1}` is trivial, so `ℤ[Γ_2] ⊗ T ≅ T`
   (`collapseEquiv`, `t ↦ [1] ⊗ t`), under which the constituent action
   `g ↦ χ_x(g⁻¹)[κ g]⁻¹ ⊗ g` becomes `P ↦ χ_x(g⁻¹) · gP` (`centralCollapse_smul`), and the
   precision map becomes `P ↦ 2P` (`centralCollapse_precMap`).
2. **Restriction to the decomposition group.** Points of `E` over `ℚ_S` are moved to `ℚ̄₂` along
   `embS`, the restriction to `ℚ_S` of the embedding `ℚ̄ → ℚ̄₂` behind `locMap`; this is
   `G_{ℚ₂}`-equivariant along `locMap` (`map_embS_galS`).
3. **The twist.** With `u ∈ ℚ₂`, `u² = h r_τ` (Hensel; `h r_τ ≡ h² ≡ 1 (mod 8)`), and the square
   root `√h ∈ ℚ_S` defining `χ_x`, put `t = embS(√h) r_τ / u`. Then `t² = r_τ`
   (`centralT_sq`) and `σ t = χ_x(locMap σ) t` for `σ ∈ G_{ℚ₂}` (`centralT_galois`): on
   `G_{ℚ₂}` the characters `χ_h` and `χ_{r_τ}` agree. The twisting isomorphism `twistCore` for
   `t` carries `E(ℚ̄₂)` to `B_τ(ℚ̄₂)` and turns `σ` into `χ_x(locMap σ) · σ` (`centralPt_galois`).
4. **Bijectivity.** The composite `E(ℚ_S)[2^i] → B_τ(ℚ̄₂)[2^i]` (`centralTors`) is injective,
   and both sides have `4^i` points when `E[2^∞] ⊆ E(ℚ_S)` (`HasFullTwoTorsion`; the local count
   is the vendored `natCard_torsionBy` over `ℚ̄₂`), so it is bijective
   (`centralTors_bijective`). The two characters cancel, `χ_x(g⁻¹) χ_x(g) = 1`, so the composite
   with the collapse is `G_{ℚ₂}`-equivariant.

Only finite torsion coefficients occur.

## Results

* `centralIdent`: a `CentralComparison E fam hN x (famLocType fam x)` for every family and
  constituent, given `HasFullTwoTorsion ℚ (familyPlaces fam) E`.
* `centralComparisonGlue_of_fullTorsion`, and `centralComparisonGlue_iff`:
  **`CentralComparisonGlue E N` holds exactly when `E[2^∞] ⊆ E(ℚ_S)` for every family**
  (`hasFullTwoTorsion_of_centralComparison`: any identification forces the point count).
  Hence some hypothesis on `E` and `N` is unavoidable: for a prime of bad reduction outside
  `S` the glue can fail.
* `centralComparisonGlue_of_goodReduction`: the glue for every family and constituent when `E`
  has good reduction at every prime not dividing `2N` (through the repository's proved
  `hasFullTwoTorsion_of_goodReduction`).
* `not_recipCentral_zero_of_goodReduction`, `not_recipCentral_zero_of_fullTorsion`:
  **non-vacuity of R2 without `CentralComparisonGlue`**.
* `centralLoc_mem_H1f_iff_of_recipCentral`: (K3)'s first clause for the constructed `ι`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
open ZInQ.Contrib.CloudB3RC53 (qtwist)
open scoped TensorProduct

section Collapse
variable {G Γ T : Type} [Group G] [CommGroup Γ] [Subsingleton Γ] [AddCommGroup T]
  [DistribMulAction G T] (α : G →* (MonoidAlgebra ℤ Γ)ˣ)

/-- Over a trivial group every element of `ℤ[Γ]` is `[1]` times its coefficient. -/
theorem monoidAlgebra_eq_single_one (a : MonoidAlgebra ℤ Γ) :
    a = MonoidAlgebra.single 1 (a.coeff 1) := by
  refine MonoidAlgebra.ext (Finsupp.ext fun γ => ?_)
  rw [Subsingleton.elim γ 1, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- Over a trivial group, the coefficient at `1` is multiplicative. -/
theorem coeff_one_mul_of_subsingleton (a b : MonoidAlgebra ℤ Γ) :
    (a * b).coeff 1 = a.coeff 1 * b.coeff 1 := by
  conv_lhs => rw [monoidAlgebra_eq_single_one a]
  rw [MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul]

/-- The augmentation `ℤ[Γ] ⊗ T → T`, `[γ] ⊗ t ↦ t`, for a trivial group `Γ`. -/
def collapseLin : CoefMod (MonoidAlgebra ℤ Γ) α T →ₗ[ℤ] T :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun (a : MonoidAlgebra ℤ Γ) (t : T) => a.coeff 1 • t)
    (fun a b t => by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul])
    (fun n a t => by rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul])
    (fun a t u => smul_add _ _ _)
    (fun n a t => smul_comm _ _ _))

omit [Subsingleton Γ] [DistribMulAction G T] in
theorem collapseLin_tmul (a : MonoidAlgebra ℤ Γ) (t : T) :
    collapseLin α (CoefMod.equiv _ α T (a ⊗ₜ t)) = a.coeff 1 • t :=
  TensorProduct.lift.tmul _ _

/-- The inverse `t ↦ [1] ⊗ t`. -/
def collapseInv : T →+ CoefMod (MonoidAlgebra ℤ Γ) α T where
  toFun t := CoefMod.equiv _ α T (MonoidAlgebra.single 1 1 ⊗ₜ t)
  map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
  map_add' a b := by rw [TensorProduct.tmul_add, map_add]

/-- **`ℤ[Γ] ⊗ T ≅ T` for a trivial group `Γ`.** -/
def collapseEquiv : CoefMod (MonoidAlgebra ℤ Γ) α T ≃+ T where
  toFun := collapseLin α
  invFun := collapseInv α
  left_inv z := by
    refine TensorProduct.inductionOn (motive := fun v : MonoidAlgebra ℤ Γ ⊗[ℤ] T =>
      collapseInv α (collapseLin α (show CoefMod _ α T from v)) = (show CoefMod _ α T from v))
      (show MonoidAlgebra ℤ Γ ⊗[ℤ] T from z) ?_ ?_
    · intro a t
      change collapseInv α (collapseLin α (CoefMod.equiv _ α T (a ⊗ₜ t))) =
        CoefMod.equiv _ α T (a ⊗ₜ t)
      rw [collapseLin_tmul]
      change CoefMod.equiv _ α T (MonoidAlgebra.single 1 1 ⊗ₜ (a.coeff 1 • t)) = _
      rw [← TensorProduct.smul_tmul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
        ← monoidAlgebra_eq_single_one]
    · intro a b ha hb
      let a' : CoefMod _ α T := a
      let b' : CoefMod _ α T := b
      change collapseInv α (collapseLin α (a' + b')) = a' + b'
      rw [map_add, map_add, ha, hb]
  right_inv t := by
    change collapseLin α (CoefMod.equiv _ α T (MonoidAlgebra.single 1 1 ⊗ₜ t)) = t
    rw [collapseLin_tmul, MonoidAlgebra.coeff_single, Finsupp.single_eq_same, one_smul]
  map_add' := map_add _

/-- The collapse turns the action `g • (a ⊗ t) = α(g) a ⊗ g t` into `t ↦ α(g)₁ · g t`. -/
theorem collapseEquiv_smul (g : G) (z : CoefMod (MonoidAlgebra ℤ Γ) α T) :
    collapseEquiv α (g • z) = ((α g : MonoidAlgebra ℤ Γ).coeff 1) • g • collapseEquiv α z := by
  refine TensorProduct.inductionOn (motive := fun v : MonoidAlgebra ℤ Γ ⊗[ℤ] T =>
      collapseEquiv α (g • (show CoefMod _ α T from v)) =
        ((α g : MonoidAlgebra ℤ Γ).coeff 1) • g • collapseEquiv α (show CoefMod _ α T from v))
      (show MonoidAlgebra ℤ Γ ⊗[ℤ] T from z) ?_ ?_
  · intro a t
    change collapseLin α (g • CoefMod.equiv _ α T (a ⊗ₜ t)) = _ •
      g • collapseLin α (CoefMod.equiv _ α T (a ⊗ₜ t))
    rw [CoefMod.smul_tmul, collapseLin_tmul, collapseLin_tmul, coeff_one_mul_of_subsingleton,
      smul_comm g, mul_smul]
  · intro a b ha hb
    let a' : CoefMod _ α T := a
    let b' : CoefMod _ α T := b
    change collapseEquiv α (g • (a' + b')) = _ • g • collapseEquiv α (a' + b')
    rw [smul_add, map_add, ha, hb, map_add, smul_add, smul_add]

end Collapse

/-! ### `Γ_2` is trivial -/

/-- `(ℤ/4)ˣ = {±1}`. -/
theorem units_zmod_four (u : (ZMod (2 ^ 2))ˣ) : u = 1 ∨ u = -1 := by
  revert u
  decide

/-- **`Γ_2` is trivial.** -/
instance : Subsingleton (GammaLevel 2) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨u, rfl⟩ := gammaProj_surjective 2 a
  obtain ⟨w, rfl⟩ := gammaProj_surjective 2 b
  have h : ∀ v : (ZMod (2 ^ 2))ˣ, gammaProj 2 v = 1 := by
    intro v
    rcases units_zmod_four v with rfl | rfl
    · exact map_one _
    · exact gammaProj_neg_one 2
  rw [h u, h w]

/-- `Γ_2`, at the central level `n = 0 + 2`. -/
instance : Subsingleton (GammaLevel (0 + 2)) := inferInstanceAs (Subsingleton (GammaLevel 2))

section Central

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- The coefficient of the constituent action at level `2` is `χ_x(g⁻¹)`. -/
theorem primAction_coeff_one (g : GKS ℚ (familyPlaces fam)) :
    ((primAction fam hN x 0 g : (MonoidAlgebra ℤ (GammaLevel (0 + 2)))ˣ) :
      MonoidAlgebra ℤ (GammaLevel (0 + 2))).coeff 1 = (famChar fam hN x g⁻¹ : ℤ) := by
  rw [primAction_apply, MonoidAlgebra.coeff_single, Subsingleton.elim
    ((kappaLevel _ g)⁻¹ : GammaLevel (0 + 2)) 1, Finsupp.single_eq_same]

/-- The collapse at the central level: `ℤ[Γ_2](χ_x κ⁻¹) ⊗ E[2^i] ≅ E(ℚ_S)[2^i]`. -/
abbrev centralCollapse (i : ℕ) : PrimMod E fam hN x 0 i ≃+ Lev ℚ (familyPlaces fam) E i :=
  collapseEquiv (primAction fam hN x 0)

/-- Under the collapse, `g` acts by `P ↦ χ_x(g⁻¹) · gP`. -/
theorem centralCollapse_smul (i : ℕ) (g : GKS ℚ (familyPlaces fam)) (m : PrimMod E fam hN x 0 i) :
    centralCollapse E fam hN x i (g • m) =
      (famChar fam hN x g⁻¹ : ℤ) • g • centralCollapse E fam hN x i m := by
  rw [centralCollapse, collapseEquiv_smul, primAction_coeff_one]

/-- The collapse carries the precision map to `P ↦ 2P`. -/
theorem centralCollapse_precMap (i : ℕ) (m : PrimMod E fam hN x 0 (i + 1)) :
    centralCollapse E fam hN x i (precMap E (primAction fam hN x 0) i m) =
      transLev ℚ (familyPlaces fam) E i (centralCollapse E fam hN x (i + 1) m) := by
  refine TensorProduct.inductionOn (motive := fun v : MonoidAlgebra ℤ (GammaLevel (0 + 2)) ⊗[ℤ]
      Lev ℚ (familyPlaces fam) E (i + 1) =>
      centralCollapse E fam hN x i (precMap E (primAction fam hN x 0) i
        (show PrimMod E fam hN x 0 (i + 1) from v)) =
      transLev ℚ (familyPlaces fam) E i (centralCollapse E fam hN x (i + 1)
        (show PrimMod E fam hN x 0 (i + 1) from v))) (show _ ⊗[ℤ] _ from m) ?_ ?_
  · intro a P
    change collapseLin (primAction fam hN x 0) (precMap E (primAction fam hN x 0) i
        (CoefMod.equiv _ (primAction fam hN x 0) _ (a ⊗ₜ P))) =
      transLev ℚ (familyPlaces fam) E i (collapseLin (primAction fam hN x 0)
        (CoefMod.equiv _ (primAction fam hN x 0) _ (a ⊗ₜ P)))
    rw [precMap_tmul, collapseLin_tmul, collapseLin_tmul, map_zsmul]
  · intro a b ha hb
    let a' : PrimMod E fam hN x 0 (i + 1) := a
    let b' : PrimMod E fam hN x 0 (i + 1) := b
    change centralCollapse E fam hN x i (precMap E (primAction fam hN x 0) i (a' + b')) =
      transLev ℚ (familyPlaces fam) E i (centralCollapse E fam hN x (i + 1) (a' + b'))
    rw [map_add, map_add, map_add, ha, hb, map_add]

/-! ### The local square root `t = √r_τ` matched with `√h` -/

/-- The representative `r_τ` of the local type of `h(x)` is the residue of `h(x)` mod `8`. -/
theorem locRep_famLocType :
    locRep (famLocType fam x) = (((fam.h x : ZMod 8)).val : ℚ) := rfl

/-- `h r_τ ≡ h² ≡ 1 (mod 8)`. -/
theorem famH_mul_rep_mod_eight :
    ((fam.h x * (((fam.h x : ZMod 8)).val : ℤ) : ℤ) : ZMod 8) = 1 := by
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact odd_mul_self_zmod8 (fam.odd x)

/-- A square root `u ∈ ℚ₂` of `h(x) r_τ`. -/
def centralUnit : QTwo :=
  (exists_sq_qTwo (famH_mul_rep_mod_eight fam x)).choose

/-- `u² = h r_τ`. -/
theorem centralUnit_sq :
    centralUnit fam x ^ 2 = ((fam.h x * (((fam.h x : ZMod 8)).val : ℤ) : ℤ) : QTwo) :=
  (exists_sq_qTwo (famH_mul_rep_mod_eight fam x)).choose_spec

/-- `√h ∈ ℚ_S` (the square root defining `χ_x`). -/
abbrev centralSqrt : KS ℚ (familyPlaces fam) :=
  sqrtS (famH_ne_zero fam x) (famConductor_places fam hN x)

/-- **`t = √h · r_τ / u ∈ ℚ̄₂`**, a square root of `r_τ` on which `G_{ℚ₂}` acts by
`χ_x ∘ locMap`. -/
def centralT : QbarTwo :=
  embS (familyPlaces fam) (centralSqrt fam hN x) *
      ((((fam.h x : ZMod 8)).val : ℕ) : QbarTwo) / algebraMap QTwo QbarTwo (centralUnit fam x)

/-- `embS(√h)² = h`. -/
theorem embS_centralSqrt_sq :
    embS (familyPlaces fam) (centralSqrt fam hN x) ^ 2 = ((fam.h x : ℤ) : QbarTwo) := by
  rw [← map_pow, centralSqrt, sqrtS_sq, AlgHom.commutes, eq_ratCast, Rat.cast_intCast]

/-- `u ≠ 0`. -/
theorem centralUnit_ne_zero : centralUnit fam x ≠ 0 := by
  intro h0
  have h := centralUnit_sq fam x
  rw [h0, zero_pow two_ne_zero] at h
  have hr : (((fam.h x : ZMod 8)).val : ℤ) ≠ 0 := by
    have := locRep_ne_zero (famLocType fam x)
    rw [locRep_famLocType] at this
    exact_mod_cast this
  have : (fam.h x * (((fam.h x : ZMod 8)).val : ℤ) : ℤ) ≠ 0 :=
    mul_ne_zero (famH_ne_zero fam x) hr
  exact this (by exact_mod_cast h.symm)

/-- `t ≠ 0`. -/
theorem centralT_ne_zero : centralT fam hN x ≠ 0 := by
  have hs : embS (familyPlaces fam) (centralSqrt fam hN x) ≠ 0 := by
    intro h0
    have h := embS_centralSqrt_sq fam hN x
    rw [h0, zero_pow two_ne_zero] at h
    exact famH_ne_zero fam x (by exact_mod_cast h.symm)
  have hr : ((((fam.h x : ZMod 8)).val : ℕ) : QbarTwo) ≠ 0 := by
    have := locRep_ne_zero (famLocType fam x)
    rw [locRep_famLocType] at this
    exact_mod_cast this
  have hu : algebraMap QTwo QbarTwo (centralUnit fam x) ≠ 0 :=
    (map_ne_zero _).mpr (centralUnit_ne_zero fam x)
  exact div_ne_zero (mul_ne_zero hs hr) hu

/-- **`t² = r_τ`.** -/
theorem centralT_sq :
    centralT fam hN x ^ 2 = algebraMap ℚ QbarTwo (locRep (famLocType fam x)) := by
  have hu : algebraMap QTwo QbarTwo (centralUnit fam x) ≠ 0 :=
    (map_ne_zero _).mpr (centralUnit_ne_zero fam x)
  have hu2 : algebraMap QTwo QbarTwo (centralUnit fam x) ^ 2 =
      ((fam.h x : ℤ) : QbarTwo) * ((((fam.h x : ZMod 8)).val : ℕ) : QbarTwo) := by
    rw [← map_pow, centralUnit_sq, map_intCast]
    push_cast
    ring
  have hh : ((fam.h x : ℤ) : QbarTwo) ≠ 0 := by exact_mod_cast famH_ne_zero fam x
  rw [locRep_famLocType, eq_ratCast, Rat.cast_natCast, centralT, div_pow, mul_pow,
    embS_centralSqrt_sq, hu2]
  field_simp

/-- **`σ t = χ_x(locMap σ) t`** for `σ ∈ G_{ℚ₂}`. -/
theorem centralT_galois (σ : GTwo) :
    σ.toAlgHom (centralT fam hN x) =
      (famChar fam hN x (locMap ℚ (familyPlaces fam) placeTwo σ) : ℤ) • centralT fam hN x := by
  have hs := congrArg (embS (familyPlaces fam)) (quadChar_spec (centralSqrt fam hN x)
    (sqrtS_sq _ _) (sqrtS_ne_zero _ _) (locMap ℚ (familyPlaces fam) placeTwo σ))
  rw [embS_galS, map_zsmul] at hs
  rw [centralT, map_div₀, map_mul, map_natCast, AlgHom.commutes, hs, zsmul_eq_mul, zsmul_eq_mul]
  simp only [famChar, quadCharS]
  ring

/-! ### The local identification of the torsion points -/

open scoped Classical in
/-- **`E(ℚ_S) → B_τ(ℚ̄₂)`**: the point map along `embS : ℚ_S → ℚ̄₂` followed by the twisting
isomorphism for `t = centralT` (`t² = r_τ`). -/
def centralPt : (E.baseChange (KS ℚ (familyPlaces fam))).toAffine.Point →+
    PtAlg QTwo (locCurve E (famLocType fam x)) :=
  (ptEquiv QTwo (locCurve E (famLocType fam x))).toAddMonoidHom.comp
    ((twistCore E (locRep (famLocType fam x)) (centralT_ne_zero fam hN x)
      (centralT_sq fam hN x)).toAddMonoidHom.comp
      (Affine.Point.map (W' := E) (embS (familyPlaces fam))))

/-- `centralPt` is injective. -/
theorem centralPt_injective : Function.Injective (centralPt E fam hN x) :=
  (ptEquiv QTwo _).injective.comp
    ((twistCore E _ (centralT_ne_zero fam hN x) (centralT_sq fam hN x)).injective.comp
      (Affine.Point.map_injective _))

open scoped Classical in
theorem centralPt_galois (σ : GTwo) (P : (E.baseChange (KS ℚ (familyPlaces fam))).toAffine.Point) :
    centralPt E fam hN x (Affine.Point.map (W' := E)
        (galS ℚ (familyPlaces fam) (locMap ℚ (familyPlaces fam) placeTwo σ)).toAlgHom P) =
      (famChar fam hN x (locMap ℚ (familyPlaces fam) placeTwo σ) : ℤ) •
        (σ • centralPt E fam hN x P) := by
  simp only [centralPt, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [map_embS_galS, twistCore_galois E _ _ _ σ _ (centralT_galois fam hN x σ), smul_ptEquiv,
    map_zsmul]

/-- **`E(ℚ_S)[2^i] → B_τ(ℚ̄₂)[2^i]`.** -/
def centralTors (i : ℕ) :
    Lev ℚ (familyPlaces fam) E i →+ TorsAlg QTwo (locCurve E (famLocType fam x)) (2 ^ i) where
  toFun P := ⟨centralPt E fam hN x P.1, by
    rw [mem_torsAlg_iff, ← map_nsmul, two_pow_nsmul_lev P, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (centralPt E fam hN x))
  map_add' P Q := Subtype.ext (map_add (centralPt E fam hN x) P.1 Q.1)

/-- `centralTors` is `centralPt` on the underlying points. -/
theorem coe_centralTors (i : ℕ) (P : Lev ℚ (familyPlaces fam) E i) :
    (centralTors E fam hN x i P : PtAlg QTwo (locCurve E (famLocType fam x))) =
      centralPt E fam hN x P.1 := rfl

/-- `centralTors` is injective. -/
theorem centralTors_injective (i : ℕ) : Function.Injective (centralTors E fam hN x i) :=
  fun _ _ h => Subtype.ext (centralPt_injective E fam hN x (congrArg Subtype.val h))

/-- `centralTors (locMap σ · P) = χ_x(locMap σ) · σ (centralTors P)`. -/
theorem centralTors_smul (i : ℕ) (σ : GTwo) (P : Lev ℚ (familyPlaces fam) E i) :
    centralTors E fam hN x i (locMap ℚ (familyPlaces fam) placeTwo σ • P) =
      (famChar fam hN x (locMap ℚ (familyPlaces fam) placeTwo σ) : ℤ) •
        σ • centralTors E fam hN x i P := by
  apply Subtype.ext
  rw [AddSubgroup.coe_zsmul, coe_smul_torsAlg, coe_centralTors, coe_centralTors, coe_smul_torsS,
    centralPt_galois]

/-- `centralTors` commutes with `P ↦ 2P`. -/
theorem centralTors_trans (i : ℕ) (P : Lev ℚ (familyPlaces fam) E (i + 1)) :
    centralTors E fam hN x i (transLev ℚ (familyPlaces fam) E i P) =
      twoMulTors (locCurve E (famLocType fam x)) i (centralTors E fam hN x (i + 1) P) := by
  apply Subtype.ext
  rw [coe_twoMulTors, coe_centralTors, coe_centralTors, coe_transLev, map_nsmul]

/-- `#B_τ(ℚ̄₂)[2^i] = 4^i`. -/
theorem natCard_torsAlg_locCurve [E.IsElliptic] (τ : LocType2) (i : ℕ) :
    Nat.card (TorsAlg QTwo (locCurve E τ) (2 ^ i)) = (2 ^ i) ^ 2 := by
  have hn : (((2 ^ i : ℕ) : ℤ) : QbarTwo) ≠ 0 := by
    rw [Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero i two_ne_zero)
  have h := ((locCurve E τ).baseChange QbarTwo).natCard_torsionBy hn
  rw [Int.natAbs_natCast] at h
  exact h

/-- **`centralTors` is bijective** when `E[2^∞] ⊆ E(ℚ_S)`. -/
theorem centralTors_bijective [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E]
    (i : ℕ) : Function.Bijective (centralTors E fam hN x i) :=
  (centralTors_injective E fam hN x i).bijective_of_nat_card_le
    (by
      rw [natCard_torsAlg_locCurve]
      exact (HasFullTwoTorsion.full (K := ℚ) (S := familyPlaces fam) (W := E) i).ge)

/-! ### The central identification -/

/-- **The central identification `ι` at two** (given `E[2^∞] ⊆ E(ℚ_S)`): at precision `i`,
`ℤ[Γ_2](χ_x κ⁻¹) ⊗ E(ℚ_S)[2^i] ≅ E(ℚ_S)[2^i] → B_τ(ℚ̄₂)[2^i]`, `P ↦ φ_t(embS P)`, with
`τ` the local type of `h(x)`. -/
def centralIdent [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] :
    CentralComparison E fam hN x (famLocType fam x) where
  toEquiv i := (centralCollapse E fam hN x i).trans
    (AddEquiv.ofBijective (centralTors E fam hN x i) (centralTors_bijective E fam hN x i))
  equivariant i σ m := by
    simp only [AddEquiv.trans_apply, AddEquiv.ofBijective_apply]
    rw [centralCollapse_smul, map_zsmul, centralTors_smul, smul_smul, ← Units.val_mul,
      ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_smul]
  compat i m := by
    simp only [AddEquiv.trans_apply, AddEquiv.ofBijective_apply]
    rw [centralCollapse_precMap, centralTors_trans]

/-! ### Sharpness: an identification forces full `2`-power torsion over `ℚ_S` -/

/-- **Any central identification forces `E[2^∞] ⊆ E(ℚ_S)`**: counting points at each precision,
`#E(ℚ_S)[2^i] = #(ℤ[Γ_2] ⊗ E(ℚ_S)[2^i]) = #B_τ(ℚ̄₂)[2^i] = 4^i`. -/
theorem hasFullTwoTorsion_of_centralComparison [E.IsElliptic] {τ : LocType2}
    (ι : CentralComparison E fam hN x τ) : HasFullTwoTorsion ℚ (familyPlaces fam) E where
  full i := by
    change Nat.card (Lev ℚ (familyPlaces fam) E i) = (2 ^ i) ^ 2
    rw [← Nat.card_congr (centralCollapse E fam hN x i).toEquiv,
      Nat.card_congr (ι.toEquiv i).toEquiv, natCard_torsAlg_locCurve]

end Central

/-! ### `CentralComparisonGlue` -/

section Glue

variable {E : WeierstrassCurve ℚ} {N : ℕ}

/-- **`CentralComparisonGlue` from full `2`-power torsion over `ℚ_S`**, for every family with
`N ≠ 0`: the identification is `centralIdent`. -/
theorem centralComparisonGlue_of_fullTorsion [E.IsElliptic]
    (hT : ∀ fam : BinaryFamily N, N ≠ 0 → HasFullTwoTorsion ℚ (familyPlaces fam) E) :
    CentralComparisonGlue E N := fun fam hN x =>
  letI := hT fam hN
  ⟨centralIdent E fam hN x⟩

/-- **`CentralComparisonGlue` is exactly full `2`-power torsion over `ℚ_S`** for every family. -/
theorem centralComparisonGlue_iff [E.IsElliptic] :
    CentralComparisonGlue E N ↔
      ∀ fam : BinaryFamily N, N ≠ 0 → HasFullTwoTorsion ℚ (familyPlaces fam) E := by
  refine ⟨fun hG fam hN => ?_, centralComparisonGlue_of_fullTorsion⟩
  obtain ⟨ι⟩ := hG fam hN 0
  exact hasFullTwoTorsion_of_centralComparison E fam hN 0 ι

open ZInQ.Manuscript.RC.DivisionPoints (HasGoodReductionAt) in
/-- Good reduction away from `2N` gives full `2`-power torsion over `ℚ_S`, `S = prime(2NF)`
(the repository's `hasFullTwoTorsion_of_goodReduction`, the direction of Néron–Ogg–Shafarevich
from good reduction to unramified torsion). -/
theorem hasFullTwoTorsion_familyPlaces [E.IsElliptic]
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (∀ p ∈ (2 * N).primeFactors, (p : 𝓞 ℚ) ∉ v.asIdeal) → HasGoodReductionAt E v)
    (fam : BinaryFamily N) (hN : N ≠ 0) : HasFullTwoTorsion ℚ (familyPlaces fam) E := by
  refine hasFullTwoTorsion_of_goodReduction (fun v hv => ?_) (fun v hv => hgood v ?_)
  · have h := mem_familyPlaces_of_primes fam hN (m := 2) (fun p hp hp2 => by
      have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
      subst this
      exact dvd_mul_of_dvd_left (dvd_mul_right 2 N) _) v
    exact h (by exact_mod_cast hv)
  · intro p hp hpv
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact hv (mem_familyPlaces_of_primes fam hN (m := p) (fun q hq hqp => by
      have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp').mp hqp
      subst this
      exact dvd_mul_of_dvd_left hpd _) v hpv)

open ZInQ.Manuscript.RC.DivisionPoints (HasGoodReductionAt) in
/-- **`CentralComparisonGlue` for every constituent**, when `E` has good reduction at every
prime not dividing `2N`. -/
theorem centralComparisonGlue_of_goodReduction [E.IsElliptic]
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (∀ p ∈ (2 * N).primeFactors, (p : 𝓞 ℚ) ∉ v.asIdeal) → HasGoodReductionAt E v) :
    CentralComparisonGlue E N :=
  centralComparisonGlue_of_fullTorsion (hasFullTwoTorsion_familyPlaces hgood)

/-! ### Non-vacuity of R2 without the glue -/

open ZInQ.Manuscript.RC.DivisionPoints (HasGoodReductionAt) in
/-- **Non-vacuity of R2**: for `E` with good reduction away from `2N`, the zero retained print
fails R2 as soon as one constituent of one binary family has `L_{prime(2N)}(E, χ_x, 1) ≠ 0`. -/
theorem not_recipCentral_zero_of_goodReduction [E.IsElliptic] (c : ℕ)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (∀ p ∈ (2 * N).primeFactors, (p : 𝓞 ℚ) ∉ v.asIdeal) → HasGoodReductionAt E v)
    (hL : ∃ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2),
      ¬ LSValueVanishes E (2 * N).primeFactors (famDirChar fam hN x)) :
    ¬ KatoRecipCentral (KatoRetainedPrint.zero E N c) :=
  not_recipCentral_zero_of_glue c (centralComparisonGlue_of_goodReduction hgood) hL

/-- **Non-vacuity of R2, torsion form**: the same, assuming only `E[2^∞] ⊆ E(ℚ_S)` for the
family of the constituent. -/
theorem not_recipCentral_zero_of_fullTorsion [E.IsElliptic] (c : ℕ)
    (hL : ∃ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2),
      HasFullTwoTorsion ℚ (familyPlaces fam) E ∧
        ¬ LSValueVanishes E (2 * N).primeFactors (famDirChar fam hN x)) :
    ¬ KatoRecipCentral (KatoRetainedPrint.zero E N c) := by
  obtain ⟨fam, hN, x, hT, hnv⟩ := hL
  exact not_recipCentral_zero c ⟨fam, hN, x, ⟨centralIdent E fam hN x⟩, hnv⟩

/-! ### (K3) for the constructed identification -/

open ZInQ.Manuscript.RC.DivisionPoints (HasGoodReductionAt) in
/-- **(K3), first clause, for the constructed `ι`**: from R2 for a retained print `P` and good
reduction away from `2N`, for every family, constituent and retained exponent,
`loc₂ y_x(0) ∈ H¹_f ⇔ L_{prime(2N)}(E, χ_x, 1) = 0`, with `loc₂` built from `centralIdent`. -/
theorem centralLoc_mem_H1f_iff_of_recipCentral [E.IsElliptic] {P : KatoRetainedPrint E N}
    (hR : KatoRecipCentral P)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (∀ p ∈ (2 * N).primeFactors, (p : 𝓞 ℚ) ∉ v.asIdeal) → HasGoodReductionAt E v)
    (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e)
    (hv : N.factorization 2 ≤ e) :
    letI := hasFullTwoTorsion_familyPlaces hgood fam hN
    (centralLoc (centralIdent E fam hN x) P he hv ∈ H1f E (famLocType fam x) ↔
      LSValueVanishes E (2 * N).primeFactors (famDirChar fam hN x)) := by
  let _ := hasFullTwoTorsion_familyPlaces hgood fam hN
  obtain ⟨_, _, _, _, _, _, _, h⟩ := k3_of_recipCentral hR
  exact (h fam hN x he hv (centralIdent E fam hN x)).1

end Glue

end ZInQ.Manuscript.AppEK1

import ZInQKernel.Contrib.OneProof.BaseZeroLeaf.FaithfulCore

/-!
# Bridges from the faithful base-zero core

* `nonempty_baseZeroCoreFaithful_of_cone` (PROVED): the faithful core from its other fields and the
  hypotheses of `exists_baseLam` (the cone of `j` is a sum of tame local models with unit
  hypotheses): `exists_baseLam` produces the homotopy inverse `ψ = j⁻¹`, and `c z := c(z)`.
* `BaseZeroLeafModelFaithful`, `BaseZeroLeafInputsFaithful`: the leaf with the faithful core.
* `BaseZeroLeafModelFaithful.toText`, `baseZeroLeafInputsText_of_faithful` (PROVED): the faithful
  leaf implies the current leaf `BaseZeroLeafInputsText`; hence `BaseZeroLeafInputsSqrt`
  (`baseZeroLeafInputsSqrt_of_faithful`) and, with the Artin factorization, `BaseZeroLeafInputs`
  (`baseZeroLeafInputs_of_faithful`).

## What the faithful core still takes as input (open)

1. **The genuine `Λ`-adic Selmer complex at the base**: `CU`, `e1`, `e2`, `hd` are a complex with a
   prescribed degree-one/two matrix window; they are not identified with the primitive Selmer
   complex over `Λ_(t)` (tex 4341–4369; no genuine two-term model over `Λ_(t)` is constructed).
   Likewise `C'`, `C`, `Z`, `j`, `c`, `z` are not identified with `C_{U⊥}`, `τ^* C_U`, the complex
   of the class and the class.
2. **Cup-product duality** (Nekovář, *Selmer complexes*, Astérisque 310 (2006)): `pd1`, `pd2` with
   the Leibniz identity `hL1` are not identified with the trace of the Selmer cup product
   (`exists_baseLam_selmer` gives the Leibniz identities for such a pairing once `CU`, `C'` are
   Selmer complexes, which item 1 lacks); the homotopy equivalence `hinv` is an input, produced
   by `exists_baseLam` only under the tame-cone hypothesis, which is not established for the
   genuine complexes.
3. **The central comparison**: `central` is an abstract equivalence from the central matrix kernel
   to the rational full Selmer product (tex 4350–4352, 3952–3962, 5305–5311), with no naturality;
   `pi0`, `hpi`, `hzbar`, `hkappa` are the comparison data at the limit, not derived from a
   genuine comparison map.
4. **The Heegner classes**: the stage data `SplitNormStage` (the points `E(H_r)`, the Galois action,
   the trace `a_r`, the norm relation (4.1)) remain abstract; (4.1) is the print of Cai–Chen–Liu,
   Trans. AMS 370 (2018), Theorem 2.15, p. 3730, page reading not performed here. Of the stage
   cones only `H¹` and the Kummer map `δ` are pinned to genuine continuous cohomology; the cochain
   groups, `cls`, `honto`, `hinj`, the class `hzcls` and the projections `p1`, `p0` are not.
5. **`κ`**: only its factorization through the genuine Kummer map of `E(K)` is imposed
   (`KappaThroughKummer`); its identification with `i ∘ κ_K` in the model's coordinates is part
   of item 3.
6. `uprim`, `hu`, `hprimId` as in the current core.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.BaseZeroLeaf

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC
  ZInQ.Manuscript.RC.BaseZeroAssembly ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Limits
  ZInQ.Contrib.CloudB3RC53.PairedFunctional
open CategoryTheory Matrix Filter

/-- **The faithful core from the hypotheses of `exists_baseLam`** (PROVED): given the fields of
`BaseZeroCoreFaithful` other than `hinv`, `hinv_hom`, `ψ`, `hψ`, `cz`, `hcz_eq`, the hypotheses of
`exists_baseLam` for `(Z, j, c, z)`, and the coordinate statement for every homotopy inverse of
`j`, a faithful core exists, with `ψ` the homotopy inverse produced by `exists_baseLam` and
`c z = c(z)`. -/
theorem nonempty_baseZeroCoreFaithful_of_cone {ℓ : ℕ} (D : RCData ℓ) (Fam : Family)
    (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (P : (curveOver ℓ K).toAffine.Point) (m : ℕ)
    (Dm : Matrix (Fin (m + 1)) (Fin (m + 1)) Rings.LambdaT)
    (central : CentralSelmerComparison (selmerTwoPower (Ecurve ℓ))
      (selmerTwoPower (Etw ℓ D.kfin)) Dm)
    (zm : Fin (m + 1) → Rings.LambdaT) (hzm : Dm *ᵥ zm = 0)
    (CU C' C Z : CochainComplex (ModuleCat.{0} Rings.LambdaT) ℤ)
    (e1 : CU.X 1 ≃ₗ[Rings.LambdaT] (Fin (m + 1) → Rings.LambdaT))
    (e2 : CU.X 2 ≃ₗ[Rings.LambdaT] (Fin (m + 1) → Rings.LambdaT))
    (hd : ∀ y, e2 ((CU.d 1 2).hom y) = Dm *ᵥ e1 y)
    (j : C' ⟶ C) (c : Z ⟶ C) (z : Z.X 1)
    (pd1 : CU.X 1 →ₗ[Rings.LambdaT] C'.X 2 →ₗ[Rings.LambdaT] Rings.LambdaT)
    (pd2 : CU.X 2 →ₗ[Rings.LambdaT] C'.X 1 →ₗ[Rings.LambdaT] Rings.LambdaT)
    (pd3 : CU.X 3 →ₗ[Rings.LambdaT] C'.X 0 →ₗ[Rings.LambdaT] Rings.LambdaT) (ε ε' : Rings.LambdaT)
    (ι : Type) [Fintype ι] (Mv : ι → Type) [∀ v, AddCommGroup (Mv v)]
    [∀ v, Module Rings.LambdaT (Mv v)] (Aq Cin Dq : ∀ v, Module.End Rings.LambdaT (Mv v))
    (hDC : ∀ v, Dq v * Cin v = Cin v * Aq v) (n : ι → ℤ)
    (hunit : ∀ v, (IsUnit (Aq v) ∧ IsUnit (Dq v)) ∨ IsUnit (Cin v))
    (hcone : Nonempty (HomotopyEquiv (CochainComplex.mappingCone j)
      (⨁ fun v => (tameComplex (Aq v) (Cin v) (Dq v) (hDC v))⟦n v⟧)))
    (hz : (Z.d 1 2).hom z = 0)
    (hL1 : ∀ w y, pd2 ((CU.d 1 2).hom w) y = ε * pd1 w ((C'.d 1 2).hom y))
    (hL2 : ∀ w y, pd2 w ((C'.d 0 1).hom y) = ε' * pd3 ((CU.d 2 3).hom w) y)
    (uprim : FractionRing Uniform.Lambda)
    (hu : ∀ e : HomotopyEquiv C' C, e.hom = j → Central.IsClassFunctionalCoord
      (Dm.map (algebraMap Rings.LambdaT (FractionRing Uniform.Lambda)))
      (fun i => algebraMap Rings.LambdaT (FractionRing Uniform.Lambda) (zm i))
      (fun i => algebraMap Rings.LambdaT (FractionRing Uniform.Lambda)
        (BaseZeroLam.rowOf (BaseZeroLam.baseLam pd2 e.inv ((c.f 1).hom z)) e2 i)) uprim)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (L : ℤ) (hL : L ≠ 0) (N M0 : ℕ)
    (stage : ∀ i, GenuineStage45 hE K P L i N M0)
    (pi0 : (Fin N → ℚ_[2]) →ₗ[ℚ_[2]] (Fin (m + 1) → ℚ_[2]))
    (hpi : ∀ v : Fin M0 → ℚ_[2],
      pi0 ((ulimMat U fun i => (stage i).stage.dC).map PadicInt.Coe.ringHom *ᵥ v) = 0)
    (hzbar : pi0 (toQVec (ulimVec U fun i => (stage i).stage.zeta)) =
      fun a => Rings.rhoT (zm a))
    (kappa : (curveOver ℓ K).toAffine.Point →+ (Fin (m + 1) → ℚ_[2]))
    (hkappa : pi0 (toQVec (ulimVec U fun i => (stage i).stage.jay)) = kappa P)
    (hkappaKummer : KappaThroughKummer hE K kappa)
    (hprimId : IsTExpansion uprim (D.uPrim Fam 0)) :
    Nonempty (BaseZeroCoreFaithful D Fam hE K P) := by
  obtain ⟨e, he, -⟩ := BaseZeroLam.exists_baseLam Z j c z pd1 pd2 pd3 ε ε' ι Mv Aq Cin Dq hDC n
    hunit hcone hz hL1 hL2
  exact ⟨{
    m := m
    Dm := Dm
    central := central
    zm := zm
    hzm := hzm
    CU := CU
    C' := C'
    C := C
    e1 := e1
    e2 := e2
    hd := hd
    pd1 := pd1
    pd2 := pd2
    ε := ε
    hL1 := hL1
    Z := Z
    j := j
    c := c
    z := z
    hz := hz
    hinv := e
    hinv_hom := he
    ψ := e.inv
    hψ := rfl
    cz := (c.f 1).hom z
    hcz_eq := rfl
    uprim := uprim
    hu := hu e he
    U := U
    hU := hU
    L := L
    hL := hL
    N := N
    M0 := M0
    stage := stage
    pi0 := pi0
    hpi := hpi
    hzbar := hzbar
    kappa := kappa
    hkappa := hkappa
    hkappaKummer := hkappaKummer
    hprimId := hprimId }⟩

/-- **The base-zero leaf model, faithful edition** (tex 4330–4376): the conductor-one Heegner data
in the form `HeegnerDataSqrt` and a faithful core at the Heegner point. -/
structure BaseZeroLeafModelFaithful {ℓ : ℕ} (D : RCData ℓ) (Fam : Family) : Type 1 where
  /-- `E_ℓ` is elliptic -/
  hE : (Ecurve ℓ).IsElliptic
  /-- the field `K = ℚ(√k)` -/
  K : Type
  [fieldK : Field K]
  [nfK : NumberField K]
  [decK : DecidableEq K]
  /-- the conductor-one Heegner point -/
  P : (curveOver ℓ K).toAffine.Point
  /-- its Heegner data -/
  heegner : HeegnerDataSqrt (Ecurve ℓ) hE (D.kfin : ℚ) K P
  /-- the faithful core at `P` -/
  core : BaseZeroCoreFaithful D Fam hE K P

attribute [instance] BaseZeroLeafModelFaithful.fieldK BaseZeroLeafModelFaithful.nfK
  BaseZeroLeafModelFaithful.decK

/-- **The current leaf model from the faithful one** (PROVED). -/
def BaseZeroLeafModelFaithful.toText {ℓ : ℕ} {D : RCData ℓ} {Fam : Family}
    (M : BaseZeroLeafModelFaithful D Fam) : BaseZeroLeafModelText D Fam where
  hE := M.hE
  K := M.K
  P := M.P
  heegner := M.heegner
  core := M.core.toText

/-- **The base-zero leaf inputs, faithful edition**, quantified as `BaseZeroLeafInputsText`. -/
def BaseZeroLeafInputsFaithful {ℓ : ℕ} (D : RCData ℓ) : Prop :=
  SelmerCorankOneOverK ℓ D.kfin → AnalyticRank (Etw ℓ D.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F → Nonempty (BaseZeroLeafModelFaithful D F)

/-- **The faithful leaf implies the current leaf** (PROVED). -/
theorem baseZeroLeafInputsText_of_faithful {ℓ : ℕ} {D : RCData ℓ}
    (h : BaseZeroLeafInputsFaithful D) : BaseZeroLeafInputsText D :=
  fun hSel hk Co Ce F hF => (h hSel hk Co Ce F hF).map BaseZeroLeafModelFaithful.toText

/-- **`BaseZeroLeafInputsSqrt` from the faithful leaf** (PROVED). -/
theorem baseZeroLeafInputsSqrt_of_faithful {ℓ : ℕ} {D : RCData ℓ}
    (h : BaseZeroLeafInputsFaithful D) : BaseZeroLeafInputsSqrt D :=
  baseZeroLeafInputsSqrt_of_text (baseZeroLeafInputsText_of_faithful h)

/-- **`BaseZeroLeafInputs` from the faithful leaf and the Artin factorization** (PROVED). -/
theorem baseZeroLeafInputs_of_faithful {ℓ : ℕ} {D : RCData ℓ}
    (hA : GenusOdd.ArtinFactorization) (h : BaseZeroLeafInputsFaithful D) :
    BaseZeroLeafInputs D :=
  baseZeroLeafInputs_of_text hA (baseZeroLeafInputsText_of_faithful h)

end ZInQ.Manuscript.RC.BaseZeroLeaf

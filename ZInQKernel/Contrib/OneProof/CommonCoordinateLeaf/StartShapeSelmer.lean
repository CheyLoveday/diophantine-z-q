import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StartShapeCounts

/-!
# The Euler characteristic and `h¹ − h⁰` of the residual Selmer complex with old conditions

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-residual-bound` (tex 4453–4648), the cone
(4.3) and its counts (tex 4519–4575). For the actual stage Selmer complex
`selCx (actualSelData hS W (j + 1) α c)` with residual module `W = E[2] = 𝔽₂²` over an imaginary
quadratic `K`, whose old conditions on `S₀` are the full condition outside a set `Kum` of
Kummer places and Kummer conditions at the places of `Kum` (the unramified condition at the new
places of `S`):

* **`residualSel_euler`** (PROVED): the residual Euler characteristic vanishes,
  `h⁰ + h² = h¹ + h³`;
* **`residualSel_h1_sub_h0`** (PROVED): `h¹ − h⁰ ≥ 2 · #{full places} − 2`.

Inputs: the named prints (Milne ADT I.2.3, I.2.8, I.4.10, I.5.1, the local cohomological
dimension, I.2.1 and I.4.15 for finiteness), and at each Kummer place the term range `[0, 1]` and
finite residual cohomology of the condition (both PROVED for the standard old conditions in the
staged application), together with the one local input:

* **`KummerResidualCount U d`** (a proposition, NOT proved here): the residual cohomology of the
  Kummer condition complex `U` at `w` has `h¹ = h⁰ + d_w` (tex 4551–4556: "the derived condition
  has residual dimensions `(2, 2 + d_w)` in degrees zero and one").

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape

open CategoryTheory IsLocalRing NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx selCx SelData)
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  gcxBaseChange)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (selDataBaseChange piBaseChangeHom
  piBaseChangeHom_bijective homologyIsoOfBijective BCoef finite_bcoef finite_residueField)
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.GenuineInst
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt MilneADT_I_2_8 MilneADT_I_2_3_trivial)

attribute [local instance] acoefTop acoefTop_discrete

/-- **The residual Kummer count** (tex 4551–4556): the residual cohomology of a local condition
complex `U` over a local ring satisfies `h¹ = h⁰ + d`. At an old Kummer place `w` with
`d = d_w` this is the Euler characteristic part of the text's "the derived condition has residual
dimensions `(2, 2 + d_w)` in degrees zero and one", which rests on `E^{(h)}(K_w)^∧_2` being
`ℤ₂^{d_w}` plus finite torsion with two generators. Kind: definition (a proposition; NOT proved
here, a named local input). -/
def KummerResidualCount {A : Type} [CommRing A] [IsLocalRing A] (U : GCx A) (d : ℕ) : Prop :=
  Module.finrank (ResidueField A) ((gcxBaseChange (ResidueField A) U).toCC.homology 1) =
    Module.finrank (ResidueField A) ((gcxBaseChange (ResidueField A) U).toCC.homology 0) + d

/-- The text's residual dimensions `(2, 2 + d)` give the count. Kind: PROVED. -/
theorem kummerResidualCount_of_dims {A : Type} [CommRing A] [IsLocalRing A] (U : GCx A) (d : ℕ)
    (h0 : Module.finrank (ResidueField A) ((gcxBaseChange (ResidueField A) U).toCC.homology 0) = 2)
    (h1 : Module.finrank (ResidueField A) ((gcxBaseChange (ResidueField A) U).toCC.homology 1) =
      2 + d) : KummerResidualCount U d := by
  unfold KummerResidualCount
  omega

/-- The residual cohomology rank of a complex over a local ring. Kind: definition. -/
def resRank {A : Type} [CommRing A] [IsLocalRing A] (C : GCx A) (n : ℤ) : ℕ :=
  Module.finrank (ResidueField A) ((gcxBaseChange (ResidueField A) C).toCC.homology n)

section General

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (W : WeierstrassCurve K) [W.IsElliptic]

/-- **The unramified residual condition has `h⁰ = h¹`** (a two-term complex of an endomorphism of
the residual module), and no cohomology in other degrees. Kind: PROVED. -/
theorem urAt_residual_euler (i : ℕ) [NeZero i] (M₀ : Type) [AddCommGroup M₀] [Module (Acoef i) M₀]
    [DistribMulAction (GKS K S₀) M₀] [SMulCommClass (GKS K S₀) (Acoef i) M₀]
    [TopologicalSpace M₀] [DiscreteTopology M₀] [ContinuousSMul (GKS K S₀) M₀] [Finite M₀]
    (v : Places K S) (hv : v.1 ∉ S₀) :
    Module.finrank (ResidueField (Acoef i))
        ((gcxBaseChange (ResidueField (Acoef i)) (urAt hS (Acoef i) M₀ v hv).U).toCC.homology 0) =
      Module.finrank (ResidueField (Acoef i))
        ((gcxBaseChange (ResidueField (Acoef i))
          (urAt hS (Acoef i) M₀ v hv).U).toCC.homology 1) := by
  let k := ResidueField (Acoef i)
  have : Finite k := finite_residueField
  let V := (urRep (Acoef i) M₀ (newPlace v hv)).V
  let f := ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.frob
    (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.eUr K v.1) (urRep (Acoef i) M₀ (newPlace v hv)) - 1
  change Module.finrank k ((gcxBaseChange k (endomorphismTwoTermCx i V f)).toCC.homology 0) =
    Module.finrank k ((gcxBaseChange k (endomorphismTwoTermCx i V f)).toCC.homology 1)
  have : Finite (BCoef (Acoef i) k V) := finite_bcoef _ _ _
  let e0 : (gcxBaseChange k (endomorphismTwoTermCx i V f)).X 0 ≃ₗ[k] BCoef (Acoef i) k V :=
    LinearEquiv.baseChange (Acoef i) k _ _
      (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom f)
        ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.rel01).toLinearEquiv
  let e1 : (gcxBaseChange k (endomorphismTwoTermCx i V f)).X 1 ≃ₗ[k] BCoef (Acoef i) k V :=
    LinearEquiv.baseChange (Acoef i) k _ _
      (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom f)
        ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.rel01 (by decide)).toLinearEquiv
  have : Finite ((gcxBaseChange k (endomorphismTwoTermCx i V f)).X 0) :=
    Finite.of_injective _ e0.injective
  have : Finite ((gcxBaseChange k (endomorphismTwoTermCx i V f)).X 1) :=
    Finite.of_injective _ e1.injective
  have : Module.Finite k ((gcxBaseChange k (endomorphismTwoTermCx i V f)).X 0) :=
    Module.Finite.of_finite
  have : Module.Finite k ((gcxBaseChange k (endomorphismTwoTermCx i V f)).X 1) :=
    Module.Finite.of_finite
  have h := twoTerm_euler (gcxBaseChange k (endomorphismTwoTermCx i V f))
    (fun n hn => tensor_subsingleton_right k _ (endomorphismTwoTermCx_term_range i V f n hn))
  rw [e0.finrank_eq, e1.finrank_eq] at h
  omega

/-- The unramified residual condition has no cohomology outside degrees `0, 1`.
Kind: PROVED. -/
theorem urAt_residual_zero (i : ℕ) [NeZero i] (M₀ : Type) [AddCommGroup M₀]
    [Module (Acoef i) M₀] [DistribMulAction (GKS K S₀) M₀] [SMulCommClass (GKS K S₀) (Acoef i) M₀]
    [TopologicalSpace M₀] [DiscreteTopology M₀] [ContinuousSMul (GKS K S₀) M₀] [Finite M₀]
    (v : Places K S) (hv : v.1 ∉ S₀) (n : ℤ) (hn : n < 0 ∨ 1 < n) :
    Module.finrank (ResidueField (Acoef i))
        ((gcxBaseChange (ResidueField (Acoef i)) (urAt hS (Acoef i) M₀ v hv).U).toCC.homology n) =
      0 := by
  have := baseChange_homology_subsingleton_of_term (ResidueField (Acoef i)) _ n
    (urAt_term_range hS i M₀ v hv n hn)
  exact Module.finrank_zero_of_subsingleton

/-! ### The pieces of the residual Selmer complex -/

variable (j : ℕ) (α : GKS K S₀ →* (Acoef (j + 1))ˣ) [IsOpenKer α]
  (c : ∀ v : Places K S, v.1 ∈ S₀ → CondAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)

/-- The residue-field base change of the actual Selmer data. Kind: definition. -/
def resData : SelData (ResidueField (Acoef (j + 1))) :=
  selDataBaseChange (ResidueField (Acoef (j + 1))) (actualSelData hS W (j + 1) α c)

/-- The residual cohomology rank of the condition at a place. Kind: definition. -/
def condRk (v : Places K S) (n : ℤ) : ℕ :=
  resRank ((actualConditions hS W (j + 1) α c).U v) n

/-- The cohomology rank of the local complex of the residual module at a place.
Kind: definition. -/
def locRk (v : Places K S) (n : ℤ) : ℕ :=
  Module.finrank (ZMod 2) ((locAt K S (ZMod 2) (inflatedResidualModule hS W) v).toCC.homology n)

variable (S) in
/-- The cohomology rank of the global complex of `𝔽₂²`. Kind: definition. -/
def globRk (n : ℤ) : ℕ :=
  Module.finrank (ZMod 2) ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology n)

/-- The residual cohomology of the actual Selmer complex is that of the base-changed data.
Kind: PROVED. -/
theorem residualSel_finrank (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1)))
        (residualCohomologyAt (selCx (actualSelData hS W (j + 1) α c)) n) =
      Module.finrank (ResidueField (Acoef (j + 1)))
        ((selCx (resData hS W j α c)).toCC.homology n) :=
  (residualSelEquiv _ n).finrank_eq

/-- The global part. Kind: PROVED. -/
theorem resData_G (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) ((resData hS W j α c).G.toCC.homology n) =
      globRk S n := by
  refine ((inflatedGlobalResidualEquiv hS W j α hT hM hE2).finrank_homology n).trans ?_
  change Module.finrank (ZMod 2) ((natCx (contCochains (ZMod 2) (GKS K S)
    (inflatedResidualModule hS W))).toCC.homology n) = _
  exact finrank_natCx_triv_eq (inflated_smul_eq hS W hWc) (fun _ _ => rfl) (N := Wgen K S)
    (torsTwoLinearG hS W hE2) n

theorem resData_G_finite (hT : FullTorsion K S₀ W (2 ^ (j + 1)))
    (hM : FullTorsion K S₀ W (2 ^ j)) (hE2 : FullTorsion K S₀ W 2)
    (hglob : MilneGlobalFiniteness) (hSfin : S.Finite)
    (h2S : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) ((resData hS W j α c).G.toCC.homology n) := by
  have : Finite (inflatedResidualModule hS W) :=
    inferInstanceAs (Finite (TwoTorsionResidual K S₀ W))
  have := fixedGlobalCohomology_finite K S (inflatedResidualModule hS W) hglob hSfin h2S n
  have : Finite ((gcxBaseChange (ResidueField (Acoef (j + 1)))
      (globalCx (Acoef (j + 1)) (GKS K S) (MinS hS W (j + 1) α))).toCC.homology n) :=
    Finite.of_injective _ ((inflatedGlobalResidualEquiv hS W j α hT hM hE2).homology n).injective
  change Module.Finite (ResidueField (Acoef (j + 1))) ((gcxBaseChange _
    (globalCx (Acoef (j + 1)) (GKS K S) (MinS hS W (j + 1) α))).toCC.homology n)
  exact Module.Finite.of_finite

theorem locAt_finite (hloc : MilneLocalFiniteness) (v : Places K S) (n : ℤ) :
    Module.Finite (ZMod 2)
      ((locAt K S (ZMod 2) (inflatedResidualModule hS W) v).toCC.homology n) := by
  have : Finite (inflatedResidualModule hS W) :=
    inferInstanceAs (Finite (TwoTorsionResidual K S₀ W))
  have : Finite (ResMod (locMap K S v.1) (inflatedResidualModule hS W)) :=
    inferInstanceAs (Finite (inflatedResidualModule hS W))
  have := hloc K v.1 (ZMod 2) (ResMod (locMap K S v.1) (inflatedResidualModule hS W))
    inferInstance n
  exact Module.Finite.of_finite

/-- The local part. Kind: PROVED. -/
theorem resData_L [Fintype (Places K S)] (hT : FullTorsion K S₀ W (2 ^ (j + 1)))
    (hM : FullTorsion K S₀ W (2 ^ j)) (hE2 : FullTorsion K S₀ W 2)
    (hloc : MilneLocalFiniteness) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) ((resData hS W j α c).L.toCC.homology n) =
      ∑ v : Places K S, locRk hS W v n := by
  classical
  refine ((inflatedLocalSumResidualEquiv hS W j α hT hM hE2).finrank_homology n).trans ?_
  exact finrank_piCx_homology (fun v => locAt K S (ZMod 2) (inflatedResidualModule hS W) v) n
    (fun v => locAt_finite hS W hloc v n)

theorem resData_L_finite (hT : FullTorsion K S₀ W (2 ^ (j + 1)))
    (hM : FullTorsion K S₀ W (2 ^ j)) (hE2 : FullTorsion K S₀ W 2)
    (hloc : MilneLocalFiniteness) (hSfin : S.Finite) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) ((resData hS W j α c).L.toCC.homology n) := by
  classical
  let _ : Fintype (Places K S) := hSfin.fintype
  have : Finite (inflatedResidualModule hS W) :=
    inferInstanceAs (Finite (TwoTorsionResidual K S₀ W))
  have := fixedLocalCohomology_finite K S (inflatedResidualModule hS W) hloc hSfin n
  have : Finite ((gcxBaseChange (ResidueField (Acoef (j + 1)))
      (localSumCx (Acoef (j + 1)) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) (MinS hS W (j + 1) α))).toCC.homology n) :=
    Finite.of_injective _
      ((inflatedLocalSumResidualEquiv hS W j α hT hM hE2).homology n).injective
  change Module.Finite (ResidueField (Acoef (j + 1))) ((gcxBaseChange _
    (localSumCx (Acoef (j + 1)) (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) (MinS hS W (j + 1) α))).toCC.homology n)
  exact Module.Finite.of_finite

theorem actualConditions_U_old (v : Places K S) (hv : v.1 ∈ S₀) :
    (actualConditions hS W (j + 1) α c).U v = (c v hv).U := by
  change (urOutside hS (Acoef (j + 1)) (Mcoef K S₀ W (j + 1) α) c v).U = _
  simp only [urOutside, dite_eq_left hv]

theorem actualConditions_U_new (v : Places K S) (hv : v.1 ∉ S₀) :
    (actualConditions hS W (j + 1) α c).U v =
      (urAt hS (Acoef (j + 1)) (Mcoef K S₀ W (j + 1) α) v hv).U := by
  change (urOutside hS (Acoef (j + 1)) (Mcoef K S₀ W (j + 1) α) c v).U = _
  simp only [urOutside, dite_eq_right hv]

/-- A full condition has the local ranks. Kind: PROVED. -/
theorem condRk_full (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) (v : Places K S) (hv : v.1 ∈ S₀)
    (hU : (c v hv).U = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v) (n : ℤ) :
    condRk hS W j α c v n = locRk hS W v n := by
  unfold condRk
  rw [actualConditions_U_old hS W j α c v hv, hU]
  exact (inflatedLocalResidualEquiv hS W j α hT hM hE2 v).finrank_homology n

theorem condRk_full_finite (hT : FullTorsion K S₀ W (2 ^ (j + 1)))
    (hM : FullTorsion K S₀ W (2 ^ j)) (hE2 : FullTorsion K S₀ W 2) (hloc : MilneLocalFiniteness)
    (v : Places K S) (hv : v.1 ∈ S₀)
    (hU : (c v hv).U = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) ((gcxBaseChange (ResidueField (Acoef (j + 1)))
      ((actualConditions hS W (j + 1) α c).U v)).toCC.homology n) := by
  rw [actualConditions_U_old hS W j α c v hv, hU]
  have := locAt_finite hS W hloc v n
  have : Finite ((locAt K S (ZMod 2) (inflatedResidualModule hS W) v).toCC.homology n) :=
    Module.finite_of_finite (ZMod 2)
  have : Finite ((gcxBaseChange (ResidueField (Acoef (j + 1)))
      (locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)).toCC.homology n) :=
    Finite.of_injective _ ((inflatedLocalResidualEquiv hS W j α hT hM hE2 v).homology n).injective
  exact Module.Finite.of_finite

theorem condRk_new_finite (v : Places K S) (hv : v.1 ∉ S₀) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) ((gcxBaseChange (ResidueField (Acoef (j + 1)))
      ((actualConditions hS W (j + 1) α c).U v)).toCC.homology n) := by
  rw [actualConditions_U_new hS W j α c v hv]
  have : Finite (Mcoef K S₀ W (j + 1) α) := inferInstance
  exact ZInQ.Contrib.RC53Assist.ResidualFiniteness.urAt_residualCohomologyFinite
    (k := Acoef (j + 1)) hS (Mcoef K S₀ W (j + 1) α) v hv n

/-- The condition part. Kind: PROVED. -/
theorem resData_U [Fintype (Places K S)]
    (hfin : ∀ v n, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        ((actualConditions hS W (j + 1) α c).U v)).toCC.homology n)) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) ((resData hS W j α c).U.toCC.homology n) =
      ∑ v : Places K S, condRk hS W j α c v n := by
  classical
  refine ((homologyIsoOfBijective (piBaseChangeHom _ (actualConditions hS W (j + 1) α c).U)
    (piBaseChangeHom_bijective _ _) n).toLinearEquiv.finrank_eq).trans ?_
  exact finrank_piCx_homology _ n (fun v => hfin v n)

theorem resData_U_finite [Fintype (Places K S)]
    (hfin : ∀ v n, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        ((actualConditions hS W (j + 1) α c).U v)).toCC.homology n)) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) ((resData hS W j α c).U.toCC.homology n) := by
  classical
  change Module.Finite (ResidueField (Acoef (j + 1))) ((gcxBaseChange _
    (piCx (actualConditions hS W (j + 1) α c).U)).toCC.homology n)
  have := piCx_homology_finite (fun v => gcxBaseChange (ResidueField (Acoef (j + 1)))
    ((actualConditions hS W (j + 1) α c).U v)) n (fun v => hfin v n)
  exact Module.Finite.equiv (homologyIsoOfBijective (piBaseChangeHom _
    (actualConditions hS W (j + 1) α c).U) (piBaseChangeHom_bijective _ _) n).toLinearEquiv.symm

open scoped Classical in
/-- **The per-place identities** (tex 4544–4573): with `uⁿ`, `lⁿ` the residual ranks of the
condition and of the local complex at `v`,
`χ(U_v) − χ(K_v) = d_v` and `(l⁰ − l¹) + (u¹ − u⁰) = −2 − d_v + 2 [v full]`. Kind: PROVED. -/
theorem condRk_place (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S₀)
    (Kum : Set (HeightOneSpectrum (𝓞 K)))
    (hKum2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ Kum)
    (hfull : ∀ v hv, v.1 ∉ Kum → (c v hv).U = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
    (hkt : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, n < 0 ∨ 1 < n → Subsingleton ((c v hv).U.X n))
    (hkc : ∀ v hv, v.1 ∈ Kum → KummerResidualCount (c v hv).U (twoDeg v.1)) (v : Places K S) :
    (((condRk hS W j α c v 0 : ℤ) - condRk hS W j α c v 1 + condRk hS W j α c v 2 -
        condRk hS W j α c v 3) - ((locRk hS W v 0 : ℤ) - locRk hS W v 1 + locRk hS W v 2)) =
        twoDeg v.1 ∧
      (((locRk hS W v 0 : ℤ) - locRk hS W v 1) +
        ((condRk hS W j α c v 1 : ℤ) - condRk hS W j α c v 0)) =
        -2 - twoDeg v.1 + (if v.1 ∈ S₀ ∧ v.1 ∉ Kum then 2 else 0) ∧
      condRk hS W j α c v (-1) = 0 := by
  obtain ⟨l0, l1, l2, l3, lm⟩ := locAtTriv_dims hS h28 h23 hlcd hWc hE2 v
  change locRk hS W v 0 = 2 at l0
  change locRk hS W v 1 = 4 + 2 * twoDeg v.1 at l1
  change locRk hS W v 2 = 2 at l2
  change locRk hS W v 3 = 0 at l3
  change locRk hS W v (-1) = 0 at lm
  have hd0 : (v.1 ∉ S₀ ∨ v.1 ∉ Kum) → twoDeg v.1 = 0 := by
    intro hv
    refine twoDeg_of_not_mem fun h => ?_
    rcases hv with hv | hv
    · exact hv (h2 v.1 h)
    · exact hv (hKum2 v.1 h)
  by_cases hv : v.1 ∈ S₀
  · by_cases hK : v.1 ∈ Kum
    · have hc := hkc v hv hK
      unfold KummerResidualCount at hc
      have z : ∀ n : ℤ, n < 0 ∨ 1 < n → condRk hS W j α c v n = 0 := by
        intro n hn
        unfold condRk
        rw [actualConditions_U_old hS W j α c v hv]
        unfold resRank
        have := baseChange_homology_subsingleton_of_term (ResidueField (Acoef (j + 1))) _ n
          (hkt v hv hK n hn)
        exact Module.finrank_zero_of_subsingleton
      have u1 : condRk hS W j α c v 1 = condRk hS W j α c v 0 + twoDeg v.1 := by
        unfold condRk
        rw [actualConditions_U_old hS W j α c v hv]
        exact hc
      have u2 := z 2 (Or.inr (by norm_num))
      have u3 := z 3 (Or.inr (by norm_num))
      have um := z (-1) (Or.inl (by norm_num))
      have hif : ¬ (v.1 ∈ S₀ ∧ v.1 ∉ Kum) := fun h => h.2 hK
      rw [ite_eq_right_of_eq_false _ _ (eq_false hif)]
      refine ⟨by omega, by omega, um⟩
    · have e : ∀ n, condRk hS W j α c v n = locRk hS W v n :=
        condRk_full hS W j α c hT hM hE2 v hv (hfull v hv hK)
      have hd := hd0 (Or.inr hK)
      have hif : v.1 ∈ S₀ ∧ v.1 ∉ Kum := ⟨hv, hK⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hif)]
      have e0 := e 0
      have e1 := e 1
      have e2 := e 2
      have e3 := e 3
      refine ⟨by omega, by omega, (e (-1)).trans lm⟩
  · have hd := hd0 (Or.inl hv)
    have : Finite (Mcoef K S₀ W (j + 1) α) := inferInstance
    have e01 : condRk hS W j α c v 0 = condRk hS W j α c v 1 := by
      unfold condRk
      rw [actualConditions_U_new hS W j α c v hv]
      exact urAt_residual_euler hS (j + 1) (Mcoef K S₀ W (j + 1) α) v hv
    have z : ∀ n : ℤ, n < 0 ∨ 1 < n → condRk hS W j α c v n = 0 := by
      intro n hn
      unfold condRk
      rw [actualConditions_U_new hS W j α c v hv]
      exact urAt_residual_zero hS (j + 1) (Mcoef K S₀ W (j + 1) α) v hv n hn
    have u2 := z 2 (Or.inr (by norm_num))
    have u3 := z 3 (Or.inr (by norm_num))
    have um := z (-1) (Or.inl (by norm_num))
    have hif : ¬ (v.1 ∈ S₀ ∧ v.1 ∉ Kum) := fun h => hv h.1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hif)]
    refine ⟨by omega, by omega, um⟩

/-! ### Arithmetic of the sums -/

/-- The sums of the per-place identities. Kind: PROVED. -/
theorem sum_place_identities {ι : Type} [Fintype ι] (u l : ℤ → ι → ℕ) (d : ι → ℕ)
    (full : ι → Prop) {dec : DecidablePred full}
    (hp : ∀ v, (((u 0 v : ℤ) - u 1 v + u 2 v - u 3 v) - ((l 0 v : ℤ) - l 1 v + l 2 v)) = d v ∧
      (((l 0 v : ℤ) - l 1 v) + ((u 1 v : ℤ) - u 0 v)) = -2 - d v + (if full v then 2 else 0))
    (hd : ∑ v, d v = 2) :
    (((∑ v, u 0 v : ℕ) : ℤ) - (∑ v, u 1 v : ℕ) + (∑ v, u 2 v : ℕ) - (∑ v, u 3 v : ℕ)) -
        (((∑ v, l 0 v : ℕ) : ℤ) - (∑ v, l 1 v : ℕ) + (∑ v, l 2 v : ℕ)) = 2 ∧
      (((∑ v, l 0 v : ℕ) : ℤ) - (∑ v, l 1 v : ℕ)) +
          (((∑ v, u 1 v : ℕ) : ℤ) - (∑ v, u 0 v : ℕ)) =
        -2 * (Fintype.card ι : ℤ) - 2 + 2 * ((Finset.univ.filter full).card : ℤ) := by
  have e1 : ∑ v, ((((u 0 v : ℤ) - u 1 v + u 2 v - u 3 v) - ((l 0 v : ℤ) - l 1 v + l 2 v))) =
      ∑ v, (d v : ℤ) := Finset.sum_congr rfl fun v _ => (hp v).1
  have e2 : ∑ v, (((l 0 v : ℤ) - l 1 v) + ((u 1 v : ℤ) - u 0 v)) =
      ∑ v, (-2 - (d v : ℤ) + (if full v then 2 else 0)) := Finset.sum_congr rfl fun v _ => (hp v).2
  have hd' : ∑ v, (d v : ℤ) = 2 := by exact_mod_cast hd
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at e1 e2
  rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul] at e2
  push_cast
  constructor
  · linarith
  · linarith

/-- The final arithmetic of the two counts. Kind: PROVED. -/
theorem counts_arith (s0 s1 s2 s3 g0 g1 g2 g3 U0 U1 U2 U3 L0 L1 L2 N F : ℤ)
    (hE : s0 - s1 + s2 - s3 = (g0 - g1 + g2 - g3) + (U0 - U1 + U2 - U3) - (L0 - L1 + L2))
    (hH : (L0 - L1) + (g1 - g0) + (U1 - U0) ≤ s1 - s0)
    (hg : g0 - g1 + g2 = -2) (hg3 : g3 = 0) (hg1 : 2 + 2 * N ≤ g1) (hg0 : g0 = 2)
    (sE : (U0 - U1 + U2 - U3) - (L0 - L1 + L2) = 2)
    (sH : (L0 - L1) + (U1 - U0) = -2 * N - 2 + 2 * F) :
    s0 + s2 = s1 + s3 ∧ 2 * F ≤ s1 - s0 + 2 := by
  constructor <;> linarith

/-! ### The two counts -/

/-- The global facts in terms of `globRk`. Kind: PROVED. -/
theorem globRk_facts (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (hK2 : Module.finrank ℚ K = 2)
    (hTC : IsTotallyComplex K) (hSfin : S.Finite)
    (h2S : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    globRk S 0 = 2 ∧ (globRk S 0 : ℤ) - globRk S 1 + globRk S 2 = -2 ∧ globRk S 3 = 0 ∧
      globRk S (-1) = 0 ∧ 2 + 2 * S.ncard ≤ globRk S 1 :=
  globalTriv_dims h410 h51 hK2 hTC S hSfin h2S

/-- The sums of the per-place identities over the places of `S`. Kind: PROVED. -/
theorem condRk_sums [Fintype (Places K S)]
    (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hK2 : Module.finrank ℚ K = 2)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S₀)
    (Kum : Set (HeightOneSpectrum (𝓞 K)))
    (hKum2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ Kum)
    (hfull : ∀ v hv, v.1 ∉ Kum → (c v hv).U = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
    (hkt : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, n < 0 ∨ 1 < n → Subsingleton ((c v hv).U.X n))
    (hkc : ∀ v hv, v.1 ∈ Kum → KummerResidualCount (c v hv).U (twoDeg v.1)) :
    (((∑ v, condRk hS W j α c v 0 : ℕ) : ℤ) - (∑ v, condRk hS W j α c v 1 : ℕ) +
        (∑ v, condRk hS W j α c v 2 : ℕ) - (∑ v, condRk hS W j α c v 3 : ℕ)) -
        (((∑ v, locRk hS W v 0 : ℕ) : ℤ) - (∑ v, locRk hS W v 1 : ℕ) +
          (∑ v, locRk hS W v 2 : ℕ)) = 2 ∧
      (((∑ v, locRk hS W v 0 : ℕ) : ℤ) - (∑ v, locRk hS W v 1 : ℕ)) +
          (((∑ v, condRk hS W j α c v 1 : ℕ) : ℤ) - (∑ v, condRk hS W j α c v 0 : ℕ)) =
        -2 * (S.ncard : ℤ) - 2 + 2 * ({v : Places K S | v.1 ∈ S₀ ∧ v.1 ∉ Kum}.ncard : ℤ) := by
  classical
  have h2S : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S := fun v hv =>
    hS (h2 v hv)
  have place := condRk_place hS W j α c hT hM hE2 hWc h28 h23 hlcd h2 Kum hKum2 hfull hkt hkc
  have key := sum_place_identities (fun n v => condRk hS W j α c v n)
    (fun n v => locRk hS W v n) (fun v => twoDeg v.1) (fun v => v.1 ∈ S₀ ∧ v.1 ∉ Kum)
    (fun v => ⟨(place v).1, (place v).2.1⟩) (sum_twoDeg hK2 h2S)
  have hcard : ({v : Places K S | v.1 ∈ S₀ ∧ v.1 ∉ Kum}.ncard : ℤ) =
      ((Finset.univ.filter fun v : Places K S => v.1 ∈ S₀ ∧ v.1 ∉ Kum).card : ℤ) := by
    rw [Set.ncard_eq_toFinset_card']
    congr 2
    ext v
    simp
  have hS2 : (Fintype.card (Places K S) : ℤ) = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [hcard, ← hS2]
  convert key using 3

/-- **The two counts for the base-changed Selmer data** (tex 4519–4575). Kind: PROVED. -/
theorem resData_counts
    (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃)
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hK2 : Module.finrank ℚ K = 2) (hTC : IsTotallyComplex K) (hSfin : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S₀)
    (Kum : Set (HeightOneSpectrum (𝓞 K)))
    (hKum2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ Kum)
    (hfull : ∀ v hv, v.1 ∉ Kum → (c v hv).U = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
    (hkt : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, n < 0 ∨ 1 < n → Subsingleton ((c v hv).U.X n))
    (hkf : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1))) (c v hv).U).toCC.homology n))
    (hkc : ∀ v hv, v.1 ∈ Kum → KummerResidualCount (c v hv).U (twoDeg v.1)) :
    let r := fun n : ℤ => (Module.finrank (ResidueField (Acoef (j + 1)))
      ((selCx (resData hS W j α c)).toCC.homology n) : ℤ)
    r 0 + r 2 = r 1 + r 3 ∧
      2 * ({v : Places K S | v.1 ∈ S₀ ∧ v.1 ∉ Kum}.ncard : ℤ) ≤ r 1 - r 0 + 2 := by
  classical
  intro r
  let _ : Fintype (Places K S) := hSfin.fintype
  have h2S : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S := fun v hv =>
    hS (h2 v hv)
  have hfin : ∀ v n, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1)))
        ((actualConditions hS W (j + 1) α c).U v)).toCC.homology n) := by
    intro v n
    by_cases hv : v.1 ∈ S₀
    · by_cases hK : v.1 ∈ Kum
      · rw [actualConditions_U_old hS W j α c v hv]; exact hkf v hv hK n
      · exact condRk_full_finite hS W j α c hT hM hE2 hloc v hv (hfull v hv hK) n
    · exact condRk_new_finite hS W j α c v hv n
  have place := condRk_place hS W j α c hT hM hE2 hWc h28 h23 hlcd h2 Kum hKum2 hfull hkt hkc
  have hzero : ∀ {X : Type} [AddCommGroup X] [Module (ResidueField (Acoef (j + 1))) X]
      [Module.Finite (ResidueField (Acoef (j + 1))) X],
      Module.finrank (ResidueField (Acoef (j + 1))) X = 0 → Subsingleton X :=
    fun h => Module.finrank_zero_iff.mp h
  obtain ⟨g0, ge, g3, gm, g1⟩ := globRk_facts h410 h51 hK2 hTC hSfin h2S
  have hyp : SelCountHyp (resData hS W j α c) := by
    refine ⟨resData_G_finite hS W j α c hT hM hE2 hglob hSfin h2S,
      resData_U_finite hS W j α c hfin, resData_L_finite hS W j α c hT hM hE2 hloc hSfin,
      ?_, ?_, ?_, ?_⟩
    · have := resData_G_finite hS W j α c hT hM hE2 hglob hSfin h2S (-1)
      exact hzero ((resData_G hS W j α c hT hM hE2 hWc (-1)).trans gm)
    · have := resData_U_finite hS W j α c hfin (-1)
      exact hzero ((resData_U hS W j α c hfin (-1)).trans
        (Finset.sum_eq_zero fun v _ => (place v).2.2))
    · have := resData_L_finite hS W j α c hT hM hE2 hloc hSfin (-1)
      exact hzero ((resData_L hS W j α c hT hM hE2 hloc (-1)).trans (Finset.sum_eq_zero
        fun v _ => (locAtTriv_dims hS h28 h23 hlcd hWc hE2 v).2.2.2.2))
    · have := resData_L_finite hS W j α c hT hM hE2 hloc hSfin 3
      exact hzero ((resData_L hS W j α c hT hM hE2 hloc 3).trans (Finset.sum_eq_zero
        fun v _ => (locAtTriv_dims hS h28 h23 hlcd hWc hE2 v).2.2.2.1))
  have hE := selCx_euler hyp
  have hH := selCx_h1_sub_h0 hyp
  simp only [resData_G hS W j α c hT hM hE2 hWc, resData_U hS W j α c hfin,
    resData_L hS W j α c hT hM hE2 hloc] at hE hH
  obtain ⟨sE, sH⟩ := condRk_sums hS W j α c hT hM hE2 hWc h28 h23 hlcd hK2 h2 Kum hKum2 hfull
    hkt hkc
  have g1' : (2 : ℤ) + 2 * S.ncard ≤ globRk S 1 := by exact_mod_cast g1
  exact counts_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hE hH ge (by exact_mod_cast g3) g1'
    (by exact_mod_cast g0) sE sH

/-- **The residual counts of the actual Selmer complex with full and Kummer old conditions**
(tex 4519–4575). With `hⁿ` the residual ranks of `selCx (actualSelData hS W (j + 1) α c)`:
`h⁰ + h² = h¹ + h³`, and `2 · #{v ∈ S₀ ∖ Kum} ≤ h¹ − h⁰ + 2`. Kind: PROVED from the named prints
and the hypotheses at the Kummer places. -/
theorem residualSel_counts
    (hT : FullTorsion K S₀ W (2 ^ (j + 1))) (hM : FullTorsion K S₀ W (2 ^ j))
    (hE2 : FullTorsion K S₀ W 2) {e₁ e₂ e₃ : K} (hWc : W = cubicCurve e₁ e₂ e₃)
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hK2 : Module.finrank ℚ K = 2) (hTC : IsTotallyComplex K) (hSfin : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S₀)
    (Kum : Set (HeightOneSpectrum (𝓞 K)))
    (hKum2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ Kum)
    (hfull : ∀ v hv, v.1 ∉ Kum → (c v hv).U = locAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)
    (hkt : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, n < 0 ∨ 1 < n → Subsingleton ((c v hv).U.X n))
    (hkf : ∀ v hv, v.1 ∈ Kum → ∀ n : ℤ, Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1))) (c v hv).U).toCC.homology n))
    (hkc : ∀ v hv, v.1 ∈ Kum → KummerResidualCount (c v hv).U (twoDeg v.1)) :
    let r := fun n : ℤ => Module.finrank (ResidueField (Acoef (j + 1)))
      (residualCohomologyAt (selCx (actualSelData hS W (j + 1) α c)) n)
    r 0 + r 2 = r 1 + r 3 ∧
      2 * ({v : Places K S | v.1 ∈ S₀ ∧ v.1 ∉ Kum}.ncard : ℤ) ≤ (r 1 : ℤ) - r 0 + 2 := by
  intro r
  have h := resData_counts hS W j α c hT hM hE2 hWc h410 h51 h28 h23 hlcd hloc hglob hK2 hTC
    hSfin h2 Kum hKum2 hfull hkt hkf hkc
  have e : ∀ n, r n = Module.finrank (ResidueField (Acoef (j + 1)))
      ((selCx (resData hS W j α c)).toCC.homology n) := residualSel_finrank hS W j α c
  obtain ⟨h1, h2'⟩ := h
  beta_reduce at h1 h2'
  simp only [e]
  exact ⟨by exact_mod_cast h1, h2'⟩

end General

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape

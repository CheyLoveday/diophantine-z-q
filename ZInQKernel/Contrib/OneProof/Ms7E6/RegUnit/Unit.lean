import ZInQKernel.Contrib.OneProof.Ms7E6.Integrate

/-!
# Height-one regularity with the coordinate identified up to units of `Λ_𝔭`

Manuscript `diophantine_zq.tex`, the paragraph "Height-one regularity, including quadratic
specializations" of the proof of Proposition `ex:limits-uniform-lower-bound` (tex 4976–5200),
Definition `ex:arith-coordinate` (tex 3877–3892).

The coordinate of an integral model depends on the choice of basis and generator, which is fixed
only up to units: rescaling the closed functional rescales it (`stage_u_smulLam`). The text uses
the regularity only through `u ∈ Λ_𝔭` at every height-one `𝔭 ≠ (2)` (hence `u ∈ Λ[1/2]`), a
statement invariant under multiplication by `Λ_𝔭^×`. Here the identification is stated up to such
units:

* **`local_of_ILPAt`** (PROVED): the faithful-pin clause at a coordinate `v` and a height-one `𝔭`
  gives `v ∈ Λ_𝔭`;
* `RegularityInputsILPUnit ℓ h k u` (definition): `u = 0`, or at every height-one `𝔭 ≠ (2)` the
  clause at `ε·u` for some `ε ∈ Λ_𝔭^×`; **`RegularityInputsILP.toUnit`** (PROVED, `ε = 1`: not
  stronger than the exact form); **`RegularityInputsILPUnit.mem_lambdaHalf`** (PROVED);
* `CoordModelUR Q r P` (data): an integral model of an address limit whose coordinate is a
  `Λ_𝔭`-unit multiple of the package's `u_prim(r)`; `GaloisUR M` (data): the Galois-side fields
  over it, started at the model's own coordinate;
* **`regularityInputsILPAt_of_unitSplit`**, **`regularityInputsILPUnit_of_unitSplit`** (PROVED);
* **`coordModelUR_of_coordModelR`**, **`galoisUR_of_galoisR`** (definitions): the exact split gives
  the unit split (`ε = 1`), so the new inputs are not stronger.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open NumberField IsDedekindDomain IsLocalRing
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (selCx)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (toFracAt toFracAt_injective)
open ZInQ.Contrib.CloudB3RC53.SwitchInputs (SwitchFamily)
open ZInQ.Manuscript.RC.Rings (isDiscreteValuationRing_atPrime_of_height_one)
open ZInQ.Manuscript.RC.Uniform (Lambda lambdaHalfToFrac mem_range_lambdaHalf_iff_forall_height_one)
open ZInQ.Manuscript.RC.Limits (stageIdeal_tendsToZero)
open ZInQ.Manuscript.RC.CoefModules (ActualConj)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.RC53Assist.InnerLimitMoving (IntegralMatrixStageData selmerStages
  derivativeDiagram retainedRestrictionStages)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints RetainedPackage)
open ZInQ.Contrib.OneProof.Ms3Eq35 (finrank_eq_two exists_sqrt baseChange_map_conj)
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open scoped PowerSeries.WithPiTopology

section Local

variable {ℓ : ℕ} {h k : ℤ}

/-- **The faithful-pin clause gives local regularity**: at a height-one prime `𝔭`, the clause at
a coordinate `v` gives `v ∈ ι(Λ_𝔭)` (`regular_of_switchModelInputs`, `regular_of_homologyPK` over
the DVR `Λ_𝔭`; tex 4976–5200). Kind: PROVED. -/
theorem local_of_ILPAt {v : FractionRing Lambda} {P : Ideal Lambda} [P.IsPrime]
    (hP : P.height = 1) (hI : RegularityInputsILPAt ℓ h k v P) :
    ∃ a : Localization.AtPrime P, toFracAt P a = v := by
  obtain ⟨Φ, -, K, _, _, S, Cn, W, hW, _, _, -, -, -, A, L, Dfin, -, hb⟩ := hI
  have := isDiscreteValuationRing_atPrime_of_height_one P hP
  rcases hb with ⟨X, -⟩ | ⟨-, G, -⟩
  · exact regular_of_switchModelInputs (toFracAt_injective P)
      (fun _ hx => (IsLocalRing.residue_eq_zero_iff _).2 hx) X.toMoving.toInner.toModelInputs
  · exact regular_of_homologyPK (toFracAt_injective P)
      (fun _ hx => (IsLocalRing.residue_eq_zero_iff _).2 hx) G

variable (ℓ h k) in
/-- **The regularity inputs with the coordinate identified up to units of `Λ_𝔭`**: `u = 0`, or at
every height-one prime `𝔭 ≠ (2)` the faithful-pin clause at `ε·u` for some `ε ∈ Λ_𝔭^×`
(tex 4976–5200, 3877–3892). Kind: definition. -/
def RegularityInputsILPUnit (u : FractionRing Lambda) : Prop :=
  u = 0 ∨ ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {2} →
    ∃ ε : (Localization.AtPrime P)ˣ, RegularityInputsILPAt ℓ h k (toFracAt P ε * u) P

/-- **The exact form gives the unit form** (`ε = 1`). Kind: PROVED. -/
theorem RegularityInputsILP.toUnit {u : FractionRing Lambda} (hI : RegularityInputsILP ℓ h k u) :
    RegularityInputsILPUnit ℓ h k u := by
  rcases hI with hI | hI
  · exact Or.inl hI
  · refine Or.inr fun P _ hP hne => ⟨1, ?_⟩
    rw [Units.val_one, map_one, one_mul]
    exact hI P hP hne

/-- **`u ∈ Λ[1/2]` from the unit form** (tex 4916): at every height-one `𝔭 ≠ (2)`,
`ε·u ∈ Λ_𝔭` with `ε ∈ Λ_𝔭^×`, so `u ∈ Λ_𝔭`; then the intersection formula. Kind: PROVED. -/
theorem RegularityInputsILPUnit.mem_lambdaHalf {u : FractionRing Lambda}
    (hI : RegularityInputsILPUnit ℓ h k u) : u ∈ lambdaHalfToFrac.range := by
  rw [mem_range_lambdaHalf_iff_forall_height_one]
  intro P _ hP hne
  rcases hI with rfl | hI
  · exact Subalgebra.zero_mem _
  · obtain ⟨ε, hε⟩ := hI P hP hne
    obtain ⟨a, ha⟩ := local_of_ILPAt hP hε
    refine ⟨((ε⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P) * a, ?_⟩
    rw [map_mul, ha, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      map_one, one_mul]

end Local

/-! ### The split with the identification up to units -/

section Instance

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}

/-- **The identification up to units, over the instance's own field** (tex 4976–4980,
3877–3892): an address moving family of `E_ℓ ⊗ K` for the instance's twist, `K` the field of the
instance's presentation, a retained limit of it, an integral model of its finite side at `𝔭`, and
a unit `ε ∈ Λ_𝔭^×` with `coord`: the model's coordinate is `ε · u_prim(r)`. Kind: definition
(data). -/
structure CoordModelUR (Q : RetainedPackage W pr) (r : RingInstance W) (P : Ideal Lambda)
    [P.IsPrime] where
  /-- The address's actual moving stage family. -/
  A : AddressMovingFamily ℓ r.h ((Ecurve ℓ).baseChange (Q.D r).P.K)
  /-- Its retained limit. -/
  L : MovingRetainedLimit A.Fam
  /-- The integral model of the finite side at `𝔭`. -/
  Dfin : IntegralMatrixStageData stageIdeal_tendsToZero L.hU
    (algebraMap Lambda (Localization.AtPrime P)) (toFracAt P)
    (selmerStages (derivativeDiagram L.C (retainedRestrictionStages L.D) .finite))
  /-- The unit of `Λ_𝔭` (the choice of basis and generator). -/
  ε : (Localization.AtPrime P)ˣ
  /-- The identification up to the unit. -/
  coord : Dfin.stage.u = toFracAt P ε * Q.toPackage.uprim r

/-- **The Galois-side fields over a model** (tex 4976–5136), started at the model's own
coordinate. Kind: definition (data). -/
structure GaloisUR {Q : RetainedPackage W pr} {r : RingInstance W} {P : Ideal Lambda} [P.IsPrime]
    (M : CoordModelUR Q r P) where
  /-- The places. -/
  S : Set (HeightOneSpectrum (𝓞 (Q.D r).P.K))
  /-- The actual conjugation. -/
  Cn : ActualConj (Q.D r).P.K S
  /-- Full two-torsion over `S`. -/
  full : HasFullTwoTorsion (Q.D r).P.K S ((Ecurve ℓ).baseChange (Q.D r).P.K)
  /-- The configuration family over `Λ_𝔭`. -/
  Φ : SwitchFamily (ResAt P) (Localization.AtPrime P)
  /-- It is genuine at `𝔭`. -/
  hΦ : IsGenuineFamilyAt P Φ
  /-- The pin. -/
  pin : Nonempty (HomotopyEquiv (selCx (Φ.fibre Φ.actual)).toCC (M.L.finiteFibre P).toCC)
  /-- The nonquadratic switching inputs at the model's own coordinate. -/
  nq : ¬ Φ.quadratic (resAt P) →
    ∃ X : InnerLimitSwitchPinned P Cn (baseChange_map_conj ℓ Cn.κ) M.A Φ (toFracAt P)
      M.Dfin.stage.u, X.stage Φ.actual = M.Dfin.stage
  /-- The quadratic switching inputs at the model's own coordinate, at `(t)` and `(t + 2)` only. -/
  q : ((PowerSeries.X : Lambda) ∈ P ∨ (PowerSeries.X : Lambda) + 2 ∈ P) →
    Φ.quadratic (resAt P) →
    ∃ G : HomologySwitchDataPK Φ (toFracAt P) (resAt P) M.Dfin.stage.u,
      G.stage Φ.actual = M.Dfin.stage

/-- **The faithful-pin clause at the model's own coordinate.** Kind: PROVED. -/
theorem regularityInputsILPAt_of_unitSplit {Q : RetainedPackage W pr} {r : RingInstance W}
    {P : Ideal Lambda} [P.IsPrime] (M : CoordModelUR Q r P) (G : GaloisUR M) :
    RegularityInputsILPAt ℓ r.h r.k M.Dfin.stage.u P := by
  refine ⟨G.Φ, G.hΦ, (Q.D r).P.K, inferInstance, inferInstance, G.S, G.Cn,
    (Ecurve ℓ).baseChange (Q.D r).P.K, baseChange_map_conj ℓ G.Cn.κ, inferInstance, G.full,
    rfl, finrank_eq_two (Q.D r).P r.rough.1, exists_sqrt (Q.D r).P, M.A, M.L, M.Dfin, G.pin, ?_⟩
  by_cases hq : G.Φ.quadratic (resAt P)
  · obtain ⟨X, hX⟩ := G.q (ZInQ.Contrib.OneProof.Ms3Eq35.mem_of_quadratic G.hΦ hq) hq
    exact Or.inr ⟨hq, X, hX⟩
  · obtain ⟨X, hX⟩ := G.nq hq
    exact Or.inl ⟨X, hX⟩

/-- **The unit form of the regularity at the package's coordinate from the unit split** at every
height-one `𝔭 ≠ (2)` (nothing asked when `u_prim(r) = 0`). Kind: PROVED. -/
theorem regularityInputsILPUnit_of_unitSplit (Q : RetainedPackage W pr) (r : RingInstance W)
    (I : Q.toPackage.uprim r ≠ 0 → ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} → ∃ M : CoordModelUR Q r P, Nonempty (GaloisUR M)) :
    RegularityInputsILPUnit ℓ r.h r.k (Q.toPackage.uprim r) := by
  by_cases h0 : Q.toPackage.uprim r = 0
  · exact Or.inl h0
  · refine Or.inr fun P _ hP hne => ?_
    obtain ⟨M, ⟨G⟩⟩ := I h0 P hP hne
    refine ⟨M.ε, ?_⟩
    rw [← M.coord]
    exact regularityInputsILPAt_of_unitSplit M G

/-- **The exact model gives a unit model** (`ε = 1`). Kind: definition. -/
def coordModelUR_of_coordModelR {Q : RetainedPackage W pr} {r : RingInstance W}
    {P : Ideal Lambda} [P.IsPrime] (M : CoordModelR Q r P) : CoordModelUR Q r P where
  A := M.A
  L := M.L
  Dfin := M.Dfin
  ε := 1
  coord := by rw [Units.val_one, map_one, one_mul]; exact M.coord

/-- **The exact Galois-side fields give the unit ones** over the same model. Kind: definition. -/
def galoisUR_of_galoisR {Q : RetainedPackage W pr} {r : RingInstance W} {P : Ideal Lambda}
    [P.IsPrime] {M : CoordModelR Q r P} (G : GaloisR M) :
    GaloisUR (coordModelUR_of_coordModelR M) where
  S := G.S
  Cn := G.Cn
  full := G.full
  Φ := G.Φ
  hΦ := G.hΦ
  pin := G.pin
  nq := G.nq
  q := G.q

end Instance

end ZInQ.Contrib.OneProof.Ms7E6

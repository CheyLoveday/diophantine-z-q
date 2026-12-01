import ZInQKernel.Contrib.OneProof.Ms3Eq35.RegOut.Reg

/-!
# The coordinate identification of the regularity input `hreg`, isolated

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:limits-uniform-lower-bound`, paragraph
"Height-one regularity, including quadratic specializations" (tex 4976–5194: "use the actual
primitive scalar Selmer complex over `R`"), Definition `ex:arith-coordinate` (tex 3877–3892: the
coordinate of `[z] ⊗ [λ]` in the retained integral determinant basis), Lemma
`ex:limits-inner-limit` (tex 4385–4451), tex 4909–4926.

The faithful-pin clause `RegularityInputsILPAt ℓ h k u 𝔭` contains an integral model `Dfin` of the
finite side at `𝔭` of a retained limit `L` of an address moving family `A`, and its switching
inputs start at `u` with actual stage `Dfin.stage`; so it forces `Dfin.stage.u = u`
(`Ms3Eq35.exists_integralModel_coord_of_regularityInputsILPAt`). At `u = u_prim(r)` this is the
coordinate identification `RegPrimeInputs.coord`.

It is NOT a consequence of the definitions. `u_prim(r)` is the class-functional coordinate of the
minimal model over `Λ_(2)` chosen (`Classical.choice`) from the ultralimit of the retained models
of the presentation's complexes `riCx P s`; `Dfin.stage.u` is the class-functional coordinate of
the based model chosen over `Λ_𝔭` from the scalar complex of `L.C`, with the class `Dfin.z` and
the functional `Dfin.lam` of `Dfin`. Nothing in `AddressMovingFamily` or `MovingRetainedLimit`
refers to the presentation or to `riCx`, and the coordinate of `Dfin` is not determined by
`(A, L)`: rescaling the functional by `c ∈ Λ_𝔭` rescales it by `c` (`stage_u_smulLam`, PROVED).
Hence no definitional or provable route from the package to `Dfin` exists in the present types.

Here the identification is isolated as a statement about the integral model alone, separate from
the Galois-side data (configuration family, places, conjugation, two-torsion, pin, switches):

* `smulLam`, **`stage_u_smulLam`** (definition, PROVED): rescaling the
  functional of an integral model by `c` rescales its coordinate by `c`;
* `CoordModelAt ℓ h k u 𝔭` (data): a quadratic field `K ∋ √k`, an address moving family of
  `E_ℓ ⊗ K` for the twist `h`, a retained limit of it and an integral model of its finite side at
  `𝔭` WITH COORDINATE `u` (the identification, field `coord`);
* `CoordModelAt.rescale` (definition): a model of coordinate `v` and `c` with `c v = u` give a
  model of coordinate `u` (the identification holds up to the functional's normalization);
* `GaloisAt M` (data): the Galois-side fields over the model `M`: places, the actual conjugation,
  full two-torsion, a configuration family genuine at `𝔭`, the pin to the finite fibre of `M.L`,
  and the switching inputs started at the model's OWN coordinate `M.Dfin.stage.u` with actual
  stage `M.Dfin.stage`; `GaloisAt.ofCases` (definition): from the nonquadratic inputs and the
  quadratic inputs at `(t)`, `(t + 2)` only;
* **`regularityInputsILPAt_iff`** (PROVED): the clause at `(u, 𝔭)` is EQUIVALENT to a model of
  coordinate `u` together with the Galois-side data over it (nothing is strengthened);
* **`hreg_of_coordModel`** (PROVED): `hreg` from, at every instance with `u_prim(r) ≠ 0` and
  every height-one `𝔭 ≠ (2)`, a model of coordinate `u_prim(r)` and the Galois-side data over it;
  `coordModel_of_regPrimeInputs` (PROVED): the earlier `RegPrimeInputs` give these (not stronger);
* `CoordModelAt.toZero`, **`CoordModelAt.nonempty_of_mem`** (definition, PROVED): satisfiability
  of the identification: any model gives one of coordinate `0`, and a model of coordinate `v ≠ 0`
  gives one of every coordinate `u` with `u / v ∈ Λ_𝔭`;
* over the instance's own field: `CoordModelR Q r 𝔭` (data: the identification residue of
  `RegPrimeInputs`), `GaloisR M` (data: its Galois-side fields only), `regPrimeInputs_of_split`,
  `split_of_regPrimeInputs` (definitions: the split is exactly `RegPrimeInputs`), **`IR_of_split`**
  (PROVED: the field `IR` of the (3.5) inputs `Eq35InputsAll` from the split, so the final theorem
  takes the split unchanged), `CoordModelR.toAt` (definition).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open NumberField IsDedekindDomain IsLocalRing Polynomial
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (selCx)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (toFracAt)
open ZInQ.Contrib.CloudB3RC53.SwitchInputs (SwitchFamily)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Limits (stageIdeal_tendsToZero)
open ZInQ.Manuscript.RC.CoefModules (ActualConj)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.RC53Assist.InnerLimitMoving (IntegralMatrixStageData selmerStages
  derivativeDiagram retainedRestrictionStages)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints RetainedPackage)
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.OneProof.Ms3Eq35 (RegPrimeInputs RegPrimeData baseChange_map_conj finrank_eq_two
  exists_sqrt mem_of_quadratic)
open scoped PowerSeries.WithPiTopology

/-! ### Rescaling the functional of an integral model -/

section Rescale

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] {I : ℕ → Ideal R} {U : Ultrafilter ℕ}
  {hI : ZInQ.Manuscript.RC.Limits.IdealsTendToZero I} {hU : (U : Filter ℕ) ≤ Filter.cofinite}
  {A : Type} [CommRing A] [IsLocalRing A] {ρ : R →+* A} {F : Type} [Field F] {ι : A →+* F}
  {C : ZInQ.Contrib.RC53Assist.InnerLimit.ComplexStages I U}

/-- **The integral model with its functional rescaled by `c`** (same complex, model, class and
shape). Kind: definition. -/
def smulLam (D : IntegralMatrixStageData hI hU ρ ι C) (c : A) :
    IntegralMatrixStageData hI hU ρ ι C where
  shape := D.shape
  z := D.z
  hz := D.hz
  lam := c • D.lam
  hlam y := by rw [LinearMap.smul_apply, D.hlam y, smul_zero]
  determinant := D.determinant
  adjugate := D.adjugate

/-- **Rescaling the functional by `c` rescales the coordinate by `c`** (Definition
`ex:arith-coordinate`, tex 3886–3889: the coordinate of `[z] ⊗ [λ]` is linear in `λ`): the
coordinate is determined by the class-functional identity `z wᵀ = u · adj(D)` with `adj(D) ≠ 0`.
So the coordinate of an integral model is not determined by the address limit alone. Kind:
PROVED. -/
theorem stage_u_smulLam (D : IntegralMatrixStageData hI hU ρ ι C) (c : A) :
    (smulLam D c).stage.u = ι c * D.stage.u := by
  have h1 : (Matrix.vecMulVec (fun i => ι (D.stage.z i)) fun i => ι (c * D.stage.w i)) =
      (smulLam D c).stage.u • (D.stage.D.map ι).adjugate := (smulLam D c).stage.hu
  have h0 := D.stage.hu
  unfold ZInQ.Manuscript.RC.Central.IsClassFunctionalCoord at h0
  have hadj : (D.stage.D.map ι).adjugate ≠ 0 := D.adjugate
  have e : ((smulLam D c).stage.u) • (D.stage.D.map ι).adjugate =
      (ι c * D.stage.u) • (D.stage.D.map ι).adjugate := by
    rw [← h1, mul_smul, ← h0]
    ext i j
    simp only [Matrix.vecMulVec_apply, map_mul, Matrix.smul_apply, smul_eq_mul]
    ring
  exact smul_left_injective F hadj e

end Rescale

/-! ### The integral model with a given coordinate, and the Galois-side data over it -/

section Split

variable (ℓ : ℕ) [(Ecurve ℓ).IsElliptic] (h k : ℤ) (u : FractionRing Lambda) (P : Ideal Lambda)
  [P.IsPrime]

/-- **An integral model of an address limit's finite side at `𝔭` with coordinate `u`** (tex
4976–4980, 3877–3892, 4385–4451): a quadratic field `K` containing `√k`, the address's actual
moving stage family `A` of `E_ℓ ⊗ K` for the twist `h`, a retained limit `L` of it, an integral
model `Dfin` of its finite side at `𝔭`, and the identification `coord`: the coordinate of `Dfin`
is `u`. Kind: definition (data; `coord` is the identification). -/
structure CoordModelAt where
  /-- The field. -/
  K : Type
  [fK : Field K]
  [nK : NumberField K]
  /-- It is quadratic. -/
  hK : Module.finrank ℚ K = 2
  /-- It contains `√k`. -/
  hk : ∃ sk : K, sk ^ 2 = (k : K)
  /-- The address's actual moving stage family. -/
  A : AddressMovingFamily ℓ h ((Ecurve ℓ).baseChange K)
  /-- Its retained limit. -/
  L : MovingRetainedLimit A.Fam
  /-- The integral model of the finite side at `𝔭`. -/
  Dfin : IntegralMatrixStageData stageIdeal_tendsToZero L.hU
    (algebraMap Lambda (Localization.AtPrime P)) (toFracAt P)
    (selmerStages (derivativeDiagram L.C (retainedRestrictionStages L.D) .finite))
  /-- The identification: the coordinate of the integral model is `u`. -/
  coord : Dfin.stage.u = u

attribute [instance] CoordModelAt.fK CoordModelAt.nK

variable {ℓ h k u P}

/-- **The Galois-side data over an integral model** (tex 4976–5194): places `S`, the actual
conjugation, full two-torsion of `E_ℓ ⊗ K` over `S`, a configuration family `Φ` genuine at `𝔭`, the
pin (the actual fibre of `Φ` homotopy equivalent to the finite fibre of the model's limit), and
the switching inputs started at the model's OWN coordinate, whose actual stage is the model's
stage: nonquadratic `InnerLimitSwitchPinned` or quadratic `HomologySwitchDataPK`. Kind:
definition (data). -/
structure GaloisAt (M : CoordModelAt ℓ h k u P) where
  /-- The places. -/
  S : Set (HeightOneSpectrum (𝓞 M.K))
  /-- The actual conjugation. -/
  Cn : ActualConj M.K S
  /-- Full two-torsion over `S`. -/
  full : HasFullTwoTorsion M.K S ((Ecurve ℓ).baseChange M.K)
  /-- The configuration family over `Λ_𝔭`. -/
  Φ : SwitchFamily (ResAt P) (Localization.AtPrime P)
  /-- It is genuine at `𝔭`. -/
  hΦ : IsGenuineFamilyAt P Φ
  /-- The pin. -/
  pin : Nonempty (HomotopyEquiv (selCx (Φ.fibre Φ.actual)).toCC (M.L.finiteFibre P).toCC)
  /-- The switching inputs at the model's own coordinate. -/
  sw : (∃ X : InnerLimitSwitchPinned P Cn (baseChange_map_conj ℓ Cn.κ) M.A Φ (toFracAt P)
      M.Dfin.stage.u, X.stage Φ.actual = M.Dfin.stage) ∨
    (Φ.quadratic (resAt P) ∧
      ∃ G : HomologySwitchDataPK Φ (toFracAt P) (resAt P) M.Dfin.stage.u,
        G.stage Φ.actual = M.Dfin.stage)

/-- **The Galois-side data from the case split of the text** (tex 4997–5136): the nonquadratic
switching inputs when the specialization is not quadratic, the quadratic ones only when it is
quadratic and `t ∈ 𝔭` or `t + 2 ∈ 𝔭` (the only quadratic primes, `Ms3Eq35.mem_of_quadratic`).
Kind: definition. -/
def GaloisAt.ofCases (M : CoordModelAt ℓ h k u P) (S : Set (HeightOneSpectrum (𝓞 M.K)))
    (Cn : ActualConj M.K S) (full : HasFullTwoTorsion M.K S ((Ecurve ℓ).baseChange M.K))
    (Φ : SwitchFamily (ResAt P) (Localization.AtPrime P)) (hΦ : IsGenuineFamilyAt P Φ)
    (pin : Nonempty (HomotopyEquiv (selCx (Φ.fibre Φ.actual)).toCC (M.L.finiteFibre P).toCC))
    (nq : ¬ Φ.quadratic (resAt P) →
      ∃ X : InnerLimitSwitchPinned P Cn (baseChange_map_conj ℓ Cn.κ) M.A Φ (toFracAt P)
        M.Dfin.stage.u, X.stage Φ.actual = M.Dfin.stage)
    (q : ((PowerSeries.X : Lambda) ∈ P ∨ (PowerSeries.X : Lambda) + 2 ∈ P) →
      Φ.quadratic (resAt P) →
      ∃ G : HomologySwitchDataPK Φ (toFracAt P) (resAt P) M.Dfin.stage.u,
        G.stage Φ.actual = M.Dfin.stage) : GaloisAt M where
  S := S
  Cn := Cn
  full := full
  Φ := Φ
  hΦ := hΦ
  pin := pin
  sw := by
    by_cases hq : Φ.quadratic (resAt P)
    · exact Or.inr ⟨hq, q (mem_of_quadratic hΦ hq) hq⟩
    · exact Or.inl (nq hq)

/-- **The rescaled model**: a model of coordinate `v` and `c ∈ Λ_𝔭` with `c v = u` give a model
of coordinate `u` (same field, family and limit; the functional rescaled by `c`). Kind:
definition. -/
def CoordModelAt.rescale {v : FractionRing Lambda} (M : CoordModelAt ℓ h k v P)
    (c : Localization.AtPrime P) (hc : toFracAt P c * v = u) : CoordModelAt ℓ h k u P where
  K := M.K
  hK := M.hK
  hk := M.hk
  A := M.A
  L := M.L
  Dfin := smulLam M.Dfin c
  coord := by rw [stage_u_smulLam, M.coord, hc]

/-- **Satisfiability of the identification at `u = 0`**: any model gives one of coordinate `0`
(rescaling by `0`). Kind: definition. -/
def CoordModelAt.toZero {v : FractionRing Lambda} (M : CoordModelAt ℓ h k v P) :
    CoordModelAt ℓ h k 0 P :=
  M.rescale 0 (by rw [map_zero, zero_mul])

/-- **Satisfiability of the identification up to `Λ_𝔭`-multiples**: a model of coordinate `v ≠ 0`
gives a model of every coordinate `u` with `u / v ∈ Λ_𝔭`. Kind: PROVED. -/
theorem CoordModelAt.nonempty_of_mem {v : FractionRing Lambda} (M : CoordModelAt ℓ h k v P)
    (hv : v ≠ 0) (hu : u / v ∈ Set.range (toFracAt P)) : Nonempty (CoordModelAt ℓ h k u P) := by
  obtain ⟨c, hc⟩ := hu
  exact ⟨M.rescale c (by rw [hc, div_mul_cancel₀ u hv])⟩

/-- **The clause at `(u, 𝔭)` is exactly a model of coordinate `u` and the Galois-side data over
it** (nothing is strengthened: the identification `coord` is the necessary condition
`Ms3Eq35.exists_integralModel_coord_of_regularityInputsILPAt`, and the rest is Galois-side).
Kind: PROVED. -/
theorem regularityInputsILPAt_iff :
    RegularityInputsILPAt ℓ h k u P ↔ ∃ M : CoordModelAt ℓ h k u P, Nonempty (GaloisAt M) := by
  constructor
  · rintro ⟨Φ, hΦ, K, _, _, S, Cn, W, hW, hE, hT, rfl, h2, hsk, A, L, Dfin, pin, hb⟩
    have hcoord : Dfin.stage.u = u := by
      rcases hb with ⟨X, hX⟩ | ⟨-, G, hG⟩
      · rw [← hX]
        exact X.hu0
      · rw [← hG]
        exact G.hu0
    refine ⟨⟨K, h2, hsk, A, L, Dfin, hcoord⟩, ⟨⟨S, Cn, hT, Φ, hΦ, pin, ?_⟩⟩⟩
    change (∃ X : InnerLimitSwitchPinned P Cn (baseChange_map_conj ℓ Cn.κ) A Φ (toFracAt P)
      Dfin.stage.u, X.stage Φ.actual = Dfin.stage) ∨
      (Φ.quadratic (resAt P) ∧ ∃ G : HomologySwitchDataPK Φ (toFracAt P) (resAt P) Dfin.stage.u,
        G.stage Φ.actual = Dfin.stage)
    rw [hcoord]
    exact hb
  · rintro ⟨M, ⟨G⟩⟩
    refine ⟨G.Φ, G.hΦ, M.K, inferInstance, inferInstance, G.S, G.Cn,
      (Ecurve ℓ).baseChange M.K, baseChange_map_conj ℓ G.Cn.κ, inferInstance, G.full, rfl, M.hK,
      M.hk, M.A, M.L, M.Dfin, G.pin, ?_⟩
    have hs := G.sw
    rw [M.coord] at hs
    exact hs

end Split

/-! ### `hreg` from the isolated identification and the Galois-side data -/

section Hreg

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}

/-- **`hreg` from a model with coordinate `u_prim(r)` and the Galois-side data over it**, at every
instance with `u_prim(r) ≠ 0` and every height-one `𝔭 ≠ (2)` (the instances with `u_prim(r) = 0`
need nothing: tex 5196–5197). Kind: PROVED (from the inputs). -/
theorem hreg_of_coordModel (Q : RetainedPackage W pr)
    (I : ∀ r : RingInstance W, Q.toPackage.uprim r ≠ 0 →
      ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {2} →
        ∃ M : CoordModelAt ℓ r.h r.k (Q.toPackage.uprim r) P, Nonempty (GaloisAt M)) :
    ∀ r, RegularityInputsILP ℓ r.h r.k (Q.toPackage.uprim r) := by
  intro r
  by_cases h0 : Q.toPackage.uprim r = 0
  · exact Or.inl h0
  · exact Or.inr fun P _ hP hne => regularityInputsILPAt_iff.2 (I r h0 P hP hne)

/-- **The earlier inputs give the isolated form** (so the isolated form is not stronger). Kind:
PROVED. -/
theorem coordModel_of_regPrimeInputs (Q : RetainedPackage W pr) (r : RingInstance W)
    (P : Ideal Lambda) [P.IsPrime] (J : RegPrimeInputs Q r P) :
    ∃ M : CoordModelAt ℓ r.h r.k (Q.toPackage.uprim r) P, Nonempty (GaloisAt M) :=
  regularityInputsILPAt_iff.1
    (Ms3Eq35.regularityInputsILPAt_of_regPrimeInputs Q r P J)

end Hreg

/-! ### Over the instance's own field: the earlier inputs, split -/

section Instance

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}

/-- **The identification over the instance's own field** (the residue of `RegPrimeInputs`): an
address moving family of `E_ℓ ⊗ K` for the instance's twist, `K` the field of the instance's
presentation, a retained limit of it, an integral model of its finite side at `𝔭`, and the
identification `coord`: its coordinate is the package's `u_prim(r)`. Kind: definition (data;
`coord` is the identification). -/
structure CoordModelR (Q : RetainedPackage W pr) (r : RingInstance W) (P : Ideal Lambda)
    [P.IsPrime] where
  /-- The address's actual moving stage family. -/
  A : AddressMovingFamily ℓ r.h ((Ecurve ℓ).baseChange (Q.D r).P.K)
  /-- Its retained limit. -/
  L : MovingRetainedLimit A.Fam
  /-- The integral model of the finite side at `𝔭`. -/
  Dfin : IntegralMatrixStageData stageIdeal_tendsToZero L.hU
    (algebraMap Lambda (Localization.AtPrime P)) (toFracAt P)
    (selmerStages (derivativeDiagram L.C (retainedRestrictionStages L.D) .finite))
  /-- The identification: the coordinate of the integral model is the package's `u_prim(r)`. -/
  coord : Dfin.stage.u = Q.toPackage.uprim r

/-- **The Galois-side fields of `RegPrimeInputs` over a model** (tex 4976–5136): places, the
actual conjugation, full two-torsion, a configuration family genuine at `𝔭`, the pin to the finite
fibre of the model's limit, the nonquadratic switching inputs and the quadratic ones at `(t)`,
`(t + 2)` only, started at the model's OWN coordinate. Kind: definition (data). -/
structure GaloisR {Q : RetainedPackage W pr} {r : RingInstance W} {P : Ideal Lambda} [P.IsPrime]
    (M : CoordModelR Q r P) where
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

/-- **The earlier inputs from the split** (definitional). Kind: definition. -/
def regPrimeInputs_of_split {Q : RetainedPackage W pr} {r : RingInstance W} {P : Ideal Lambda}
    [P.IsPrime] (M : CoordModelR Q r P) (G : GaloisR M) : RegPrimeInputs Q r P where
  D := ⟨G.Φ, G.hΦ, G.S, G.Cn, G.full, M.A, M.L, M.Dfin, G.pin⟩
  coord := M.coord
  nq := G.nq
  q := G.q

/-- **The split from the earlier inputs** (so the split is exactly the earlier inputs, with the
identification isolated in `CoordModelR`). Kind: definition. -/
def split_of_regPrimeInputs {Q : RetainedPackage W pr} {r : RingInstance W} {P : Ideal Lambda}
    [P.IsPrime] (I : RegPrimeInputs Q r P) : Σ M : CoordModelR Q r P, GaloisR M :=
  ⟨⟨I.D.A, I.D.L, I.D.Dfin, I.coord⟩, ⟨I.D.S, I.D.Cn, I.D.full, I.D.Φ, I.D.hΦ, I.D.pin, I.nq, I.q⟩⟩

/-- **The field `IR` of the (3.5) inputs from the split** (feeds `Eq35InputsAll.IR` unchanged).
Kind: PROVED. -/
theorem IR_of_split (Q : RetainedPackage W pr)
    (I : ∀ (r : RingInstance W) (P : Ideal Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} → ∃ M : CoordModelR Q r P, Nonempty (GaloisR M)) :
    ∀ (r : RingInstance W) (P : Ideal Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} → Nonempty (RegPrimeInputs Q r P) := by
  intro r P _ hP hne
  obtain ⟨M, ⟨G⟩⟩ := I r P hP hne
  exact ⟨regPrimeInputs_of_split M G⟩

/-- **The model over the instance's field is a model of coordinate `u_prim(r)`** (forgetting the
field). Kind: definition. -/
def CoordModelR.toAt {Q : RetainedPackage W pr} {r : RingInstance W} {P : Ideal Lambda}
    [P.IsPrime] (M : CoordModelR Q r P) : CoordModelAt ℓ r.h r.k (Q.toPackage.uprim r) P where
  K := (Q.D r).P.K
  hK := finrank_eq_two (Q.D r).P r.rough.1
  hk := exists_sqrt (Q.D r).P
  A := M.A
  L := M.L
  Dfin := M.Dfin
  coord := M.coord

end Instance

end ZInQ.Contrib.OneProof.Ms7E6

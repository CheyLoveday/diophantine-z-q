import ZInQKernel.Contrib.OneProof.Ms2Retained.RiRetained
import ZInQKernel.Contrib.OneProof.RC.Wiring.InnerLimitAddressPin

/-!
# Lane T7b: the regularity input `hreg` of the (3.5) inputs, reduced

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:limits-uniform-lower-bound`, paragraph
"Height-one regularity, including quadratic specializations" (tex 4976–5200), at the ring
instances of the retained package (Lemma `ex:limits-inner-limit`, tex 4391–4451).

The field `hreg` of the (3.5) inputs asks, at every ring instance `r`, the faithful-pin clause
`RegularityInputsILP ℓ r.h r.k (Q.toPackage.uprim r)`: at every height-one prime `𝔭 ≠ (2)` of `Λ`,
a configuration family genuine at `𝔭`, a quadratic field `K ∋ √k` with the curve `E_ℓ ⊗ K`, the
address's moving stage family, its retained limit and an integral model of its finite side, the
pin of the actual fibre, and the switching inputs started at the coordinate `u_prim(r)`.

Here the clause is split, at each instance `r` and prime `𝔭`, into strictly finer statements:

* `RegPrimeData ℓ h k K 𝔭` (data): the Galois-side objects at `𝔭` over the instance's OWN field
  `K` (the field of the instance's presentation, tex 2720–2760): the configuration family, its
  genuineness, the support with the actual conjugation and full two-torsion, the address's moving
  family, its retained limit, the integral model of the finite side and the pin (tex 4976–4980,
  4385–4451). The coordinate `RegPrimeData.u` is the coordinate of that integral model.
* the coordinate identification `D.u = Q.toPackage.uprim r` (the package's coordinate, built from
  the ultralimit of the retained stage models over `Λ_(2)`, is the coordinate of the integral model
  of the address limit's finite side at `𝔭`; tex 4976–4980 "use the actual primitive scalar Selmer
  complex over `R`", 3877–3892);
* the nonquadratic switching inputs at the coordinate `D.u` itself (tex 4997–5002), asked only
  when the specialization is not quadratic;
* the quadratic switching inputs at `D.u` (tex 5002–5136), asked only when the specialization is
  quadratic AND `t ∈ 𝔭` or `t + 2 ∈ 𝔭`.

PROVED here:
* `finrank_eq_two`, `exists_sqrt`: the instance's field is quadratic and contains `√k`
  (from the presentation and `k < 0`);
* `baseChange_map_conj`: `E_ℓ ⊗ K` is fixed by any ring automorphism of `K`;
* `mem_of_quadratic`: a genuine family is quadratic at `𝔭` only if `t (t + 2) ∈ 𝔭`, so only if
  `t ∈ 𝔭` or `t + 2 ∈ 𝔭` (tex 5004–5007: "quadraticity implies `t(t+2) = 0` in `k`. The only
  possible primes are therefore `(t)` and `(t+2)`");
* **`regularityInputsILPAt_of_regPrimeInputs`** and **`hreg_of_regPrimeInputs`**: the adapters;
* `exists_integralModel_coord_of_regularityInputsILPAt`: the coordinate identification is
  necessary (every witness of the clause at `u` has an address limit's integral model with
  coordinate `u`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Eq35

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
open scoped PowerSeries.WithPiTopology

/-! ### The instance's field -/

section Field

variable {ℓ : ℕ} {h k : ℤ}

/-- **The field of a presentation is quadratic** when `k < 0` (tex 2720–2723: `K = ℚ(√k')`, with
`k' < 0` the first rough-companion condition): `K = ℚ[r]` with `r² = k`, and `X² − k` is
irreducible over `ℚ` since `k < 0` is not a rational square. Kind: PROVED. -/
theorem finrank_eq_two (P : ZInQ.Manuscript.MsEq35.RIPresentation ℓ h k) (hk : k < 0) :
    Module.finrank ℚ P.K = 2 := by
  have hirr : Irreducible (X ^ 2 - C ((k : ℚ))) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
    have h1 : (0 : ℚ) ≤ b ^ 2 := sq_nonneg b
    have h2 : ((k : ℚ)) < 0 := by exact_mod_cast hk
    linarith
  have hmon : (X ^ 2 - C ((k : ℚ))).Monic := monic_X_pow_sub_C _ (by norm_num)
  have hroot : aeval P.r (X ^ 2 - C ((k : ℚ))) = 0 := by
    simp [P.hr]
  have hint : IsIntegral ℚ P.r := ⟨_, hmon, hroot⟩
  have hmin : X ^ 2 - C ((k : ℚ)) = minpoly ℚ P.r :=
    minpoly.eq_of_irreducible_of_monic hirr hroot hmon
  have htop : IntermediateField.adjoin ℚ {P.r} = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.top_toSubalgebra]
    exact top_le_iff.1 (P.hgen ▸ IntermediateField.algebra_adjoin_le_adjoin ℚ {P.r})
  have hfr := IntermediateField.adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top', ← hmin, natDegree_X_pow_sub_C] at hfr
  exact hfr

/-- **The field of a presentation contains `√k`** (its generator). Kind: PROVED. -/
theorem exists_sqrt (P : ZInQ.Manuscript.MsEq35.RIPresentation ℓ h k) :
    ∃ sk : P.K, sk ^ 2 = (k : P.K) :=
  ⟨P.r, P.hr⟩

/-- **`E_ℓ ⊗ K` is fixed by every ring automorphism of `K`** (the curve is defined over `ℚ`).
Kind: PROVED. -/
theorem baseChange_map_conj (ℓ : ℕ) {K : Type} [Field K] [NumberField K] (κ : K ≃+* K) :
    ((Ecurve ℓ).baseChange K).map (κ : K →+* K) = (Ecurve ℓ).baseChange K := by
  have h := WeierstrassCurve.map_baseChange (Ecurve ℓ) (S := ℚ) (A := K) (B := K)
    ((κ : K →+* K).toRatAlgHom)
  exact h

end Field

/-! ### Quadratic specializations occur only at `(t)` and `(t + 2)` -/

section Quadratic

variable {P : Ideal Lambda} [P.IsPrime]

/-- **A genuine family is quadratic at `𝔭` only if `t (t + 2) ∈ 𝔭`** (tex 5004–5007: "Since the
moving inertia generator has value `1+t`, quadraticity implies `t(t+2)=0` in `k`"). Kind:
PROVED. -/
theorem mul_mem_of_quadratic {Φ : SwitchFamily (ResAt P) (Localization.AtPrime P)}
    (hΦ : IsGenuineFamilyAt P Φ) (hq : Φ.quadratic (resAt P)) :
    (PowerSeries.X : Lambda) * (PowerSeries.X + 2) ∈ P := by
  have ht := hΦ.2
  unfold SwitchFamily.quadratic at hq
  rw [ht] at hq
  have h0 : resAt P (algebraMap Lambda (Localization.AtPrime P)
      ((PowerSeries.X : Lambda) * (PowerSeries.X + 2))) = 0 := by
    rw [map_mul, map_add, map_mul, map_add, map_ofNat, map_ofNat]
    exact hq
  have h1 := (IsLocalRing.residue_eq_zero_iff _).1 h0
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P _).1 h1

/-- **The only possible quadratic primes are `(t)` and `(t + 2)`** (tex 5006–5007): a genuine
family quadratic at `𝔭` has `t ∈ 𝔭` or `t + 2 ∈ 𝔭`. Kind: PROVED. -/
theorem mem_of_quadratic {Φ : SwitchFamily (ResAt P) (Localization.AtPrime P)}
    (hΦ : IsGenuineFamilyAt P Φ) (hq : Φ.quadratic (resAt P)) :
    (PowerSeries.X : Lambda) ∈ P ∨ (PowerSeries.X : Lambda) + 2 ∈ P :=
  Ideal.IsPrime.mem_or_mem inferInstance (mul_mem_of_quadratic hΦ hq)

end Quadratic

/-! ### The Galois-side data at a height-one prime -/

section Data

variable (ℓ : ℕ) [(Ecurve ℓ).IsElliptic] (h k : ℤ) (K : Type) [Field K] [NumberField K]
  (P : Ideal Lambda) [P.IsPrime]

/-- **The Galois-side data at a height-one prime `𝔭`, over the field `K`** (tex 4976–4980,
4385–4451, 2723–2760, 4255–4280): a configuration family `Φ` over `Λ_𝔭` genuine at `𝔭`; a set of
places `S` with the actual conjugation and full two-torsion of `E_ℓ ⊗ K` over `S`; the address's
actual moving stage family `A` for the twist `h`; a retained limit `L` of it; an integral model
`Dfin` of its finite side at `𝔭`; and the pin: the actual fibre of `Φ` homotopy equivalent to the
finite fibre of `L` at `𝔭`. These are the objects of the faithful-pin clause other than the
switching inputs, with the field fixed. Kind: definition (data). -/
structure RegPrimeData where
  /-- The configuration family over `Λ_𝔭`. -/
  Φ : SwitchFamily (ResAt P) (Localization.AtPrime P)
  /-- It is genuine at `𝔭` (Galois fibres, `t` the variable). -/
  hΦ : IsGenuineFamilyAt P Φ
  /-- The places. -/
  S : Set (HeightOneSpectrum (𝓞 K))
  /-- The actual conjugation. -/
  Cn : ActualConj K S
  /-- Full two-torsion of `E_ℓ ⊗ K` over `S`. -/
  full : HasFullTwoTorsion K S ((Ecurve ℓ).baseChange K)
  /-- The address's actual moving stage family. -/
  A : AddressMovingFamily ℓ h ((Ecurve ℓ).baseChange K)
  /-- Its retained limit. -/
  L : MovingRetainedLimit A.Fam
  /-- The integral model of the finite side at `𝔭`. -/
  Dfin : IntegralMatrixStageData stageIdeal_tendsToZero L.hU
    (algebraMap Lambda (Localization.AtPrime P)) (toFracAt P)
    (selmerStages (derivativeDiagram L.C (retainedRestrictionStages L.D) .finite))
  /-- The pin (tex 4976–4980). -/
  pin : Nonempty (HomotopyEquiv (selCx (Φ.fibre Φ.actual)).toCC (L.finiteFibre P).toCC)

variable {ℓ h k K P}

namespace RegPrimeData

/-- **The coordinate of the data**: the class-functional coordinate of the integral model of the
finite side at `𝔭` (tex 3877–3892). Kind: definition. -/
def u (D : RegPrimeData ℓ h K P) : FractionRing Lambda := D.Dfin.stage.u

/-- **The nonquadratic switching inputs at the data's own coordinate** (tex 4997–5002):
`InnerLimitSwitchPinned` over `Φ` on the address's families, started at `D.u`, whose actual stage
is the stage of the integral model. Kind: definition. -/
def NqSwitching (D : RegPrimeData ℓ h K P) : Prop :=
  letI := D.full
  ∃ X : InnerLimitSwitchPinned P D.Cn (baseChange_map_conj ℓ D.Cn.κ) D.A D.Φ (toFracAt P) D.u,
    X.stage D.Φ.actual = D.Dfin.stage

/-- **The quadratic switching inputs at the data's own coordinate** (tex 5002–5136):
`HomologySwitchDataPK` over `Φ`, started at `D.u`, whose actual stage is the stage of the integral
model. Kind: definition. -/
def QSwitching (D : RegPrimeData ℓ h K P) : Prop :=
  ∃ G : HomologySwitchDataPK D.Φ (toFracAt P) (resAt P) D.u, G.stage D.Φ.actual = D.Dfin.stage

end RegPrimeData

end Data

/-! ### The inputs at an instance and a prime, and the adapters -/

section Inputs

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pr : RIPrints}

/-- **The regularity inputs at the ring instance `r` and the height-one prime `𝔭`** (tex
4976–5200), each strictly finer than the clause:
* `D` (data; tex 4976–4980, 4385–4451): the Galois-side objects over the instance's own field;
* `coord` (interface; tex 4976–4980, 3877–3892, 4444–4448): the package's coordinate `u_prim(r)`
  (from the ultralimit of the retained stage models over `Λ_(2)`) is the coordinate of the
  integral model of the address limit's finite side at `𝔭`;
* `nq` (manuscript; tex 4997–5002): the nonquadratic switching inputs at `D.u`, only when the
  specialization is not quadratic;
* `q` (manuscript; tex 5002–5136): the quadratic switching inputs at `D.u`, only when the
  specialization is quadratic and `t ∈ 𝔭` or `t + 2 ∈ 𝔭`.
Kind: definition (data). -/
structure RegPrimeInputs (Q : RetainedPackage W pr) (r : RingInstance W) (P : Ideal Lambda)
    [P.IsPrime] where
  /-- The Galois-side data over the instance's field. -/
  D : RegPrimeData ℓ r.h (Q.D r).P.K P
  /-- The coordinate identification. -/
  coord : D.u = Q.toPackage.uprim r
  /-- The nonquadratic switching inputs. -/
  nq : ¬ D.Φ.quadratic (resAt P) → D.NqSwitching
  /-- The quadratic switching inputs, at `(t)` and `(t + 2)` only. -/
  q : ((PowerSeries.X : Lambda) ∈ P ∨ (PowerSeries.X : Lambda) + 2 ∈ P) →
    D.Φ.quadratic (resAt P) → D.QSwitching

/-- **The faithful-pin clause at `𝔭` from the inputs at `(r, 𝔭)`.** The field, its degree, `√k`,
the curve and its conjugation invariance are PROVED from the presentation; the remaining objects
are the data's; the switching inputs are transported along `coord`. Kind: PROVED (from the
inputs). -/
theorem regularityInputsILPAt_of_regPrimeInputs (Q : RetainedPackage W pr) (r : RingInstance W)
    (P : Ideal Lambda) [P.IsPrime] (I : RegPrimeInputs Q r P) :
    RegularityInputsILPAt ℓ r.h r.k (Q.toPackage.uprim r) P := by
  have hd : I.D.u = Q.toPackage.uprim r := I.coord
  refine ⟨I.D.Φ, I.D.hΦ, (Q.D r).P.K, inferInstance, inferInstance, I.D.S, I.D.Cn,
    (Ecurve ℓ).baseChange (Q.D r).P.K, baseChange_map_conj ℓ I.D.Cn.κ, inferInstance, I.D.full,
    rfl, finrank_eq_two (Q.D r).P r.rough.1, exists_sqrt (Q.D r).P, I.D.A, I.D.L, I.D.Dfin,
    I.D.pin, ?_⟩
  by_cases hq : I.D.Φ.quadratic (resAt P)
  · obtain ⟨G, hG⟩ := I.q (mem_of_quadratic I.D.hΦ hq) hq
    rw [← hd]
    exact Or.inr ⟨hq, G, hG⟩
  · obtain ⟨X, hX⟩ := I.nq hq
    rw [← hd]
    exact Or.inl ⟨X, hX⟩

/-- **`hreg` from the inputs at every instance and every height-one prime `𝔭 ≠ (2)`**, for an
arbitrary retained package (tex 4976–5200). The disjunct `u = 0` is not used. Kind: PROVED (from
the inputs). -/
theorem hreg_of_regPrimeInputs (Q : RetainedPackage W pr)
    (I : ∀ (r : RingInstance W) (P : Ideal Lambda) [P.IsPrime], P.height = 1 →
      P ≠ Ideal.span {2} → Nonempty (RegPrimeInputs Q r P)) :
    ∀ r, RegularityInputsILP ℓ r.h r.k (Q.toPackage.uprim r) := by
  intro r
  refine Or.inr fun P _ hP hne => ?_
  obtain ⟨J⟩ := I r P hP hne
  exact regularityInputsILPAt_of_regPrimeInputs Q r P J

omit [(Ecurve ℓ).IsElliptic] in
/-- **The coordinate identification is necessary** (the faithful pin at `𝔭`): every witness of
the clause at `𝔭` for a coordinate `u` contains an address limit's integral model of the finite
side whose coordinate IS `u` (the actual stage of the switching inputs is that model's stage, and
its coordinate is the starting coordinate, in both branches). So the clause for
`u = u_prim(r)` cannot hold without an integral model of an address limit's finite side at `𝔭`
with coordinate `u_prim(r)`; this is the identification asked by `RegPrimeInputs.coord`.
Kind: PROVED. -/
theorem exists_integralModel_coord_of_regularityInputsILPAt {h k : ℤ} {u : FractionRing Lambda}
    {P : Ideal Lambda} [P.IsPrime] (H : RegularityInputsILPAt ℓ h k u P) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (W' : WeierstrassCurve K) (_ : W'.IsElliptic)
      (A : AddressMovingFamily ℓ h W') (L : MovingRetainedLimit A.Fam)
      (Dfin : IntegralMatrixStageData stageIdeal_tendsToZero L.hU
        (algebraMap Lambda (Localization.AtPrime P)) (toFracAt P)
        (selmerStages (derivativeDiagram L.C (retainedRestrictionStages L.D) .finite))),
      Dfin.stage.u = u := by
  obtain ⟨Φ, -, K, _, _, S, Cn, W', hW, hE, hT, -, -, -, A, L, Dfin, -, hb⟩ := H
  refine ⟨K, inferInstance, inferInstance, W', hE, A, L, Dfin, ?_⟩
  rcases hb with ⟨X, hX⟩ | ⟨-, G, hG⟩
  · rw [← hX]
    exact X.hu0
  · rw [← hG]
    exact G.hu0

end Inputs

end ZInQ.Contrib.OneProof.Ms3Eq35

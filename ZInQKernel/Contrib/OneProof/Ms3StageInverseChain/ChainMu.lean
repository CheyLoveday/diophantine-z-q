import ZInQKernel.Contrib.OneProof.Ms3StageInverseChain.ChainCond
import ZInQKernel.Contrib.OneProof.Ms7Mx.R16.MovingTraceDet
import ZInQKernel.Contrib.OneProof.RC.CalLocalLengths.Suppliers
import ZInQKernel.Contrib.OneProof.RC.GlueSweep.TateChebotarev
import ZInQKernel.Contrib.OneProof.Ms2AppE.CoeffBound
import ZInQKernel.Contrib.OneProof.PrimRegular.Witness
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate9

/-!
# The scalar of the chain places is nonzero

`ChainCond.chainMu P S j = det(F̃ − 1 | T₂E)` is the scalar that kills the cohomology of the two
fibres at the place `q = P.pl j` of the chain. At a place of residue degree `1` over an odd prime
`r` of good reduction, `F̃` acts on `T₂E` as an arithmetic Frobenius at `r`, so
`μ_j = 1 − a_r + r` with `a_r = L(E, ·)` at `r` (`frobeniusTrace_proved`, the determinant of the
cyclotomic character), and `|a_r| ≤ r` makes it nonzero. In particular `μ_j ∣ 2^B` for some `B`
independent of the stage.

* **`det_act_sub_one_eq_of_frob`** (PROVED): `det(φ − 1 | T₂E) = r + 1 − a_r` for any Frobenius lift
  `φ` at a place of residue degree `1` over an odd prime `r` of good reduction; the `det(1 − φ)`
  form is `det_one_sub_act_eq_of_frob`.
* **`det_one_sub_smul_act_eq_of_frob`** (PROVED): the scalar family `det(1 − cφ) = 1 − c a_r + c² r`;
  **`trace_det_act_eq_of_frob`** (`tr φ = a_r`, `det φ = r`) and **`act_charpoly_of_frob`**
  (`φ² − a_r φ + r = 0`), each also in the arithmetic-Frobenius-lift form.
* **`chainMu_eq`** (PROVED): `μ_j = r + 1 − a_r`, the instance `φ = F̃`.
* **`chainMu_ne_zero`** (PROVED).
* **`chainMu_ne_zero_of_places`** (PROVED): at the places `P.pl (P.pidx i, b)` of the presentation
  (split pairs of residue degree `1`).

Kinds: PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseChain

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

/-- In rank `2`, `det (f − 1) = det (1 − f)`. PROVED. -/
theorem det_sub_one_eq_det_one_sub {M : Type*} [AddCommGroup M] [Module ℤ_[2] M]
    (b : Module.Basis (Fin 2) ℤ_[2] M) (f : M →ₗ[ℤ_[2]] M) :
    LinearMap.det (f - 1) = LinearMap.det (1 - f) := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have h : f - 1 = (-1 : ℤ_[2]) • (1 - f) := by rw [neg_one_smul, neg_sub]
  rw [h, LinearMap.det_smul, Module.finrank_eq_card_basis b, Fintype.card_fin]
  norm_num

/-- A place of residue degree `1` over `q` contains `q`. PROVED. -/
theorem natCast_mem_of_absNorm {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {q : ℕ} (hN : Ideal.absNorm v.asIdeal = q) : (q : 𝓞 K) ∈ v.asIdeal := by
  rw [← hN]
  exact Ideal.absNorm_mem _

section Mu

open ZInQ.Manuscript.RC.KummerMaps (tateGalToQ tateAlgEquiv tateGalToQ_injective
  tateGalToQ_apply_e)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (gksOfQ galKOfQ tateGalToQ_galKOfQ basisK)
open ZInQKernel.OneProof.R16.MovingTraceDet (act det_one_sub_smul_act_gksOfQ
  det_one_sub_smul_of_finrank_two free_tateMod finite_tateMod finrank_tateMod)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (chnFrob chnFrob_spec)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n))

include hFull in
/-- **`det(φ − 1 | T₂E) = r + 1 − a_r` for any Frobenius lift `φ`** at a place `v` of residue degree
`1` over an odd prime `r` of good reduction: `φ` is an arithmetic Frobenius at `r` in `G_ℚ`, its
trace on `T₂E` is `a_r` (`frobeniusTrace_proved`) and its determinant is `r`. PROVED. -/
theorem det_act_sub_one_eq_of_frob (v : Places C.K S) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hgood : Nonvanishing.GoodAt (Ecurve ℓ) r) (hN : Ideal.absNorm v.1.asIdeal = r)
    (φ : Gloc C.K v.1)
    (hφ : urRes C.K v.1 φ = ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.frobElt
      (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.eUr C.K v.1)) :
    LinearMap.det (act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ) - 1) =
      (((r : ℤ) + 1 - (Ecurve ℓ).LFunction r : ℤ) : ℤ_[2]) := by
  have hT : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  have hg : ∀ y : C.K, (tateGalToQ (tateAlgEquiv C.K) (decompMap C.K v.1 φ))
      ((tateAlgEquiv C.K) ((algebraMap C.K (AlgebraicClosure C.K)) y)) =
      (tateAlgEquiv C.K) ((algebraMap C.K (AlgebraicClosure C.K)) y) := fun y =>
    (tateGalToQ_apply_e _ _ _).trans
      (congrArg _ ((decompMap C.K v.1 φ).commutes y))
  have hgal : galKOfQ (tateAlgEquiv C.K)
      (tateGalToQ (tateAlgEquiv C.K) (decompMap C.K v.1 φ)) hg = decompMap C.K v.1 φ :=
    tateGalToQ_injective (tateAlgEquiv C.K) (tateGalToQ_galKOfQ _ _ hg)
  have hσ : locMap C.K S v.1 φ = gksOfQ S (tateAlgEquiv C.K)
      (tateGalToQ (tateAlgEquiv C.K) (decompMap C.K v.1 φ)) hg := by
    show resAbsCont C.K S (decompMap C.K v.1 φ) = resAbsCont C.K S (galKOfQ _ _ hg)
    rw [hgal]
  have hFrob := ZInQ.Contrib.RC53Assist.Calibration.moving_isFrobAt_of_residueDegreeOne
    v hr (natCast_mem_of_absNorm _ hN) hN φ hφ
  have := free_tateMod (Ecurve ℓ) S (tateAlgEquiv C.K)
  have := finite_tateMod (Ecurve ℓ) S (tateAlgEquiv C.K)
  have hD := det_one_sub_smul_act_gksOfQ (S := S) (Ecurve ℓ) (tateAlgEquiv C.K) 1
    (tateGalToQ (tateAlgEquiv C.K) (decompMap C.K v.1 φ)) hg
  have h2 := det_one_sub_smul_of_finrank_two (finrank_tateMod (Ecurve ℓ) S (tateAlgEquiv C.K)) 1
    (ZInQ.Manuscript.RC.PrintsArith.tateRep (Ecurve ℓ) 2
      (tateGalToQ (tateAlgEquiv C.K) (decompMap C.K v.1 φ)))
  rw [one_smul, one_smul] at hD
  rw [one_smul] at h2
  rw [det_sub_one_eq_det_one_sub (basisK S (Ecurve ℓ)), hσ, hD, h2,
    ZInQ.Manuscript.RC.Wiring.frobeniusTrace_proved (Ecurve ℓ) r hr hr2 hgood _ hFrob,
    ZInQ.Manuscript.RC.GlueSweep.Tate.det_tateRep_eq_of_isFrobAt (Ecurve ℓ) hr2 hFrob]
  push_cast
  ring

include hFull in
/-- **The `det(1 − φ)` form** of `det_act_sub_one_eq_of_frob`. PROVED. -/
theorem det_one_sub_act_eq_of_frob (v : Places C.K S) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hgood : Nonvanishing.GoodAt (Ecurve ℓ) r) (hN : Ideal.absNorm v.1.asIdeal = r)
    (φ : Gloc C.K v.1)
    (hφ : urRes C.K v.1 φ = ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.frobElt
      (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.eUr C.K v.1)) :
    LinearMap.det (1 - act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ)) =
      (((r : ℤ) + 1 - (Ecurve ℓ).LFunction r : ℤ) : ℤ_[2]) := by
  have hT : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  rw [← det_sub_one_eq_det_one_sub (basisK S (Ecurve ℓ))]
  exact det_act_sub_one_eq_of_frob hFull v hr hr2 hgood hN φ hφ

include hFull in
/-- **The arithmetic-Frobenius-lift form** of `det_act_sub_one_eq_of_frob`
(`resUr_of_isArithFrobeniusLift`). PROVED. -/
theorem det_act_sub_one_eq_of_isArithFrobeniusLift (v : Places C.K S) {r : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hgood : Nonvanishing.GoodAt (Ecurve ℓ) r) (hN : Ideal.absNorm v.1.asIdeal = r)
    (φ : Gloc C.K v.1) (hφ : TauCeti.IsArithFrobeniusLift (v.1.adicCompletion C.K) φ) :
    LinearMap.det (act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ) - 1) =
      (((r : ℤ) + 1 - (Ecurve ℓ).LFunction r : ℤ) : ℤ_[2]) :=
  det_act_sub_one_eq_of_frob hFull v hr hr2 hgood hN φ
    (ZInQ.Manuscript.RC.Local.resUr_of_isArithFrobeniusLift hφ)

include hFull in
/-- **The arithmetic-Frobenius-lift form** of `det_one_sub_act_eq_of_frob`. PROVED. -/
theorem det_one_sub_act_eq_of_isArithFrobeniusLift (v : Places C.K S) {r : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hgood : Nonvanishing.GoodAt (Ecurve ℓ) r) (hN : Ideal.absNorm v.1.asIdeal = r)
    (φ : Gloc C.K v.1) (hφ : TauCeti.IsArithFrobeniusLift (v.1.adicCompletion C.K) φ) :
    LinearMap.det (1 - act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ)) =
      (((r : ℤ) + 1 - (Ecurve ℓ).LFunction r : ℤ) : ℤ_[2]) :=
  det_one_sub_act_eq_of_frob hFull v hr hr2 hgood hN φ
    (ZInQ.Manuscript.RC.Local.resUr_of_isArithFrobeniusLift hφ)

include hFull in
/-- **The scalar family `det(1 − c φ | T₂E) = 1 − c a_r + c² r`** for any Frobenius lift `φ` at a
place of residue degree `1` over an odd prime `r` of good reduction. PROVED. -/
theorem det_one_sub_smul_act_eq_of_frob (v : Places C.K S) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hgood : Nonvanishing.GoodAt (Ecurve ℓ) r) (hN : Ideal.absNorm v.1.asIdeal = r)
    (φ : Gloc C.K v.1)
    (hφ : urRes C.K v.1 φ = ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.frobElt
      (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.eUr C.K v.1)) (c : ℤ_[2]) :
    LinearMap.det (1 - c • act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ)) =
      1 - c * (((Ecurve ℓ).LFunction r : ℤ) : ℤ_[2]) + c ^ 2 * (r : ℤ_[2]) := by
  have hT : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  have hg : ∀ y : C.K, (tateGalToQ (tateAlgEquiv C.K) (decompMap C.K v.1 φ))
      ((tateAlgEquiv C.K) ((algebraMap C.K (AlgebraicClosure C.K)) y)) =
      (tateAlgEquiv C.K) ((algebraMap C.K (AlgebraicClosure C.K)) y) := fun y =>
    (tateGalToQ_apply_e _ _ _).trans
      (congrArg _ ((decompMap C.K v.1 φ).commutes y))
  have hgal : galKOfQ (tateAlgEquiv C.K)
      (tateGalToQ (tateAlgEquiv C.K) (decompMap C.K v.1 φ)) hg = decompMap C.K v.1 φ :=
    tateGalToQ_injective (tateAlgEquiv C.K) (tateGalToQ_galKOfQ _ _ hg)
  have hσ : locMap C.K S v.1 φ = gksOfQ S (tateAlgEquiv C.K)
      (tateGalToQ (tateAlgEquiv C.K) (decompMap C.K v.1 φ)) hg := by
    show resAbsCont C.K S (decompMap C.K v.1 φ) = resAbsCont C.K S (galKOfQ _ _ hg)
    rw [hgal]
  have hFrob := ZInQ.Contrib.RC53Assist.Calibration.moving_isFrobAt_of_residueDegreeOne
    v hr (natCast_mem_of_absNorm _ hN) hN φ hφ
  have := free_tateMod (Ecurve ℓ) S (tateAlgEquiv C.K)
  have := finite_tateMod (Ecurve ℓ) S (tateAlgEquiv C.K)
  have hD := det_one_sub_smul_act_gksOfQ (S := S) (Ecurve ℓ) (tateAlgEquiv C.K) c
    (tateGalToQ (tateAlgEquiv C.K) (decompMap C.K v.1 φ)) hg
  have h2 := det_one_sub_smul_of_finrank_two (finrank_tateMod (Ecurve ℓ) S (tateAlgEquiv C.K)) c
    (ZInQ.Manuscript.RC.PrintsArith.tateRep (Ecurve ℓ) 2
      (tateGalToQ (tateAlgEquiv C.K) (decompMap C.K v.1 φ)))
  rw [hσ, hD, h2,
    ZInQ.Manuscript.RC.Wiring.frobeniusTrace_proved (Ecurve ℓ) r hr hr2 hgood _ hFrob,
    ZInQ.Manuscript.RC.GlueSweep.Tate.det_tateRep_eq_of_isFrobAt (Ecurve ℓ) hr2 hFrob]

include hFull in
/-- **The arithmetic-Frobenius-lift form** of `det_one_sub_smul_act_eq_of_frob`. PROVED. -/
theorem det_one_sub_smul_act_eq_of_isArithFrobeniusLift (v : Places C.K S) {r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hgood : Nonvanishing.GoodAt (Ecurve ℓ) r)
    (hN : Ideal.absNorm v.1.asIdeal = r) (φ : Gloc C.K v.1)
    (hφ : TauCeti.IsArithFrobeniusLift (v.1.adicCompletion C.K) φ) (c : ℤ_[2]) :
    LinearMap.det (1 - c • act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ)) =
      1 - c * (((Ecurve ℓ).LFunction r : ℤ) : ℤ_[2]) + c ^ 2 * (r : ℤ_[2]) :=
  det_one_sub_smul_act_eq_of_frob hFull v hr hr2 hgood hN φ
    (ZInQ.Manuscript.RC.Local.resUr_of_isArithFrobeniusLift hφ) c

include hFull in
/-- **Trace and determinant of a Frobenius lift on `T₂E`**: `tr φ = a_r`, `det φ = r` (compare the
scalar family at `c = ±1` with the rank-`2` expansion). PROVED. -/
theorem trace_det_act_eq_of_frob (v : Places C.K S) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hgood : Nonvanishing.GoodAt (Ecurve ℓ) r) (hN : Ideal.absNorm v.1.asIdeal = r)
    (φ : Gloc C.K v.1)
    (hφ : urRes C.K v.1 φ = ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.frobElt
      (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.eUr C.K v.1)) :
    LinearMap.trace ℤ_[2] _ (act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ)) =
        (((Ecurve ℓ).LFunction r : ℤ) : ℤ_[2]) ∧
      LinearMap.det (act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ)) = (r : ℤ_[2]) := by
  have hT : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  have := Module.Free.of_basis (basisK S (Ecurve ℓ))
  have := Module.Finite.of_basis (basisK S (Ecurve ℓ))
  have hfr : Module.finrank ℤ_[2] (TateS C.K S ((Ecurve ℓ).baseChange C.K)) = 2 := by
    rw [Module.finrank_eq_card_basis (basisK S (Ecurve ℓ)), Fintype.card_fin]
  have e1 := (det_one_sub_smul_of_finrank_two hfr 1
    (act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ))).symm.trans
    (det_one_sub_smul_act_eq_of_frob hFull v hr hr2 hgood hN φ hφ 1)
  have e2 := (det_one_sub_smul_of_finrank_two hfr (-1)
    (act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ))).symm.trans
    (det_one_sub_smul_act_eq_of_frob hFull v hr hr2 hgood hN φ hφ (-1))
  constructor
  · refine mul_left_cancel₀ (two_ne_zero (α := ℤ_[2])) ?_
    linear_combination e2 - e1
  · refine mul_left_cancel₀ (two_ne_zero (α := ℤ_[2])) ?_
    linear_combination e1 + e2

include hFull in
/-- **Cayley–Hamilton for a Frobenius lift on `T₂E`**: `φ² − a_r φ + r = 0`. PROVED. -/
theorem act_charpoly_of_frob (v : Places C.K S) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hgood : Nonvanishing.GoodAt (Ecurve ℓ) r) (hN : Ideal.absNorm v.1.asIdeal = r)
    (φ : Gloc C.K v.1)
    (hφ : urRes C.K v.1 φ = ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.frobElt
      (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.eUr C.K v.1))
    (t : TateS C.K S ((Ecurve ℓ).baseChange C.K)) :
    act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ)
        (act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ) t) -
      (((Ecurve ℓ).LFunction r : ℤ) : ℤ_[2]) •
        act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ) t + (r : ℤ_[2]) • t = 0 := by
  have hT : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  obtain ⟨htr, hdet⟩ := trace_det_act_eq_of_frob hFull v hr hr2 hgood hN φ hφ
  have h := apply_adj2 (basisK S (Ecurve ℓ))
    (act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ)) t
  rw [adj2_apply, map_sub, map_smul, htr, hdet] at h
  rw [← h]
  abel

include hFull in
/-- **Cayley–Hamilton, arithmetic-Frobenius-lift form.** PROVED. -/
theorem act_charpoly_of_isArithFrobeniusLift (v : Places C.K S) {r : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hgood : Nonvanishing.GoodAt (Ecurve ℓ) r) (hN : Ideal.absNorm v.1.asIdeal = r)
    (φ : Gloc C.K v.1) (hφ : TauCeti.IsArithFrobeniusLift (v.1.adicCompletion C.K) φ)
    (t : TateS C.K S ((Ecurve ℓ).baseChange C.K)) :
    act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ)
        (act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ) t) -
      (((Ecurve ℓ).LFunction r : ℤ) : ℤ_[2]) •
        act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S v.1 φ) t + (r : ℤ_[2]) • t = 0 :=
  act_charpoly_of_frob hFull v hr hr2 hgood hN φ
    (ZInQ.Manuscript.RC.Local.resUr_of_isArithFrobeniusLift hφ) t

include hFull in
/-- **`μ_j = r + 1 − a_r`** at a place of the chain of residue degree `1` over an odd prime `r` of
good reduction: the instance `φ = F̃` of `det_act_sub_one_eq_of_frob`. PROVED. -/
theorem chainMu_eq (j : P.ι × Bool) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hgood : Nonvanishing.GoodAt (Ecurve ℓ) r) (hpl : P.pl j ∈ S)
    (hN : Ideal.absNorm (P.pl j).asIdeal = r) :
    chainMu P S j = (((r : ℤ) + 1 - (Ecurve ℓ).LFunction r : ℤ) : ℤ_[2]) := by
  have hA : frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1 =
      ((tqEquiv S ((Ecurve ℓ).baseChange C.K) (P.pl j)) : _ →ₗ[ℤ_[2]] _) ∘ₗ
        (act S ((Ecurve ℓ).baseChange C.K) (locMap C.K S (P.pl j) (chnFrob (P.pl j))) - 1) ∘ₗ
        ((tqEquiv S ((Ecurve ℓ).baseChange C.K) (P.pl j)).symm : _ →ₗ[ℤ_[2]] _) :=
    LinearMap.ext fun _ => rfl
  show LinearMap.det (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) = _
  rw [hA, LinearMap.det_conj]
  exact det_act_sub_one_eq_of_frob hFull ⟨P.pl j, hpl⟩ hr hr2 hgood hN (chnFrob (P.pl j))
    (chnFrob_spec _)

include hFull in
/-- **`μ_j ≠ 0`** at a place of the chain of residue degree `1` over an odd prime of good
reduction (`|a_r| ≤ r`). PROVED. -/
theorem chainMu_ne_zero (j : P.ι × Bool) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hgood : Nonvanishing.GoodAt (Ecurve ℓ) r) (hpl : P.pl j ∈ S)
    (hN : Ideal.absNorm (P.pl j).asIdeal = r) : chainMu P S j ≠ 0 := by
  rw [chainMu_eq P hFull j hr hr2 hgood hpl hN]
  have hmem : (r : 𝓞 ℚ) ∈ (ZInQ.Manuscript.RC.PrimRegular.ratPlace r hr).asIdeal := by
    show Rat.ringOfIntegersEquiv (r : 𝓞 ℚ) ∈ Ideal.span {(r : ℤ)}
    rw [map_natCast]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hb := (abs_le.mp (ZInQ.Manuscript.Ms2AppE.abs_LFunction_le_of_mem (Ecurve ℓ) hr
    (ZInQ.Manuscript.RC.PrimRegular.ratPlace r hr) hmem)).2
  intro h0
  have h1 : ((r : ℤ) + 1 - (Ecurve ℓ).LFunction r) = 0 := by exact_mod_cast h0
  omega

include hFull in
/-- **`μ_j ≠ 0` at the places of the presentation**: `P.pl (P.pidx i, b)` is one of the split pair
of places above `r = P.ps[i]`, of residue degree `1` (`StagedPresentation.places`). PROVED. -/
theorem chainMu_ne_zero_of_places (s i : ℕ) (hi : i < P.ps.length) (b : Bool)
    (hr : (P.ps.getD i 1).Prime) (hr2 : P.ps.getD i 1 ≠ 2)
    (hgood : Nonvanishing.GoodAt (Ecurve ℓ) (P.ps.getD i 1)) (hpl : P.pl (P.pidx i, b) ∈ S) :
    chainMu P S (P.pidx i, b) ≠ 0 := by
  refine chainMu_ne_zero P hFull _ hr hr2 hgood hpl ?_
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  cases b
  · exact (P.places s i hi).card
  · exact (P.places s i hi).card'

end Mu

end ZInQ.Contrib.OneProof.Ms3StageInverseChain

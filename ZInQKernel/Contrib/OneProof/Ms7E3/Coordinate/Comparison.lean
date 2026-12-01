import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Clear

/-!
# The represented corrected coordinate and the retained chain end

The arithmetic data already give the corrected coordinate of their own
retained chain.  The comparison below uses the expansion pins and the
actual universal correction; it does not identify a different family
source with that chain.

The basis unit is the unit recorded by the corrected expansion pin.
Its normalized end is independent of the choice of the inner-limit
presentation.  At an address with no unused prime, the unit and the
correction are both one, and the primitive expansion pin gives the same
coordinate without introducing a step.

Manuscript: Lemma 8.10, lines 4142–4224; Proposition 9.8,
lines 5605–5617.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E3.Coordinate

open Matrix Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Rings (iotaO iotaO_algebraMap)
open ZInQ.Manuscript.RC.Determinant (Lam OO evK sgnChar uK)
open ZInQ.Contrib.CloudB3RC53 (Ecurve Adm)
open ZInQ.Contrib.OneProof.GenuineSelmer (vqG evK_etaOf_vqG)
open ZInQ.Contrib.OneProof.ClearingLeaf (etaOf)
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (uPrimL)

/-- The fraction in `Frac Λ` specified by an integral numerator and a power of two. -/
def representedFraction (e : ℕ) (g : Lam) : FractionRing Lambda :=
  lamToF g / (2 : FractionRing Lambda) ^ e

/-- A representation of the corrected series is an expansion of the same fraction. -/
theorem representedFraction_isTExpansion {ℓ : ℕ} {D : RCData ℓ} {F : Family}
    {e : Addr F.b → ℕ} {g : Addr F.b → Lam} (hrep : UTildeRep D F e g) (x : Addr F.b) :
    IsTExpansion (representedFraction (e x) (g x)) (D.uTilde F x) := by
  have h2F : (2 : FractionRing Lambda) ≠ 0 := natCast_ne_zero_F (by decide : (2 : ℕ) ≠ 0)
  have h2L : (2 : Lambda) ≠ 0 := by
    intro h0
    apply h2F
    simpa only [map_ofNat, map_zero] using congrArg lamToF h0
  refine ⟨g x, (2 : Lambda) ^ e x, pow_ne_zero _ h2L, ?_, ?_⟩
  · unfold representedFraction
    rw [map_pow, map_ofNat, div_mul_cancel₀ _ (pow_ne_zero _ h2F)]
  · ext j
    rw [lamIncl_two_pow, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, hrep x j,
      div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
    rfl

/-- The scalar fraction and the clearing representation have the same image in `Frac 𝒪`. -/
theorem iotaO_representedFraction (e : ℕ) (g : Lam) :
    iotaO (representedFraction e g) = uK (O := OO) e g := by
  unfold representedFraction uK
  rw [map_div₀, map_pow, map_ofNat, iotaO_algebraMap]
  rfl

section Limit

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}

/-- The determinant-basis unit already recorded by the corrected expansion pin. -/
def retainedUnit (L : CommonCoordinateLimitSTE C D F x U hU) : Lambdaˣ :=
  Classical.choose L.htildeE

/-- The actual value of the retained chain after its last relaxation. -/
def retainedEnd (L : CommonCoordinateLimitSTE C D F x U hU) : FractionRing Lambda :=
  (fracChain L.c U).chainV (fracChain_holds L.c hU L.f L.ps.length L.hs) L.ps.length

/-- The actual retained end in the determinant basis recorded by the expansion pin. -/
def normalizedEnd (L : CommonCoordinateLimitSTE C D F x U hU) : FractionRing Lambda :=
  lamToF (retainedUnit L : Lambda) * retainedEnd L

/-- Both the unit condition and the corrected expansion are retained, without a new pin. -/
theorem retainedUnit_spec (L : CommonCoordinateLimitSTE C D F x U hU) :
    (L.ps = [] → retainedUnit L = 1) ∧
      IsTExpansion (lamToF (retainedUnit L : Lambda) * (etaF ℓ F x * retainedEnd L))
        (D.uTilde F x) :=
  Classical.choose_spec L.htildeE

/-- The genuine correction is nonzero in the scalar fraction field. -/
theorem etaF_ne_zero (L : CommonCoordinateLimitSTE C D F x U hU) : etaF ℓ F x ≠ 0 := by
  have hodd : ∀ q ∈ F.Q, Odd q := fun q hq =>
    (L.hprime q hq).1.odd_of_ne_two (L.hprime q hq).2
  intro h0
  have hne := ms3_evK_eta_ne_zero F (vqG ℓ F) x
  rw [evK_etaOf_vqG ℓ F hodd x, h0, map_zero] at hne
  exact hne rfl

/-- Every representation is the correction times the same unit-normalized retained end. -/
theorem represented_eq_eta_normalizedEnd (L : CommonCoordinateLimitSTE C D F x U hU)
    {e : Addr F.b → ℕ} {g : Addr F.b → Lam} (hrep : UTildeRep D F e g) :
    uK (O := OO) (e x) (g x) =
      evK (sgnChar x) (etaOf F (vqG ℓ F)) * iotaO (normalizedEnd L) := by
  have hodd : ∀ q ∈ F.Q, Odd q := fun q hq =>
    (L.hprime q hq).1.odd_of_ne_two (L.hprime q hq).2
  have heq := (representedFraction_isTExpansion hrep x).unique_left (retainedUnit_spec L).2
  rw [← iotaO_representedFraction, heq, evK_etaOf_vqG ℓ F hodd x]
  unfold normalizedEnd
  simp only [map_mul]
  ring

/-- The primitive expansion pin determines its fraction, independently of presentation choices. -/
theorem primitive_choice_independent
    {C' : TateCoef (Ecurve ℓ)} {U' : Ultrafilter ℕ} {hU' : (U' : Filter ℕ) ≤ cofinite}
    (L : CommonCoordinateLimitSTE C D F x U hU)
    (L' : CommonCoordinateLimitSTE C' D F x U' hU') : uPrimL L = uPrimL L' :=
  L.hprim.unique_left L'.hprim

/-- The unit-normalized retained end is determined by the corrected expansion, not freely chosen. -/
theorem normalizedEnd_choice_independent
    {C' : TateCoef (Ecurve ℓ)} {U' : Ultrafilter ℕ} {hU' : (U' : Filter ℕ) ≤ cofinite}
    (L : CommonCoordinateLimitSTE C D F x U hU)
    (L' : CommonCoordinateLimitSTE C' D F x U' hU') : normalizedEnd L = normalizedEnd L' := by
  have heq := (retainedUnit_spec L).2.unique_left (retainedUnit_spec L').2
  have hmul : etaF ℓ F x * normalizedEnd L = etaF ℓ F x * normalizedEnd L' := by
    unfold normalizedEnd
    linear_combination heq
  exact mul_left_cancel₀ (etaF_ne_zero L) hmul

/-- With no unused prime the chain is empty. -/
theorem ps_nil_of_noUnused (L : CommonCoordinateLimitSTE C D F x U hU)
    (h0 : unusedAt F x = ∅) : L.ps = [] := by
  exact (List.toFinset_eq_empty_iff L.ps).mp (L.hps.trans h0)

/-- With no unused prime the retained end has exactly the primitive expansion. -/
theorem tilde_eq_prim_of_noUnused (L : CommonCoordinateLimitSTE C D F x U hU)
    (h0 : unusedAt F x = ∅) : D.uTilde F x = D.uPrim F x := by
  have hp := ps_nil_of_noUnused L h0
  have ht := (retainedUnit_spec L).2
  rw [(retainedUnit_spec L).1 hp, Units.val_one, map_one, one_mul,
    ZInQ.Contrib.OneProof.Ms5Final.etaF_eq_one_of_unusedAt_eq_empty h0, one_mul] at ht
  have hend : retainedEnd L = uPrimL L := by
    unfold retainedEnd uPrimL
    exact congrArg ((fracChain L.c U).chainV
      (fracChain_holds L.c hU L.f L.ps.length L.hs)) (congrArg List.length hp)
  rw [hend] at ht
  exact ht.unique_right L.hprim

/-- The no-chain case uses the actual primitive coordinate, with no auxiliary coordinate. -/
theorem represented_eq_primitive_of_noUnused (L : CommonCoordinateLimitSTE C D F x U hU)
    (h0 : unusedAt F x = ∅) {e : Addr F.b → ℕ} {g : Addr F.b → Lam}
    (hrep : UTildeRep D F e g) : uK (O := OO) (e x) (g x) = iotaO (uPrimL L) := by
  have he := representedFraction_isTExpansion hrep x
  rw [tilde_eq_prim_of_noUnused L h0] at he
  rw [← iotaO_representedFraction]
  exact congrArg iotaO (he.unique_left L.hprim)

end Limit

/-! ## Based comparisons, including the non-contractible case -/

open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (torsion_reindex' Contraction.fst σBlock σFull)

section Maps

variable {R S : Type*} [CommRing R] [CommRing S]
  {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]

/-- Entrywise change of coefficients of a based complex. -/
def basedMap (C : BasedCx R E O) (φ : R →+* S) : BasedCx S E O where
  degE := C.degE
  degO := C.degO
  even_degE := C.even_degE
  odd_degO := C.odd_degO
  dOE := C.dOE.map φ
  dEO := C.dEO.map φ
  dd_E := by rw [← Matrix.map_mul, C.dd_E]; exact Matrix.map_zero _ φ.map_zero
  dd_O := by rw [← Matrix.map_mul, C.dd_O]; exact Matrix.map_zero _ φ.map_zero
  deg_dOE i j hij := C.deg_dOE i j (fun h0 => hij (by simp [h0]))
  deg_dEO i j hij := C.deg_dEO i j (fun h0 => hij (by simp [h0]))

/-- A retained contraction is carried by a change of coefficients. -/
def contractionMap {C : BasedCx R E O} (φ : R →+* S) (h : Contraction C) :
    Contraction (basedMap C φ) where
  hOE := h.hOE.map φ
  hEO := h.hEO.map φ
  deg_hOE i j hij := h.deg_hOE i j (fun h0 => hij (by simp [h0]))
  deg_hEO i j hij := h.deg_hEO i j (fun h0 => hij (by simp [h0]))
  htpy_E := by
    change C.dEO.map φ * h.hOE.map φ + h.hEO.map φ * C.dOE.map φ = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ φ.map_add, h.htpy_E]
    exact Matrix.map_one _ φ.map_zero φ.map_one
  htpy_O := by
    change C.dOE.map φ * h.hEO.map φ + h.hOE.map φ * C.dEO.map φ = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ φ.map_add, h.htpy_O]
    exact Matrix.map_one _ φ.map_zero φ.map_one

/-- The determinant of a retained contraction commutes with coefficient change. -/
theorem tau_basedMap (C : BasedCx R E O) (φ : R →+* S) (h : Contraction C) (σ : E ≃ O) :
    tau (basedMap C φ) (contractionMap φ h) σ = φ (tau C h σ) := by
  unfold tau
  have hm : ((C.dOE.map φ + h.hOE.map φ).submatrix σ id) =
      ((C.dOE + h.hOE).submatrix σ id).map φ := by
    ext i j
    exact (map_add φ _ _).symm
  change ((C.dOE.map φ + h.hOE.map φ).submatrix σ id).det = _
  rw [hm]
  exact (RingHom.map_det φ _).symm

/-- Contractible integral summands have the expected torsion after coefficient change. -/
theorem torsion_basedMap_of_contraction [IsDomain R] [IsDomain S]
    (C : BasedCx R E O) (φ : R →+* S) (h : Contraction C) (σ : E ≃ O) :
    torsion (basedMap C φ) σ = φ (torsion C σ) := by
  rw [← tau_eq_torsion C h, ← tau_eq_torsion _ (contractionMap φ h)]
  exact tau_basedMap C φ h σ

end Maps

section FieldMaps

variable {R S : Type*} [Field R] [Field S]
  {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]

/-- A contraction over a field extension descends: apply a linear retraction of the scalar field
entrywise to the contraction equations, whose differential coefficients lie in the base field. -/
theorem contraction_of_basedMap (C : BasedCx R E O) (φ : R →+* S)
    (hC : Nonempty (Contraction (basedMap C φ))) : Nonempty (Contraction C) := by
  let : Algebra R S := φ.toAlgebra
  have hinj : Function.Injective (Algebra.linearMap R S) := φ.injective
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap R S)
    (LinearMap.ker_eq_bot.mpr hinj)
  have hret : ∀ a : R, r (φ a) = a := fun a => LinearMap.congr_fun hr a
  have h1 : r (1 : S) = 1 := by simpa only [map_one] using hret 1
  have hm : ∀ (a : R) (b : S), r (φ a * b) = a * r b := by
    intro a b
    change r (a • b) = a • r b
    exact r.map_smul a b
  have hm' : ∀ (a : R) (b : S), r (b * φ a) = r b * a := by
    intro a b
    rw [mul_comm, hm, mul_comm]
  obtain ⟨h⟩ := hC
  refine ⟨{
    hOE := h.hOE.map r
    hEO := h.hEO.map r
    deg_hOE := ?_
    deg_hEO := ?_
    htpy_E := ?_
    htpy_O := ?_ }⟩
  · intro i j hij
    exact h.deg_hOE i j (fun h0 => hij (by simp [h0]))
  · intro i j hij
    exact h.deg_hEO i j (fun h0 => hij (by simp [h0]))
  · ext i j
    have he := congrArg r (congrFun (congrFun h.htpy_E i) j)
    simp only [basedMap, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, map_add,
      map_sum, hm, hm', Matrix.one_apply, apply_ite, map_zero, h1] at he
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply,
      apply_ite] using he
  · ext i j
    have he := congrArg r (congrFun (congrFun h.htpy_O i) j)
    simp only [basedMap, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, map_add,
      map_sum, hm, hm', Matrix.one_apply, apply_ite, map_zero, h1] at he
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply,
      apply_ite] using he

/-- Torsion commutes with extension of scalar fields, also when the augmented complex is not
contractible.  Thus the defined zero coordinate is preserved without a nonvanishing assumption. -/
theorem torsion_basedMap_field (C : BasedCx R E O) (φ : R →+* S) (σ : E ≃ O) :
    torsion (basedMap C φ) σ = φ (torsion C σ) := by
  classical
  by_cases hC : Nonempty (Contraction C)
  · exact torsion_basedMap_of_contraction C φ hC.some σ
  · have hmap : ¬ Nonempty (Contraction (basedMap C φ)) := fun hm =>
      hC (contraction_of_basedMap C φ hm)
    unfold torsion
    simp only [hC, hmap, dite_false, map_zero]

end FieldMaps

section Rebase

variable {R : Type*} [CommRing R] [IsDomain R]
  {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]

/-- The inverse retained basis change. -/
def inverseBasis (C : BasedCx R E O) (P : GradedBasisChange C) :
    GradedBasisChange (C.rebase P) where
  Pe := P.Qe
  Qe := P.Pe
  Po := P.Qo
  Qo := P.Po
  hPQe := mul_eq_one_comm.mp P.hPQe
  hPQo := mul_eq_one_comm.mp P.hPQo
  deg_Pe := P.deg_Qe
  deg_Qe := P.deg_Pe
  deg_Po := P.deg_Qo
  deg_Qo := P.deg_Po

omit [IsDomain R] in
/-- The retained basis change followed by its inverse is the original complex. -/
theorem rebase_inverseBasis (C : BasedCx R E O) (P : GradedBasisChange C) :
    (C.rebase P).rebase (inverseBasis C P) = C := by
  refine BasedCx.ext' (C := (C.rebase P).rebase (inverseBasis C P)) (C' := C) rfl rfl ?_ ?_
  · change P.Qo * (P.Po * C.dOE * P.Qe) * P.Pe = C.dOE
    calc
      _ = (P.Qo * P.Po) * C.dOE * (P.Qe * P.Pe) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_eq_one_comm.mp P.hPQo, mul_eq_one_comm.mp P.hPQe,
        Matrix.one_mul, Matrix.mul_one]
  · change P.Qe * (P.Pe * C.dEO * P.Qo) * P.Po = C.dEO
    calc
      _ = (P.Qe * P.Pe) * C.dEO * (P.Qo * P.Po) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_eq_one_comm.mp P.hPQe, mul_eq_one_comm.mp P.hPQo,
        Matrix.one_mul, Matrix.mul_one]

/-- The basis determinant formula, without assuming that the actual class generates cohomology. -/
theorem torsion_rebase_all (C : BasedCx R E O) (P : GradedBasisChange C) (σ : E ≃ O) :
    torsion (C.rebase P) σ = P.Po.det * torsion C σ * P.Qe.det := by
  classical
  by_cases hC : Nonempty (Contraction C)
  · rw [← tau_eq_torsion C hC.some, ← tau_eq_torsion _ (hC.some.rebase P)]
    exact tau_rebase C hC.some P σ
  · have hnew : ¬ Nonempty (Contraction (C.rebase P)) := by
      rintro ⟨h⟩
      exact hC ⟨rebase_inverseBasis C P ▸ h.rebase (inverseBasis C P)⟩
    unfold torsion
    simp only [hC, hnew, dite_false, mul_zero, zero_mul]

variable {E' O' : Type*} [Fintype E'] [Fintype O'] [DecidableEq E'] [DecidableEq O']

omit [IsDomain R] in
/-- Restrict a retained contraction to the first summand, over the coefficient ring itself. -/
def contractionFirst {C : BasedCx R E O} {A : BasedCx R E' O'}
    (h : Contraction (C.sum A)) : Contraction C where
  hOE := h.hOE.toBlocks₁₁
  hEO := h.hEO.toBlocks₁₁
  deg_hOE i j hij := h.deg_hOE (Sum.inl i) (Sum.inl j) hij
  deg_hEO i j hij := h.deg_hEO (Sum.inl i) (Sum.inl j) hij
  htpy_E := by
    ext i j
    have he := congrFun (congrFun h.htpy_E (Sum.inl i)) (Sum.inl j)
    simpa [BasedCx.sum, Matrix.mul_apply, Fintype.sum_sum_type, toBlocks₁₁,
      Matrix.one_apply] using he
  htpy_O := by
    ext i j
    have he := congrFun (congrFun h.htpy_O (Sum.inl i)) (Sum.inl j)
    simpa [BasedCx.sum, Matrix.mul_apply, Fintype.sum_sum_type, toBlocks₁₁,
      Matrix.one_apply] using he

/-- Adding a retained contractible summand multiplies torsion, even if the original augmented
complex is not contractible. -/
theorem torsion_sum_all (C : BasedCx R E O) (A : BasedCx R E' O') (hA : Contraction A)
    (σ : E ≃ O) (τ : E' ≃ O') :
    torsion (C.sum A) (σ.sumCongr τ) = torsion C σ * torsion A τ := by
  classical
  by_cases hC : Nonempty (Contraction C)
  · exact torsion_sum C A hC.some hA σ τ
  · have hsum : ¬ Nonempty (Contraction (C.sum A)) := by
      rintro ⟨h⟩
      exact hC ⟨contractionFirst (C := C) (A := A) h⟩
    unfold torsion
    simp only [hC, hsum, dite_false, zero_mul]

end Rebase

/-! ## Integral retained bases and unit-disk stabilization -/

section Integral

variable {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]

/-- An integral graded change of the retained determinant bases, including its integral inverse.
The differential and the two actual cochains are not variables of this datum. -/
structure IntegralBasisChange (C : BasedCx (FractionRing OO) E O) where
  Pe : Matrix E E Lambda
  Qe : Matrix E E Lambda
  Po : Matrix O O Lambda
  Qo : Matrix O O Lambda
  hPQe : Pe * Qe = 1
  hPQo : Po * Qo = 1
  deg_Pe : HasDeg Pe C.degE C.degE 0
  deg_Qe : HasDeg Qe C.degE C.degE 0
  deg_Po : HasDeg Po C.degO C.degO 0
  deg_Qo : HasDeg Qo C.degO C.degO 0

namespace IntegralBasisChange

variable {C : BasedCx (FractionRing OO) E O} (P : IntegralBasisChange C)

/-- The same retained integral basis change over the scalar fraction field. -/
def toField : GradedBasisChange C where
  Pe := P.Pe.map (algebraMap Lambda (FractionRing OO))
  Qe := P.Qe.map (algebraMap Lambda (FractionRing OO))
  Po := P.Po.map (algebraMap Lambda (FractionRing OO))
  Qo := P.Qo.map (algebraMap Lambda (FractionRing OO))
  hPQe := by
    rw [← Matrix.map_mul, P.hPQe]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  hPQo := by
    rw [← Matrix.map_mul, P.hPQo]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  deg_Pe i j hij := P.deg_Pe i j (fun h0 => hij (by simp [h0]))
  deg_Qe i j hij := P.deg_Qe i j (fun h0 => hij (by simp [h0]))
  deg_Po i j hij := P.deg_Po i j (fun h0 => hij (by simp [h0]))
  deg_Qo i j hij := P.deg_Qo i j (fun h0 => hij (by simp [h0]))

/-- The inverse-determinant-line multiplier of the retained basis change. -/
def factor : Lambda := P.Po.det * P.Qe.det

/-- The basis multiplier is a `Λ`-unit, not an arbitrary `𝒪`-unit. -/
theorem factor_isUnit : IsUnit P.factor := by
  have ho : IsUnit P.Po.det := IsUnit.of_mul_eq_one P.Qo.det (by
    rw [← Matrix.det_mul, P.hPQo, Matrix.det_one])
  have he : IsUnit P.Qe.det := IsUnit.of_mul_eq_one P.Pe.det (by
    rw [← Matrix.det_mul, mul_eq_one_comm.mp P.hPQe, Matrix.det_one])
  exact ho.mul he

/-- The scalar multiplier is the image of the integral basis determinant. -/
theorem factor_toField : P.toField.Po.det * P.toField.Qe.det =
    algebraMap Lambda (FractionRing OO) P.factor := by
  change (P.Po.map (algebraMap Lambda (FractionRing OO))).det *
    (P.Qe.map (algebraMap Lambda (FractionRing OO))).det = _
  unfold factor
  rw [map_mul, RingHom.map_det, RingHom.map_det]
  rfl

/-- The identity retained basis change. -/
def identity (C : BasedCx (FractionRing OO) E O) : IntegralBasisChange C where
  Pe := 1
  Qe := 1
  Po := 1
  Qo := 1
  hPQe := Matrix.one_mul 1
  hPQo := Matrix.one_mul 1
  deg_Pe := hasDeg_one C.degE
  deg_Qe := hasDeg_one C.degE
  deg_Po := hasDeg_one C.degO
  deg_Qo := hasDeg_one C.degO

/-- Identity bases leave the based complex unchanged. -/
theorem rebase_identity (C : BasedCx (FractionRing OO) E O) :
    C.rebase (identity C).toField = C := by
  let φ : Lambda →+* FractionRing OO := algebraMap Lambda (FractionRing OO)
  refine BasedCx.ext' (C := C.rebase (identity C).toField) (C' := C) rfl rfl ?_ ?_
  · ext i j
    change ∑ k : E, (∑ l : O, φ ((1 : Matrix O O Lambda) i l) * C.dOE l k) *
      φ ((1 : Matrix E E Lambda) k j) = C.dOE i j
    simp [Matrix.one_apply]
  · ext i j
    change ∑ k : O, (∑ l : E, φ ((1 : Matrix E E Lambda) i l) * C.dEO l k) *
      φ ((1 : Matrix O O Lambda) k j) = C.dEO i j
    simp [Matrix.one_apply]

end IntegralBasisChange

end Integral

/-- The empty collection of unit disks.  The retained complex itself is not replaced. -/
def emptyDisks : BasedCx Lambda (Fin 0) (Fin 0) where
  degE := Fin.elim0
  degO := Fin.elim0
  even_degE := fun i => Fin.elim0 i
  odd_degO := fun i => Fin.elim0 i
  dOE := 0
  dEO := 0
  dd_E := by simp
  dd_O := by simp
  deg_dOE := fun i => Fin.elim0 i
  deg_dEO := fun i => Fin.elim0 i

/-- The empty collection has its empty retained contraction. -/
def emptyDisksContraction : Contraction emptyDisks where
  hOE := 0
  hEO := 0
  deg_hOE := fun i => Fin.elim0 i
  deg_hEO := fun i => Fin.elim0 i
  htpy_E := by ext i; exact Fin.elim0 i
  htpy_O := by ext i; exact Fin.elim0 i

/-- An empty determinant is one. -/
theorem torsion_emptyDisks : torsion emptyDisks (Equiv.refl _) = 1 := by
  rw [← tau_eq_torsion emptyDisks emptyDisksContraction]
  simp [tau]

/-- Cancel the nonzero retained determinant factors in the scalar balance equation. -/
theorem cancelDeterminantFactor {K : Type*} [Field K] {p e s t v w : K}
    (hp : p ≠ 0) (hs : s ≠ 0) (hb : w * t = p * (v * s)) (hf : t = p * e * s) :
    v = e * w := by
  have hc : (p * s) * v = (p * s) * (e * w) := by
    rw [hf] at hb
    linear_combination -hb
  exact mul_left_cancel₀ (mul_ne_zero hp hs) hc

section Stable

variable {Es Os Et Ot : Type*} [Fintype Es] [Fintype Os] [Fintype Et] [Fintype Ot]
  [DecidableEq Es] [DecidableEq Os] [DecidableEq Et] [DecidableEq Ot]

/-- The residual same-source and determinant-basis comparison.  The two complexes are fixed
augmented complexes of actual cycles and actual functionals.  Only retained contractible integral
summands and integral changes of their bases are supplied.  The last field fixes their multiplier
to the already recorded basis unit, rather than assuming a coordinate identity.

Manuscript: lines 4183–4194, 5509–5516, and 5605–5617. -/
structure StableBasisComparison (Cs : BasedCx (FractionRing OO) Es Os)
    (Ct : BasedCx (FractionRing OO) Et Ot) (σs : Es ≃ Os) (σt : Et ≃ Ot) (ε : Lambdaˣ) where
  ns : ℕ
  nt : ℕ
  disksS : BasedCx Lambda (Fin ns) (Fin ns)
  disksT : BasedCx Lambda (Fin nt) (Fin nt)
  contrS : Contraction disksS
  contrT : Contraction disksT
  orientS : Fin ns ≃ Fin ns
  orientT : Fin nt ≃ Fin nt
  eE : (Es ⊕ Fin ns) ≃ (Et ⊕ Fin nt)
  eO : (Os ⊕ Fin ns) ≃ (Ot ⊕ Fin nt)
  bases : IntegralBasisChange
    ((Cs.sum (basedMap disksS (algebraMap Lambda (FractionRing OO)))).reindex eE eO)
  hcomplex :
    (((Cs.sum (basedMap disksS (algebraMap Lambda (FractionRing OO)))).reindex eE eO).rebase
      bases.toField) = Ct.sum (basedMap disksT (algebraMap Lambda (FractionRing OO)))
  horient : eE.symm.trans ((σs.sumCongr orientS).trans eO) = σt.sumCongr orientT
  hfactor : bases.factor * (ε : Lambda) * torsion disksS orientS = torsion disksT orientT

namespace StableBasisComparison

variable {Cs : BasedCx (FractionRing OO) Es Os} {Ct : BasedCx (FractionRing OO) Et Ot}
  {σs : Es ≃ Os} {σt : Et ≃ Ot} {ε : Lambdaˣ}

/-- The oriented source complex, including its retained unit disks, has the source torsion
multiplied by the torsion of those disks. -/
theorem source_torsion (B : StableBasisComparison Cs Ct σs σt ε) :
    torsion ((Cs.sum (basedMap B.disksS (algebraMap Lambda (FractionRing OO)))).reindex B.eE B.eO)
      (σt.sumCongr B.orientT) =
    torsion Cs σs * algebraMap Lambda (FractionRing OO) (torsion B.disksS B.orientS) := by
  let φ : Lambda →+* FractionRing OO := algebraMap Lambda (FractionRing OO)
  have hsSum : torsion (Cs.sum (basedMap B.disksS φ)) (σs.sumCongr B.orientS) =
      torsion Cs σs * φ (torsion B.disksS B.orientS) :=
    (torsion_sum_all Cs (basedMap B.disksS φ) (contractionMap φ B.contrS)
      σs B.orientS).trans
      (congrArg (fun y => torsion Cs σs * y)
        (torsion_basedMap_of_contraction B.disksS φ B.contrS B.orientS))
  calc
    _ = torsion ((Cs.sum (basedMap B.disksS φ)).reindex B.eE B.eO)
        (B.eE.symm.trans ((σs.sumCongr B.orientS).trans B.eO)) :=
      congrArg (fun σ => torsion ((Cs.sum (basedMap B.disksS φ)).reindex B.eE B.eO) σ)
        B.horient.symm
    _ = torsion (Cs.sum (basedMap B.disksS φ)) (σs.sumCongr B.orientS) :=
      torsion_reindex' (Cs.sum (basedMap B.disksS φ)) (σs.sumCongr B.orientS) B.eE B.eO
    _ = _ := hsSum

omit [DecidableEq Es] [DecidableEq Os] in
/-- The corresponding torsion identity for the fixed target and its retained unit disks. -/
theorem target_torsion (B : StableBasisComparison Cs Ct σs σt ε) :
    torsion (Ct.sum (basedMap B.disksT (algebraMap Lambda (FractionRing OO))))
      (σt.sumCongr B.orientT) =
    torsion Ct σt * algebraMap Lambda (FractionRing OO) (torsion B.disksT B.orientT) :=
  (torsion_sum_all Ct (basedMap B.disksT (algebraMap Lambda (FractionRing OO)))
    (contractionMap (algebraMap Lambda (FractionRing OO)) B.contrT) σt B.orientT).trans
    (congrArg (fun y => torsion Ct σt * y)
      (torsion_basedMap_of_contraction B.disksT (algebraMap Lambda (FractionRing OO))
        B.contrT B.orientT))

/-- The scalar torsion balance read from the retained integral basis comparison. -/
theorem basis_torsion_balance (B : StableBasisComparison Cs Ct σs σt ε) :
    torsion Ct σt * algebraMap Lambda (FractionRing OO) (torsion B.disksT B.orientT) =
      algebraMap Lambda (FractionRing OO) B.bases.factor *
        (torsion Cs σs * algebraMap Lambda (FractionRing OO) (torsion B.disksS B.orientS)) := by
  let : IsDomain (FractionRing OO) := IsDomain.mk
  let φ : Lambda →+* FractionRing OO := algebraMap Lambda (FractionRing OO)
  have h := torsion_rebase_all
    ((Cs.sum (basedMap B.disksS φ)).reindex B.eE B.eO) B.bases.toField
    (σt.sumCongr B.orientT)
  calc
    _ = torsion (Ct.sum (basedMap B.disksT φ)) (σt.sumCongr B.orientT) := B.target_torsion.symm
    _ = torsion (((Cs.sum (basedMap B.disksS φ)).reindex B.eE B.eO).rebase B.bases.toField)
        (σt.sumCongr B.orientT) :=
      congrArg (fun X => torsion X (σt.sumCongr B.orientT)) B.hcomplex.symm
    _ = B.bases.toField.Po.det *
        torsion ((Cs.sum (basedMap B.disksS φ)).reindex B.eE B.eO)
          (σt.sumCongr B.orientT) * B.bases.toField.Qe.det := h
    _ = B.bases.toField.Po.det *
        (torsion Cs σs * φ (torsion B.disksS B.orientS)) * B.bases.toField.Qe.det :=
      congrArg (fun y => B.bases.toField.Po.det * y * B.bases.toField.Qe.det) B.source_torsion
    _ = (B.bases.toField.Po.det * B.bases.toField.Qe.det) *
        (torsion Cs σs * φ (torsion B.disksS B.orientS)) := by ring
    _ = _ := congrArg (fun p => p * (torsion Cs σs * φ (torsion B.disksS B.orientS)))
      B.bases.factor_toField

omit [DecidableEq Es] [DecidableEq Os] in
/-- The integral determinant-unit relation, carried to the scalar fraction field. -/
theorem factor_balance (B : StableBasisComparison Cs Ct σs σt ε) :
    algebraMap Lambda (FractionRing OO) (torsion B.disksT B.orientT) =
      algebraMap Lambda (FractionRing OO) B.bases.factor *
        algebraMap Lambda (FractionRing OO) (ε : Lambda) *
          algebraMap Lambda (FractionRing OO) (torsion B.disksS B.orientS) := by
  let φ : Lambda →+* FractionRing OO := algebraMap Lambda (FractionRing OO)
  exact (congrArg φ B.hfactor).symm.trans
    ((map_mul φ (B.bases.factor * (ε : Lambda)) (torsion B.disksS B.orientS)).trans
      (congrArg (fun p => p * φ (torsion B.disksS B.orientS))
        (map_mul φ B.bases.factor (ε : Lambda))))

/-- The comparison gives the exact determinant coordinate, including zero actual classes. -/
theorem torsion_eq (B : StableBasisComparison Cs Ct σs σt ε) : torsion Cs σs =
    algebraMap Lambda (FractionRing OO) (ε : Lambda) * torsion Ct σt := by
  let φ : Lambda →+* FractionRing OO := algebraMap Lambda (FractionRing OO)
  have hu : IsUnit (torsion B.disksS B.orientS) := by
    rw [← tau_eq_torsion B.disksS B.contrS]
    exact isUnit_tau B.disksS B.contrS B.orientS
  exact cancelDeterminantFactor
    (p := φ B.bases.factor) (e := φ (ε : Lambda))
    (s := φ (torsion B.disksS B.orientS)) (t := φ (torsion B.disksT B.orientT))
    (v := torsion Cs σs) (w := torsion Ct σt)
    (B.bases.factor_isUnit.map φ).ne_zero (hu.map φ).ne_zero
    B.basis_torsion_balance B.factor_balance

/-- Reflexive comparison uses the actual complex, identity bases and no unit disks. -/
def refl (C : BasedCx (FractionRing OO) Es Os) (σ : Es ≃ Os) :
    StableBasisComparison C C σ σ 1 where
  ns := 0
  nt := 0
  disksS := emptyDisks
  disksT := emptyDisks
  contrS := emptyDisksContraction
  contrT := emptyDisksContraction
  orientS := Equiv.refl _
  orientT := Equiv.refl _
  eE := Equiv.refl _
  eO := Equiv.refl _
  bases := IntegralBasisChange.identity _
  hcomplex := by
    rw [IntegralBasisChange.rebase_identity]
    apply BasedCx.ext'
    · rfl
    · rfl
    · ext i j; rfl
    · ext i j; rfl
  horient := by ext i; rfl
  hfactor := by
    simp [IntegralBasisChange.factor, IntegralBasisChange.identity, torsion_emptyDisks]

end StableBasisComparison

end Stable

/-- The class-row form of the integral identity matrix. -/
theorem oneLambdaRow {I : Type*} [DecidableEq I] (i j : I) :
    (1 : Matrix I I Lambda) i j = if j = i then 1 else 0 := by
  change (if i = j then 1 else 0) = if j = i then 1 else 0
  by_cases h : i = j
  · subst j
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

section Augmented

variable {Es Os Et Ot : Type*} [Fintype Es] [Fintype Os] [Fintype Et] [Fintype Ot]
  [DecidableEq Es] [DecidableEq Os] [DecidableEq Et] [DecidableEq Ot]

/-- A retained comparison preserving the two distinguished augmentation lines.  The class line
is fixed as a quotient in degree zero and the functional line as a submodule in degree three.
Consequently the actual class can change only by a boundary and the actual functional only by a
coboundary; neither can be replaced or rescaled to force the coordinate. -/
structure AugmentedBasisComparison (Cs : BasedCx (FractionRing OO) Es Os)
    (Ct : BasedCx (FractionRing OO) Et Ot) (σs : Es ≃ Os) (σt : Et ≃ Ot) (ε : Lambdaˣ)
    (classS : Es) (classT : Et) (functionalS : Os) (functionalT : Ot)
    extends StableBasisComparison Cs Ct σs σt ε where
  hclassIndex : eE (Sum.inl classS) = Sum.inl classT
  hfunctionalIndex : eO (Sum.inl functionalS) = Sum.inl functionalT
  hclassPe : ∀ j, bases.Pe (Sum.inl classT) j = if j = Sum.inl classT then 1 else 0
  hclassQe : ∀ j, bases.Qe (Sum.inl classT) j = if j = Sum.inl classT then 1 else 0
  hfunctionalPo : ∀ i, bases.Po i (Sum.inl functionalT) = if i = Sum.inl functionalT then 1 else 0
  hfunctionalQo : ∀ i, bases.Qo i (Sum.inl functionalT) = if i = Sum.inl functionalT then 1 else 0

/-- Reflexive comparison preserves the actual class and functional augmentation lines. -/
def AugmentedBasisComparison.refl (C : BasedCx (FractionRing OO) Es Os) (σ : Es ≃ Os)
    (classSlot : Es) (functionalSlot : Os) :
    AugmentedBasisComparison C C σ σ 1 classSlot classSlot functionalSlot functionalSlot where
  toStableBasisComparison := StableBasisComparison.refl C σ
  hclassIndex := rfl
  hfunctionalIndex := rfl
  hclassPe := fun j => oneLambdaRow (I := Es ⊕ Fin 0) (Sum.inl classSlot) j
  hclassQe := fun j => oneLambdaRow (I := Es ⊕ Fin 0) (Sum.inl classSlot) j
  hfunctionalPo := fun i => Matrix.one_apply (n := Os ⊕ Fin 0) (α := Lambda)
    (i := i) (j := Sum.inl functionalSlot)
  hfunctionalQo := fun i => Matrix.one_apply (n := Os ⊕ Fin 0) (α := Lambda)
    (i := i) (j := Sum.inl functionalSlot)

end Augmented

/-! ## The exact residual at a genuine retained source -/

open ZInQ.Contrib.OneProof.Ms2Retained (RetainedFamilySource IsFamCxUSource)
open ZInQ.Contrib.OneProof.MsRetarget (specLimit specCycle specRow specCycle_hz specRow_hlam specCoord)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (GenuineSelmerPackageE)

section Source

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
  {N : Type} [Fintype N] [DecidableEq N]

/-- The actual chain end, augmented by its retained cycle and closed functional, then carried
into the scalar fraction field. -/
def endBased (L : CommonCoordinateLimitSTE C D F x U hU) :
    BasedCx (FractionRing OO) ((Fin L.m0 ⊕ Unit) ⊕ cD2 L.m1 L.m2 L.ps.length)
      (cD1 L.m0 L.m1 L.ps.length ⊕ (Fin L.m2 ⊕ Unit)) :=
  basedMap (((fracChain L.c U).blockAt
    (fracChain_holds L.c hU L.f L.ps.length L.hs) L.ps.length le_rfl).toFour.aug
    ((fracChain L.c U).zP L.ps.length) ((fracChain L.c U).lP L.ps.length)
    ((fracChain L.c U).blockAt_cycle
      (fracChain_holds L.c hU L.f L.ps.length L.hs) L.ps.length le_rfl)
    ((fracChain L.c U).blockAt_closed
      (fracChain_holds L.c hU L.f L.ps.length L.hs) L.ps.length le_rfl)).toBased iotaO

/-- The retained block orientation of the actual end. -/
abbrev endOrientation (L : CommonCoordinateLimitSTE C D F x U hU) :=
  σBlock L.m0 (L.m1 + 4 * L.ps.length) L.m2

/-- The mapped augmented end computes precisely the existing retained end value. -/
theorem endBased_torsion (L : CommonCoordinateLimitSTE C D F x U hU) :
    iotaO (retainedEnd L) = -torsion (endBased L) (endOrientation L) := by
  unfold retainedEnd
  rw [fracChain_v_end_one L.c hU L.f L.ps.length L.hs]
  unfold ChainMat.vPrim kmCoord
  rw [map_neg]
  exact congrArg Neg.neg (torsion_basedMap_field
    (((fracChain L.c U).blockAt (fracChain_holds L.c hU L.f L.ps.length L.hs)
      L.ps.length le_rfl).toFour.aug ((fracChain L.c U).zP L.ps.length)
      ((fracChain L.c U).lP L.ps.length)
      ((fracChain L.c U).blockAt_cycle (fracChain_holds L.c hU L.f L.ps.length L.hs)
        L.ps.length le_rfl)
      ((fracChain L.c U).blockAt_closed (fracChain_holds L.c hU L.f L.ps.length L.hs)
        L.ps.length le_rfl)).toBased iotaO (endOrientation L)).symm

/-- The scalar specialization of the genuine retained source, augmented by its transported
actual cycle and closed functional. -/
def sourceBased (src : RetainedFamilySource F.b N) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (x : Addr F.b) :
    BasedCx (FractionRing OO)
      ((Fin src.m0 ⊕ Unit) ⊕ ((Fin src.m1 ⊕ Unit ⊕ Fin src.m2) ⊕ N))
      (((Fin src.m0 ⊕ Unit ⊕ Fin src.m1) ⊕ N) ⊕ (Fin src.m2 ⊕ Unit)) :=
  ((specLimit src.models U hU x).toFour.aug (specCycle src.models U hU x)
    (specRow src.models U hU x) (specCycle_hz src.models U hU x)
    (specRow_hlam src.models U hU x)).toBased

/-- The original full-condition determinant orientation of the genuine retained source. -/
abbrev sourceOrientation (src : RetainedFamilySource F.b N) :=
  σFull src.m0 src.m1 src.m2 N

/-- The manuscript residual is a same-cochain and original-basis comparison of the two fixed
augmented complexes.  It contains no scalar-coordinate field or coordinate-identity hypothesis. -/
def SourceBasisIdentification (src : RetainedFamilySource F.b N)
    (L : CommonCoordinateLimitSTE C D F x U hU) : Type :=
  AugmentedBasisComparison (sourceBased src U hU x) (endBased L) (sourceOrientation src)
    (endOrientation L) (retainedUnit L) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ()))
    (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ()))

/-- The residual comparison identifies the genuine scalar determinant coordinate. -/
theorem specCoord_of_sourceBasis (src : RetainedFamilySource F.b N)
    (L : CommonCoordinateLimitSTE C D F x U hU) (B : SourceBasisIdentification src L) :
    specCoord src.models U hU x = iotaO (normalizedEnd L) := by
  have hi : ∀ a : Lambda, iotaO (lamToF a) = algebraMap Lambda (FractionRing OO) a := by
    intro a
    rw [iotaO_algebraMap]
    exact (IsScalarTower.algebraMap_apply Lambda OO (FractionRing OO) a).symm
  calc
    _ = -torsion (sourceBased src U hU x) (sourceOrientation src) := rfl
    _ = algebraMap Lambda (FractionRing OO) (retainedUnit L : Lambda) *
        (-torsion (endBased L) (endOrientation L)) := by
      rw [B.toStableBasisComparison.torsion_eq]
      ring
    _ = iotaO (normalizedEnd L) := by
      rw [← endBased_torsion L]
      unfold normalizedEnd
      rw [map_mul, hi]

/-- Non-vacuity of the basis-comparison datum at an actual no-chain end: the complex, class and
functional are retained unchanged.  This does not choose an unrelated zero coordinate. -/
theorem noChain_basis_nonvacuity (L : CommonCoordinateLimitSTE C D F x U hU)
    (h0 : unusedAt F x = ∅) :
    Nonempty (AugmentedBasisComparison (endBased L) (endBased L) (endOrientation L)
      (endOrientation L) (retainedUnit L) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ()))
      (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ()))) := by
  rw [(retainedUnit_spec L).1 (ps_nil_of_noUnused L h0)]
  exact ⟨AugmentedBasisComparison.refl (endBased L) (endOrientation L)
    (Sum.inl (Sum.inr ())) (Sum.inr (Sum.inr ()))⟩

/-- In particular, the empty family requires no step and admits the reflexive comparison of its
actual retained end, not a fabricated coordinate. -/
theorem emptyFamily_basis_nonvacuity {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
    {x : Addr ZInQ.Contrib.OneProof.Ms4Address.emptyFamily.b}
    (L : CommonCoordinateLimitSTE C D ZInQ.Contrib.OneProof.Ms4Address.emptyFamily x U hU) :
    Nonempty (AugmentedBasisComparison (endBased L) (endBased L) (endOrientation L)
      (endOrientation L) (retainedUnit L) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ()))
      (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ()))) :=
  noChain_basis_nonvacuity L (ZInQ.Contrib.OneProof.Ms4Address.unusedAt_emptyFamily x)

end Source

section PackageLeaf

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} (pkg : GenuineSelmerPackageE W)
  {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F)
  {N : Type} [Fintype N] [DecidableEq N]
  (src : RetainedFamilySource F.b N) (Δ : MonoidAlgebra OO (ZInQ.Manuscript.RC.Determinant.SignGroup F.b))

/-- The remaining manuscript leaf, only at admissible curve indices, a nonzero genus partner,
and a source of genuine family complexes.  No guard excludes the empty family.  The supplied
objects must compare the actual augmented source with the package's actual retained end in the
original determinant bases (lines 4183–4194, 5509–5516, 5605–5617). -/
def SourceBasisLeaf : Prop :=
  Adm ℓ → W.toRCData.hstar ≠ 0 →
    IsFamCxUSource (C := pkg.C) (D := W.toRCData) src →
      ∀ x : Addr F.b, evK (sgnChar x) Δ ≠ 0 →
        Nonempty (SourceBasisIdentification src (((pkg.fam Co Ce F hF).addr x).toLimitSTE))

/-- The excluded zero curve index imposes no impossible source-comparison obligation. -/
theorem sourceBasisLeaf_at_zero {W : WData 0} [(Ecurve 0).IsElliptic]
    (pkg : GenuineSelmerPackageE W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) {N : Type} [Fintype N] [DecidableEq N]
    (src : RetainedFamilySource F.b N)
    (Δ : MonoidAlgebra OO (ZInQ.Manuscript.RC.Determinant.SignGroup F.b)) :
    SourceBasisLeaf pkg hF src Δ := by
  intro hadm
  exact False.elim ((Nat.lt_irrefl 0) hadm.1)

/-- A zero genus partner imposes no impossible source-comparison obligation. -/
theorem sourceBasisLeaf_at_hstar_zero (h0 : W.toRCData.hstar = 0) :
    SourceBasisLeaf pkg hF src Δ := by
  intro _ hh
  exact False.elim (hh h0)

/-- Adapter into the precise clearing gap.  The expansion, correction evaluation and determinant
algebra are proved; the only supplied result is the same-source and original-basis residual. -/
theorem gapCoordinate_of_sourceBasisLeaf (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (hX : IsFamCxUSource (C := pkg.C) (D := W.toRCData) src)
    (hB : SourceBasisLeaf pkg hF src Δ) :
    Ms3Gap_coordinate W.toRCData F (etaOf F (vqG ℓ F)) Δ
      (specCoord src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU) := by
  intro e g hrep x hx
  obtain ⟨B⟩ := hB hadm hh hX x hx
  have hc := specCoord_of_sourceBasis src (((pkg.fam Co Ce F hF).addr x).toLimitSTE) B
  rw [hc]
  exact represented_eq_eta_normalizedEnd (((pkg.fam Co Ce F hF).addr x).toLimitSTE) hrep

end PackageLeaf

end ZInQ.Contrib.OneProof.Ms7E3.Coordinate

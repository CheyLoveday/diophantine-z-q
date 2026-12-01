import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Coords

/-!
# The global system on the constituents of one actual form

Lane N4-EVEN. For a basis index `x` of level `L` and character `ψ` (PROVED):

* `forget_level_dvd`: the level of its datum divides `L`;
* `gConst_level`: the level primes of a constituent are those of `2 · level`;
* `gConst_χ_forget`: at a prime `r ∤ L` the nebentypus value of the constituent is `σ(ψ(r))`;
* `fourier_of_formData`: the constituent sum of the coordinates of a form is `σ` of its
  coefficients.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.Even

open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Contrib.G9.PkgI4 (CF coeff)
open HeckeRing.GL2

theorem forget_level_dvd {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (x : ALLIndex N χ ⊕ EisKey N χ) : (GDatum.forget x).level ∣ N := by
  rcases x with i | i | t
  · change i.M * i.d ∣ N
    have h1 := Nat.mul_dvd_mul_left i.M i.hd
    rwa [Nat.mul_div_cancel' i.hM] at h1
  · exact i.hdiv
  · exact t.2.2.1

variable {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F} (R : CoeffRealization V)
variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} (T : TypeData L ε)
variable (h : ModularGaloisLeaves)

theorem gConst_level : ∀ k : GDatum, (gConst R T h k).level = (2 * k.level).primeFactors
  | .inl k => by
      change (exists_cuspConstituent R T h k).choose.level = _
      rw [(exists_cuspConstituent R T h k).choose_spec.2.2.1]
      simp [GDatum.level, mul_assoc]
  | .inr (.inl e) => by
      change (2 * e.t * e.u * e.v).primeFactors = (2 * (e.t * e.u * e.v)).primeFactors
      simp [mul_assoc]
  | .inr (.inr t) => rfl

theorem charK_unit {u : ℕ} (χ : DirichletCharacter ℂ u) (a : ZMod u) :
    charK R χ a = R.σ ⟨χ a, char_mem_QbarC χ a⟩ := rfl

/-- **The nebentypus of the constituent of a basis index** (PROVED). -/
theorem gConst_χ_forget {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (x : ALLIndex N χ ⊕ EisKey N χ) {r : ℕ} (hr : r.Prime) (hrN : r.Coprime N) :
    (gConst R T h (GDatum.forget x)).χ r = R.σ ⟨χ (r : ZMod N), char_mem_QbarC χ _⟩ := by
  set u := ZMod.unitOfCoprime r hrN with hu
  have hu' : ((u : (ZMod N)ˣ) : ZMod N) = (r : ZMod N) := ZMod.coe_unitOfCoprime r hrN
  rcases x with i | i | t
  · change (exists_cuspConstituent R T h _).choose.χ r = _
    rw [(exists_cuspConstituent R T h _).choose_spec.2.1 r hr]
    congr 2
    change (MulChar.ofUnitHom i.f.χ) (r : ZMod i.M) = χ (r : ZMod N)
    have hc : ((ZMod.unitsMap i.hM u : (ZMod i.M)ˣ) : ZMod i.M) = (r : ZMod i.M) := by
      rw [ZMod.unitsMap_def]
      change ZMod.castHom i.hM (ZMod i.M) (u : ZMod N) = _
      rw [hu', map_natCast]
    rw [← hc, MulChar.ofUnitHom_coe, i.induces u, hu']
  · change charN R i.ψ r * charN R i.φ r = _
    have hχ := congrArg (fun φ : DirichletCharacter ℂ N => φ (u : ZMod N)) i.char
    simp only [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd] at hχ
    rw [hu', ZMod.cast_natCast i.hu, ZMod.cast_natCast i.hv] at hχ
    rw [charN, charN, charK_unit, charK_unit, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [IntermediateField.coe_mul]
    exact hχ
  · change (1 : R.K) * 1 = _
    have h1 : χ (r : ZMod N) = 1 := by rw [t.2.2.2, ← hu', MulChar.one_apply_coe]
    have e : (⟨χ (r : ZMod N), char_mem_QbarC χ _⟩ : QbarC) = 1 := Subtype.ext h1
    rw [e, map_one, one_mul]

/-- **The constituent sum of the coordinates of a form** (PROVED). -/
theorem fourier_of_formData {P : Finset ℕ} {b : ℕ → ℂ}
    {hb : ∀ n, ThetaCoeff.timesTheta b n ∈ QbarC} {Q : ∀ N : ℕ, DirichletCharacter ℂ (4 * N) → Prop}
    (fd : FormData h T P b hb Q) (s : Finset GDatum) (hs : fd.c.support ⊆ s) {n : ℕ}
    (hn : n ≠ 0) :
    MsEvenModel.fourier (eigenSystem R T h).e s (fun k => R.σ (fd.c k)) n =
      R.σ ⟨ThetaCoeff.timesTheta b n, hb n⟩ := by
  change ∑ k ∈ s, R.σ (fd.c k) * (gConst R T h k).e n = _
  rw [← fd.hc ⟨n, hn⟩, Finsupp.sum_of_support_subset fd.c hs
    (fun k a => a * seqQ (hnf h) k ⟨n, hn⟩) (fun _ _ => zero_mul _), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gConst_e, map_mul]
  rfl

end ZInQ.Manuscript.RC.Ms2Constituents.Even

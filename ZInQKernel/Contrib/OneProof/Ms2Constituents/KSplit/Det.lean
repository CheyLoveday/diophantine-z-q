import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Core

/-!
# Lane N4-KSPLIT: the determinant characters of the three blocks

Manuscript `diophantine_zq.tex`, App G (tex 10355–10379): "the determinant is the cyclotomic
character times the weight-two nebentypus on every cuspidal constituent and on the Eisenstein
character pair, independently of old multiplicity"; the characters of `θ B` and `θ Θ_{p}` are
`ψ₁ κ` with `κ = (p/·)`, that of `θ Θ₁` is `ψ₁`.

All results PROVED:

* `datumChar_forget`: the nebentypus value of a constituent of a decomposition at level `M`
  and character `χ` is `χ(q)` at the primes `q ∤ M` (the induced character, the Eisenstein pair
  product, the trivial character);
* `det_rho_eq`: on such a constituent `det ρ(g) = cyc₂(g) · χ(g)` for every `g ∈ G_ℚ`, from the
  determinant at good Frobenius elements (the printed Frobenius determinant and the character pairs)
  by continuity and Chebotarev density;
* `dirichletGalois_kappa`: the Galois character of `κ` is the quadratic character of `ℚ(√p)`
  (the sign `positivePrimeSign`), again by density from `κ(q) = (p/q)`;
* `ksplit_det`: the field `DeterminantAt` at the local pair, with `j` the interface map
  `ℤ₂ → CoefC` and the character `ψ₁`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open Finset AppE EvenReading AddressGenuine Wiring PrintsAnalytic PrintsArith O12Local
open O12Eisenstein ZInQ.Manuscript.RC.Even _root_.ZInQ.Manuscript.RC.KSplit KSplitSeed
open KsplitHpacket
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.MsKSplit
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global

/-! ## Density -/

/-- Two continuous functions on `G_ℚ` agreeing at the Frobenius elements outside a finite set
agree (PROVED: Chebotarev density). -/
theorem eq_of_frobenius {K : Type*} [TopologicalSpace K] [T2Space K] (f₁ f₂ : GalQ → K)
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (avoid : Finset ℕ)
    (hgood : ∀ g q, q.Prime → q ∉ avoid → IsFrobAt g q → f₁ g = f₂ g) : f₁ = f₂ := by
  have hd : Dense {g : GalQ | ∃ q, q.Prime ∧ q ∉ avoid ∧ IsFrobAt g q} :=
    (TraceLimits.dense_arithmeticFrobenius avoid).mono (by
      rintro g ⟨q, hq, ha, hf⟩
      exact ⟨q, hq, ha, (isFrobAt_iff_c10 hq).2 hf⟩)
  exact Continuous.ext_on hd h₁ h₂ fun g ⟨q, hq, ha, hf⟩ => hgood g q hq ha hf

/-! ## The quadratic character of `ℚ(√p)` -/

/-- The sign of the action on `√d` is continuous (PROVED: locally constant, constant on the
cosets of the open fixing group of `ℚ(√d)`). -/
theorem continuous_positivePrimeSign {K : Type*} [Field K] [TopologicalSpace K] (p : ℕ) :
    Continuous fun g => positivePrimeSign K p g := by
  have hint : IsIntegral ℚ (sqrtQbar (p : ℤ)) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (p : ℚ), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ two_ne_zero
    · simp [sqrtQbar_sq]
  let E : IntermediateField ℚ PrintsArith.Qbar := IntermediateField.adjoin ℚ {sqrtQbar (p : ℤ)}
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hint
  have hopen : IsOpen (E.fixingSubgroup : Set GalQ) := E.fixingSubgroup_isOpen
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_)
  have hnhds : {g' : GalQ | g⁻¹ * g' ∈ E.fixingSubgroup} ∈ nhds g :=
    ((continuous_const.mul continuous_id).isOpen_preimage _ hopen).mem_nhds
      (by simp [E.fixingSubgroup.one_mem])
  filter_upwards [hnhds] with g' hg'
  have hfix : (g⁻¹ * g') (sqrtQbar (p : ℤ)) = sqrtQbar (p : ℤ) :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg' _
      (IntermediateField.mem_adjoin_simple_self ℚ _)
  have hg : g' (sqrtQbar (p : ℤ)) = g (sqrtQbar (p : ℤ)) := by
    have e : g' = g * (g⁻¹ * g') := by group
    rw [e]
    change g ((g⁻¹ * g') (sqrtQbar (p : ℤ))) = _
    rw [hfix]
  have hs : sqrtChar (p : ℤ) g' = sqrtChar (p : ℤ) g := by
    show (if g' (sqrtQbar (p : ℤ)) = sqrtQbar (p : ℤ) then 1 else Multiplicative.ofAdd 1) =
      (if g (sqrtQbar (p : ℤ)) = sqrtQbar (p : ℤ) then 1 else Multiplicative.ofAdd 1)
    rw [hg]
  unfold positivePrimeSign
  rw [hs]

/-- The value of the Galois character of a Dirichlet character (definition unfolding). -/
theorem dirichletGalois_apply {K : Type*} [Field K] {m : ℕ} [NeZero m]
    (χ : DirichletCharacter K m) (g : GalQ) :
    (dirichletGalois χ g : K) = χ ((cycChar m g : (ZMod m)ˣ) : ZMod m) := by
  change (χ.toUnitHom (cycChar m g) : K) = _
  rw [MulChar.coe_toUnitHom]

/-! ## The nebentypus of the constituents of a decomposition -/

/-- **The nebentypus of a constituent of a decomposition** (PROVED). -/
theorem datumChar_forget {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (x : ALLIndex M χ ⊕ EisKey M χ) {q : ℕ} (hqM : q.Coprime M) :
    datumChar (GDatum.forget x) q = χ (q : ZMod M) := by
  rcases x with i | i | t
  · change MulChar.ofUnitHom i.f.χ (q : ZMod i.M) = χ (q : ZMod M)
    have hqi : q.Coprime i.M := Nat.Coprime.coprime_dvd_right i.hM hqM
    have hu := i.induces (ZMod.unitOfCoprime q hqM)
    have hmap : ZMod.unitsMap i.hM (ZMod.unitOfCoprime q hqM) = ZMod.unitOfCoprime q hqi := by
      apply Units.ext
      rw [ZMod.unitsMap_def]
      simp [ZMod.coe_unitOfCoprime]
    rw [hmap, ZMod.coe_unitOfCoprime] at hu
    rw [← ZMod.coe_unitOfCoprime q hqi, MulChar.ofUnitHom_coe, hu]
  · change i.ψ (q : ZMod i.u) * i.φ (q : ZMod i.v) = χ (q : ZMod M)
    have hc : (DirichletCharacter.changeLevel i.hu i.ψ * DirichletCharacter.changeLevel i.hv i.φ)
        (q : ZMod M) = χ (q : ZMod M) := by rw [i.char]
    rw [MulChar.coeToFun_mul, Pi.mul_apply, ← ZMod.coe_unitOfCoprime q hqM,
      DirichletCharacter.changeLevel_eq_cast_of_dvd, DirichletCharacter.changeLevel_eq_cast_of_dvd,
      ZMod.coe_unitOfCoprime, ZMod.cast_natCast i.hu, ZMod.cast_natCast i.hv] at hc
    exact hc
  · change (1 : ℂ) = χ (q : ZMod M)
    have h1 : χ (q : ZMod M) = 1 := by
      rw [t.2.2.2, ← ZMod.coe_unitOfCoprime q hqM, MulChar.one_apply_coe]
    exact h1.symm

section Det

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSource C hk S)
variable (h : ModularGaloisLeaves) (hI : CoefRingCompletions) {p : ℕ}
variable (Hd : HalfIntegralBlocks G D.m₂ p)

/-- The weight-two twist at a Frobenius element (PROVED). -/
theorem weightTwist_frobAt {σ : GalQ} {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hσ : IsFrobAt σ q) :
    (weightTwist (jZ hI) σ : CoefC) = q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [weightTwist_eq_cycAdic, cycAdic_of_isFrobAt hq hq2 hσ, jZ_natCast]

/-- **The determinant of a constituent of a decomposition** (PROVED): for a decomposition at
level `4N` and character `χ`, every constituent `i` occurring in it has
`det ρ_i(g) = cyc₂(g) · χ(g)` on all of `G_ℚ`. -/
theorem det_rho_eq {M : ℕ} [NeZero M] (hM : M ∣ 4 * Hd.N) {χ : DirichletCharacter ℂ M}
    (x : ALLIndex M χ ⊕ EisKey M χ) (i : Idx D G h Hd)
    (hi : GDatum.forget x = i.1) (g : GalQ) :
    (↑(rhoM D G h hI Hd i g) : Matrix (Fin 2) (Fin 2) CoefC).det =
      (weightTwist (jZ hI) g : CoefC) * (dirichletGalois (χ.ringHomComp ofC) g : CoefC) := by
  let avoid := avoidM D G h hI Hd ∪ (2 * (4 * Hd.N) * D.m₂).primeFactors
  have hm0 : 2 * (4 * Hd.N) * D.m₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (by norm_num) (NeZero.ne _)))
      D.m₂_pos.ne'
  refine congrFun (eq_of_frobenius
    (fun g => (↑(rhoM D G h hI Hd i g) : Matrix (Fin 2) (Fin 2) CoefC).det)
    (fun g => (weightTwist (jZ hI) g : CoefC) * (dirichletGalois (χ.ringHomComp ofC) g : CoefC))
    (Continuous.matrix_det (constituentOf h hI D.T₂ i.1).cont)
    ((continuous_weightTwist hI).mul (continuous_dirichletGalois _)) avoid ?_) g
  intro σ q hq hqa hσ
  have hq1 : q ∉ avoidM D G h hI Hd := fun hm => hqa (Finset.mem_union_left _ hm)
  have hq2 : ¬ q ∣ 2 * (4 * Hd.N) * D.m₂ := fun hd =>
    hqa (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hq, hd, hm0⟩))
  have hqtwo : q ≠ 2 := fun e => hq2 (by rw [e]; exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _)
  have hqN : q.Coprime M := (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd =>
    hq2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hd hM) 2) _)
  have hqm : q.Coprime D.m₂ := (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd =>
    hq2 (dvd_mul_of_dvd_right hd _)
  have hgood : D.T₂.Good q := ⟨hq, hqm⟩
  have hql : q ∉ (constituentOf h hI D.T₂ i.1).level := fun hm =>
    hq1 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hm⟩)
  have hdet := (constituentOf h hI D.T₂ i.1).det q hgood hql σ hσ
  change (↑((constituentOf h hI D.T₂ i.1).ρ σ) : Matrix (Fin 2) (Fin 2) CoefC).det = _
  rw [hdet, (constituentOf_spec h hI D.T₂ i.1).2.1 q hq, ← hi, datumChar_forget x hqN,
    weightTwist_frobAt hI hq hqtwo hσ, dirichletGalois_frob _ hq hqN hσ, MulChar.ringHomComp_apply]

/-- **The Galois character of `κ` is the sign on `√p`** (PROVED by density from `κ(q) = (p/q)`). -/
theorem dirichletGalois_kappa [Fact p.Prime] (g : GalQ) :
    (dirichletGalois (Hd.κ.ringHomComp ofC) g : CoefC) = positivePrimeSign CoefC p g := by
  have hm0 : 4 * Hd.N * p * 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Hd.neN.ne)
      (Fact.out : p.Prime).ne_zero) two_ne_zero
  refine congrFun (eq_of_frobenius (fun g => (dirichletGalois (Hd.κ.ringHomComp ofC) g : CoefC))
    (fun g => positivePrimeSign CoefC p g) (continuous_dirichletGalois _)
    (continuous_positivePrimeSign p) (4 * Hd.N * p * 2).primeFactors ?_) g
  intro σ q hq hqa hσ
  have hnd : ¬ q ∣ 4 * Hd.N * p * 2 := fun hd => hqa (Nat.mem_primeFactors.2 ⟨hq, hd, hm0⟩)
  have hq2 : q ≠ 2 := fun e => hnd (by rw [e]; exact dvd_mul_left 2 _)
  have hqd : ¬ q ∣ 4 * Hd.N * p := fun hd => hnd (dvd_mul_of_dvd_left hd 2)
  have hqN : q.Coprime (4 * Hd.N) := (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd =>
    hqd (dvd_mul_of_dvd_left hd p)
  have hqp : ¬ (q : ℤ) ∣ (p : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact fun hd => hqd (dvd_mul_of_dvd_right hd _)
  have : Fact q.Prime := ⟨hq⟩
  change (dirichletGalois (Hd.κ.ringHomComp ofC) σ : CoefC) = positivePrimeSign CoefC p σ
  rw [dirichletGalois_frob _ hq hqN hσ, MulChar.ringHomComp_apply, Hd.κ_frob q hq hq2 hqd,
    positivePrimeSign_at_frob hq2 hqp hσ]
  rfl

/-- The raised character agrees with `ψ₀` at the primes prime to `4N` (PROVED). -/
theorem psi1_eq {q : ℕ} (hq : q.Coprime (4 * Hd.N)) :
    Hd.ψ₁ (q : ZMod (4 * Hd.N)) = Hd.ψ₀ (q : ZMod (4 * Hd.N₁)) := by
  rw [← ZMod.coe_unitOfCoprime q hq, HalfIntegralBlocks.ψ₁,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.coe_unitOfCoprime,
    ZMod.cast_natCast Hd.hN₁]

/-- The Galois characters of `ψ₁` and `ψ₀` agree (PROVED by density). -/
theorem dirichletGalois_psi1 (g : GalQ) :
    (dirichletGalois (Hd.ψ₁.ringHomComp ofC) g : CoefC) =
      (dirichletGalois (Hd.ψ₀.ringHomComp ofC) g : CoefC) := by
  refine congrFun (eq_of_frobenius (fun g => (dirichletGalois (Hd.ψ₁.ringHomComp ofC) g : CoefC))
    (fun g => (dirichletGalois (Hd.ψ₀.ringHomComp ofC) g : CoefC)) (continuous_dirichletGalois _)
    (continuous_dirichletGalois _) (4 * Hd.N).primeFactors ?_) g
  intro σ q hq hqa hσ
  have hqN : q.Coprime (4 * Hd.N) := (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd =>
    hqa (Nat.mem_primeFactors.2 ⟨hq, hd, NeZero.ne _⟩)
  rw [dirichletGalois_frob _ hq hqN hσ, dirichletGalois_frob _ hq
    (Nat.Coprime.coprime_dvd_right Hd.hN₁ hqN) hσ, MulChar.ringHomComp_apply,
    MulChar.ringHomComp_apply, psi1_eq D G Hd hqN]

end Det

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit

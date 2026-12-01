import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Gaps
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.GlobalIndep
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Cyclotomic

/-!
# Lane N4-KSPLIT: the eigen-constituents of the global data, with coefficients in `CoefC`

Manuscript `diophantine_zq.tex`, App F (tex 9647–9654, 9762–9797): the constituents of the
weight-two blocks are the degenerate newforms, with the representations `ρ_{f,λ}` of the printed
theorem (Carayol 1986, Théorème A, the joint leaf of `ModularGaloisLeaves`), and the Eisenstein
character pairs `ψ ⊕ φ·cyc`.

For every global datum `k : Global.GDatum` (a degenerate newform, an Eisenstein series
`E_2^{ψ,φ,t}`, or `E_2 − t E_2(t·)`), `exists_constituent` (PROVED from the leaves and the
completions at the coefficient place `CoefRingCompletions`, PROVED as `coefRingCompletions`) gives a constituent over `CoefC` whose expansion is the
coefficient sequence of `k`, whose nebentypus values at primes are those of `k`, and whose level
primes divide `2 · level k`:

* newforms: `BridgeA.exists_constituent_with_line` (the joint Carayol leaf), with the place and
  the continuous map `φ : K_{f,λ} → CoefC` of the interface condition;
* `E_2^{ψ,φ,t}`: `BridgeA.eisensteinConstituent` with `α = ψ` and `β = φ · cyc₂` (the `2`-adic
  cyclotomic character, mapped to `CoefC` by the interface map `ℚ₂ → CoefC`);
* `E_2 − t E_2(t ·)`: the same combination of the constituents of `σ` and `σ(·/t)`, which share
  the representation `1 ⊕ cyc₂`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Manuscript.RC.O12Eisenstein
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Contrib.G9.PkgI4 (CF coeff)
open HeckeRing.GL2 NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

/-! ## Continuity of the Galois characters of Dirichlet characters -/

/-- The finite cyclotomic character is constant on the cosets of the fixing group of `ℚ(ζ_m)`
(PROVED). -/
theorem cycChar_mul_fix {m : ℕ} [NeZero m] {ζ : Qbar} (hζ : IsPrimitiveRoot ζ m) (g h : GalQ)
    (hh : h ζ = ζ) : cycChar m (g * h) = cycChar m g := by
  have hc : cycChar m h = 1 := by
    have hspec := cycChar_spec m h ζ hζ.pow_eq_one
    rw [hh] at hspec
    have hmod : ((cycChar m h : (ZMod m)ˣ) : ZMod m).val ≡ 1 [MOD m] := by
      let u := (hζ.isUnit (NeZero.ne m)).unit
      have hu : u ^ ((cycChar m h : (ZMod m)ˣ) : ZMod m).val = u ^ 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, IsUnit.unit_spec, pow_one]
        exact hspec.symm
      have h' := (pow_eq_pow_iff_modEq (x := u)).mp hu
      rwa [← orderOf_units, IsUnit.unit_spec, ← hζ.eq_orderOf] at h'
    apply Units.ext
    rw [Units.val_one, ← ZMod.natCast_zmod_val ((cycChar m h : (ZMod m)ˣ) : ZMod m),
      ← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  rw [map_mul, hc, mul_one]

/-- **The Galois character of a Dirichlet character is continuous** for any topology on the
coefficient field (PROVED: it is locally constant, constant on the cosets of the open fixing
group of `ℚ(ζ_m)`). -/
theorem continuous_dirichletGalois {K : Type*} [Field K] [TopologicalSpace K] {m : ℕ} [NeZero m]
    (χ : DirichletCharacter K m) : Continuous fun g => (dirichletGalois χ g : K) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar m
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral (NeZero.pos m)).tower_top
  let E : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ {ζ}
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hint
  have hopen : IsOpen (E.fixingSubgroup : Set GalQ) := E.fixingSubgroup_isOpen
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_)
  have hnhds : {g' : GalQ | g⁻¹ * g' ∈ E.fixingSubgroup} ∈ nhds g :=
    ((continuous_const.mul continuous_id).isOpen_preimage _ hopen).mem_nhds
      (by simp [E.fixingSubgroup.one_mem])
  filter_upwards [hnhds] with g' hg'
  have hfix : (g⁻¹ * g') ζ = ζ :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg' ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  have hg : g' = g * (g⁻¹ * g') := by group
  change (χ.toUnitHom (cycChar m g') : K) = (χ.toUnitHom (cycChar m g) : K)
  rw [hg, cycChar_mul_fix hζ g _ hfix]

/-- The value of the Galois character of a Dirichlet character at a Frobenius element (PROVED). -/
theorem dirichletGalois_frob {K : Type*} [Field K] {m : ℕ} [NeZero m] (χ : DirichletCharacter K m)
    {q : ℕ} (hq : q.Prime) (hqm : q.Coprime m) {σ : GalQ} (hσ : IsFrobAt σ q) :
    (dirichletGalois χ σ : K) = χ (q : ZMod m) := by
  change (χ.toUnitHom (cycChar m σ) : K) = _
  rw [MulChar.coe_toUnitHom, cycChar_of_isFrobAt m hq hqm hσ]

/-- The Galois character of a Dirichlet character is trivial on inertia away from its modulus
(PROVED). -/
theorem dirichletGalois_inertia {K : Type*} [Field K] {m : ℕ} [NeZero m]
    (χ : DirichletCharacter K m) {q : ℕ} (hq : q.Prime) (hqm : q.Coprime m) {Q : Ideal Zbar}
    (hQ : Q.IsMaximal) (hqQ : ((q : ℤ) : Zbar) ∈ Q) {τ : GalQ} (hτ : τ ∈ Q.inertia GalQ) :
    dirichletGalois χ τ = 1 := by
  change χ.toUnitHom (cycChar m τ) = 1
  rw [cycChar_eq_one_of_mem_inertia hq hqm hQ hqQ hτ, map_one]

/-! ## The interface maps -/

/-- The interface map `ℤ₂ → CoefC`. -/
def jZ (hI : CoefRingCompletions) : ℤ_[2] →+* CoefC :=
  hI.1.choose.comp (PadicInt.Coe.ringHom)

theorem continuous_jZ (hI : CoefRingCompletions) : Continuous (jZ hI) :=
  hI.1.choose_spec.1.comp (continuous_iff_le_induced.mpr fun _ a => a)

theorem jZ_natCast (hI : CoefRingCompletions) (n : ℕ) : jZ hI n = (n : CoefC) := map_natCast _ n

/-- The `2`-adic cyclotomic character with values in `CoefC` (this is `weightTwist (jZ hI)`). -/
theorem continuous_weightTwist (hI : CoefRingCompletions) :
    Continuous fun g => (weightTwist (jZ hI) g : CoefC) :=
  (continuous_jZ hI).comp (Units.continuous_val.comp (continuous_cycAdic 2))

theorem weightTwist_eq_cycAdic (hI : CoefRingCompletions) (g : GalQ) :
    (weightTwist (jZ hI) g : CoefC) = jZ hI (cycAdic 2 g : ℤ_[2]) := rfl

/-! ## The nebentypus values of a datum -/

/-- The nebentypus value of a global datum at `q`. -/
def datumChar : GDatum → ℕ → ℂ
  | .inl k, q => MulChar.ofUnitHom k.f.χ (q : ZMod k.M)
  | .inr (.inl e), q => e.ψ (q : ZMod e.u) * e.φ (q : ZMod e.v)
  | .inr (.inr _), _ => 1

/-! ## The constituents -/

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}

theorem degen_ofC (a : ℕ → ℂ) (d n : ℕ) :
    degen (fun m => ofC (a m)) d n = ofC (degen a d n) := by
  unfold degen
  split_ifs <;> simp

theorem good_facts (T : TypeData L ε) {q c : ℕ} (hq : T.Good q) (hc : c ≠ 0)
    (hql : q ∉ (2 * c).primeFactors) : q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ c := by
  have hqp : q.Prime := hq.1
  have hnd : ¬ q ∣ 2 * c := fun h => hql (Nat.mem_primeFactors.2 ⟨hqp, h, by omega⟩)
  exact ⟨hqp, fun h2 => hnd (h2 ▸ dvd_mul_right 2 c), fun h => hnd (dvd_mul_of_dvd_right h 2)⟩

/-- The conductor part of a datum: `M`, `u v`, `1`. -/
def GDatum.cond : GDatum → ℕ
  | .inl k => k.M
  | .inr (.inl e) => e.u * e.v
  | .inr (.inr _) => 1

/-- The degeneracy of a datum: `d`, `t`, `t`. -/
def GDatum.deg : GDatum → ℕ
  | .inl k => k.d
  | .inr (.inl e) => e.t
  | .inr (.inr t) => t.t

/-- The Hecke eigenvalue of a datum at `q`: `a_q(f)`, `ψ(q) + q φ(q)`, `1 + q`. -/
def lamQ (q : ℕ) : GDatum → ℂ
  | .inl k => coeff (k.f.toCuspForm : CF k.M 2) q
  | .inr (.inl e) => e.ψ (q : ZMod e.u) + q * e.φ (q : ZMod e.v)
  | .inr (.inr _) => 1 + q

/-- The representation-level clause of a constituent of a datum: the ramified eigenline of the
joint Carayol leaf for a newform; the character pair for an Eisenstein series. -/
def ExtraSpec (hI : CoefRingCompletions) {T : TypeData L ε} :
    GDatum → Constituent T CoefC → Prop
  | .inl k, C => ∀ q, q.Prime → q ≠ 2 → q ∣ k.M → ¬ q ^ 2 ∣ k.M →
      (∃ u : (ZMod k.M)ˣ, ((u : ZMod k.M).cast : ZMod (k.M / q)) = 1 ∧ k.f.χ u ≠ 1) →
      ZInQ.Manuscript.RC.EvenDensity.BridgeB.QuadOnInertia k.f q → ZInQ.Manuscript.RC.EvenDensity.BridgeB.LineLocal C.ρ q (ofC (lamQ q (.inl k)))
  | .inr (.inl e), C => C.ρ = diagRep (@dirichletGalois CoefC _ e.u ⟨e.hu⟩ (e.ψ.ringHomComp ofC))
      (@dirichletGalois CoefC _ e.v ⟨e.hv⟩ (e.φ.ringHomComp ofC) * weightTwist (jZ hI))
  | .inr (.inr _), C => C.ρ = diagRep 1 (weightTwist (jZ hI))

/-- **The local specification of a constituent of a datum**: unramified at the odd primes prime to
the conductor, with Frobenius trace `λ_q` and determinant `q χ(q)` there, and `ExtraSpec`. -/
def LocalSpec (hI : CoefRingCompletions) {T : TypeData L ε} (k : GDatum)
    (C : Constituent T CoefC) : Prop :=
  (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ GDatum.cond k →
    (∀ Q : Ideal Zbar, Q.IsMaximal → ((q : ℤ) : Zbar) ∈ Q → ∀ τ ∈ Q.inertia GalQ, C.ρ τ = 1) ∧
    ∀ σ, IsFrobAt σ q →
      (↑(C.ρ σ) : Matrix (Fin 2) (Fin 2) CoefC).trace = ofC (lamQ q k) ∧
      (↑(C.ρ σ) : Matrix (Fin 2) (Fin 2) CoefC).det = (q : CoefC) * ofC (datumChar k q)) ∧
  ExtraSpec hI k C

theorem diagRep_one_of {K : Type} [Field K] (α β : GalQ →* Kˣ) (g : GalQ) (hα : α g = 1)
    (hβ : β g = 1) : diagRep α β g = 1 := by
  apply Units.ext
  rw [diagRep_mat, hα, hβ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- **The constituent of a degenerate newform** (PROVED from the joint Carayol leaf and the
interface condition). -/
theorem exists_constituent_cusp (h : ModularGaloisLeaves) (hI : CoefRingCompletions)
    (T : TypeData L ε) (k : CuspDatum) :
    ∃ C : Constituent T CoefC, (∀ n, C.e n = ofC (GDatum.seq (.inl k) n)) ∧
      (∀ q, q.Prime → C.χ q = ofC (datumChar (.inl k) q)) ∧
      C.level ⊆ (2 * GDatum.level (.inl k)).primeFactors ∧ LocalSpec hI (.inl k) C := by
  have := h.numberField_newform k.f
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨lam, h2, φ, hφ, hext⟩ := hI.2 (Kf k.f)
  obtain ⟨ρ, hcont, hdet, hram, hin⟩ := h.carayol k.M k.f 2 lam h2
  have hP : CarayolRepProps k.f lam 2 ρ := ⟨hcont, hdet⟩
  obtain ⟨C, hCρ, hCe, hCχ, hCl⟩ := exists_constituentOfRep k.f lam φ T 2 ρ hP hφ k.hd.ne'
  refine ⟨C, fun n => ?_, fun q hq => ?_, ?_, fun q hq hq2 hqM => ?_, fun q hq hq2 hqM hqM2 hu hqd =>
    ?_⟩
  · rw [hCe]
    change degen (fun m => toK k.f lam φ (aF k.f m)) k.d n = _
    simp only [toK, hext]
    exact degen_ofC _ _ _
  · rw [hCχ]
    change φ (algebraMap _ _ (chiF k.f q)) = _
    rw [hext, coe_chiF k.f hq]
    rfl
  · rw [hCl]
    unfold levelOf
    simp only [GDatum.level, mul_assoc, subset_refl]
  · have hqN : q.Coprime k.M := (Nat.Prime.coprime_iff_not_dvd hq).2 hqM
    have hqℓ : ¬ q ∣ 2 := fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd)
    refine ⟨fun Q hQ hqQ τ hτ => ?_, fun σ hσ => ?_⟩
    · have : Q.IsPrime := hQ.isPrime
      have h1 := (hP.2 q hq hqN hqℓ).1 (valQ Q hq hqQ) (liesOver_valQ Q hq hqQ)
        ⟨τ, mem_decomposition_of_mem_inertia Q hq hqQ hτ⟩ (mem_inertiaSubgroup_valQ Q hq hqQ hτ)
      rw [hCρ]
      change Units.map _ (ρ τ) = 1
      rw [show ρ τ = 1 from h1, map_one]
    · obtain ⟨v, hv, hfr⟩ := exists_isArithFrob_of_isFrobAt hq hσ
      obtain ⟨htr, c, hc, hdc⟩ := (hP.2 q hq hqN hqℓ).2 v σ hv hfr
      refine ⟨?_, ?_⟩
      · rw [hCρ, pushRep_mat, trace_map_ringHom, htr]
        exact hext _
      · rw [hCρ, pushRep_mat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdc, hext, hc]
        change (q : ℂ) * ((k.f.χ (ZMod.unitOfCoprime q hqN) : ℂˣ) : ℂ) =
          (q : ℂ) * MulChar.ofUnitHom k.f.χ (q : ZMod k.M)
        rw [← ZMod.coe_unitOfCoprime q hqN, MulChar.ofUnitHom_coe]
  · have hl := ZInQ.Manuscript.RC.EvenDensity.BridgeB.lineLocal_of_carayol' C.ρ k.f hram hin φ 1 (fun g => by
      rw [hCρ, one_mul, inv_one, mul_one]; rfl) hq hq2 hqM hqM2 hu hqd
    have ha : φ (ZInQ.Manuscript.RC.EvenDensity.BridgeB.apAt k.f lam q) = ofC (lamQ q (.inl k)) := hext _
    rwa [ha] at hl

/-- **The constituent of `E_2^{ψ,φ,t}`** (PROVED: the character pair `ψ ⊕ φ · cyc₂`). -/
theorem exists_constituent_eis (hI : CoefRingCompletions) (T : TypeData L ε) (e : EisDatum) :
    ∃ C : Constituent T CoefC, (∀ n, C.e n = ofC (GDatum.seq (.inr (.inl e)) n)) ∧
      (∀ q, q.Prime → C.χ q = ofC (datumChar (.inr (.inl e)) q)) ∧
      C.level ⊆ (2 * GDatum.level (.inr (.inl e))).primeFactors ∧
      LocalSpec hI (.inr (.inl e)) C := by
  have : NeZero e.u := ⟨e.hu⟩
  have : NeZero e.v := ⟨e.hv⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : GDatum.level (.inr (.inl e)) ≠ 0 := GDatum.level_ne_zero _
  set c := GDatum.level (.inr (.inl e)) with hcdef
  have hcuv : e.t * e.u * e.v = c := rfl
  let ψ' : ℕ → CoefC := fun n => ofC (e.ψ (n : ZMod e.u))
  let ϕ' : ℕ → CoefC := fun n => ofC (e.φ (n : ZMod e.v))
  let α : GalQ →* CoefCˣ := dirichletGalois (e.ψ.ringHomComp ofC)
  let β : GalQ →* CoefCˣ := dirichletGalois (e.φ.ringHomComp ofC) * weightTwist (jZ hI)
  have hfacts : ∀ q, T.Good q → q ∉ (2 * c).primeFactors →
      q.Prime ∧ q ≠ 2 ∧ q.Coprime e.u ∧ q.Coprime e.v := by
    intro q hq hql
    obtain ⟨hqp, hq2, hqc⟩ := good_facts T hq hc hql
    refine ⟨hqp, hq2, (Nat.Prime.coprime_iff_not_dvd hqp).2 fun h => hqc ?_,
      (Nat.Prime.coprime_iff_not_dvd hqp).2 fun h => hqc ?_⟩
    · rw [← hcuv]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    · rw [← hcuv]; exact dvd_mul_of_dvd_right h _
  have hψ : ∀ a b, ψ' (a * b) = ψ' a * ψ' b := fun a b => by
    simp only [ψ', Nat.cast_mul, map_mul]
  have hϕ : ∀ a b, ϕ' (a * b) = ϕ' a * ϕ' b := fun a b => by
    simp only [ϕ', Nat.cast_mul, map_mul]
  have hα : Continuous fun g => (α g : CoefC) := continuous_dirichletGalois _
  have hβ : Continuous fun g => (β g : CoefC) :=
    (continuous_dirichletGalois _).mul (continuous_weightTwist hI)
  have hdl : ∀ q, q.Prime → q ∣ e.t → q ∈ (2 * c).primeFactors := fun q hq hqt =>
    Nat.mem_primeFactors.2 ⟨hq, dvd_mul_of_dvd_right (hcuv ▸ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left hqt _) _) 2, by omega⟩
  have hunr : ∀ q, T.Good q → q ∉ (2 * c).primeFactors → ∀ Q : Ideal Zbar, Q.IsMaximal →
      ((q : ℤ) : Zbar) ∈ Q → ∀ σ ∈ Q.inertia GalQ, α σ = 1 ∧ β σ = 1 := by
    intro q hq hql Q hQ hqQ σ hσ
    obtain ⟨hqp, hq2, hqu, hqv⟩ := hfacts q hq hql
    refine ⟨dirichletGalois_inertia _ hqp hqu hQ hqQ hσ, ?_⟩
    change dirichletGalois (e.φ.ringHomComp ofC) σ * Units.map (jZ hI).toMonoidHom (cycAdic 2 σ) = 1
    rw [dirichletGalois_inertia _ hqp hqv hQ hqQ hσ, cycAdic_of_mem_inertia hQ hqp hq2 hqQ hσ,
      map_one, one_mul]
  have hfrob : ∀ q, T.Good q → q ∉ (2 * c).primeFactors → ∀ σ, IsFrobAt σ q →
      (α σ : CoefC) = ψ' q ∧ (β σ : CoefC) = q * ϕ' q := by
    intro q hq hql σ hσ
    obtain ⟨hqp, hq2, hqu, hqv⟩ := hfacts q hq hql
    refine ⟨?_, ?_⟩
    · rw [dirichletGalois_frob _ hqp hqu hσ]
      rfl
    · change ((dirichletGalois (e.φ.ringHomComp ofC) σ : CoefCˣ) : CoefC) *
          jZ hI (cycAdic 2 σ : ℤ_[2]) = _
      rw [dirichletGalois_frob _ hqp hqv hσ, cycAdic_of_isFrobAt hqp hq2 hσ, jZ_natCast,
        mul_comm]
      rfl
  have hloc : ∀ q, q.Prime → q ≠ 2 → ¬ q ∣ e.u * e.v → q.Coprime e.u ∧ q.Coprime e.v :=
    fun q hq _ hd => ⟨(Nat.Prime.coprime_iff_not_dvd hq).2 fun h => hd (dvd_mul_of_dvd_left h _),
      (Nat.Prime.coprime_iff_not_dvd hq).2 fun h => hd (dvd_mul_of_dvd_right h _)⟩
  refine ⟨eisensteinConstituent T ψ' ϕ' hψ hϕ α β hα hβ (2 * c).primeFactors e.t e.ht.ne' hdl
    hunr hfrob, fun n => ?_, fun q _ => ?_, subset_refl _, fun q hq hq2 hqc => ?_, rfl⟩
  · change degen (eisSum ψ' (fun b => ϕ' b * b)) e.t n = _
    have hE : (fun m => eisSum ψ' (fun b => ϕ' b * b) m) =
        fun m => ofC (sigmaPsiPhi e.ψ e.φ m) := by
      funext m
      unfold eisSum sigmaPsiPhi
      rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => ψ' a * (ϕ' b * b)), map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [ψ', ϕ', map_mul, map_natCast]
      ring
    rw [show eisSum ψ' (fun b => ϕ' b * b) = fun m => ofC (sigmaPsiPhi e.ψ e.φ m) from hE]
    exact degen_ofC _ _ _
  · change ψ' q * ϕ' q = _
    simp only [ψ', ϕ', datumChar, map_mul]
  · obtain ⟨hqu, hqv⟩ := hloc q hq hq2 hqc
    refine ⟨fun Q hQ hqQ τ hτ => diagRep_one_of _ _ τ (dirichletGalois_inertia _ hq hqu hQ hqQ hτ)
      ?_, fun σ hσ => ?_⟩
    · change dirichletGalois (e.φ.ringHomComp ofC) τ *
        Units.map (jZ hI).toMonoidHom (cycAdic 2 τ) = 1
      rw [dirichletGalois_inertia _ hq hqv hQ hqQ hτ, cycAdic_of_mem_inertia hQ hq hq2 hqQ hτ,
        map_one, one_mul]
    · have h1 : ((α σ : CoefCˣ) : CoefC) = ofC (e.ψ (q : ZMod e.u)) := by
        rw [dirichletGalois_frob _ hq hqu hσ]; rfl
      have h2 : ((β σ : CoefCˣ) : CoefC) = (q : CoefC) * ofC (e.φ (q : ZMod e.v)) := by
        change ((dirichletGalois (e.φ.ringHomComp ofC) σ : CoefCˣ) : CoefC) *
            jZ hI (cycAdic 2 σ : ℤ_[2]) = _
        rw [dirichletGalois_frob _ hq hqv hσ, cycAdic_of_isFrobAt hq hq2 hσ, jZ_natCast, mul_comm]
        rfl
      refine ⟨?_, ?_⟩
      · change (↑(diagRep α β σ) : Matrix (Fin 2) (Fin 2) CoefC).trace = _
        rw [diagRep_trace, h1, h2]
        rfl
      · change (↑(diagRep α β σ) : Matrix (Fin 2) (Fin 2) CoefC).det = _
        rw [diagRep_det, h1, h2]
        change e.ψ (q : ZMod e.u) * ((q : ℂ) * e.φ (q : ZMod e.v)) =
          (q : ℂ) * (e.ψ (q : ZMod e.u) * e.φ (q : ZMod e.v))
        ring

theorem eisSum_one_one {K : Type} [Field K] (m : ℕ) :
    eisSum (fun _ => (1 : K)) (fun b => (1 : K) * b) m =
      ((ArithmeticFunction.sigma 1 m : ℕ) : K) := by
  unfold eisSum
  rw [Nat.sum_divisorsAntidiagonal' (f := fun _ b => (1 : K) * ((1 : K) * b)),
    ArithmeticFunction.sigma_one_apply]
  push_cast
  simp

/-- **The constituent of `E_2 − t E_2(t ·)`** (PROVED: the combination of the constituents of `σ`
and `σ(·/t)`, which share the representation `1 ⊕ cyc₂`). -/
theorem exists_constituent_triv (hI : CoefRingCompletions) (T : TypeData L ε) (t : TrivDatum) :
    ∃ C : Constituent T CoefC, (∀ n, C.e n = ofC (GDatum.seq (.inr (.inr t)) n)) ∧
      (∀ q, q.Prime → C.χ q = ofC (datumChar (.inr (.inr t)) q)) ∧
      C.level ⊆ (2 * GDatum.level (.inr (.inr t))).primeFactors ∧
      LocalSpec hI (.inr (.inr t)) C := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : t.t ≠ 0 := by have := t.ht; omega
  let one : ℕ → CoefC := fun _ => 1
  have h1 : ∀ a b, one (a * b) = one a * one b := fun _ _ => (mul_one 1).symm
  let β : GalQ →* CoefCˣ := weightTwist (jZ hI)
  have hα : Continuous fun g => ((1 : GalQ →* CoefCˣ) g : CoefC) := continuous_const
  have hβ : Continuous fun g => (β g : CoefC) := continuous_weightTwist hI
  have hunr : ∀ q, T.Good q → q ∉ (2 * t.t).primeFactors → ∀ Q : Ideal Zbar, Q.IsMaximal →
      ((q : ℤ) : Zbar) ∈ Q → ∀ σ ∈ Q.inertia GalQ, (1 : GalQ →* CoefCˣ) σ = 1 ∧ β σ = 1 := by
    intro q hq hql Q hQ hqQ σ hσ
    obtain ⟨hqp, hq2, -⟩ := good_facts T hq hc hql
    refine ⟨rfl, ?_⟩
    change Units.map (jZ hI).toMonoidHom (cycAdic 2 σ) = 1
    rw [cycAdic_of_mem_inertia hQ hqp hq2 hqQ hσ, map_one]
  have hfrob : ∀ q, T.Good q → q ∉ (2 * t.t).primeFactors → ∀ σ, IsFrobAt σ q →
      ((1 : GalQ →* CoefCˣ) σ : CoefC) = one q ∧ (β σ : CoefC) = q * one q := by
    intro q hq hql σ hσ
    obtain ⟨hqp, hq2, -⟩ := good_facts T hq hc hql
    refine ⟨rfl, ?_⟩
    change jZ hI (cycAdic 2 σ : ℤ_[2]) = _
    rw [cycAdic_of_isFrobAt hqp hq2 hσ, jZ_natCast, mul_one]
  have hdl1 : ∀ q, q.Prime → q ∣ 1 → q ∈ (2 * t.t).primeFactors := fun q hq h =>
    absurd (Nat.dvd_one.1 h) hq.ne_one
  have hdlt : ∀ q, q.Prime → q ∣ t.t → q ∈ (2 * t.t).primeFactors := fun q hq h =>
    Nat.mem_primeFactors.2 ⟨hq, dvd_mul_of_dvd_right h 2, by omega⟩
  let E₁ := eisensteinConstituent T one one h1 h1 1 β hα hβ (2 * t.t).primeFactors 1 one_ne_zero
    hdl1 hunr hfrob
  let E₂ := eisensteinConstituent T one one h1 h1 1 β hα hβ (2 * t.t).primeFactors t.t hc
    hdlt hunr hfrob
  have he₁ : ∀ n, E₁.e n = ((ArithmeticFunction.sigma 1 n : ℕ) : CoefC) := fun n => by
    change degen (eisSum one (fun b => one b * b)) 1 n = _
    simp only [degen, one_dvd, ite_true, Nat.div_one]
    exact eisSum_one_one n
  have he₂ : ∀ n, E₂.e n = degen (fun m => ((ArithmeticFunction.sigma 1 m : ℕ) : CoefC)) t.t n :=
    fun n => by
      change degen (eisSum one (fun b => one b * b)) t.t n = _
      unfold degen
      split_ifs
      · exact eisSum_one_one _
      · rfl
  have hk : ∀ q, T.Good q → q ∉ E₁.level → ∀ σ, IsFrobAt σ q → ∀ n, n ≠ 0 →
      (↑(E₁.ρ σ) : Matrix (Fin 2) (Fin 2) CoefC).trace * (E₁.e n - (t.t : CoefC) * E₂.e n) =
        (E₁.e (q * n) - (t.t : CoefC) * E₂.e (q * n)) +
          if q ∣ n then (q : CoefC) * E₁.χ q * (E₁.e (n / q) - (t.t : CoefC) * E₂.e (n / q))
          else 0 := by
    intro q hq hql σ hσ n hn
    have k₁ := E₁.hecke q hq hql σ hσ n hn
    have k₂ : (↑(E₁.ρ σ) : Matrix (Fin 2) (Fin 2) CoefC).trace * E₂.e n =
        E₂.e (q * n) + if q ∣ n then (q : CoefC) * E₁.χ q * E₂.e (n / q) else 0 :=
      E₂.hecke q hq hql σ hσ n hn
    rw [mul_sub, k₁, mul_left_comm, k₂]
    split_ifs <;> ring
  let C : Constituent T CoefC :=
    { ρ := E₁.ρ
      cont := E₁.cont
      e := fun n => E₁.e n - (t.t : CoefC) * E₂.e n
      χ := E₁.χ
      level := E₁.level
      unram := E₁.unram
      hecke := hk
      det := E₁.det }
  refine ⟨C, fun n => ?_, fun q _ => ?_, subset_refl _, fun q hq hq2 _ => ⟨fun Q hQ hqQ τ hτ =>
    diagRep_one_of _ _ τ rfl ?_, fun σ hσ => ?_⟩, rfl⟩
  · change E₁.e n - (t.t : CoefC) * E₂.e n = ofC (trivialEisSeq t.t n)
    have hd : degen (fun m => ((ArithmeticFunction.sigma 1 m : ℕ) : CoefC)) t.t n =
        ofC (degen (fun m => ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ)) t.t n) := by
      rw [← degen_ofC]
      simp only [map_natCast]
    rw [he₁, he₂, hd]
    simp only [trivialEisSeq, map_sub, map_mul, map_natCast]
  · change one q * one q = ofC 1
    simp [one]
  · change Units.map (jZ hI).toMonoidHom (cycAdic 2 τ) = 1
    rw [cycAdic_of_mem_inertia hQ hq hq2 hqQ hτ, map_one]
  · have h2 : ((β σ : CoefCˣ) : CoefC) = (q : CoefC) := by
      change jZ hI (cycAdic 2 σ : ℤ_[2]) = _
      rw [cycAdic_of_isFrobAt hq hq2 hσ, jZ_natCast]
    refine ⟨?_, ?_⟩
    · change (↑(diagRep 1 β σ) : Matrix (Fin 2) (Fin 2) CoefC).trace = _
      rw [diagRep_trace, h2]
      rfl
    · change (↑(diagRep 1 β σ) : Matrix (Fin 2) (Fin 2) CoefC).det = _
      rw [diagRep_det, h2]
      change (1 : ℂ) * (q : ℂ) = (q : ℂ) * 1
      ring

/-- **The constituent of a global datum** (PROVED). -/
theorem exists_constituent (h : ModularGaloisLeaves) (hI : CoefRingCompletions)
    (T : TypeData L ε) (k : GDatum) :
    ∃ C : Constituent T CoefC, (∀ n, C.e n = ofC (k.seq n)) ∧
      (∀ q, q.Prime → C.χ q = ofC (datumChar k q)) ∧
      C.level ⊆ (2 * k.level).primeFactors ∧ LocalSpec hI k C := by
  rcases k with k | e | t
  · exact exists_constituent_cusp h hI T k
  · exact exists_constituent_eis hI T e
  · exact exists_constituent_triv hI T t

/-- The chosen constituent of a global datum. -/
def constituentOf (h : ModularGaloisLeaves) (hI : CoefRingCompletions) (T : TypeData L ε)
    (k : GDatum) : Constituent T CoefC :=
  (exists_constituent h hI T k).choose

theorem constituentOf_spec (h : ModularGaloisLeaves) (hI : CoefRingCompletions)
    (T : TypeData L ε) (k : GDatum) :
    (∀ n, (constituentOf h hI T k).e n = ofC (k.seq n)) ∧
      (∀ q, q.Prime → (constituentOf h hI T k).χ q = ofC (datumChar k q)) ∧
      (constituentOf h hI T k).level ⊆ (2 * k.level).primeFactors :=
  ⟨(exists_constituent h hI T k).choose_spec.1, (exists_constituent h hI T k).choose_spec.2.1,
    (exists_constituent h hI T k).choose_spec.2.2.1⟩

/-- The local specification of the chosen constituent (PROVED). -/
theorem constituentOf_local (h : ModularGaloisLeaves) (hI : CoefRingCompletions)
    (T : TypeData L ε) (k : GDatum) : LocalSpec hI k (constituentOf h hI T k) :=
  (exists_constituent h hI T k).choose_spec.2.2.2

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit

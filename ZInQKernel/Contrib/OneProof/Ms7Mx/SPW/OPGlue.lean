import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPMovingDat
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPPlaces
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ConjInertia

/-!
# S2-OP: the old-place data `dat` for a3-i's no-chain `OP` discharge

Manuscript `diophantine_zq.tex`, tex 3729–3779 (the local contractions at the old places) and the
place enumeration (M4). At every old place `v ∤ 2N` of `S₀(s)`, M4 makes `v` active (above
`q ∈ Q` with `λ_q(x) = 1`) or moving (above `r_s`); an Iwasawa triple at `v` (from the counted
`IwasawaGenerators`) feeds `activeData` (with M1's sign `χ_{h_x}(σ) = −1` and the orientation
`ψ_s(φ) = ±1`) or `movingData` (with M2's oddness, the inertia conjugation from a2's
`conj_inertia_locMap`).

* `psi_odd_moving'`: M2 with the inertia conjugation discharged;
* **`dat`**: a3-i's `dat`;
* **`dat_hcX`** (MovingDataP at `dat`): at a moving place, `c − 1 = mk (X · w)` with `w` a unit.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (stageIdeal Lambda)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Local (IsIwasawaTriple IwasawaGenerators IwasawaGeneratorsAt)
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms7Mx.SPW (ActiveData MovingData)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- **M2 with the inertia conjugation discharged** (a2's `conj_inertia_locMap`). -/
theorem psi_odd_moving' {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {Q : Finset ℕ}
    (Ψ : FamilyMovingCharacter K ℓ Q) {s : ℕ} (hs : 1 ≤ s)
    (hK : Module.finrank ℚ K = 2) (Cc : ActualConj K (Ψ.Sr s)) (hκ : Cc.κ ≠ RingEquiv.refl K)
    (hconj : ∀ g, Ψ.ψ s (Cc.conj g) = (Ψ.ψ s g)⁻¹)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ placesOf K (Ψ.r s : ℤ))
    {φ σ : Gloc K v} {P : Subgroup (Gloc K v)} (hT : IsIwasawaTriple K v φ σ P)
    (h2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    Odd (Multiplicative.toAdd (Ψ.ψ s (locMap K (Ψ.Sr s) v σ))).val :=
  psi_odd_moving Ψ hs hK Cc hκ hconj
    (fun σ hσ => ZInQ.Contrib.OneProof.Ms7Mx.SPW.conj_inertia_locMap Cc _ _ rfl σ hσ) hv hT h2

/-- `2 ∉ v` at a place outside `placesTwoN`. -/
theorem two_not_mem_of_not_twoN {K : Type} [Field K] {ℓ : ℕ} {v : HeightOneSpectrum (𝓞 K)}
    (h : v ∉ placesTwoN K ℓ) : (2 : 𝓞 K) ∉ v.asIdeal := by
  intro h2
  apply h
  change ((_ : ℕ) : 𝓞 K) ∈ v.asIdeal
  rw [Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (by exact_mod_cast h2)

/-- The orientation value at an active place, along an equation of places. -/
theorem psi_orient {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {Q : Finset ℕ}
    (Ψ : FamilyMovingCharacter K ℓ Q) (s : ℕ) {q : ℕ} (hq : q ∈ Q) {w : HeightOneSpectrum (𝓞 K)}
    (hw : w = Ψ.orient q ∨ w = Ψ.orientBar q) (φ : Gloc K w)
    (hφ : TauCeti.IsArithFrobeniusLift (w.adicCompletion K) φ) :
    Ψ.ψ s (locMap K (Ψ.Sr s) w φ) = Multiplicative.ofAdd 1 ∨
      Ψ.ψ s (locMap K (Ψ.Sr s) w φ) = Multiplicative.ofAdd (-1) := by
  rcases hw with rfl | rfl
  · exact Or.inl (Ψ.orient_one s q hq φ hφ)
  · exact Or.inr (Ψ.orientBar_neg s q hq φ hφ)

/-- A place above `q ∈ Q` with `λ_q(x) = 1` divides `h_x`. -/
theorem mem_placesOf_of_lam {K : Type} [Field K] [NumberField K] {F : Family} (x : Addr F.b)
    {q : ℕ} (hq : q ∈ F.Q) (hlam : F.lam q x = 1) {v : HeightOneSpectrum (𝓞 K)}
    (hqv : ((q : ℤ) : 𝓞 K) ∈ v.asIdeal) : v ∈ placesOf K (F.h x) := by
  show ((F.h x : ℤ) : 𝓞 K) ∈ v.asIdeal
  have hd : (q : ℤ) ∣ F.h x := by
    unfold Family.h
    have h1 : (q : ℤ) ∣ qstar q ^ (F.lam q x).val := by
      rw [hlam, show (1 : ZMod 2).val = 1 from rfl, pow_one]
      unfold qstar
      exact Dvd.intro_left _ rfl
    exact h1.trans (Finset.dvd_prod_of_mem _ hq)
  obtain ⟨c, hc⟩ := hd
  rw [hc, Int.cast_mul]
  exact Ideal.mul_mem_right _ _ hqv

/-- An active place lies in the support of `h_x`. -/
theorem active_mem_placesOf {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {F : Family}
    {x : Addr F.b} {Ψ : FamilyMovingCharacter K ℓ F.Q}
    (hsplit : ∀ q ∈ F.Q, (Ψ.orient q).asIdeal * (Ψ.orientBar q).asIdeal =
      Ideal.span {((q : ℤ) : 𝓞 K)})
    {q : ℕ} (hq : q ∈ F.Q) (hlam : F.lam q x = 1) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v = Ψ.orient q ∨ v = Ψ.orientBar q) : v ∈ placesOf K (F.h x) := by
  apply mem_placesOf_of_lam x hq hlam
  have hmem : ((q : ℤ) : 𝓞 K) ∈ (Ψ.orient q).asIdeal * (Ψ.orientBar q).asIdeal := by
    rw [hsplit q hq]; exact Ideal.mem_span_singleton_self _
  rcases hv with rfl | rfl
  · exact (Ideal.mul_le.mpr fun a ha b _ => Ideal.mul_mem_right b _ ha) hmem
  · exact (Ideal.mul_le.mpr fun a _ b hb => Ideal.mul_mem_left _ a hb) hmem

section Dat

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

omit [(Ecurve ℓ).IsElliptic] in
/-- The moving exponent at `S₀(s)` read through the moving support. -/
theorem xi_locMap {s : ℕ} (v : HeightOneSpectrum (𝓞 C.K)) (g : Gloc C.K v) :
    N.ξ s (locMap C.K (N.S₀ s) v g) = Ψ.ψ s (locMap C.K (Ψ.Sr s) v g) :=
  congrArg (Ψ.ψ s) (locMap_compat C.K (N.hSr s) v g)

omit [(Ecurve ℓ).IsElliptic] in
/-- **M1 + the tame sign: `χ_{h_x}(σ) = −1` at an active place.** -/
theorem active_chi {S : Finset ℕ} {k : ℤ} (hF : F.Admissible S k)
    (hsplit : ∀ q ∈ F.Q, (Ψ.orient q).asIdeal * (Ψ.orientBar q).asIdeal =
      Ideal.span {((q : ℤ) : 𝓞 C.K)})
    {s' : ℕ} (v : Places C.K (N.S₀ (s' + 1))) {q : ℕ} (hq : q ∈ F.Q) (hlam : F.lam q x = 1)
    (hv : v.1 = Ψ.orient q ∨ v.1 = Ψ.orientBar q)
    {φ σ : Gloc C.K v.1} {P : Subgroup (Gloc C.K v.1)} (hT : IsIwasawaTriple C.K v.1 φ σ P)
    (h2 : (2 : 𝓞 C.K) ∉ v.1.asIdeal) :
    quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1))
      (locMap C.K (N.S₀ (s' + 1)) v.1 σ) = -1 := by
  have hh : ((F.h x : ℤ) : C.K) ≠ 0 := by exact_mod_cast Family.h_ne_zero hF x
  have hh0 : algebraMap C.K (v.1.adicCompletion C.K) ((F.h x : ℤ) : C.K) ≠ 0 :=
    (map_ne_zero _).mpr hh
  have hval : (TauCeti.normalizedValuation (v.1.adicCompletion C.K)
      (Units.mk0 (algebraMap C.K (v.1.adicCompletion C.K) ((F.h x : ℤ) : C.K)) hh0)).toAdd = 1 := by
    rcases hv with hv | hv
    · exact toAdd_normalizedValuation_h hF x hq hlam (w := Ψ.orientBar q)
        (by rw [hv]; exact hsplit q hq) (by rw [hv]; exact orient_ne_orientBar Ψ hq) hh0
    · exact toAdd_normalizedValuation_h hF x hq hlam (w := Ψ.orient q)
        (by rw [hv, mul_comm]; exact hsplit q hq)
        (by rw [hv]; exact (orient_ne_orientBar Ψ hq).symm) hh0
  have hodd2 := (coprime_ringChar_two_pow h2 1).symm
  rw [pow_one] at hodd2
  obtain ⟨σ₀, hσ₀, h1⟩ :=
    ZInQ.Contrib.RC53Assist.StrictSymmFull.LocalContractions.exists_actual_primitive_inertia
      (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1)) v hodd2 hh0 hval
  exact iwasawa_sign_tame hT h2 ((quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1))).comp
      (locMap C.K (N.S₀ (s' + 1)) v.1).toMonoidHom)
    ((IsOpenKer.isOpen_ker (α := quadChar (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1)))).preimage
      (locMap C.K (N.S₀ (s' + 1)) v.1).continuous) hσ₀ h1

/-- The frame inputs of `dat` beyond `N` (all statements about `E_ℓ`, `Ψ`, `h_x`, places). -/
structure DatInputs where
  /-- The counted local input (headline). -/
  hI : IwasawaGenerators
  S : Finset ℕ
  k : ℤ
  hF : F.Admissible S k
  hsplit : ∀ q ∈ F.Q, (Ψ.orient q).asIdeal * (Ψ.orientBar q).asIdeal =
    Ideal.span {((q : ℤ) : 𝓞 C.K)}
  hex : ∀ s, Ψ.Sr s = placesOf C.K (Ψ.r s : ℤ)
  /-- `r_s ∤ h_x`: the moving support misses the support of `h_x`. -/
  hdisj : ∀ s, ∀ v, v ∈ placesOf C.K (F.h x) → v ∉ Ψ.Sr s
  /-- A support with full `2`-power torsion inside `placesTwoN`. -/
  S' : Set (HeightOneSpectrum (𝓞 C.K))
  full' : HasFullTwoTorsion C.K S' ((Ecurve ℓ).baseChange C.K)
  hS' : S' ⊆ placesTwoN C.K ℓ
  hdeg : Module.finrank ℚ C.K = 2
  Cc : ∀ s, ActualConj C.K (Ψ.Sr s)
  hκ : ∀ s, (Cc s).κ ≠ RingEquiv.refl C.K
  hconj : ∀ s g, Ψ.ψ s ((Cc s).conj g) = (Ψ.ψ s g)⁻¹

variable {N}

omit [(Ecurve ℓ).IsElliptic] in
/-- The Iwasawa triple at an old place, from `IwasawaGenerators`. -/
theorem exists_triple (I : DatInputs (C := C) (x := x) (Ψ := Ψ)) {s' : ℕ}
    (v : Places C.K (N.S₀ (s' + 1))) (h2N : v.1 ∉ placesTwoN C.K ℓ) :
    IwasawaGeneratorsAt C.K v.1 :=
  I.hI C.K v.1 (two_not_mem_of_not_twoN h2N)

/-- The active-place predicate. -/
abbrev IsActive {s' : ℕ} (v : Places C.K (N.S₀ (s' + 1))) : Prop :=
  ∃ q ∈ F.Q, F.lam q x = 1 ∧ (v.1 = Ψ.orient q ∨ v.1 = Ψ.orientBar q)

omit [(Ecurve ℓ).IsElliptic] in
theorem moving_of_not_active (I : DatInputs (C := C) (x := x) (Ψ := Ψ)) {s' : ℕ}
    (v : Places C.K (N.S₀ (s' + 1))) (h2N : v.1 ∉ placesTwoN C.K ℓ) (h : ¬ IsActive (N := N) v) :
    v.1 ∈ placesOf C.K (Ψ.r (s' + 1) : ℤ) :=
  (oldPlace_cases x Ψ I.hsplit (I.hex (s' + 1)) (N.hS₀ (s' + 1)) v.2 h2N).resolve_left h

open Classical in
/-- **a3-i's `dat`**: the old-place data at every old place `v ∤ 2N`. -/
noncomputable def dat (I : DatInputs (C := C) (x := x) (Ψ := Ψ)) (s' : ℕ)
    (v : Places C.K (N.S₀ (s' + 1))) (h2N : v.1 ∉ placesTwoN C.K ℓ) :
    ActiveData N s' v ⊕ MovingData N s' v :=
  haveI := I.full'
  have h2 := two_not_mem_of_not_twoN h2N
  have hvS' : v.1 ∉ I.S' := fun h => h2N (I.hS' h)
  have hT := (exists_triple I v h2N).choose_spec.choose_spec.choose_spec
  if hA : IsActive (N := N) v then
    Sum.inl (activeData N hT h2 hvS'
      (by
        obtain ⟨q, hq, hlam, hv⟩ := hA
        exact I.hdisj (s' + 1) v.1 (active_mem_placesOf I.hsplit hq hlam hv))
      (by
        obtain ⟨q, hq, hlam, hv⟩ := hA
        exact active_chi N I.hF I.hsplit v hq hlam hv hT h2)
      (quadChar_proP_one N hT h2)
      (by
        obtain ⟨q, hq, _, hv⟩ := hA
        rw [xi_locMap N]
        exact psi_orient Ψ (s' + 1) hq hv _ hT.frob))
  else
    Sum.inr (movingData N hT h2 hvS' (by
      rw [xi_locMap N]
      exact psi_odd_moving' Ψ (by omega) I.hdeg (I.Cc (s' + 1)) (I.hκ (s' + 1)) (I.hconj (s' + 1))
        (moving_of_not_active I v h2N hA) hT h2))

end Dat

end ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

import ZInQKernel.Contrib.OneProof.AppFRealization.Assembly
import ZInQKernel.Contrib.OneProof.MsAppFLocal.LocalInputs

/-!
# The local component of a source at a tested prime

For a source `s` of an actual placed row whose level the tested prime `q` divides, the
level is `q · M` with `q ∤ M`, and the `q`-part of the nebentypus is the primitive
quadratic character (`tested_sourceChar_at_tested_unit`). The local component is the
principal series `Ind(μ₁, μ₂)` (tex 9799–9811), realized over the receiving completion in
its unnormalized form `indAction ν₁ ν₂` with

* `ν₁` unramified with `ν₁(q) = a_q / q` (the manuscript's `μ₁(q) = a_q / √q`, tex 9855,
  with the half-modulus `|·|^{1/2}` absorbed);
* `ν₂` tamely ramified with the quadratic residue character on units and
  `ν₁(q) ν₂(q) = χ_{M}(q)`, the value at `q` of the prime-to-`q` part of the nebentypus
  (the adelic central character at `q`, from `α_ℓ β_ℓ = χ(ℓ)` at good primes, tex 9777).

The unit `ν₁(q)` needs `a_q ≠ 0`; this is the printed `|a_q| = √q` for a primitive form
whose character is not defined modulo `M` (Miyake, Theorem 4.6.17 (1)).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsAppFLocal

open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenExpansion
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.EvenAuxFaithful
open O12 O12Local BlocksPerU ThetaCoeff Matrix
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField ModularForm ModularFormClass UpperHalfPlane
open ZInQ.Manuscript.RC.AppFRealization

/-- PRINT: T. Miyake, *Modular Forms*, Springer (1989), Theorem 4.6.17 (1), in weight two
(UNREAD). Let `f` be a primitive form of level `N` and weight `k` with character `χ`, and
`q` a prime dividing `N`. If `χ` is not defined modulo `N/q`, then `|a(q)| = q^{(k-1)/2}`.
(A normalized newform that is an eigenform of the good Hecke operators is a primitive form
in Miyake's sense, §4.6.) -/
def MiyakeThm4617 : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : HeckeRing.GL2.Newform N 2) (q : ℕ) (_ : q.Prime) (hqN : q ∣ N),
    (¬ ∃ χ' : (ZMod (N / q))ˣ →* ℂˣ,
        ∀ u, f.χ u = χ' (ZMod.unitsMap (Nat.div_dvd_of_dvd hqN) u)) →
      ‖(qExpansion 1 f.toCuspForm).coeff q‖ = Real.sqrt q

section Row

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSource W C τ}
variable {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel P b)
  (evenBlockSeries P hS i b)}
variable [NeZero (movingLevel P U)]
variable (D : PlacedCuspLists A (evenBlockLevel_dvd (P := P)) v)

theorem coeff_mem_E (s : RowSources A) (n : ℕ) : s.val.coeff n ∈ D.E := by
  obtain ⟨x, hx⟩ := cuspSource_exists _ s
  have h := D.source_mem x
  rw [hx] at h
  exact h (s.val.coeff_mem_field n)

theorem char_mem_E (s : RowSources A) (u : (ZMod s.val.level)ˣ) : (s.val.char u : ℂ) ∈ D.E := by
  obtain ⟨x, hx⟩ := cuspSource_exists _ s
  have h := D.source_mem x
  rw [hx] at h
  exact h (s.val.char_mem_field u)

/-- The element of the receiving completion with a given complex image in `D.E`. -/
def liftE {z : ℂ} (hz : z ∈ D.E) : FixedField D.w := (D.in_image hz).choose

theorem liftE_spec {z : ℂ} (hz : z ∈ D.E) : D.κ (liftE D hz) = z := (D.in_image hz).choose_spec

variable (hU : ∀ q ∈ U, (evenTypes W.S hS.1).Good q)
variable (hB : IsMovingCharacter P U (A none).χ)
variable (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacter P i j.val (A (some j)).χ)
variable {q : ℕ} (hq : q ∈ U)

include hU hq in
theorem moving_split : movingLevel P U = q * movingLevel P (U.erase q) ∧
    q.Coprime (movingLevel P (U.erase q)) := by
  have hsplit : movingLevel P U = q * movingLevel P (U.erase q) := by
    unfold movingLevel
    rw [← Finset.mul_prod_erase U (fun q : ℕ => q) hq]
    ac_rfl
  refine ⟨hsplit, (Nat.Prime.coprime_iff_not_dvd (hU q hq).1).mpr fun h => ?_⟩
  exact tested_square_not_dvd_movingLevel (P := P) (hS := hS) hU hq
    (by rw [hsplit, pow_two]; exact Nat.mul_dvd_mul_left _ h)

include hU hq hB hJ in
/-- The value of the nebentypus at a lift of a residue, one at the complementary level,
is the quadratic residue symbol. -/
theorem source_char_quadratic [Fact q.Prime] (s : RowSources A) (hs : q ∣ s.val.level)
    {n : ℕ} (hn : n.Coprime (movingLevel P U))
    (hnM : n ≡ 1 [MOD movingLevel P (U.erase q)]) :
    (s.val.char (ZMod.unitOfCoprime n (hn.of_dvd_right (cuspSource_dvd _ s))) : ℂ) =
      (quadraticChar (ZMod q) (n : ZMod q) : ℂ) := by
  have hp := (hU q hq).1
  have h4 : 4 ∣ movingLevel P (U.erase q) := (evenMasked P hS).1.trans (dvd_mul_right _ _)
  have hn4 : n % 4 = 1 := Nat.ModEq.of_dvd h4 hnM
  rw [tested_sourceChar_at_tested_unit hU hq hB hJ s hs hn hnM,
    jacobiSym.quadratic_reciprocity_one_mod_four' (hp.odd_of_ne_two (hU q hq).ne_two) hn4,
    ← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast]

include hU hq hB hJ in
/-- **The nebentypus of a tested source is not defined modulo the complementary level.** -/
theorem source_char_not_defined [Fact q.Prime] (s : RowSources A) (hs : q ∣ s.val.level) :
    ¬ ∃ χ' : (ZMod (s.val.level / q))ˣ →* ℂˣ,
      ∀ u, s.val.char u = χ' (ZMod.unitsMap (Nat.div_dvd_of_dvd hs) u) := by
  classical
  rintro ⟨χ', hχ'⟩
  obtain ⟨hsplit, hcop⟩ := moving_split hU hq (P := P) (hS := hS)
  set M' := movingLevel P (U.erase q)
  have hp := (hU q hq).1
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; exact (hU q hq).ne_two)
  obtain ⟨n, hnq, hnM⟩ := Nat.chineseRemainder hcop (a : ZMod q).val 1
  have hnZ : (n : ZMod q) = (a : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (a : ZMod q), ZMod.natCast_eq_natCast_iff']
    exact hnq
  have hnp : n.Coprime q := (ZMod.isUnit_iff_coprime _ _).mp (hnZ.symm ▸ a.isUnit)
  have hnM' : n.Coprime M' := by rw [Nat.Coprime, hnM.gcd_eq, Nat.gcd_one_left]
  have hn : n.Coprime (movingLevel P U) := by rw [hsplit]; exact hnp.mul_right hnM'
  have hval := source_char_quadratic hU hB hJ hq s hs hn hnM
  rw [hnZ, ha] at hval
  -- the complementary level divides `M'`
  obtain ⟨M, hM, -⟩ := tested_sourceLevel_exponent_one hU hq s hs
  have hdiv : s.val.level / q ∣ M' := by
    have h1 : q * M ∣ q * M' := hM ▸ hsplit ▸ cuspSource_dvd _ s
    rw [hM, Nat.mul_div_cancel_left _ hp.pos]
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos h1
  have hone : ZMod.unitsMap (Nat.div_dvd_of_dvd hs)
      (ZMod.unitOfCoprime n (hn.of_dvd_right (cuspSource_dvd _ s))) = 1 := by
    apply Units.ext
    rw [ZMod.unitsMap_unitOfCoprime]
    rw [ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.of_dvd hdiv hnM
  rw [hχ', hone, map_one, Units.val_one] at hval
  norm_num at hval

include hU hq hB hJ in
/-- **`a_q ≠ 0`** at a tested source, from the printed absolute value. -/
theorem source_coeff_ne_zero [Fact q.Prime] (hMiy : MiyakeThm4617) (s : RowSources A)
    (hs : q ∣ s.val.level) : s.val.coeff q ≠ 0 := by
  let : NeZero s.val.level := ⟨s.val.level_ne⟩
  have h := hMiy s.val.level s.val.newform q (hU q hq).1 hs
    (source_char_not_defined hU hB hJ hq s hs)
  intro h0
  have h0' : (qExpansion 1 s.val.newform.toCuspForm).coeff q = 0 := h0
  rw [h0', norm_zero] at h
  exact (Real.sqrt_pos.mpr (by exact_mod_cast (hU q hq).1.pos)).ne h

end Row

section Component

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSource W C τ}
variable {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel P b)
  (evenBlockSeries P hS i b)}
variable [NeZero (movingLevel P U)]
variable (D : PlacedCuspLists A (evenBlockLevel_dvd (P := P)) v)
variable (hU : ∀ q ∈ U, (evenTypes W.S hS.1).Good q)
variable (hB : IsMovingCharacter P U (A none).χ)
variable (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacter P i j.val (A (some j)).χ)
variable {q : ℕ} (hq : q ∈ U) [Fact q.Prime]

/-- The quadratic residue character of `(ℤ/q)ˣ`, with values `±1` in a field. -/
def quadUnits (q : ℕ) [Fact q.Prime] (K : Type*) [Field K] : (ZMod q)ˣ →* Kˣ :=
  (Units.map (Int.castRingHom K).toMonoidHom).comp (quadraticChar (ZMod q)).toUnitHom

theorem quadUnits_apply (K : Type*) [Field K] (a : (ZMod q)ˣ) :
    (quadUnits q K a : K) = ((quadraticChar (ZMod q) (a : ZMod q) : ℤ) : K) := by
  simp [quadUnits]

theorem quadUnits_ne_one (K : Type*) [Field K] [CharZero K] (hq2 : q ≠ 2) :
    quadUnits q K ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; exact hq2)
  have e := congrArg (fun χ : (ZMod q)ˣ →* Kˣ => (χ a : K)) h
  simp only [quadUnits_apply, ha, MonoidHom.one_apply, Units.val_one] at e
  norm_num at e

include hU hq in
/-- A lift of `q` to a unit modulo the level that is one modulo `q`: the prime-to-`q`
part of the nebentypus evaluated at `q`. -/
theorem exists_centralLift (s : RowSources A) (hs : q ∣ s.val.level) :
    ∃ (u : (ZMod s.val.level)ˣ) (n : ℕ), (u : ZMod s.val.level) = n ∧ n ≡ 1 [MOD q] ∧
      n ≡ q [MOD s.val.level / q] := by
  obtain ⟨M, hM, hcop⟩ := tested_sourceLevel_exponent_one hU hq s hs
  have hp := (hU q hq).1
  obtain ⟨n, hn1, hnq⟩ := Nat.chineseRemainder hcop 1 q
  have hnp : n.Coprime q := by rw [Nat.Coprime, hn1.gcd_eq, Nat.gcd_one_left]
  have hnM : n.Coprime M := by rw [Nat.Coprime, hnq.gcd_eq]; exact hcop
  have hn : n.Coprime s.val.level := by rw [hM]; exact hnp.mul_right hnM
  refine ⟨ZMod.unitOfCoprime n hn, n, ZMod.coe_unitOfCoprime _ _, hn1, ?_⟩
  rw [hM, Nat.mul_div_cancel_left _ hp.pos]
  exact hnq

/-- The chosen central lift. -/
def centralLift (s : RowSources A) (hs : q ∣ s.val.level) : (ZMod s.val.level)ˣ :=
  (exists_centralLift hU hq s hs).choose

variable (hMiy : MiyakeThm4617)

/-- `ν₁(q) = a_q / q` in the receiving completion. -/
def unramValue (s : RowSources A) (hs : q ∣ s.val.level) : (FixedField D.w)ˣ :=
  Units.mk0 (liftE D (coeff_mem_E D s q) / (q : FixedField D.w)) (by
    refine div_ne_zero (fun h => ?_) (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)
    apply source_coeff_ne_zero hU hB hJ hq hMiy s hs
    rw [← liftE_spec D (coeff_mem_E D s q), h, map_zero])

/-- The value of the central character at `q`. -/
def centralValue (s : RowSources A) (hs : q ∣ s.val.level) : (FixedField D.w)ˣ :=
  Units.mk0 (liftE D (char_mem_E D s (centralLift hU hq s hs))) (by
    intro h
    have e := liftE_spec D (char_mem_E D s (centralLift hU hq s hs))
    rw [h, map_zero] at e
    exact (s.val.char (centralLift hU hq s hs)).ne_zero e.symm)

/-- The unramified inducing character. -/
def nu₁ (s : RowSources A) (hs : q ∣ s.val.level) : LocalCharacter q (FixedField D.w) :=
  unramChar (unramValue D hU hB hJ hq hMiy s hs)

/-- The ramified inducing character. -/
def nu₂ (s : RowSources A) (hs : q ∣ s.val.level) : LocalCharacter q (FixedField D.w) :=
  tameChar (quadUnits q (FixedField D.w))
    (centralValue D hU hq s hs * (unramValue D hU hB hJ hq hMiy s hs)⁻¹)

theorem nu₁_trivial (s : RowSources A) (hs : q ∣ s.val.level) :
    charTrivialAt q (nu₁ D hU hB hJ hq hMiy s hs) 0 :=
  (unramChar_conductor _).1

theorem nu₂_conductor (s : RowSources A) (hs : q ∣ s.val.level) :
    charConductor q (nu₂ D hU hB hJ hq hMiy s hs) 1 :=
  tameChar_conductor_one _ _ (quadUnits_ne_one _ (hU q hq).ne_two)

include hB hJ in
theorem nu_central_source (s : RowSources A) (hs : q ∣ s.val.level) :
    SourceCentralCharacterAt D.κ s (nu₁ D hU hB hJ hq hMiy s hs * nu₂ D hU hB hJ hq hMiy s hs) := by
  intro u hu n hn hnM hnZ
  rw [source_char_quadratic hU hB hJ hq s hs hn hnM, hnZ]
  have h1 : (nu₁ D hU hB hJ hq hMiy s hs u : FixedField D.w) = 1 := by
    rw [nu₁_trivial D hU hB hJ hq hMiy s hs u ⟨hu, Or.inl rfl⟩, Units.val_one]
  simp only [MonoidHom.mul_apply, Units.val_mul, h1, one_mul, nu₂, tameChar_unit _ _ u hu,
    quadUnits_apply, map_intCast]
  rfl

/-- **The local component of the source at the tested prime**, over the receiving
completion: the principal series of `nu₁`, `nu₂` with its newvector. -/
def msComponent (s : RowSources A) (hs : q ∣ s.val.level) : LocalComponent D (p := q) s where
  V := indSpace q (FixedField D.w) (nu₁ D hU hB hJ hq hMiy s hs) (nu₂ D hU hB hJ hq hMiy s hs)
  π := indAction _ _
  smooth := fun f => by
    obtain ⟨n, hn⟩ := indSpace_smooth f
    exact ⟨n, fun g hg => indAction_fix_of hn hg⟩
  admissible := fun n => princSpace_finiteDimensional n
  irreducible := ⟨indSpace_nontrivial (nu₁_trivial D hU hB hJ hq hMiy s hs)
      (nu₂_conductor D hU hB hJ hq hMiy s hs),
    indAction_irreducible (nu₁_trivial D hU hB hJ hq hMiy s hs)
      (nu₂_conductor D hU hB hJ hq hMiy s hs)⟩
  infinite := indSpace_not_finiteDimensional (nu₁_trivial D hU hB hJ hq hMiy s hs)
    (nu₂_conductor D hU hB hJ hq hMiy s hs)
  χ := nu₁ D hU hB hJ hq hMiy s hs * nu₂ D hU hB hJ hq hMiy s hs
  central := indAction_central _ _
  central_source := nu_central_source D hU hB hJ hq hMiy s hs
  v := newvec (nu₁_trivial D hU hB hJ hq hMiy s hs) (nu₂_conductor D hU hB hJ hq hMiy s hs)
  v_fixed := newvec_fixed _ _
  v_ne_zero := newvec_ne_zero _ _

/-- **Whittaker normalization at the constructed component** (tex 9841–9856). PROVED, by
construction: `msComponent` is built with `ν₁(q) = a_q / q`. The Carayol leaf at `msComponent`
(in `MsPrintedLeaves`) is GLUE: Carayol's Théorème A plus the identification of the local
component with `msComponent`. -/
theorem msComponent_whittaker (s : RowSources A) (hs : q ∣ s.val.level) :
    (msComponent D hU hB hJ hq hMiy s hs).WhittakerLeaf := by
  have h₁ := nu₁_trivial D hU hB hJ hq hMiy s hs
  have h₂ := nu₂_conductor D hU hB hJ hq hMiy s hs
  obtain ⟨ev, hev1, hinv⟩ := exists_whittaker_functional h₁ h₂ D.κ
  refine ⟨ev, hev1, hinv, ?_⟩
  refine (whittaker_diagonal h₁ h₂ D.κ ev hev1 hinv).trans ?_
  simp only [nu₁, unramChar_uniformizer, unramValue, Units.val_mk0, map_div₀, liftE_spec,
    map_natCast]

/-- **Interchange at the constructed component** (tex 9825–9827), for the half-modulus of
the positive square root. -/
theorem msComponent_interchange (s : RowSources A) (hs : q ∣ s.val.level)
    (r : (FixedField D.w)ˣ) (hr : D.κ (r : FixedField D.w) = (Real.sqrt (q : ℝ) : ℂ)) :
    (msComponent D hU hB hJ hq hMiy s hs).InterchangeLeaf (halfModulusOfRoot q r) := by
  have hsq : (r : FixedField D.w) ^ 2 = (q : FixedField D.w) := D.κ.injective (by
    rw [map_pow, hr, map_natCast]
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q))
  exact interchange (nu₁_trivial D hU hB hJ hq hMiy s hs) (nu₂_conductor D hU hB hJ hq hMiy s hs)
    _ (halfModulusOfRoot_units q r) (halfModulusOfRoot_uniformizer q r hsq)

end Component

end ZInQ.Manuscript.RC.MsAppFLocal

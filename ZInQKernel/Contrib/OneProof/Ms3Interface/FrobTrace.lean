import ZInQKernel.Contrib.OneProof.RC.TateWiring.Kummer
import ZInQKernel.Contrib.OneProof.RC.GlueSweep.AnaLevel
import ZInQKernel.Contrib.OneProof.MsAppELengths.LFunctionCoeff

/-!
# The Frobenius trace input of the post leaves, reduced to the Eichler–Shimura relation over `𝔽_r`

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-moving-character` (tex 3509–3512: `a_r` is
the coefficient of `E`; tex 3686: "`a_r ≡ tr ρ_T(σ) (mod 2^{B'})`").

`FrobeniusTrace E` (the glue statement consumed by the post leaves through the package) asks, at
every odd prime `r` at which the model `E` is good (`GoodAt E r`) and every arithmetic Frobenius
element `h` at `r`, that `tr ρ_T(h) = a_r(E)`, the `r`-th coefficient of Mathlib's
`E.LFunction`. That coefficient is computed in the tree
(`MsAppELengths.LFunction_apply_prime_of_hasGoodReduction`) as `r + 1 − #Ẽ(κ_v)` for the reduction
`Ẽ` of the chosen minimal model of `E` over `ℚ_v`, `v` the place over `r`, as soon as that minimal
model has good reduction. Two steps separate the two statements:

1. **`GoodAt E r` ⇒ the minimal model at `r` has good reduction.** PROVED here
   (`minimal_hasGoodReduction_of_goodAt`): `GoodAt` makes the model itself integral over `ℤ_r`
   with unit discriminant, hence minimal with good reduction (`hasGoodReduction_of_goodAt`), and
   good reduction passes to the chosen minimal model (`hasGoodReduction_minimal`); the place over
   `r` is the place with natural generator `r` (`natGenerator_eq_of_natCast_mem`,
   `exists_place_over`).
2. **`tr ρ_T(Fr_r) = r + 1 − #Ẽ(𝔽_r)`.** Not provable in the tree: it needs the `2`-adic Tate
   module of the reduction `Ẽ` over `𝔽̄_r`, the identification `T₂E ≅ T₂Ẽ` compatible with the
   decomposition group (Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Prop. VII.3.1(b),
   p. 192, and Prop. VII.4.1, p. 195), the `r`-power Frobenius endomorphism `φ` of `Ẽ` and
   `tr φ_2 = 1 + r − #Ẽ(𝔽_r)` (Silverman, Thm V.2.3.1, p. 142, with Remark V.2.6, p. 144;
   Prop. III.8.6), none of which is formalized. It is isolated as the named statement
   `TateTraceMinimalReduction E` (an input, never assumed globally), stated with exactly the point
   count of the tree's L-function coefficient.

Results:

* `natGenerator_eq_of_natCast_mem`, `exists_place_over` (PROVED);
* `placeBaseChange` (definition: `E` over `ℚ_v` with the completion's own `ℚ`-algebra structure,
  the one of the L-function), `hasGoodReduction_baseChange_congr` (PROVED: good reduction does not
  depend on the `ℚ`-algebra structure);
* `minimal_hasGoodReduction_of_goodAt` (PROVED): step 1;
* `TateTraceMinimalReduction` (definition, the isolated input of step 2) and
  `EichlerShimuraReduction` (its form for every curve over `ℚ`);
* **`frobeniusTrace_of_tateTrace`** (PROVED): `TateTraceMinimalReduction E → FrobeniusTrace E`;
* **`frobeniusTrace_of_eichlerShimura`** (PROVED): `FrobeniusTrace E` for every `E` from the one
  global statement.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Interface

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.PrintsArith (GalQ TateMod tateRep)

/-! ### The place of `ℚ` over a prime -/

/-- **The natural generator of a place containing a prime `r` is `r`.** PROVED. -/
theorem natGenerator_eq_of_natCast_mem {r : ℕ} (hr : r.Prime) {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : ((r : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) : Rat.HeightOneSpectrum.natGenerator v = r := by
  have hmem : ((r : ℕ) : ℤ) ∈ Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) v.asIdeal := by
    have := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) hv
    simpa using this
  have hdvd := (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mpr hmem
  exact (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator v) hr).mp hdvd

/-- **Every prime `r` lies in some place of `ℚ`.** PROVED. -/
theorem exists_place_over {r : ℕ} (hr : r.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), ((r : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
  set e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  let I : Ideal (𝓞 ℚ) := Ideal.comap e (Ideal.span {((r : ℕ) : ℤ)})
  have hspan : (Ideal.span {((r : ℕ) : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hr.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hr)
  have hI : I.IsPrime := Ideal.comap_isPrime e _
  have hmem : ((r : ℕ) : 𝓞 ℚ) ∈ I := by
    show e ((r : ℕ) : 𝓞 ℚ) ∈ Ideal.span {((r : ℕ) : ℤ)}
    rw [map_natCast]
    exact Ideal.subset_span rfl
  have hne : I ≠ ⊥ := by
    intro h
    have h0 : ((r : ℕ) : 𝓞 ℚ) = 0 := by
      have := hmem
      rw [h, Ideal.mem_bot] at this
      exact this
    have h1 : e ((r : ℕ) : 𝓞 ℚ) = 0 := by rw [h0, map_zero]
    rw [map_natCast] at h1
    exact hr.ne_zero (by exact_mod_cast h1)
  exact ⟨⟨I, hI, hne⟩, hmem⟩

/-! ### Step 1: `GoodAt` gives good reduction of the minimal model -/

/-- **`E` over the completion `ℚ_v`**, with the completion's own `ℚ`-algebra structure (the one of
Mathlib's L-function and of the tree's coefficient computation). Kind: definition. -/
abbrev placeBaseChange (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    WeierstrassCurve (v.adicCompletion ℚ) :=
  @WeierstrassCurve.baseChange ℚ _ E (v.adicCompletion ℚ) _
    (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v)

/-- **Good reduction of a base change does not depend on the `ℚ`-algebra structure** (there is at
most one). PROVED. -/
theorem hasGoodReduction_baseChange_congr {K' : Type*} [Field K'] {R : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K'] [IsFractionRing R K']
    (E : WeierstrassCurve ℚ) (i₁ i₂ : Algebra ℚ K')
    (h : letI := i₁; (E.baseChange K').HasGoodReduction R) :
    letI := i₂; (E.baseChange K').HasGoodReduction R := by
  cases Subsingleton.elim i₁ i₂; exact h

/-- **A model good at `r` has a minimal model of good reduction at the place over `r`**: from
`GoodAt E r` (integral coefficients and unit discriminant at `r`) the model is minimal with good
reduction over `ℤ_r` (`hasGoodReduction_of_goodAt`), and good reduction passes to the chosen
minimal model (`hasGoodReduction_minimal`). PROVED. -/
theorem minimal_hasGoodReduction_of_goodAt {E : WeierstrassCurve ℚ} {r : ℕ} (hr : r.Prime)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ((r : ℕ) : 𝓞 ℚ) ∈ v.asIdeal)
    (hg : Nonvanishing.GoodAt E r) :
    ((placeBaseChange E v).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have hg' : Nonvanishing.GoodAt E (Rat.HeightOneSpectrum.natGenerator v) := by
    rw [natGenerator_eq_of_natCast_mem hr hv]; exact hg
  exact @ZInQ.Manuscript.MsAppELengths.hasGoodReduction_minimal _ _ _ _ _ _ _ _ _
    (hasGoodReduction_baseChange_congr _ _ _ (GlueSweep.Ana.hasGoodReduction_of_goodAt v hg'))

/-! ### Step 2: the isolated statement -/

/-- **The trace of an arithmetic Frobenius on the `2`-adic Tate module is `r + 1 − #Ẽ(𝔽_r)`**
(the Eichler–Shimura relation for elliptic curves over finite fields, transported by reduction;
tex 3509–3512, 3686). For every odd prime `r` at which the model `E` is good, every arithmetic
Frobenius element `h ∈ G_ℚ` at `r` and the place `v` of `ℚ` over `r`, the trace of `ρ_T(h)` on
`T₂E` is `r + 1 − #Ẽ(κ_v)`, `Ẽ` the reduction of the chosen minimal model of `E` over `ℚ_v` (the
point count of Mathlib's local polynomial).

Printed: J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Prop. VII.3.1(b),
p. 192, and Prop. VII.4.1, p. 195 (for `r` odd and good reduction, `T₂E ≅ T₂Ẽ` compatibly with the
decomposition group, an arithmetic Frobenius acting as the `r`-power Frobenius `φ` of `Ẽ`), with
Thm V.2.3.1, p. 142, and Remark V.2.6, p. 144 (`tr φ_2 = 1 + r − #Ẽ(𝔽_r)`). The Tate module of the
reduction and the Frobenius endomorphism are not formalized, so this is an input. Kind: definition
(the isolated statement). -/
def TateTraceMinimalReduction (E : WeierstrassCurve ℚ) : Prop :=
  ∀ (r : ℕ), r.Prime → r ≠ 2 → Nonvanishing.GoodAt E r → ∀ h : GalQ,
    ZInQ.Contrib.ChebFD.C10.IsFrobAt h r → ∀ v : HeightOneSpectrum (𝓞 ℚ),
      ((r : ℕ) : 𝓞 ℚ) ∈ v.asIdeal →
        LinearMap.trace ℤ_[2] (TateMod E 2) (tateRep E 2 h) =
          ((((r : ℕ) : ℤ) + 1 -
            (Nat.card (((placeBaseChange E v).minimal
              (v.adicCompletionIntegers ℚ)).reduction
                (v.adicCompletionIntegers ℚ)).toAffine.Point : ℤ) : ℤ) : ℤ_[2])

/-- **`TateTraceMinimalReduction` for every curve over `ℚ`**: the single global form of the
isolated statement (Silverman VII.3.1(b), VII.4.1, V.2.3.1). Kind: definition. -/
def EichlerShimuraReduction : Prop :=
  ∀ E : WeierstrassCurve ℚ, TateTraceMinimalReduction E

/-! ### The adapter -/

/-- **`FrobeniusTrace E` from the isolated statement**: at an odd good prime `r`, the minimal model
at the place `v` over `r` has good reduction (step 1, PROVED), so the tree's computation of the
L-function coefficient gives `a_r = r + 1 − #Ẽ(κ_v)`, which is the trace by
`TateTraceMinimalReduction E`. PROVED. -/
theorem frobeniusTrace_of_tateTrace {E : WeierstrassCurve ℚ} (hA : TateTraceMinimalReduction E) :
    TateWiring.FrobeniusTrace E := by
  intro r hr hr2 hg h hF
  obtain ⟨v, hv⟩ := exists_place_over hr
  have hk := ZInQ.Manuscript.MsAppELengths.LFunction_apply_prime_of_hasGoodReduction E hr v hv
    (minimal_hasGoodReduction_of_goodAt hr v hv hg)
  have ht := hA r hr hr2 hg h hF v hv
  rw [ht, hk]

/-- **`FrobeniusTrace E` for every `E` from the global statement.** PROVED. -/
theorem frobeniusTrace_of_eichlerShimura (hES : EichlerShimuraReduction) (E : WeierstrassCurve ℚ) :
    TateWiring.FrobeniusTrace E :=
  frobeniusTrace_of_tateTrace (hES E)

end ZInQ.Contrib.OneProof.Ms3Interface

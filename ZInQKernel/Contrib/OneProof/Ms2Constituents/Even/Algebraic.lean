import ZInQKernel.Contrib.OneProof.Ms2Constituents.Indep
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.GlobalIndep

/-!
# Descent of the constituent coordinates to the algebraic numbers

Lane N4-EVEN. The coefficient field of the even model receives the algebraic numbers `ℚ̄ ⊆ ℂ`
(`QbarC`), not `ℂ`. All constituent sequences have algebraic values (`seq_mem`), and the
coordinates of an algebraic sequence in the span of an independent family of algebraic
sequences are algebraic (`descend_coeffs`, PROVED: a vector outside the span over `ℚ̄` would stay
independent over `ℂ`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.Global

open ZInQ.Contrib.G9.PkgI4 HeckeRing.GL2 Polynomial
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA (degen)
open ZInQ.Manuscript.RC.Ms2Constituents

/-- The algebraic numbers inside `ℂ`. -/
abbrev QbarC : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

theorem mem_QbarC_iff {x : ℂ} : x ∈ QbarC ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff

theorem mem_QbarC_of_mem {E : IntermediateField ℚ ℂ} [NumberField E] {x : ℂ} (hx : x ∈ E) :
    x ∈ QbarC := by
  rw [mem_QbarC_iff]
  have h : IsAlgebraic ℚ (⟨x, hx⟩ : E) := Algebra.IsAlgebraic.isAlgebraic _
  exact IsAlgebraic.algebraMap (A := ℂ) h

theorem mem_QbarC_of_pow {x : ℂ} {n : ℕ} (hn : 0 < n) (h : x ^ n = 1) : x ∈ QbarC := by
  rw [mem_QbarC_iff]
  refine IsIntegral.isAlgebraic ⟨X ^ n - C 1, monic_X_pow_sub_C 1 hn.ne', ?_⟩
  simp [h]

theorem natCast_mem_QbarC (n : ℕ) : (n : ℂ) ∈ QbarC := natCast_mem _ n

/-- Values of a Dirichlet character are algebraic. -/
theorem char_mem_QbarC {u : ℕ} (χ : DirichletCharacter ℂ u) (a : ZMod u) : χ a ∈ QbarC := by
  by_cases ha : IsUnit a
  · obtain ⟨w, rfl⟩ := ha
    have hfin : ∃ n, 0 < n ∧ w ^ n = 1 := by
      by_cases hu : u = 0
      · subst hu
        -- `(ZMod 0)ˣ = ℤˣ` has order two
        exact ⟨2, two_pos, Int.units_sq w⟩
      · have : NeZero u := ⟨hu⟩
        exact ⟨orderOf w, orderOf_pos w, pow_orderOf_eq_one w⟩
    obtain ⟨n, hn, hw⟩ := hfin
    refine mem_QbarC_of_pow hn ?_
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hw, Units.val_one, map_one]
  · rw [MulChar.map_nonunit χ ha]; exact zero_mem _

theorem degen_mem {A : ℕ → ℂ} (hA : ∀ m, A m ∈ QbarC) (d n : ℕ) : degen A d n ∈ QbarC := by
  unfold degen; split_ifs
  · exact hA _
  · exact zero_mem _

/-- **All constituent sequences have algebraic values** (PROVED, given that the coefficient
fields of the newforms are number fields). -/
theorem seq_mem (hnf : ∀ (M : ℕ) [NeZero M] (f : Newform M 2),
      NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF M 2))) :
    ∀ (k : GDatum) (n : ℕ), k.seq n ∈ QbarC
  | .inl k, n => by
      have := hnf k.M k.f
      exact degen_mem (fun m => mem_QbarC_of_mem (DSCoeffExt.coeff_mem_coeffField _ m)) _ _
  | .inr (.inl e), n => by
      refine degen_mem (fun m => ?_) _ _
      unfold sigmaPsiPhi
      exact sum_mem fun d _ => mul_mem (mul_mem (char_mem_QbarC _ _) (char_mem_QbarC _ _))
        (natCast_mem_QbarC d)
  | .inr (.inr t), n => by
      show trivialEisSeq t.t n ∈ QbarC
      unfold trivialEisSeq
      refine sub_mem (natCast_mem_QbarC _) (mul_mem (natCast_mem_QbarC _) ?_)
      exact degen_mem (fun m => natCast_mem_QbarC _) _ _

/-- The sequence with values in `ℚ̄`. -/
def seqQ (hnf : ∀ (M : ℕ) [NeZero M] (f : Newform M 2),
      NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF M 2))) (k : GDatum)
    (n : {n : ℕ // n ≠ 0}) : QbarC :=
  ⟨k.seq n, seq_mem hnf k n⟩

/-- **The global family is independent over `ℚ̄`** (PROVED). -/
theorem linearIndependent_seqQ (h : ModularGaloisLeaves) :
    LinearIndependent QbarC (seqQ fun _ _ f => h.numberField_newform f) :=
  linearIndependent_of_map (algebraMap QbarC ℂ) _ (linearIndependent_global h)

variable {E L : Type*} [Field E] [Field L] {I X : Type*}

/-- **Coordinates of an `E`-valued vector in the span of an independent `E`-valued family are
in `E`** (PROVED). -/
theorem descend_coeffs (ι : E →+* L) (s : I → X → E) (b : X → E)
    (hind : LinearIndependent L (fun i x => ι (s i x))) (c : I →₀ L)
    (hc : (c.sum fun i a => a • fun x => ι (s i x)) = fun x => ι (b x)) :
    ∃ c' : I →₀ E, ∀ i, ι (c' i) = c i := by
  classical
  have hE := linearIndependent_of_map ι s hind
  have hb : b ∈ Submodule.span E (Set.range s) := by
    by_contra hb
    have hopt : LinearIndependent E (fun o : Option I => o.casesOn' b s) :=
      linearIndependent_option'.mpr ⟨hE, hb⟩
    have hL := linearIndependent_map_of_linearIndependent ι _ hopt
    have hL' : LinearIndependent L (fun o : Option I =>
        o.casesOn' (fun x => ι (b x)) (fun i x => ι (s i x))) := by
      convert hL using 1
      funext o x
      cases o <;> rfl
    have := (linearIndependent_option'.mp hL').2
    apply this
    rw [← hc]
    exact Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩
  obtain ⟨c', hc'⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hb
  refine ⟨c', fun i => ?_⟩
  let d : I →₀ L := c'.mapRange ι (map_zero ι)
  have e1 : (d.sum fun i a => a • fun x => ι (s i x)) =
      c'.sum (fun i a => ι a • fun x => ι (s i x)) :=
    Finsupp.sum_mapRange_index (fun i => zero_smul L _)
  have hd : Finsupp.linearCombination L (fun i x => ι (s i x)) d =
      Finsupp.linearCombination L (fun i x => ι (s i x)) c := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, hc, e1]
    funext x
    rw [← hc']
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  have := congrArg (fun f : I →₀ L => f i) (hind hd)
  simpa [d] using this

end ZInQ.Manuscript.RC.Ms2Constituents.Global

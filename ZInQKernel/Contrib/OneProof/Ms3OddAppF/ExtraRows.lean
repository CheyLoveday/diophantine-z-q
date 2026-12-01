import ZInQKernel.Contrib.OneProof.Ms2OddSide.OddFilter
import ZInQKernel.Contrib.OneProof.MsOddModel.Phases

/-!
# The (O.7) rows at the extra indices of the intrinsic odd filter (lane T8-A)

Manuscript `diophantine_zq.tex`, Proposition `ex:app-theta-comparison` and its proof
(tex 9100–9135): (O.7) holds for every positive squarefree `D` in the fixed odd filter with
`(D/ℓ₀) = 1`, with `λ_M(LP_D)` of the Heegner datum of `D` itself; the proof uses that `D h_*` is
an odd fundamental discriminant split at every prime of `2N`, that `(D, h_*) = 1`, and the fixed
unit filters. The primes of `k` do not resieve the intrinsic odd source (tex 9471–9489, esp.
9487–9489; tex 10588–10596).

## Where the repository's (O.7) chain uses admissibility

The actual rows of the chain (`ThetaBound.actualRowsAt`, `AtkinSign.actualRowFamily`,
`O7Residual.actualRowFamily`, `O7Assemble.actualRows`) are indexed by `hD : W.admissible i D`.
The admissibility is consumed at exactly two places:

* `O7Assemble.admissibleAt` (the support record `AdmissibleD` of the actual stage): it reads
  `W.prepared D` (from `StagesFrom`), then only `I.hprep D : Prepared (Ecurve ℓ) W.hstar D`
  (positive, squarefree, a unit square at every prime of `2N`, prime to `h_*`), the genus partner
  `I.hgp` (independent of `D`), and the stage test `(D/ℓ₀) = 1`
  (`O7Assemble.admissible_of_prepared`);
* `ThetaBound.selectedRow`: it reads `W.prepared D` for positivity and for the row-total
  selection `sel` of the genus instance.

Everything after these two steps (`O7Residual.datumAtActual`, the point inputs, the CM diagram,
`DatumAt.representative`) is stated for an arbitrary record `AdmissibleD` and an arbitrary
selected datum `t` with `I.selG n = some t`. The exclusion of the primes of `W.S` outside the unit
support is therefore irrelevant to the Heegner/CM construction (confirmed): `Prepared` asks only
the unit conditions at `2N` and coprimality with `h_*`, which `positivePrepared Sunit` gives as
soon as the primes of `2 · |h_*| · N` lie in `Sunit` (`prepared_of_intrinsicFilter`, PROVED).

## Contents

* `prepared_of_intrinsicFilter` (PROVED): the intrinsic unit filter gives `Prepared`.
* `admOdd` (PROVED): the support record `AdmissibleD` at every index of the intrinsic odd filter.
* `selectedRowOdd` (definition): the selected datum at an index of the intrinsic odd filter,
  from the selection condition `selOdd` on the genus instance (same kind as `sel`).
* `RowReferenceOdd` (interface, the same fields as `ThetaBound.RowReference`, with the same
  printed sources, all UNREAD: Voight Prop. 14.6.7; Cornut–Jetchev Cor. 4.1, §3.6, §4.10; the
  integral CM diagram), indexed by membership in the intrinsic odd filter.
* `datumOdd` (definition): the actual row `DatumAt` of the actual stage at every such index.
* `extraO7_of_rows` (PROVED): `Ms2OddSide.ExtraO7` from `selOdd` and `RowReferenceOdd`, for any
  label data whose odd filter at `θ` is `positivePrepared Sunit ∧ stageTest`; hence
  `OddFilterCoeff` (`oddFilterCoeff_of_rows`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility

namespace ZInQ.Contrib.OneProof.Ms3OddAppF

open ZInQ.Manuscript.RC.ThetaBound
open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin PicardFibers Eichler Adelic ThetaJoin

/-! ## The intrinsic unit filter gives the prepared conditions -/

/-- A `p`-adic square that is a `p`-adic unit integer is a square modulo `p` (PROVED). -/
theorem zmod_isSquare_of_padic {p : ℕ} [Fact p.Prime] {n : ℤ} (hp : ¬ (p : ℤ) ∣ n)
    (h : IsSquare (n : ℚ_[p])) : IsSquare (n : ZMod p) := by
  obtain ⟨x, hx⟩ := h
  have h1 : ‖(n : ℚ_[p])‖ = 1 := by
    have hle := Padic.norm_int_le_one (p := p) n
    have hlt : ¬ ‖(n : ℚ_[p])‖ < 1 := fun h => hp (Padic.norm_intCast_lt_one_iff.mp h)
    exact le_antisymm hle (not_lt.mp hlt)
  have hx1 : ‖x‖ ≤ 1 := by
    have hxx : ‖x‖ * ‖x‖ = 1 := by rw [← norm_mul, ← hx, h1]
    by_contra hc
    have hc' : (1 : ℝ) < ‖x‖ := lt_of_not_ge hc
    have h2 := mul_lt_mul' hc'.le hc' zero_le_one (zero_lt_one.trans hc')
    rw [one_mul, hxx] at h2
    exact lt_irrefl _ h2
  let y : ℤ_[p] := ⟨x, hx1⟩
  have hy : (n : ℤ_[p]) = y * y := by
    apply Subtype.ext
    rw [PadicInt.coe_mul, PadicInt.coe_intCast]
    exact hx
  refine ⟨PadicInt.toZMod y, ?_⟩
  rw [← map_mul, ← hy, map_intCast]

/-- The unit-squareclass test at a prime gives the genus-side `SquareAt` (PROVED). -/
theorem squareAt_of_unit {p : ℕ} (hp : p.Prime) {n : ℤ} (hnd : ¬ (p : ℤ) ∣ n)
    (hsq : ZInQ.Manuscript.RC.Nonvanishing.IsSquareAt p (n : ℚ)) : SquareAt p n := by
  refine ⟨hnd, fun h2 => ?_, fun _ => ?_⟩
  · subst h2
    have hodd : Odd n := Int.odd_iff.mpr (by omega)
    exact ZInQ.Manuscript.RC.Nonvanishing.modEq_eight_of_isSquareAt_two hodd odd_one
      (by simpa using hsq)
  · have : Fact p.Prime := ⟨hp⟩
    have h := hsq this
    rw [Rat.cast_intCast] at h
    exact zmod_isSquare_of_padic hnd h

/-- **The intrinsic unit filter gives `Prepared`** (PROVED): a positive squarefree parameter that
is a unit square at every prime of `Sunit` is prepared, as soon as `Sunit` contains the primes of
`2N` and of `h_*`. No condition at the primes outside `Sunit` (e.g. the primes of `k`) is used. -/
theorem prepared_of_intrinsicFilter {E : WeierstrassCurve ℚ} {hstar : ℤ} {Sunit : Finset ℕ}
    {n : ℤ} (h2N : ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel E → p ∈ Sunit)
    (hh : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ hstar → p ∈ Sunit) (hn : positivePrepared Sunit n) :
    Prepared E hstar n := by
  obtain ⟨hpos, hsf, hloc⟩ := hn
  refine ⟨hpos, hsf, fun p hp hd => ?_, ?_⟩
  · obtain ⟨hnd, hsq⟩ := hloc p (h2N p hp hd)
    exact squareAt_of_unit hp hnd hsq
  · rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have h1 : (p : ℤ) ∣ n := (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_left n hstar)
    have h2 : (p : ℤ) ∣ hstar :=
      (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_right n hstar)
    exact (hloc p (hh p hp h2)).1 h1

/-! ## The rows at the intrinsic odd filter -/

attribute [local irreducible] StageKummer.datumOnModel ringClassArtinEquiv GoodRow.specialFibre

section Glue

variable {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstance W) {L : ℕ} (s : StageKummer.Setup I L)
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  (F : ConsumerNewform I) (hr : ∃ c : ℚ, (c : ℂ) = I.κ)
  (π : (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading)
  (hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ)
  (han : ∀ τ : UpperHalfPlane, projectiveValue
    (((X0Model3.model (StageKummer.level ℓ)).complexPoint τ).comp π hQ).val =
      phiAn ((EcurveZ ℓ)⁄ℚ) (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ)) I.Lat I.κ τ)
  {R : ℕ → Type} [∀ i, CommRing (R i)] [∀ i, Algebra (R i) ℚ]
  {m : ℕ} (hN : 0 < StageKummer.level ℓ)
  (hcop : ∀ i, (StageKummer.level ℓ).Coprime (s.q.stage i).p)
  (H : ∀ i, DiscriminantData m (StageKummer.level ℓ) (s.q.stage i).p)
  (hm : (m : ℤ) = -W.hstar) {ap : ℕ → ℤ} {X : ℕ → PMAdelic.CoarseFibre}
  (J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN (hcop i) (X i))
  (O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN (hcop i) (X i) (J i))
  (G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.place s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) π hQ))
  (relations : ∀ i, (G i).Relations ap)
  (cusps : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
      (J0Cusps.algebraicCuspClass (StageKummer.level ℓ)) ∧ ∀ i, (G i).KillsTranslation L)
  {Sunit : Finset ℕ}
  (hSunit : ∀ p : ℕ, p.Prime → p ∣ 2 * m * StageKummer.level ℓ → p ∈ Sunit)

omit [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] in
include hm hSunit in
/-- The intrinsic unit filter at `Sunit ⊇ primes(2 · m · N)` gives `Prepared` at `h_*`
(PROVED). -/
theorem prepared_of_filter {n : ℤ} (hp : positivePrepared Sunit n) :
    Prepared (Ecurve ℓ) W.hstar n := by
  have hN_eq : CST.newformLevel (Ecurve ℓ) = StageKummer.level ℓ := by
    rw [StageKummer.level, EcurveZ_baseChange]
  refine prepared_of_intrinsicFilter (fun p hpp hd => ?_) (fun p hpp hd => ?_) hp
  · rw [hN_eq] at hd
    exact hSunit p hpp (by
      rcases hpp.dvd_mul.mp hd with h1 | h1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
      · exact dvd_mul_of_dvd_right h1 _)
  · have hm' : (p : ℤ) ∣ (m : ℤ) := by
      rw [hm]
      exact (dvd_neg).mpr hd
    exact hSunit p hpp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Int.natCast_dvd_natCast.mp hm') _) _)

include hSunit in
/-- **The support record at an index of the intrinsic odd filter** (PROVED): the record
`AdmissibleD` of the actual stage, exactly as `O7Assemble.admissibleAt` builds it, from the
intrinsic filter instead of admissibility. -/
theorem admOdd (i : ℕ) (n : ℕ) (hp : positivePrepared Sunit (n : ℤ))
    (ht : stageTest s.q i (n : ℤ)) :
    AdmissibleD (actualStage s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i))
        (adaptOperators (O i))
      (fibreRow I s F hr π hQ han G relations i)) (n : ℤ) := by
  have hprep := prepared_of_filter hm hSunit hp
  have hg := I.hgp
  have hN_eq : CST.newformLevel (Ecurve ℓ) = StageKummer.level ℓ := by
    rw [StageKummer.level, EcurveZ_baseChange]
  have hm' : -((actualStage s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i))
      (adaptOperators (O i))
      (fibreRow I s F hr π hQ han G relations i)).weights.m : ℤ) = W.hstar := by
    change -(m : ℤ) = W.hstar
    rw [hm, neg_neg]
  exact admissible_of_prepared hN_eq (hm'.symm ▸ hprep) (hm'.symm ▸ hg) ht

variable (selOdd : ∀ i (n : ℕ), positivePrepared Sunit (n : ℤ) → stageTest s.q i (n : ℤ) →
  (I.selG (n : ℤ)).isSome)

/-- **The selected datum at an index of the intrinsic odd filter** (definition), from the
selection condition `selOdd` (the genus selection has a value at every index of the intrinsic odd
filter; same kind as `sel`). -/
def selectedRowOdd (i : ℕ) (n : ℕ) (hp : positivePrepared Sunit (n : ℤ))
    (ht : stageTest s.q i (n : ℤ)) :
    {t : HeegnerDatum (Ecurve ℓ) I.f I.Lat I.κ ((n : ℤ) * W.hstar) 1 W.hstar //
      I.selG (n : ℤ) = some t} :=
  ⟨(I.selG (n : ℤ)).get (selOdd i n hp ht), (Option.some_get _).symm⟩

section RowReference

variable (i : ℕ) (n : ℕ) (hp : positivePrepared Sunit (n : ℤ)) (ht : stageTest s.q i (n : ℤ))

/-- **The selected-row inputs at an index of the intrinsic odd filter**: the same fields as
`ThetaBound.RowReference` (the embedding of the selected field into the quaternion algebra of the
stage, Voight, *Quaternion Algebras*, Prop. 14.6.7, UNREAD; the reference orientation; the coarse
CM reductions and their identification with the reference orbit, Cornut–Jetchev Cor. 4.1 and
§3.6, UNREAD; the integral CM diagram, Cornut–Jetchev §4.10, UNREAD, and the manuscript's CM
reduction data), at the selected datum `selectedRowOdd` and the support record
`admOdd`, indexed by membership in the intrinsic odd filter. -/
structure RowReferenceOdd where
  /-- The selected field inside the quaternion algebra at this stage. -/
  embedding :
    let t := StageKummer.chosenDatum (I := I) (D := (n : ℤ))
      (selectedRowOdd I s selOdd i n hp ht).val
    let := t.field
    let := t.nf
    t.K →ₐ[ℚ] B (-1) (-((s.q.stage i).p : ℚ))
  /-- The orientation of the reference reduction. -/
  ref : Orientations (StageKummer.level ℓ).primeFactors.card
  /-- The coarse CM reductions. -/
  r : let t := (selectedRowOdd I s selOdd i n hp ht).val
    let A := admOdd I s F hr π hQ han hN hcop H hm J O G relations hSunit i n hp ht
    (supportAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i))
      (fibreRow I s F hr π hQ han G relations i) A t).classGroup → (X i).Point
  /-- Geometric conductor-one reduction compared with the reference orbit. -/
  hCM : let t := (selectedRowOdd I s selOdd i n hp ht).val
    let S := fibreRow I s F hr π hQ han G relations i
    let A := admOdd I s F hr π hQ han hN hcop H hm J O G relations hSunit i n hp ht
    ∀ c, r c = ((J i).idealClasses (Visibility.ThetaStage.zc
      (orbitsAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i)) S
          A t embedding
        (chartAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i)) S
            A t embedding)
        (realizationsAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators
            (O i)) S A t
          embedding)).param (ref, c))).val
  /-- Comparison with the actual geometric source and elliptic lifts. -/
  diagram : let t := (selectedRowOdd I s selOdd i n hp ht).val
    let S := fibreRow I s F hr π hQ han G relations i
    let A := admOdd I s F hr π hQ han hN hcop H hm J O G relations hSunit i n hp ht
    CMDiagram (C := EcurveZ ℓ) (StageKummer.chosenDatum (I := I) (D := (n : ℤ)) t)
      (StageKummer.place s i)
      (StageKummer.chosenDatumPlace s i t
        (show stageTest s.q i (n : ℤ) from A.detecting))
      (StageKummer.goodAt s i) π hQ (G i) r
      (artinLabelAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O
          i)) S A t)

/-- The pointwise specialization premise, from the integral CM diagram (PROVED; the proof of
`ThetaBound.hpiRow`). -/
theorem hpiOdd
    (P : RowReferenceOdd I s F hr π hQ han hN hcop H hm J O G relations hSunit selOdd i n hp ht) :
    let t := (selectedRowOdd I s selOdd i n hp ht).val
    let S := fibreRow I s F hr π hQ han G relations i
    let A := admOdd I s F hr π hQ han hN hcop H hm J O G relations hSunit i n hp ht
    ∀ c, (PMAdelic.geometricInput (adaptComparison (J i)) (adaptOperators (O i)) S).specialize
        (.inl (P.r c)) =
      StageKummer.reduceDatum s i t (show stageTest s.q i (n : ℤ) from A.detecting)
        (conjugate (StageKummer.chosenDatum (I := I) (D := (n : ℤ)) t)
          (artinLabelAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators
              (O i)) S A t c)) :=
  fun c => by
    rw [(G i).specialize_eq_value (J i) (O i) (normalized' I F hr π hQ han)
      (formAt I F).2.property.2 (relations i)]
    exact hpi_of_cmDiagram (C := EcurveZ ℓ) _ _ _ _ π hQ (G i) P.r _ P.diagram han c

/-- **The actual row at an index of the intrinsic odd filter** (definition):
`O7Residual.datumAtActual` at the support record `admOdd`, the selected datum `selectedRowOdd`
and the point inputs of `RowReferenceOdd`; the signs are those of the signed special fibre and the
cusp translation is killed (`hCuspRow`). -/
def datumOdd
    (P : RowReferenceOdd I s F hr π hQ han hN hcop H hm J O G relations hSunit selOdd i n hp ht) :
    DatumAt (actualStages I s F hr π hQ han hN hcop H hm J O G relations i) (n : ℤ)
      (lamOf W.Mθ L I.selG s.ev i (n : ℤ)) :=
  datumAtActual s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i))
    (fibreRow I s F hr π hQ han G relations i)
    (admOdd I s F hr π hQ han hN hcop H hm J O G relations hSunit i n hp ht)
    (selectedRowOdd I s selOdd i n hp ht).val P.embedding (fun _ => rfl)
    (hCuspRow I s F hr π hQ han hN hcop J O G relations cusps i) P.ref (fun c => .inl (P.r c))
    (selectedRowOdd I s selOdd i n hp ht).property (fun c => congrArg Sum.inl (P.hCM c))
    (hpiOdd I s F hr π hQ han hN hcop H hm J O G relations hSunit selOdd i n hp ht P)

end RowReference

end Glue

/-! ## (O.7) at the extra indices for a faithful theta-side input -/

section Faithful

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithful I s) {Sunit : Finset ℕ}
  (hSunit : ∀ p : ℕ, p.Prime → p ∣ 2 * Φ.m * StageKummer.level ℓ → p ∈ Sunit)
  (selOdd : ∀ i (n : ℕ), positivePrepared Sunit (n : ℤ) → stageTest s.q i (n : ℤ) →
    (I.selG (n : ℤ)).isSome)

/-- **The extended row references of a faithful input** (interface): `RowReferenceOdd` at every
extra index of the intrinsic odd filter (in the filter, not an admissible row), at the inputs of
`Φ`. -/
abbrev RefsOdd : Type :=
  ∀ i (n : ℕ) (hp : positivePrepared Sunit (n : ℤ)) (ht : stageTest s.q i (n : ℤ)),
    ¬ W.admissible i (n : ℤ) →
    RowReferenceOdd I s Φ.F Φ.hr (scaleπ I Φ.hr) (scaleQ I Φ.hr) (scale_an I Φ.hr) Φ.hN Φ.hcop
      Φ.H Φ.hm Φ.J Φ.O Φ.G Φ.relations hSunit selOdd i n hp ht

/-- **The actual row of `Φ` at an extra index** (definition). -/
def rowOddAt (refsOdd : RefsOdd Φ hSunit selOdd) (i : ℕ) (n : ℕ)
    (hp : positivePrepared Sunit (n : ℤ)) (ht : stageTest s.q i (n : ℤ))
    (hw : ¬ W.admissible i (n : ℤ)) :
    DatumAt (Φ.stage i) (n : ℤ) (lamOf W.Mθ L I.selG s.ev i (n : ℤ)) :=
  datumOdd I s Φ.F Φ.hr (scaleπ I Φ.hr) (scaleQ I Φ.hr) (scale_an I Φ.hr) Φ.hN Φ.hcop Φ.H Φ.hm
    Φ.J Φ.O Φ.G Φ.relations ⟨Φ.elkik, Φ.kills⟩ hSunit selOdd i n hp ht (refsOdd i n hp ht hw)

/-- **(O.7) at the extra indices, transported to any datum with the same stage** (PROVED): for a
datum `W'` with the precision, `h_*` and bound coefficient of `Φ` at `θ`, whose admissible rows
contain those of `W`, a theta side `T` with the coefficients of `Φ.theta` at `θ`, and a label data
whose odd filter at `θ` is `positivePrepared Sunit ∧ stageTest`, the field `ext` holds. The root
of unity is the reference phase of the actual row at the index. -/
theorem oddFilterCoeff_of_rows' (refsOdd : RefsOdd Φ hSunit selOdd) {W' : WData ℓ}
    (D : AddressGenuine.LabelData W') (T : Visibility.ThetaSide W'.toRCData Φ.Coeff) (θ : ℕ)
    (hT : ∀ x, Visibility.thetaCoeff (T.S θ) x = Visibility.thetaCoeff (Φ.theta.S θ) x)
    (hM : W'.Mθ θ = W.Mθ θ) (hh : W'.hstar = W.hstar)
    (haθ : ∀ d : ℤ, W'.aθ θ d = (boundData s (StageKummer.level ℓ)).aθ θ d)
    (hadm : ∀ d : ℤ, W.admissible θ d → W'.admissible θ d)
    (hD : ∀ d : ℤ, D.oddAdmissible θ d ↔ positivePrepared Sunit d ∧ stageTest s.q θ d) :
    MsOddModel.OddFilterCoeff D T θ := by
  intro n _ ho hw
  obtain ⟨hp, ht⟩ := (hD n).mp ho
  let Y := rowOddAt Φ hSunit selOdd refsOdd θ n hp ht (fun h => hw (hadm _ h))
  refine ⟨Y.weights.phase Y.reference, MsOddModel.TorusWeights_phase_twoPower _ _, ?_⟩
  have hY := Y.representative
  rw [hT, hM, hh, haθ]
  have hm' : ((Φ.stage θ).weights.m : ℤ) = -W.hstar := Φ.hm
  have e : ((((Φ.stage θ).weights.m : ℤ) * (n : ℤ) : ℤ) : ℚ) = ((-W.hstar * (n : ℤ) : ℤ) : ℚ) := by
    rw [hm']
  rw [← e]
  exact hY

/-- **The field `ext` on the bound data from the extended rows** (PROVED). -/
theorem oddFilterCoeff_of_rows (refsOdd : RefsOdd Φ hSunit selOdd)
    (D : AddressGenuine.LabelData (boundData s (StageKummer.level ℓ))) (θ : ℕ)
    (hD : ∀ d : ℤ, D.oddAdmissible θ d ↔ positivePrepared Sunit d ∧ stageTest s.q θ d) :
    MsOddModel.OddFilterCoeff D Φ.theta θ :=
  oddFilterCoeff_of_rows' Φ hSunit selOdd refsOdd D Φ.theta θ (fun _ => rfl) rfl rfl
    (fun _ => rfl) (fun _ h => h) hD

/-- **`Ms2OddSide.ExtraO7` from the extended rows** (PROVED): (O.7) at every extra index of the
intrinsic odd filter, for any label data on the bound data whose odd filter at `θ` is
`positivePrepared Sunit ∧ stageTest` (tex 9100–9135). -/
theorem extraO7_of_rows (refsOdd : RefsOdd Φ hSunit selOdd)
    (D : AddressGenuine.LabelData (boundData s (StageKummer.level ℓ))) (θ : ℕ)
    (hD : ∀ d : ℤ, D.oddAdmissible θ d ↔ positivePrepared Sunit d ∧ stageTest s.q θ d) :
    Ms2OddSide.ExtraO7 Φ D θ :=
  (Ms2OddSide.oddFilterCoeff_iff Φ D θ).mp (oddFilterCoeff_of_rows Φ hSunit selOdd refsOdd D θ hD)

end Faithful

end ZInQ.Contrib.OneProof.Ms3OddAppF

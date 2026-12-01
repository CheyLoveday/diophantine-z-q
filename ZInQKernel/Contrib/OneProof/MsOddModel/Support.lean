import ZInQKernel.Contrib.OneProof.MsOddModel.Assembly
import ZInQKernel.Contrib.OneProof.MsOddModel.SupportLocal

/-!
# The support fields of the stage-side inputs at the actual stage

`StageSideInputs W D T θ st` (Assembly.lean) lists, among others, the fields `supp`, `hbad` and
`hgood` at the actual stage `st = actualStages … θ`, whose local data are the actual App F data
`ThetaClose.actualPmLocal` with support the exceptional places of `2 · |h_*| · N · ℓ₀`
(tex 8495–8560, 9471–9481).

* `actualStages_mem_support` (PROVED): `p ∈ st.weights.support ↔ p ∣ 2 · m · N · ℓ₀`.
* `actualStages_supportVanish` (PROVED, field `supp`): `SupportVanish st` (tex 9474–9477).
* `actualStages_hbad_of_level` (PROVED): `hbad` from `∀ p prime, p ∣ 3ℓ → p ∣ N`.
* `coord_hbad_iff` (PROVED): for the coordinated label data, `hbad ↔ ∀ p prime, p ∣ 6ℓ →
  p ∣ 2 · |h_*| · N`. The actual local data carry no coefficient sieve at the primes of `S₀(ℓ)`
  (tex 9478–9480 imposes it by a separate zero-or-retain sieve), so `hbad` is a statement about
  the level `N` of `E_ℓ` (and `h_*`), not derivable from the kernel's data alone.
* `coord_hgood` (PROVED, field `hgood`) from `∀ p prime, p ∣ N → p ∣ 6ℓ`, and
  `coord_hgood_of_newformLevelBad` from the input statement `NewformLevelBad` (newform level
  primes are bad primes) and the good reduction of `E_ℓ` away from `6ℓ`.
* `coord_stageSideInputs` (PROVED): `StageSideInputs` at the coordinated actual stage from
  `NewformLevelBad`, the level condition at `3ℓ`, and the remaining fields `hap`, `off`, `ext`.
-/

noncomputable section

open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Visibility

namespace ZInQ.Manuscript.RC.MsOddModel

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.TraceLimits ZInQ.Manuscript.RC.ThetaCoeff ZInQ.Manuscript.RC.O12
open ZInQ.Manuscript.RC.O12Theta ZInQ.Manuscript.RC.OddDensity Filter
open ZInQ.Manuscript.RC.Symbols ZInQ.Manuscript.RC.O12StageVal
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open scoped MatrixGroups

section Level

open ZInQ.Contrib.CloudB3RC53

/-- **Input statement (not proved here)**: the primes of the newform level of an elliptic curve
over `ℚ` are primes of bad reduction. This is the identification of the newform level with the
conductor (Carayol 1986, Ann. Sci. ÉNS (4) 19, Théorème A — UNREAD) together with the definition
of the conductor; it has the shape of the existing input `Nonvanishing.FromRC8.LevelSupport`. -/
def NewformLevelBad : Prop :=
  ∀ A : WeierstrassCurve ℚ, A.IsElliptic → ∀ p : ℕ, p.Prime →
    p ∣ CST.newformLevel A → ¬ Nonvanishing.GoodAt A p

/-- The primes of the level `N` of `E_ℓ` divide `6ℓ`, given `NewformLevelBad` (PROVED: `E_ℓ` is
good away from `6ℓ`, `Nonvanishing.goodAt_curve`). -/
theorem level_dvd_six_mul (hB : NewformLevelBad) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∀ p : ℕ, p.Prime → p ∣ StageKummer.level ℓ → p ∣ 6 * ℓ := by
  intro p hp hd
  have hN_eq : CST.newformLevel (Ecurve ℓ) = StageKummer.level ℓ := by
    rw [StageKummer.level, Wiring.EcurveZ_baseChange]
  have hb := hB (Ecurve ℓ) (Nonvanishing.curve_nat_isElliptic hℓ) p hp (hN_eq ▸ hd)
  by_contra hn
  apply hb
  refine Nonvanishing.goodAt_curve hp fun hz => hn ?_
  exact_mod_cast hz

end Level

section Actual

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
open ZInQ.Manuscript.RC.ThetaBound
open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin PicardFibers Eichler Adelic ThetaJoin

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
  (sel : ∀ D, W.prepared D → (I.selG D).isSome)
  (refs : ∀ i D (hD : W.admissible i D),
    RowReference I s F hr π hQ han hN hcop H hm J O G relations sel i D hD)


/-- The support of the local data at the actual stage `actualStages … θ` is the set of primes of
`2 · |h_*| · N · ℓ₀` (PROVED). -/
theorem actualStages_mem_support (θ p : ℕ) (hp : p.Prime) :
    p ∈ (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ).weights.support ↔
      p ∣ 2 * m * StageKummer.level ℓ * (s.q.stage θ).p :=
  actualStage_mem_support s θ hN (hcop θ) (H θ) F.signs hm _ _ _ p hp

/-- **(a) `SupportVanish` at the actual stage** (PROVED; tex 9474–9477, 8495–8560). -/
theorem actualStages_supportVanish (θ : ℕ) :
    SupportVanish (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ) :=
  actualStage_supportVanish s θ hN (hcop θ) (H θ) F.signs hm _ _ _

/-- **(b) from the level of `E_ℓ`** (PROVED): `hbad` at the actual stage holds as soon as every
prime of `3ℓ` divides the level `N` of the stages. -/
theorem actualStages_hbad_of_level
    (hlev : ∀ p : ℕ, p.Prime → p ∣ 3 * ℓ → p ∣ StageKummer.level ℓ) (θ : ℕ) :
    ∀ p, p.Prime →
      p ∉ (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ).weights.support →
        ¬ (p : ℤ) ∣ 6 * (ℓ : ℤ) := by
  intro p hp hs hd
  apply hs
  rw [actualStages_mem_support I s F hr π hQ han hN hcop H hm J O G relations θ p hp]
  have h6 : p ∣ 6 * ℓ := by exact_mod_cast hd
  have hd' : p ∣ 2 * (3 * ℓ) := by rw [← mul_assoc]; exact h6
  rcases hp.dvd_mul.mp hd' with h2 | h3
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 m) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hlev p hp h3) _) _

section Coordinated

variable (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
  (hsign : AdmissibleOddSign W.toRCData) (hℓ : 0 < ℓ)
  (hS : StageSupport (boundData s (StageKummer.level ℓ)))
  (hcomp : CompanionLeaf (boundData s (StageKummer.level ℓ)))
  (hU : ¬ (boundData s (StageKummer.level ℓ)).OddEmptyUnit)
  (hJB : (boundData s (StageKummer.level ℓ)).S ⊆
    (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign).B)

/-- The coordinated inputs of the odd density leaf at the actual stages (abbreviation). -/
abbrev coordAt : AddressLeaf.CoordInputs (boundData s (StageKummer.level ℓ)) :=
  AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
    (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign) hJB

/-- The moving theta prime of the coordinated label data is the prime of the actual stage
(PROVED, `rfl`). -/
theorem coordAt_ℓ₀ (θ : ℕ) :
    (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ hS hcomp hU
      hJB).labelData.ℓ₀ θ = (s.q.stage θ).p :=
  rfl

/-- The prime of the actual stage avoids `S₀(ℓ) = {2, 3} ∪ primes(ℓ)` (PROVED). -/
theorem stagePrime_not_mem_S0 (θ : ℕ) :
    (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ hS hcomp hU
      hJB).labelData.ℓ₀ θ ∉ S0 ℓ := fun h =>
  (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ hS hcomp hU
    hJB).avoid θ (Finset.mem_union_left _ ((coordAt I s F hr π hQ han hN hcop H hm J O G relations
      cusps sel refs hL hsign hℓ hS hcomp hU hJB).base h))

/-- **(c) `hgood` from the level of `E_ℓ`** (PROVED): if every prime of the level `N` divides
`6ℓ`, every good prime of the odd types `T₁ θ` of the coordinated label data is a prime outside
the support of the actual local data: the support is the set of primes of `2 · |h_*| · N · ℓ₀`
and `m₁ ℓ₀` is divisible by `2`, by the primes of `h_*` and of `S₀(ℓ)` (all in `Sunit`) and by
`ℓ₀`. -/
theorem coord_hgood (hlev : ∀ p : ℕ, p.Prime → p ∣ StageKummer.level ℓ → p ∣ 6 * ℓ) (θ : ℕ) :
    ∀ p, ((coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ hS
        hcomp hU hJB).labelData.T₁ θ).Good p →
      p.Prime ∧ p ∉ (actualStages I s F hr π hQ han hN hcop H hm J O G relations
          θ).weights.support := by
  intro p ⟨hp, hcp⟩
  refine ⟨hp, fun hs => ?_⟩
  rw [actualStages_mem_support I s F hr π hQ han hN hcop H hm J O G relations θ p hp] at hs
  set Ci := coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ hS
    hcomp hU hJB with hCi
  have hnd : ¬ p ∣ (Ci.labelData.T₁ θ).m := (Nat.Prime.coprime_iff_not_dvd hp).mp hcp
  have hm₁ : ∀ q ∈ Ci.Sunit, q ∣ (Ci.labelData.T₁ θ).m := fun q hq => by
    rw [LabelData.T₁_m]
    exact dvd_mul_of_dvd_left (AddressLeaf.dvd_modOf_of_mem hq) _
  have hS0 : ∀ q, q.Prime → q ∣ 6 * ℓ → q ∈ Ci.Sunit := fun q hq hd => by
    apply Ci.base
    rcases hq.dvd_mul.mp hd with h6 | hl
    · exact AddressLeaf.mem_S0_of_dvd_six hq h6
    · exact AddressLeaf.mem_S0_of_dvd_ell hℓ hq hl
  have hhs : (boundData s (StageKummer.level ℓ)).hstar.natAbs.primeFactors ⊆ Ci.Sunit :=
    hS.prepared_eq.choose_spec.2.2.1
  have hmpos : 0 < m := by have := (H θ).odd; omega
  have hnat : (boundData s (StageKummer.level ℓ)).hstar.natAbs = m := by
    change W.hstar.natAbs = m
    rw [show W.hstar = -(m : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]
  rcases hp.dvd_mul.mp hs with h1 | h1
  · rcases hp.dvd_mul.mp h1 with h2 | h2
    · rcases hp.dvd_mul.mp h2 with h3 | h3
      · exact hnd (hm₁ p (hS0 p hp (dvd_trans h3 (dvd_mul_of_dvd_left (by norm_num) ℓ))))
      · apply hnd
        apply hm₁
        apply hhs
        rw [hnat]
        exact Nat.mem_primeFactors.mpr ⟨hp, h3, hmpos.ne'⟩
    · exact hnd (hm₁ p (hS0 p hp (hlev p hp h2)))
  · apply hnd
    rw [LabelData.T₁_m]
    exact dvd_mul_of_dvd_right h1 _

/-- **(c) `hgood`** from the input `NewformLevelBad` (PROVED). -/
theorem coord_hgood_of_newformLevelBad (hB : NewformLevelBad) (θ : ℕ) :
    ∀ p, ((coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ hS
        hcomp hU hJB).labelData.T₁ θ).Good p →
      p.Prime ∧ p ∉ (actualStages I s F hr π hQ han hN hcop H hm J O G relations
          θ).weights.support :=
  coord_hgood I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ hS hcomp hU
    hJB (level_dvd_six_mul hB hℓ) θ

include cusps sel refs hL hsign hℓ hS hcomp hU hJB in
/-- **(b) isolated** (PROVED equivalence): at the coordinated actual stage, `hbad` holds exactly
when every prime of `6ℓ` divides `2 · |h_*| · N` (the stage prime avoids `S₀(ℓ)`). -/
theorem coord_hbad_iff (θ : ℕ) :
    (∀ p, p.Prime →
      p ∉ (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ).weights.support →
        ¬ (p : ℤ) ∣ 6 * (ℓ : ℤ)) ↔
      ∀ p, p.Prime → p ∣ 6 * ℓ → p ∣ 2 * m * StageKummer.level ℓ := by
  have hS0 : ∀ q, q.Prime → q ∣ 6 * ℓ → q ∈ S0 ℓ := fun q hq hd => by
    rcases hq.dvd_mul.mp hd with h6 | hl
    · exact AddressLeaf.mem_S0_of_dvd_six hq h6
    · exact AddressLeaf.mem_S0_of_dvd_ell hℓ hq hl
  constructor
  · intro hb p hp hd
    by_contra hn
    have hs : p ∈ (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ).weights.support
        := by
      by_contra hns
      exact hb p hp hns (by exact_mod_cast hd)
    rw [actualStages_mem_support I s F hr π hQ han hN hcop H hm J O G relations θ p hp] at hs
    rcases hp.dvd_mul.mp hs with h1 | h1
    · exact hn h1
    · have he : p = (s.q.stage θ).p :=
        (Nat.prime_dvd_prime_iff_eq hp (s.q.stage θ).prime).mp h1
      exact stagePrime_not_mem_S0 I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL
        hsign hℓ hS hcomp hU hJB θ (by
          show (s.q.stage θ).p ∈ S0 ℓ
          rw [← he]
          exact hS0 p hp hd)
  · intro h p hp hs hd
    apply hs
    rw [actualStages_mem_support I s F hr π hQ han hN hcop H hm J O G relations θ p hp]
    have hd' : p ∣ 6 * ℓ := by exact_mod_cast hd
    exact dvd_mul_of_dvd_left (h p hp hd') _

/-- **The stage-side inputs at the coordinated actual stage from the remaining fields**
(PROVED): `supp` is `actualStages_supportVanish`, `hgood` comes from `NewformLevelBad`, `hbad`
from the divisibility of the level by the primes of `3ℓ`; `hap`, `off`, `ext` are the remaining
inputs. -/
theorem coord_stageSideInputs (hB : NewformLevelBad)
    (hlev : ∀ p : ℕ, p.Prime → p ∣ 3 * ℓ → p ∣ StageKummer.level ℓ) (θ : ℕ)
    (hap : (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ).ap = apo ℓ)
    (hoff : OffFilterVanish (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs
      hL hsign hℓ hS hcomp hU hJB).labelData
      (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) θ)
    (hext : OddFilterCoeff (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs
      hL hsign hℓ hS hcomp hU hJB).labelData
      (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) θ) :
    StageSideInputs (boundData s (StageKummer.level ℓ))
      (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ hS hcomp
        hU hJB).labelData
      (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) θ
      (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ) where
  hgood := coord_hgood_of_newformLevelBad I s F hr π hQ han hN hcop H hm J O G relations cusps sel
    refs hL hsign hℓ hS hcomp hU hJB hB θ
  hap := hap
  hbad := actualStages_hbad_of_level I s F hr π hQ han hN hcop H hm J O G relations hlev θ
  supp := actualStages_supportVanish I s F hr π hQ han hN hcop H hm J O G relations θ
  off := hoff
  ext := hext

end Coordinated

end Actual

end ZInQ.Manuscript.RC.MsOddModel

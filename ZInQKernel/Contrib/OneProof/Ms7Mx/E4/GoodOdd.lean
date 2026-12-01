import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Support
import ZInQKernel.Contrib.RC53Assist.DivisionPoints.Support
import ZInQKernel.Contrib.CloudB3E2Norm.E2ChainGood
import ZInQKernel.Contrib.OneProof.Ms4Address.Support

/-!
# The guarded leaf (c2): good places of odd residue characteristic

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3904–3986), the unramified conditions at the places
of the chain (tex 3470–3498, 5315–5318), and the choice of the family's primes ("good odd primes split
in `K`", tex 2679–2681; "unused good split prime", tex 4143).

* `GoodOddAt W q`: `q ∤ 2` and `W` has good reduction at `q` (`HasGoodReductionAt`: a model with
  coefficients integral at `q` and discriminant a unit at `q`).
* `KummerUnramifiedGoodOdd W hFull`: **the guarded leaf** — at every good place of odd residue
  characteristic the `2`-adic Kummer cocycles of the local points vanish on inertia (cocycle level,
  any division tower). Print: Milne, *Abelian Varieties* (1986), Cor. 20.8 (pp. 147–148: the
  `n`-division points of a rational point generate an étale extension over a normal base on which
  the abelian scheme exists and `n` is invertible); co-citation Poonen–Rains (JAMS 2012) §4.2,
  Rem. 4.12 and Prop. 4.13.
* `DivTowerUnramifiedGoodOdd W`: the same leaf at the level of the division points (inertia fixes
  the `2`-power division points of the local points), the statement of the print itself;
  `kummerUnramifiedGoodOdd_of_divTower` derives the cocycle form from it in Lean, through the
  level-`n` cocycles `σ ↦ σ Rₙ − Rₙ` (`tateKummerFunOf_eq_zero`).
* `ChainGoodOdd P`: the guard at the places of the chain. It is discharged in Lean from
  `ChainPrimeToSixEll P` (`chainGoodOdd_of_primeToSixEll`: the model `E_ℓ` has discriminant
  `2304 ℓ⁶`, so it has good reduction away from `6ℓ`), and `ChainPrimeToSixEll P` from the support
  data (`chainPrimeToSixEll_of_support`: the chain places lie outside the places above `2N`, given
  that the primes of `3ℓ` divide `2N`).
* `chainKummerUnramified_of_goodOdd`: the guarded leaf and the guard give the consumed hypothesis
  `ChainKummerUnramified`; `smOfAddressUnionGoodOdd`: the adapter at the union support with the
  guarded leaf.

Kinds: definitions and PROVED; two hypothesis predicates (`KummerUnramifiedGoodOdd` and its
division-point form `DivTowerUnramifiedGoodOdd`), one supplier condition (`ChainPrimeToSixEll`, or
its discharge from the support).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.DivisionPoints (HasGoodReductionAt)
open ZInQ.Contrib.OneProof.Ms3StageMaps (StageMapsInput)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (resUr)

/-! ### The guard and the guarded leaf -/

section Leaf

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

/-- **A good place of odd residue characteristic**: `q ∤ 2`, and `W` has good reduction at `q` (a
model integral at `q` with unit discriminant). Definition. -/
def GoodOddAt (W : WeierstrassCurve K) (q : HeightOneSpectrum (𝓞 K)) : Prop :=
  (2 : 𝓞 K) ∉ q.asIdeal ∧ HasGoodReductionAt W q

/-- Hypothesis predicate (Milne, *Abelian Varieties* (1986), Cor. 20.8, pp. 147–148; co-citation
Poonen–Rains, JAMS 2012, §4.2, Rem. 4.12 and Prop. 4.13; tex 3471–3487, 5315–5318). **At every good
place of odd residue characteristic the `2`-adic Kummer cocycles of the local points vanish on
inertia.** The cocycle-level form: the `2`-power division points of a local point are unramified,
so inertia fixes every point of any division tower. -/
def KummerUnramifiedGoodOdd (W : WeierstrassCurve K) [W.IsElliptic]
    (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) : Prop :=
  ∀ q, GoodOddAt W q → TateKummerUnramifiedAt W hFull q

end Leaf

/-! ### The leaf at the level of the division points

The `2`-adic Kummer cocycle of a local point `Q` at `σ` is the compatible family of the level-`n`
cocycles `σ ↦ σ Rₙ − Rₙ` of its division tower `R` (`tateKummerFunOf`, `tateOfLocal`, `towerKummerOf`,
`kummerFunOf`). So it vanishes at `σ` as soon as `σ` fixes every point of the tower. This bridges
the `2`-adic cocycle and the levels `E[2ⁿ]` in Lean, and reduces the leaf to the statement of the
print: inertia fixes the `2`-power division points. -/

section Levels

open ZInQ.Manuscript.RC53Assist.CentralKummer (IsDivTower towerKummerOf tateKummerFunOf divTower)

/-- **The level-`n` Kummer cocycle vanishes at `σ` when `σ` fixes `Rₙ`.** PROVED. -/
theorem towerKummerOf_eq_zero {F : Type} [Field F] [DecidableEq F] {B : WeierstrassCurve F}
    {P : B.toAffine.Point} {R : ℕ → PtAlg F B} (h : IsDivTower F B P R) (n : ℕ)
    (σ : Field.absoluteGaloisGroup F) (hσ : σ • R n = R n) : towerKummerOf h n σ = 0 := by
  apply Subtype.ext
  show σ • R n - R n = 0
  rw [hσ, sub_self]

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

/-- **The `2`-adic Kummer cocycle vanishes at `σ` when `σ` fixes the division tower.** PROVED. -/
theorem tateKummerFunOf_eq_zero (W : WeierstrassCurve K) [W.IsElliptic]
    (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (v : HeightOneSpectrum (𝓞 K))
    [DecidableEq (v.adicCompletion K)]
    {P : (W.baseChange (v.adicCompletion K)).toAffine.Point}
    {R : ℕ → PtAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K))}
    (h : IsDivTower (v.adicCompletion K) (W.baseChange (v.adicCompletion K)) P R)
    (σ : Gloc K v) (hσ : ∀ n, σ • R n = R n) : tateKummerFunOf W hFull v h σ = 0 := by
  apply Subtype.ext
  funext n
  show (ZInQ.Manuscript.RC.KummerMaps.compTorsEquiv W (2 ^ n) _ v).symm (towerKummerOf h n σ) = 0
  rw [towerKummerOf_eq_zero h n σ (hσ n), map_zero]

open scoped Classical in
/-- Hypothesis predicate (Milne, *Abelian Varieties* (1986), Cor. 20.8, pp. 147–148). **At `q`,
inertia fixes the `2`-power division points of the local points**: every `σ` with trivial
unramified image fixes every point of the division tower of every local point. -/
def DivTowerUnramifiedAt (W : WeierstrassCurve K) [W.IsElliptic] (q : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  ∀ (Q : (W.baseChange (q.adicCompletion K)).toAffine.Point) (σ : Gloc K q),
    resUr K q σ = 1 → ∀ n,
      σ • divTower (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) Q n =
        divTower (q.adicCompletion K) (W.baseChange (q.adicCompletion K)) Q n

/-- **The cocycle statement from the division points** (bridges the `2`-adic cocycle and the
levels). PROVED. -/
theorem tateKummerUnramifiedAt_of_divTower (W : WeierstrassCurve K) [W.IsElliptic]
    (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (q : HeightOneSpectrum (𝓞 K))
    (h : DivTowerUnramifiedAt W q) : TateKummerUnramifiedAt W hFull q := by
  classical
  unfold DivTowerUnramifiedAt at h
  intro Q σ hσ
  exact tateKummerFunOf_eq_zero W hFull q _ σ (h Q σ hσ)

/-- Hypothesis predicate (Milne, *Abelian Varieties* (1986), Cor. 20.8, pp. 147–148; co-citation
Poonen–Rains, JAMS 2012, §4.2). **The guarded leaf at the level of the division points**: at every
good place of odd residue characteristic, inertia fixes the `2`-power division points of the local
points. -/
def DivTowerUnramifiedGoodOdd (W : WeierstrassCurve K) [W.IsElliptic] : Prop :=
  ∀ q, GoodOddAt W q → DivTowerUnramifiedAt W q

/-- **The guarded leaf from the division points.** PROVED. -/
theorem kummerUnramifiedGoodOdd_of_divTower (W : WeierstrassCurve K) [W.IsElliptic]
    (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (h : DivTowerUnramifiedGoodOdd W) :
    KummerUnramifiedGoodOdd W hFull :=
  fun q hq => tateKummerUnramifiedAt_of_divTower W hFull q (h q hq)

end Levels

/-! ### The guard at the places of the chain -/

section Chain

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The guard at the places of the chain**: each place of the chain is a good place of odd residue
characteristic of `E_ℓ / K` (the chain primes are good odd primes, tex 2679–2681, 4143).
Definition (Prop). -/
def ChainGoodOdd : Prop :=
  ∀ j, GoodOddAt ((Ecurve ℓ).baseChange C.K) (P.pl j)

omit [(Ecurve ℓ).IsElliptic] in
/-- Supplier condition (tex 2679–2681, 4143: the family's primes are good odd primes; for the model
`E_ℓ` with discriminant `2304 ℓ⁶` this is implied by being prime to `6ℓ`). **The places of the
chain are prime to `6ℓ`.** -/
def ChainPrimeToSixEll : Prop :=
  ∀ j, ((6 * ℓ : ℕ) : 𝓞 C.K) ∉ (P.pl j).asIdeal

omit [(Ecurve ℓ).IsElliptic] in
/-- **The guard from primality to `6ℓ`** (the model `E_ℓ` has good reduction at the places prime
to `6ℓ`, `ChainActual.hasGoodReductionAt_of_not_mem`). PROVED. -/
theorem chainGoodOdd_of_primeToSixEll (h : ChainPrimeToSixEll P) : ChainGoodOdd P := by
  intro j
  have h2 : (2 : 𝓞 C.K) ∉ (P.pl j).asIdeal := fun h2 =>
    h j (by
      have e : ((6 * ℓ : ℕ) : 𝓞 C.K) = 2 * ((3 * ℓ : ℕ) : 𝓞 C.K) := by push_cast; ring
      rw [e]
      exact Ideal.mul_mem_right _ _ h2)
  have h3 : ((3 * ℓ : ℕ) : 𝓞 C.K) ∉ (P.pl j).asIdeal := fun h3 =>
    h j (by
      have e : ((6 * ℓ : ℕ) : 𝓞 C.K) = 2 * ((3 * ℓ : ℕ) : 𝓞 C.K) := by push_cast; ring
      rw [e]
      exact Ideal.mul_mem_left _ _ h3)
  exact ⟨h2, ZInQ.Contrib.CloudB3E2.ChainActual.hasGoodReductionAt_of_not_mem ℓ (P.pl j) h2 h3⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- **Primality to `6ℓ` from the support data**: the places of the chain lie outside the places
above `2N` (`P.hw` and `PkInStageSupport`); a place dividing `6ℓ` lies above `2N` when every prime
of `3ℓ` divides `2N` (`Ms4Address.mem_placesTwoN_of_sixEll`). The level `N` is used by name only.
PROVED. -/
theorem chainPrimeToSixEll_of_support {G : Set ℕ} (hℓ : 0 < ℓ)
    (h3 : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ))
    (hPk0 : PkInStageSupport P G) {s₀ : ℕ} (hs₀ : s₀ ∈ G) : ChainPrimeToSixEll P := by
  intro j hj
  have hv := ZInQ.Contrib.OneProof.Ms4Address.mem_placesTwoN_of_sixEll (K := C.K) hℓ h3 (P.pl j) hj
  rw [← P.hPk] at hv
  exact P.hw s₀ j (hPk0 s₀ hs₀ hv)

/-- **The consumed hypothesis from the guarded leaf and the guard.** PROVED. -/
theorem chainKummerUnramified_of_goodOdd {S : Set (HeightOneSpectrum (𝓞 C.K))}
    (hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n))
    (hleaf : KummerUnramifiedGoodOdd ((Ecurve ℓ).baseChange C.K) hFull)
    (hgo : ChainGoodOdd P) : ChainKummerUnramified P hFull :=
  fun j => hleaf (P.pl j) (hgo j)

end Chain

/-! ### The adapter at the union support, with the guarded leaf -/

section AdapterGoodOdd

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The adapter at the union support with the guarded leaf** (tex 4005–4018, 5315–5335): as
`smOfAddressUnion`, with the hypothesis (c2) in the print's guarded form
(`KummerUnramifiedGoodOdd`) and the guard at the places of the chain (`ChainGoodOdd`). Its type is
the type of the field `sm` of `Ms7E9.BaseZeroInputs4L` at `S = P_K ∪ (places of the chain)`.
Definition. -/
def smOfAddressUnionGoodOdd (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hPk0 : PkInStageSupport A.P A.Gs) {S' : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS' : S' ⊆ A.P.Pk ∪ Set.range A.P.pl)
    (hFull' : ∀ n : ℕ, FullTorsion C.K S' (curveOver ℓ C.K) (2 ^ n))
    (hleaf : KummerUnramifiedGoodOdd ((Ecurve ℓ).baseChange C.K) (fullTorsion_union A.P hS' hFull'))
    (hgo : ChainGoodOdd A.P) :
    haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
    StageMapsInput A.Q C.K (A.P.Pk ∪ Set.range A.P.pl) (fullTorsion_union A.P hS' hFull') :=
  smOfAddress A _ _ (stageKummerSupport_union A.P A.Gs hPk0)
    (chainKummerUnramified_of_goodOdd A.P _ hleaf hgo)

/-- **The guarded adapter is induced by genuine maps of Selmer data.** PROVED. -/
theorem smOfAddressUnionGoodOdd_fromSelData (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hPk0 : PkInStageSupport A.P A.Gs) {S' : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS' : S' ⊆ A.P.Pk ∪ Set.range A.P.pl)
    (hFull' : ∀ n : ℕ, FullTorsion C.K S' (curveOver ℓ C.K) (2 ^ n))
    (hleaf : KummerUnramifiedGoodOdd ((Ecurve ℓ).baseChange C.K) (fullTorsion_union A.P hS' hFull'))
    (hgo : ChainGoodOdd A.P) :
    StageMapsFromSelDataMx (smOfAddressUnionGoodOdd A hPk0 hS' hFull' hleaf hgo) :=
  smOfAddress_fromSelData A _ _ _ _

end AdapterGoodOdd

end ZInQ.Contrib.OneProof.Ms7Mx.E4

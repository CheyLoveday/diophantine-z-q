import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.GoodOdd
import ZInQKernel.Contrib.OneProof.Ms7E1.Level
import ZInQKernel.Contrib.OneProof.Ms4Address.Presentation

/-!
# The guard at the places of the chain from the level support

Manuscript `diophantine_zq.tex`: the family's primes are good odd primes (tex 2679–2681, 4143), and
the primes of `3ℓ` divide the level of `E_ℓ`.

* `h3_of_levelSupport3`: the input `h3` of `chainPrimeToSixEll_of_support` (the primes of `3ℓ` divide
  `2N`), at an admissible `ℓ`, from `Ms7E1.LevelSupport3` (every prime of `3ℓ` divides the level
  `N₀ ℓ`). `LevelSupport3` follows from `ModularNewform` (lane (e)'s
  `levelSupport3_of_modularNewform`), and `ModularNewform` from the genus leaves
  (`Ms3Interface.hM3`).
* `chainGoodOdd_of_levelSupport3`: the guard at the places of the chain, from `PkInStageSupport`,
  the level support and admissibility.
* `pkInStageSupport_of_superset`: `PkInStageSupport` from `placesTwoN ⊆ S₀ s` at the retained
  stages. Example: a support text `S₀ s = placesTwoN ∪ …`, as `Ms3Eq35.RISupportText` gives for a
  presentation of type `MsEq35.RIPresentation`.
* `pkInStageSupport_stagedPresentationOf`: `PkInStageSupport` holds for the staged presentation
  `Ms4Address.stagedPresentationOf I`, whose stage supports are the pinned supports
  `placesTwoN ∪ placesOf h ∪ Sr s` (tex 2729–2741, 4489–4490). The address packages built by
  `Ms4Address.addressPackageOf I …` have this presentation as their field `P`.
* `smOfAddressUnionLS`: the adapter at the union support, with the guarded leaf and the guard taken
  from the level support. Its only supplier condition for the guard is `PkInStageSupport`.

The level appears by name only: `EvenUpperText.N₀ ℓ` unfolds by definition to the level of `E_ℓ`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.Ms3StageMaps (StageMapsInput)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)
open ZInQ.Contrib.CloudB3RC53 (Ecurve Adm)

/-- **The primes of `3ℓ` divide `2N`**, at an admissible `ℓ`, from the level support. PROVED. -/
theorem h3_of_levelSupport3 (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) {ℓ : ℕ}
    (hadm : Adm ℓ) :
    ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) :=
  fun q hq hd => Dvd.dvd.mul_left (hls ℓ hadm q hq hd) 2

section Chain

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

/-- **`PkInStageSupport` from a lower bound of the supports**: the places above `2N` lie in the
support of every retained stage (for instance from a support text `S₀ s = placesTwoN ∪ …`).
PROVED. -/
theorem pkInStageSupport_of_superset {G : Set ℕ} (h : ∀ s ∈ G, placesTwoN C.K ℓ ⊆ P.S₀ s) :
    PkInStageSupport P G := by
  intro s hs
  rw [P.hPk]
  exact h s hs

/-- **The guard at the places of the chain from the level support**: the places of the chain are
good places of odd residue characteristic of `E_ℓ / K`, given `PkInStageSupport`, a retained stage,
the level support and admissibility. PROVED. -/
theorem chainGoodOdd_of_levelSupport3 (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3)
    (hadm : Adm ℓ) {G : Set ℕ} (hPk0 : PkInStageSupport P G) {s₀ : ℕ} (hs₀ : s₀ ∈ G) :
    ChainGoodOdd P :=
  chainGoodOdd_of_primeToSixEll P
    (chainPrimeToSixEll_of_support P
      (show 0 < ℓ ∧ Squarefree ℓ ∧ ℓ % 12 = 11 from hadm).1
      (h3_of_levelSupport3 hls hadm) hPk0 hs₀)

end Chain

section Pinned

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **`PkInStageSupport` for the staged presentation of the address packages**
(`Ms4Address.stagedPresentationOf`).

Its stage supports are the pinned supports `placesTwoN ∪ placesOf h ∪ Sr s` (tex 2729–2741,
4489–4490), so they contain the places above `2N` at every stage. PROVED. -/
theorem pkInStageSupport_stagedPresentationOf
    (I : ZInQ.Contrib.OneProof.Ms4Address.PresentationInputs (D := D) (x := x) G) (Gs : Set ℕ) :
    PkInStageSupport (ZInQ.Contrib.OneProof.Ms4Address.stagedPresentationOf I) Gs :=
  pkInStageSupport_of_superset _ (fun _ _ _ hv => Or.inl (Or.inl hv))

end Pinned

section AdapterLS

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The adapter at the union support with the guard from the level support** (tex 4005–4018,
5315–5335).

It is `smOfAddressUnionGoodOdd` with `ChainGoodOdd` discharged by
`chainGoodOdd_of_levelSupport3`. The retained stage comes from the ultrafilter (`A.Q.hG.exists`).
Its type is the type of the field `sm` of `Ms7E9.BaseZeroInputs4L` at
`S = P_K ∪ (places of the chain)`.

Inputs:
* the supplier condition `PkInStageSupport`;
* a support `S' ⊆ S` with full `2`-power torsion;
* the guarded leaf `KummerUnramifiedGoodOdd`;
* the level support `LevelSupport3`, from `ModularNewform`;
* admissibility of `ℓ`.

Definition. -/
def smOfAddressUnionLS (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hPk0 : PkInStageSupport A.P A.Gs) {S' : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS' : S' ⊆ A.P.Pk ∪ Set.range A.P.pl)
    (hFull' : ∀ n : ℕ, FullTorsion C.K S' (curveOver ℓ C.K) (2 ^ n))
    (hleaf : KummerUnramifiedGoodOdd ((Ecurve ℓ).baseChange C.K) (fullTorsion_union A.P hS' hFull'))
    (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) (hadm : Adm ℓ) :
    haveI := isElliptic_curveOver ‹(Ecurve ℓ).IsElliptic› C.K
    StageMapsInput A.Q C.K (A.P.Pk ∪ Set.range A.P.pl) (fullTorsion_union A.P hS' hFull') :=
  smOfAddressUnionGoodOdd A hPk0 hS' hFull' hleaf
    (chainGoodOdd_of_levelSupport3 A.P hls hadm hPk0 A.Q.hG.exists.choose_spec)

/-- **The adapter with the guard from the level support is induced by genuine maps of Selmer
data.** PROVED. -/
theorem smOfAddressUnionLS_fromSelData (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hPk0 : PkInStageSupport A.P A.Gs) {S' : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS' : S' ⊆ A.P.Pk ∪ Set.range A.P.pl)
    (hFull' : ∀ n : ℕ, FullTorsion C.K S' (curveOver ℓ C.K) (2 ^ n))
    (hleaf : KummerUnramifiedGoodOdd ((Ecurve ℓ).baseChange C.K) (fullTorsion_union A.P hS' hFull'))
    (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) (hadm : Adm ℓ) :
    StageMapsFromSelDataMx (smOfAddressUnionLS A hPk0 hS' hFull' hleaf hls hadm) :=
  smOfAddressUnionGoodOdd_fromSelData A hPk0 hS' hFull' hleaf
    (chainGoodOdd_of_levelSupport3 A.P hls hadm hPk0 A.Q.hG.exists.choose_spec)

end AdapterLS

end ZInQ.Contrib.OneProof.Ms7Mx.E4

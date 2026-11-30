import ZInQKernel.Contrib.OneProof.GaloisCentralAdapter
import ZInQKernel.Contrib.OneProof.RC.Even.ConstituentOutputEll

/-! # The central length input for a constituent `E_ℓ^{(h)}` of the even family

For `E := qtwist (Ecurve ℓ) h` (`h ≠ 0`), `S := act ∪ U ∪ fix` with `act = activePrimes h N`,
`fix = (2N).primeFactors` and any set `U` of primes (at the call site the unused primes), and the
pinned `N` (`EllPinnedN ℓ N`):
* the good-reduction side condition of the Galois part, `hgood`, is
  `qtwist_ecurve_Δ_padicValRat_eq_zero`, `2 ∈ S` is `two_mem_fix`, and the integral model is
  `ecurveTwistZ ℓ h` (`ecurveTwistZ_map`); every element of `S` is prime;
* `centralLength_ell_exists` gives, for a witness of the joint invariant hypotheses, the held-free
  input `C` with `G = Σ_{p ∈ S} g_p`, `g = log₂ #E(ℚ)[2^∞]`, `r₁ ≤ 2`, `i = ℓ(L₂/J₂)`, and — under
  the bridge hypothesis `KummerShaBridge` — `s = shaLen (Ecurve ℓ) h`; and `C.toInput` (with the
  held fields) is the `CentralLengthInput` of the constituent.

`KummerShaBridge` (the identification of the length of `lim_n Sel_n^∨`, Kummer local conditions,
with `shaLen`) and `fin₂` (finiteness of that limit) are named hypotheses here; they are to be
derived from `CorankZero (Ecurve ℓ) h`.
-/

universe w

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.SelmerTwoPower
  CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent WeierstrassCurve

/-- The place set `act ∪ U ∪ fix` of the constituent `h`. -/
abbrev ellS (N : ℕ) (h : ℤ) (U : Finset ℕ) : Finset ℕ :=
  activePrimes h N ∪ U ∪ (2 * N).primeFactors

/-- The constituent curve `E_ℓ^{(h)}`. -/
abbrev ellE (ℓ : ℕ) (h : ℤ) : WeierstrassCurve ℚ := qtwist (Ecurve ℓ) h

/-- `2 ∈ act ∪ U ∪ fix`. -/
theorem two_mem_ellS {N : ℕ} (hN : N ≠ 0) (h : ℤ) (U : Finset ℕ) : 2 ∈ ellS N h U :=
  Finset.mem_union_right _ (two_mem_fix hN)

/-- Every element of `act ∪ U ∪ fix` is prime when every element of `U` is. -/
theorem prime_of_mem_ellS {N : ℕ} {h : ℤ} {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) :
    ∀ p ∈ ellS N h U, p.Prime := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    · exact hU p hp
  · exact Nat.prime_of_mem_primeFactors hp

/-- **The good-reduction side condition** for `E_ℓ^{(h)}` and `S = act ∪ U ∪ fix`. -/
theorem hgood_ell {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N) {h : ℤ} (hh : h ≠ 0)
    (U : Finset ℕ) : ∀ p : ℕ, p.Prime → p ∉ ellS N h U → padicValRat p (ellE ℓ h).Δ = 0 :=
  fun p hp hpS => by
    have : Fact p.Prime := ⟨hp⟩
    exact qtwist_ecurve_Δ_padicValRat_eq_zero hℓ hN hh U hpS

/-- Every element of the unused primes `unusedPrimes F h` of a prime support `F` is prime. -/
theorem prime_of_mem_unusedPrimes {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) (h : ℤ) :
    ∀ p ∈ unusedPrimes F h, p.Prime :=
  fun p hp => hF p (Finset.mem_filter.mp hp).1


section Main

variable {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) {h : ℤ} (hh : h ≠ 0) (U : Finset ℕ)
  (hU : ∀ p ∈ U, p.Prime) [(ellE ℓ h).IsElliptic]
  (hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
  (hM3 : ∀ v : placesS (ellS N h U), MilneADT_I_3_3 v.1)
  (ep : ∀ n, WeilPairingData (ellS N h U) (ellE ℓ h) n) (hLvl : WeilLevelCompat _ _ ep)

/-- The Kummer local conditions of the constituent. -/
abbrev kummerCondsEll
    (invv : ∀ v : placesS (ellS N h U),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (ellS N h U)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂) :=
  kummerCondsL (ellS N h U) (ellE ℓ h) hM (ecurveTwistZ ℓ h) (ecurveTwistZ_map ℓ h)
    (two_mem_ellS hNp.ne_zero h U) (hgood_ell hℓ hNp hh U) ep hLvl invv invR

/-- **The bridge to the genuine Shafarevich–Tate group** (named hypothesis): for every choice of
invariant maps, the length of `lim_n Sel_n^∨` (Kummer local conditions) is `shaLen (Ecurve ℓ) h`.
To be derived from `CorankZero (Ecurve ℓ) h`. -/
def KummerShaBridge (h1 : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohGS) : Prop :=
  ∀ invv invR, flen ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysSd h1 (μS_fin _)
    (kummerCondsEll hℓ hNp hh U hM ep hLvl invv invR)).L = shaLen (Ecurve ℓ) h

variable (h1 : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohGS)
  (hloc : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohLocal)
  (e : ∀ (invv : ∀ v : placesS (ellS N h U),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (ellS N h U)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂) (n : ℕ),
    (gsDataS _ invv invR).Sha 2 ((gsTowerS _ (ellE ℓ h) invv invR).A n) ≃+
      ((gsDataS _ invv invR).Sha 1 (dualTwo ((gsTowerS _ (ellE ℓ h) invv invR).A n)
        ((gsTowerS _ (ellE ℓ h) invv invR).hA n).1 (gsDataS _ invv invR).μ) →+ Λ₂))
  (he : ∀ invv invR, (gsDataS (ellS N h U) invv invR).ShaPairingNatural
    (gsTowerS _ (ellE ℓ h) invv invR).A (gsTowerS _ (ellE ℓ h) invv invR).hA
    (gsTowerS _ (ellE ℓ h) invv invR).u (e invv invR))
  (fin₂ : ∀ invv invR, Finite ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysSd h1 (μS_fin _)
      (kummerCondsEll hℓ hNp hh U hM ep hLvl invv invR)).L)

include hU hM3 hloc e he fin₂ in
/-- **The central length input of the constituent `E_ℓ^{(h)}`** (module docstring). For a witness
of the joint invariant hypotheses (returned), the held-free input `C` has the listed lengths, and
`C.toInput` with any held data satisfying `wedge` and `expStar` for `C` is a `CentralLengthInput`
with `s = shaLen (Ecurve ℓ) h`. -/
theorem centralLength_ell_exists [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hTop : ∀ v : placesS (ellS N h U), TopDegreeVanishing (GvS _ v))
    (hL3 : ∀ v : placesS (ellS N h U), MilneADT_I_3_3_printed v.1)
    (hLR : MilneADT_I_3_7_real)
    (hsha : KummerShaBridge hℓ hNp hh U hM ep hLvl h1)
    (hN : ∃ invv invR, (∀ v, (gsDataS (ellS N h U) invv invR).LocalDualityH2 v) ∧
      (gsDataS _ invv invR).PoitouTate410b ∧ (∀ v, (gsDataS _ invv invR).LocalDualityH1 v) ∧
      (gsDataS _ invv invR).LocalDualityH1R ∧ (gsDataS _ invv invR).PoitouTate410b_one ∧
      KummerSelfAnnihilatingPR _ (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) ep invv invR) :
    ∃ invv invR, ((∀ v, (gsDataS (ellS N h U) invv invR).LocalDualityH2 v) ∧
      (gsDataS _ invv invR).PoitouTate410b ∧ (∀ v, (gsDataS _ invv invR).LocalDualityH1 v) ∧
      (gsDataS _ invv invR).LocalDualityH1R ∧ (gsDataS _ invv invR).PoitouTate410b_one ∧
      KummerSelfAnnihilatingPR _ (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) ep invv invR) ∧
      ∃ (h1' : (gsDataS (ellS N h U) invv invR).FiniteCohGS)
        (hloc' : (gsDataS (ellS N h U) invv invR).FiniteCohLocal) (C : CentralLengthGalois),
      C.s = shaLen (Ecurve ℓ) h ∧
      C.i = flen (L₂ (ellS N h U) (ellE ℓ h) invv invR hloc' (two_mem_ellS hNp.ne_zero h U) ⧸
        J₂ (ellS N h U) (ellE ℓ h) invv invR hloc' h1' (two_mem_ellS hNp.ne_zero h U)) ∧
      (C.G : ℤ) = ∑ p ∈ ellS N h U, (appEBdLocalTorsLen (ellE ℓ h) p : ℤ) ∧
      C.g = Nat.log 2 (Nat.card (AddCommGroup.primaryComponent (ellE ℓ h).toAffine.Point 2)) ∧
      C.r₁ ≤ 2 ∧
      ∀ (v2u vfree e₂ v2exp : ℤ)
        (wedge : v2u = ((C.aₛ : ℤ) + 1 + vfree - C.m) + ((C.p₀ : ℤ) - C.lH2p))
        (expStar : v2exp = vfree + C.i + e₂),
        (C.toInput v2u vfree e₂ v2exp wedge expStar).s = shaLen (Ecurve ℓ) h := by
  obtain ⟨invv, invR, hP, h1', hloc', C, hs, hi, hG, hg, hr⟩ :=
    centralLength_kummer_exists (ellS N h U) (ellE ℓ h) hM (ecurveTwistZ ℓ h)
      (ecurveTwistZ_map ℓ h) (two_mem_ellS hNp.ne_zero h U) (hgood_ell hℓ hNp hh U) hM3 ep hLvl
      h1 hloc e he fin₂ hTop (prime_of_mem_ellS hU) hL3 hLR hN
  have hs' : C.s = shaLen (Ecurve ℓ) h := hs.trans (hsha invv invR)
  exact ⟨invv, invR, hP, h1', hloc', C, hs', hi, hG, hg, hr, fun _ _ _ _ _ _ => hs'⟩

end Main

end ZInQ.Contrib.GaloisPT

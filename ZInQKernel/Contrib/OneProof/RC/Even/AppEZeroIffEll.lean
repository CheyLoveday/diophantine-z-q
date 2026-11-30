import ZInQKernel.Contrib.OneProof.GaloisCompactSelmer
import ZInQKernel.Contrib.OneProof.RC.Even.AppEZeroIffSixTerm
import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarKernel
import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarSixTerm

/-!
# Theorem 5.3, Lane RC11-even: `zero_iff` for the constituents `E_ℓ^{(h)}`

For the curve `E_ℓ` (`Ecurve ℓ`) and a constituent `h`, the constituent curve is
`ellE ℓ h = qtwist (Ecurve ℓ) h`, and the six-term place set is `ellS N h U = act ∪ U ∪ fix`.

* `compactSelmerTorsion_ell` (PROVED from the six-term lane's
  `compactSelmerTorsion_ell_of_corankZero`) derives compact Selmer torsion at a corank-zero
  constituent from the data of the constituent's central length input:
  * Milne's Prop. 8.1(c) data `hM`;
  * the Weil family `ep` with Milne AV Lemma 16.1 (`hLvl`);
  * local invariant maps `invv`, `invR` with the printed Poonen–Rains self-annihilation
    `KummerSelfAnnihilatingPR`, one of the joint invariant hypotheses that come with the
    witness `invv`, `invR` of `centralLength_ell_corankZero`;
  * Milne ADT I Lemma 3.3 (printed) at every prime;
  * the real-place form (`hLR : MilneADT_I_3_7_real`, proved natively by
    `milneADT_I_3_7_real_proved`).
* `zero_iff_ell_at` gives `zero_iff` at one corank-zero constituent from these data, a dual
  exponential and the central class, together with the remaining inputs. Those are the central
  criterion, `DexpKerLeKummer` and the (K3) criterion (lane (d)).
* `dexpKerLeKummer_ell` derives `DexpKerLeKummer` on the local module at two from lane (d)'s
  `dexpKerLeKummer_of_printed` (PROVED). Its printed leaves are Berger's remark (Documenta Math.
  Extra Vol. Kato, p. 116) and Bloch–Kato Ex. 3.11. The torsion-freeness of
  `L₂ = H¹(ℚ₂, T) ⧸ H¹_f` comes from `L₂_isTorsionFree`.
* `zero_iff_ell` is the receivers' field `zero_iff` for `E = Ecurve ℓ`, with the curve tied to
  `ellE ℓ (fam.h x)` and the place set to `ellS N (fam.h x) (U x)` at every constituent.
  `zero_iff_ell_printed` is the same, with `DexpKerLeKummer` from the printed leaves.
-/

universe v

noncomputable section

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT

namespace ZInQ.Manuscript.RC.Even.ZeroIff

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Contrib.CloudB3RC53

attribute [local instance] gsDataSDecEq

section Ell

variable {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) {h : ℤ} (hh : h ≠ 0) (U : Finset ℕ)
  [(ellE ℓ h).IsElliptic]

include hℓ hh in
/-- **Compact Selmer torsion for the constituent, from the data of its length input** (PROVED:
`compactSelmerTorsion_ell_of_corankZero`, with `WeilTowerCompat` from Lemma 16.1 and the
self-annihilation from its printed sign form). -/
theorem compactSelmerTorsion_ell (hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
    (ep : ∀ n, WeilPairingData (ellS N h U) (ellE ℓ h) n) (hLvl : WeilLevelCompat _ _ ep)
    (invv : ∀ v : placesS (ellS N h U),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (ellS N h U)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
    (h1 : (gsDataS (ellS N h U) invv invR).FiniteCohGS)
    (hloc : (gsDataS (ellS N h U) invv invR).FiniteCohLocal)
    (hPR : KummerSelfAnnihilatingPR _ (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) ep invv invR)
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hLR : MilneADT_I_3_7_real)
    (hcz : CorankZero (Ecurve ℓ) h) :
    CompactSelmerTorsion
      (resv (ellS N h U) (ellE ℓ h) invv invR hloc h1
        (placeTwo _ (two_mem_ellS hNp.ne_zero h U))).lim
      (K₂ (ellS N h U) (ellE ℓ h) invv invR hloc (two_mem_ellS hNp.ne_zero h U)) :=
  compactSelmerTorsion_ell_of_corankZero hℓ hNp hh U hM invv invR h1 hloc ep
    (weilTowerCompat_of_levelCompat (ellS N h U) (ellE ℓ h) invv invR hM (ecurveTwistZ ℓ h)
      (ecurveTwistZ_map ℓ h) (two_mem_ellS hNp.ne_zero h U) (hgood_ell hℓ hNp hh U) ep hLvl)
    (kummerSelfAnnihilating_of_PR _ _ (two_mem_ellS hNp.ne_zero h U) ep invv invR hPR) hpr hLR hcz

include hℓ hh in
/-- **`zero_iff` at one corank-zero constituent `E_ℓ^{(h)}`** (PROVED: corank-zero duality with
`compactSelmerTorsion_ell`). Inputs besides the length-input data:
* the central criterion `hcen` (lane (d)'s `central_eq_zero_iff`);
* `DexpKerLeKummer` (lane (d)'s `dexpKerLeKummer_of_printed`);
* the (K3) criterion `hK3` (lane (d)'s `dexp_eq_zero_iff_of_kato`). -/
theorem zero_iff_ell_at {Lc : CentralNormalization (Ecurve ℓ)} {u₀ : ℚ_[2]}
    (hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
    (ep : ∀ n, WeilPairingData (ellS N h U) (ellE ℓ h) n) (hLvl : WeilLevelCompat _ _ ep)
    (invv : ∀ v : placesS (ellS N h U),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (ellS N h U)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
    (h1 : (gsDataS (ellS N h U) invv invR).FiniteCohGS)
    (hloc : (gsDataS (ellS N h U) invv invR).FiniteCohLocal)
    (hPR : KummerSelfAnnihilatingPR _ (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) ep invv invR)
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hLR : MilneADT_I_3_7_real)
    (hcz : CorankZero (Ecurve ℓ) h)
    (dexp : (sysLoc (ellS N h U) (ellE ℓ h) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero h U))).L →ₗ[ℤ_[2]] ℚ_[2])
    (z : ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysH 1 h1).L)
    (hcen : u₀ = 0 ↔
      z ∈ Submodule.torsion ℤ_[2] ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysH 1 h1).L)
    (hinj : DexpKerLeKummer dexp
      (K₂ (ellS N h U) (ellE ℓ h) invv invR hloc (two_mem_ellS hNp.ne_zero h U)))
    (hK3 : dexp ((resv (ellS N h U) (ellE ℓ h) invv invR hloc h1
        (placeTwo _ (two_mem_ellS hNp.ne_zero h U))).lim z) = 0 ↔ Lc.Lstar h = 0) :
    u₀ = 0 ↔ Lc.Lstar h = 0 :=
  zero_iff_at_sixTerm (E₀ := Ecurve ℓ) (ellS N h U) invv invR hloc h1
    (two_mem_ellS hNp.ne_zero h U) dexp z hcen
    (compactSelmerTorsion_ell hℓ hNp hh U hM ep hLvl invv invR h1 hloc hPR hpr hLR hcz) hinj hK3

end Ell

/-- **The receivers' field `zero_iff` for `E = E_ℓ`** (PROVED: assembly of `zero_iff_ell_at`). At
every corank-zero constituent `x` the curve is `ellE ℓ (fam.h x)` and the place set
`ellS N (fam.h x) (U x)`. Choose there the length input's data: `hM`, the Weil family with
Lemma 16.1, and the witness `invv`, `invR` of the joint invariant hypotheses with its printed
self-annihilation, `h1`, `hloc`. Also choose a dual exponential, the central class, and the
inputs `hcen`, `DexpKerLeKummer`, `hK3`. -/
theorem zero_iff_ell {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N)
    {Lc : CentralNormalization (Ecurve ℓ)} {fam : BinaryFamily N}
    (u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2]) (U : (Fin fam.b → ZMod 2) → Finset ℕ)
    (hh : ∀ x, fam.h x ≠ 0)
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hLR : MilneADT_I_3_7_real)
    (hdata : ∀ x, CorankZero (Ecurve ℓ) (fam.h x) →
      ∃ (_ : (ellE ℓ (fam.h x)).IsElliptic)
        (_ : MilneEC2Prop81C (ellE ℓ (fam.h x)) (ellS N (fam.h x) (U x)))
        (ep : ∀ n, WeilPairingData (ellS N (fam.h x) (U x)) (ellE ℓ (fam.h x)) n)
        (_ : WeilLevelCompat _ _ ep)
        (invv : ∀ v : placesS (ellS N (fam.h x) (U x)),
          Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
        (invR : Ext.{0} (trivialZDisc (HrealS (ellS N (fam.h x) (U x))))
          ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
        (_ : KummerSelfAnnihilatingPR _ (ellE ℓ (fam.h x))
          (two_mem_ellS hNp.ne_zero (fam.h x) (U x)) ep invv invR)
        (h1 : (gsDataS (ellS N (fam.h x) (U x)) invv invR).FiniteCohGS)
        (hloc : (gsDataS (ellS N (fam.h x) (U x)) invv invR).FiniteCohLocal)
        (dexp : (sysLoc (ellS N (fam.h x) (U x)) (ellE ℓ (fam.h x)) invv invR hloc
          (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (U x)))).L →ₗ[ℤ_[2]] ℚ_[2])
        (z : ((gsTowerS (ellS N (fam.h x) (U x)) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L),
        (central (charEval u x) = 0 ↔ z ∈ Submodule.torsion ℤ_[2]
          ((gsTowerS (ellS N (fam.h x) (U x)) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L) ∧
        DexpKerLeKummer dexp (K₂ (ellS N (fam.h x) (U x)) (ellE ℓ (fam.h x)) invv invR hloc
          (two_mem_ellS hNp.ne_zero (fam.h x) (U x))) ∧
        (dexp ((resv (ellS N (fam.h x) (U x)) (ellE ℓ (fam.h x)) invv invR hloc h1
          (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (U x)))).lim z) = 0 ↔
          Lc.Lstar (fam.h x) = 0)) :
    ∀ x, CorankZero (Ecurve ℓ) (fam.h x) →
      (central (charEval u x) = 0 ↔ Lc.Lstar (fam.h x) = 0) := by
  intro x hx
  obtain ⟨_, hM, ep, hLvl, invv, invR, hPR, h1, hloc, dexp, z, hcen, hinj, hK3⟩ := hdata x hx
  exact zero_iff_ell_at hℓ hNp (hh x) (U x) hM ep hLvl invv invR h1 hloc hPR hpr hLR hx dexp z hcen
    hinj hK3

/-- **`DexpKerLeKummer` on the six-term local module at two, from the printed leaves** (PROVED:
lane (d)'s `dexpKerLeKummer_of_printed`, with `L₂_isTorsionFree`). -/
theorem dexpKerLeKummer_sixTerm (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (hloc : (gsDataS S invv invR).FiniteCohLocal) (h2 : 2 ∈ S)
    (BK : BlochKatoLocalData.{0, v} (sysLoc S E invv invR hloc (placeTwo S h2)).L)
    (dexp : (sysLoc S E invv invR hloc (placeTwo S h2)).L →ₗ[ℤ_[2]] ℚ_[2])
    (hdexp : ∀ y, dexp y = BK.expStarV (BK.rat y))
    (hB : BK.BergerKernelRemark) (hBK2 : BK.BlochKatoEx3112)
    (hBK1 : BK.BlochKatoEx3111 (K₂ S E invv invR hloc h2)) :
    DexpKerLeKummer dexp (K₂ S E invv invR hloc h2) :=
  have _instTF : Module.IsTorsionFree ℤ_[2] (L₂ S E invv invR hloc h2) :=
    L₂_isTorsionFree S E invv invR hloc h2
  BK.dexpKerLeKummer_of_printed (K₂ S E invv invR hloc h2) dexp hdexp hB hBK2 hBK1

/-- **The receivers' field `zero_iff` for `E = E_ℓ`, with `DexpKerLeKummer` from the printed
leaves** (PROVED: `zero_iff_ell_at` with `dexpKerLeKummer_sixTerm`). At every corank-zero
constituent, the inputs are:
* the length input's data, as in `zero_iff_ell`;
* Bloch–Kato local data `BK` on the local module at two, with `dexp = expStarV ∘ rat` and the
  printed leaves (Berger's kernel remark, Bloch–Kato (3.11.2) and (3.11.1));
* the central criterion `hcen` and the (K3) criterion `hK3`. Lane (d)'s `central_eq_zero_iff`
  and `dexp_eq_zero_iff_of_kato` have exactly these conclusions. -/
theorem zero_iff_ell_printed {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N)
    {Lc : CentralNormalization (Ecurve ℓ)} {fam : BinaryFamily N}
    (u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2]) (U : (Fin fam.b → ZMod 2) → Finset ℕ)
    (hh : ∀ x, fam.h x ≠ 0)
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hLR : MilneADT_I_3_7_real)
    (hdata : ∀ x, CorankZero (Ecurve ℓ) (fam.h x) →
      ∃ (_ : (ellE ℓ (fam.h x)).IsElliptic)
        (_ : MilneEC2Prop81C (ellE ℓ (fam.h x)) (ellS N (fam.h x) (U x)))
        (ep : ∀ n, WeilPairingData (ellS N (fam.h x) (U x)) (ellE ℓ (fam.h x)) n)
        (_ : WeilLevelCompat _ _ ep)
        (invv : ∀ v : placesS (ellS N (fam.h x) (U x)),
          Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
        (invR : Ext.{0} (trivialZDisc (HrealS (ellS N (fam.h x) (U x))))
          ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
        (_ : KummerSelfAnnihilatingPR _ (ellE ℓ (fam.h x))
          (two_mem_ellS hNp.ne_zero (fam.h x) (U x)) ep invv invR)
        (h1 : (gsDataS (ellS N (fam.h x) (U x)) invv invR).FiniteCohGS)
        (hloc : (gsDataS (ellS N (fam.h x) (U x)) invv invR).FiniteCohLocal)
        (BK : BlochKatoLocalData.{0, v} (sysLoc (ellS N (fam.h x) (U x)) (ellE ℓ (fam.h x)) invv
          invR hloc (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (U x)))).L)
        (dexp : (sysLoc (ellS N (fam.h x) (U x)) (ellE ℓ (fam.h x)) invv invR hloc
          (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (U x)))).L →ₗ[ℤ_[2]] ℚ_[2])
        (z : ((gsTowerS (ellS N (fam.h x) (U x)) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L),
        (∀ y, dexp y = BK.expStarV (BK.rat y)) ∧ BK.BergerKernelRemark ∧ BK.BlochKatoEx3112 ∧
        BK.BlochKatoEx3111 (K₂ (ellS N (fam.h x) (U x)) (ellE ℓ (fam.h x)) invv invR hloc
          (two_mem_ellS hNp.ne_zero (fam.h x) (U x))) ∧
        (central (charEval u x) = 0 ↔ z ∈ Submodule.torsion ℤ_[2]
          ((gsTowerS (ellS N (fam.h x) (U x)) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L) ∧
        (dexp ((resv (ellS N (fam.h x) (U x)) (ellE ℓ (fam.h x)) invv invR hloc h1
          (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (U x)))).lim z) = 0 ↔
          Lc.Lstar (fam.h x) = 0)) :
    ∀ x, CorankZero (Ecurve ℓ) (fam.h x) →
      (central (charEval u x) = 0 ↔ Lc.Lstar (fam.h x) = 0) := by
  intro x hx
  obtain ⟨_, hM, ep, hLvl, invv, invR, hPR, h1, hloc, BK, dexp, z, hdexp, hB, hBK2, hBK1, hcen,
    hK3⟩ := hdata x hx
  exact zero_iff_ell_at hℓ hNp (hh x) (U x) hM ep hLvl invv invR h1 hloc hPR hpr hLR hx dexp z hcen
    (dexpKerLeKummer_sixTerm _ _ invv invR hloc _ BK dexp hdexp hB hBK2 hBK1) hK3

end ZInQ.Manuscript.RC.Even.ZeroIff

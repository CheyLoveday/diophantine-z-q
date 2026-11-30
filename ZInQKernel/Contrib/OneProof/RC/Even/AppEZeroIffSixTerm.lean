import ZInQKernel.Contrib.OneProof.GaloisX1Local
import ZInQKernel.Contrib.OneProof.RC.Even.AppECorankZeroDuality

/-!
# Theorem 5.3, Lane RC11-even: `zero_iff` on the six-term objects

`zero_iff_of_exists` (AppECorankZeroDuality) takes, at each corank-zero constituent, a global
module, a local module at two, restriction, the compact Kummer image, the dual exponential and the
central class. This file fixes the first four to the six-term lane's genuine objects, for an
elliptic curve `E/ℚ`, a finite set of primes `S ∋ 2`, local invariant maps `invv`, `invR` and the
finiteness hypotheses `hloc`, `h1`:
* the global module `lim_n H¹(G_S, E[2ⁿ](K_S))`, i.e. `((gsTowerS S E invv invR).sysH 1 h1).L`;
* the local module `lim_n H¹(G_{v₂}, E[2ⁿ](K_S))`, i.e. `(sysLoc S E invv invR hloc (placeTwo S h2)).L`;
* restriction `loc₂ = (resv S E invv invR hloc h1 (placeTwo S h2)).lim`;
* the compact Kummer image `K₂ S E invv invR hloc h2`, i.e. `H¹_f(ℚ₂, T)`.

`zero_iff_at_sixTerm` gives `zero_iff` at one corank-zero constituent, for the twist
`qtwist E₀ h` and the constituent's six-term data. `zero_iff_of_sixTerm` is the receivers' field
`zero_iff`, with the curve tied to `qtwist E₀ (fam.h x)` at every constituent. Both are PROVED
(assembly) from the four constituent inputs over these objects. The inputs are:
* the central criterion (lane (d));
* compact Selmer torsion (six-term lane);
* `DexpKerLeKummer` (lane (d), from printed leaves);
* the (K3) zero criterion (lane (d)).
-/

noncomputable section

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT

namespace ZInQ.Manuscript.RC.Even.ZeroIff

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Contrib.CloudB3RC53

attribute [local instance] gsDataSDecEq

/-- **`zero_iff` at one corank-zero constituent, on the six-term objects** (PROVED: corank-zero
duality). For the twist `E = qtwist E₀ h`, six-term data `(S, invv, invR, hloc, h1, h2)` (the same
data the constituent's length input is built from), a dual exponential `dexp` on the local limit at
two and the central class `z`, the four inputs give `u₀ = 0 ↔ L_*(h) = 0`. -/
theorem zero_iff_at_sixTerm {E₀ : WeierstrassCurve ℚ} {Lc : CentralNormalization E₀} {h : ℤ}
    {u₀ : ℚ_[2]} (S : Finset ℕ) [(qtwist E₀ h).IsElliptic]
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (hloc : (gsDataS S invv invR).FiniteCohLocal) (h1 : (gsDataS S invv invR).FiniteCohGS)
    (h2 : 2 ∈ S)
    (dexp : (sysLoc S (qtwist E₀ h) invv invR hloc (placeTwo S h2)).L →ₗ[ℤ_[2]] ℚ_[2])
    (z : ((gsTowerS S (qtwist E₀ h) invv invR).sysH 1 h1).L)
    (hcen : u₀ = 0 ↔
      z ∈ Submodule.torsion ℤ_[2] ((gsTowerS S (qtwist E₀ h) invv invR).sysH 1 h1).L)
    (hsel : CompactSelmerTorsion (resv S (qtwist E₀ h) invv invR hloc h1 (placeTwo S h2)).lim
      (K₂ S (qtwist E₀ h) invv invR hloc h2))
    (hinj : DexpKerLeKummer dexp (K₂ S (qtwist E₀ h) invv invR hloc h2))
    (hK3 : dexp ((resv S (qtwist E₀ h) invv invR hloc h1 (placeTwo S h2)).lim z) = 0 ↔
      Lc.Lstar h = 0) :
    u₀ = 0 ↔ Lc.Lstar h = 0 := by
  rw [hcen, mem_torsion_iff_dexp_eq_zero _ _ dexp hsel hinj, hK3]

/-- **`zero_iff` on the six-term objects** (PROVED: assembly of `zero_iff_of_exists`). At every
corank-zero constituent `x`, the curve is the twist `qtwist E₀ (fam.h x)`; choose the six-term data
`(S, invv, invR, hloc, h1, h2)`, a dual exponential `dexp` on the local limit at two and the
central class `z`, together with the four inputs: the central criterion, compact Selmer torsion,
`DexpKerLeKummer` and the (K3) criterion. -/
theorem zero_iff_of_sixTerm {N : ℕ} {E₀ : WeierstrassCurve ℚ} {Lc : CentralNormalization E₀}
    {fam : BinaryFamily N} (u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2])
    (h : ∀ x, CorankZero E₀ (fam.h x) →
      ∃ (S : Finset ℕ) (_ : (qtwist E₀ (fam.h x)).IsElliptic)
        (invv : ∀ v : placesS S,
          Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
        (invR : Ext.{0} (trivialZDisc (HrealS S))
          ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
        (hloc : (gsDataS S invv invR).FiniteCohLocal) (h1 : (gsDataS S invv invR).FiniteCohGS)
        (h2 : 2 ∈ S)
        (dexp : (sysLoc S (qtwist E₀ (fam.h x)) invv invR hloc (placeTwo S h2)).L →ₗ[ℤ_[2]] ℚ_[2])
        (z : ((gsTowerS S (qtwist E₀ (fam.h x)) invv invR).sysH 1 h1).L),
        (central (charEval u x) = 0 ↔
          z ∈ Submodule.torsion ℤ_[2] ((gsTowerS S (qtwist E₀ (fam.h x)) invv invR).sysH 1 h1).L) ∧
        CompactSelmerTorsion (resv S (qtwist E₀ (fam.h x)) invv invR hloc h1 (placeTwo S h2)).lim
          (K₂ S (qtwist E₀ (fam.h x)) invv invR hloc h2) ∧
        DexpKerLeKummer dexp (K₂ S (qtwist E₀ (fam.h x)) invv invR hloc h2) ∧
        (dexp ((resv S (qtwist E₀ (fam.h x)) invv invR hloc h1 (placeTwo S h2)).lim z) = 0 ↔
          Lc.Lstar (fam.h x) = 0)) :
    ∀ x, CorankZero E₀ (fam.h x) → (central (charEval u x) = 0 ↔ Lc.Lstar (fam.h x) = 0) := by
  intro x hx
  obtain ⟨S, _, invv, invR, hloc, h1, h2, dexp, z, hcen, hsel, hinj, hK3⟩ := h x hx
  exact zero_iff_at_sixTerm S invv invR hloc h1 h2 dexp z hcen hsel hinj hK3

end ZInQ.Manuscript.RC.Even.ZeroIff

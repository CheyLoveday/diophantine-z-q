import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoConstituent
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSBridge

/-!
# The `L`-function identity of the constituent from Kato's definition of `L_S`

The field `EllKatoConstituent.hLfun` (the `L`-function identity at the minimal model) follows from
the leaf `KatoLSReading` (Kato, Astérisque 295, §6.2, p. 161) at the constituent's objects, under the
manuscript's domain `Adm ℓ` and the level support `KatoLevelBCDT K.W` (PROVED:
`KatoLS.katoLFunIdentitySq_of_reading`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.K16KatoTwist ZInQ.Manuscript.RC.Even.KatoLS

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-- **The type of `EllKatoConstituent.hLfun` from the leaf** (PROVED): for the data node `Z`, the
modulus `D`, `√h = s ∈ ℚ(ζ_D)`, the continuation `F` of `L(E^h, s)` and `ℓh = c·m²` with `c`
squarefree, Kato's `L_S` read at `S = prime(2DN)` and `χ = χ_h` gives
`L_S(f, χ_h, 1) = F(1) · ∏_{p ∈ S} N_p(twistModel c)/p`. -/
theorem EllKatoUniform.hLfun_of_reading (K : EllKatoUniform ℓ N hℓ hNp L cE) (hAdm : Adm ℓ)
    (hLev : KatoLevelBCDT K.W) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (Z : KatoZetaData K.W K.Mk) (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0)
    (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) ((fam.h x : ℤ) : ℚ))
    (F : ℂ → ℂ) (hF : IsLContinuation (qtwist (Ecurve ℓ) (fam.h x)) F)
    (csq m : ℤ) (hcsq : Squarefree csq) (hm : m ≠ 0) (hℓh : (ℓ : ℤ) * fam.h x = csq * m ^ 2)
    (hread : KatoLSReading Z (2 * D * K.W.N).primeFactors D
      (cycQuadDirichlet D s hs ((fam.h x : ℤ) : ℚ) hs2)) :
    ZD.KatoLFunIdentitySq Z (2 * D * K.W.N).primeFactors D
      (cycQuadDirichlet D s hs ((fam.h x : ℤ) : ℚ) hs2) (F 1) csq :=
  katoLFunIdentitySq_of_reading hAdm hLev Z (fam.odd x) (fam.sqfree x) s hs hs2 hF hcsq hm hℓh
    hread

end ZInQ.Manuscript.RC.Even.ExpStar

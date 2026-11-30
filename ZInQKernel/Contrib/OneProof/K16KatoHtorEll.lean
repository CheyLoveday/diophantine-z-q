import ZInQKernel.Contrib.OneProof.K16KatoH2TorsionEll
import ZInQKernel.Contrib.OneProof.K16EllDet

/-! # The receivers' torsion field `htor` from Kato's Theorem 12.4 (1) for the twist curve

The receivers' field `htor` (the torsion of `𝐇²(T₂E_ℓ(χ_x))`, `χ_x = familyChar fam x`) at the level
`M = ellFamilyM ℓ fam` follows from ONE leaf: `KatoModularWith (qtwist (Ecurve ℓ) h_x) (Kato124One M)`,
i.e. some modular representation `W` attached to the newform of the twist `E_ℓ^{(h_x)}` such that Kato's
Theorem 12.4 (1) holds for every lattice of `W.V`.

**The leaf (PRINTED).**
* Kato, Astérisque 295 (2004), Theorem 12.4 (1), p. 221: "𝐇²(T) is a torsion Λ-module". There is no
  `p ≠ 2` and no non-CM hypothesis in (1).
* Kato 12.2, p. 220, and §8.2, pp. 180–181, for the objects `𝐇^q(T)`.
* The node reading `KatoModularWith` (`K16KatoModular`): the twist curve's newform, its representation
  `W` with `V₂E′ ≅ W.V(1)`, BCDT plus Kato (14.10.3).

PROVED: **`htor_of_hmodh`**, whose conclusion is literally the receivers' `htor` field type: for every
continuity witness `hc`, `KatoH2Torsion (katoNATH M (ellTate (Ecurve ℓ) Qb)
(katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) hc)`. The proof is the κ- and ψ-free twist chain
`katoH2Torsion_ecurve`, with `familyChar fam x = quadChar (familySqrt fam x)` (definitional) and
`s² = h_x`. No relation between `M` and the bad primes is needed.

`Qb` and `katoGTOmega` are the same type, `AlgebraicClosure ℚ` (`qb_eq_katoGTOmega`, `rfl`).

Local instances: `katoK16EllM_neZero` (as in the receivers' file).
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16KatoModular
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16CoeffSheaf

attribute [local instance] katoK16EllM_neZero

theorem qb_eq_katoGTOmega : Qb = katoGTOmega := rfl

/-- **The receivers' `htor` from `KatoModularWith (qtwist (Ecurve ℓ) h_x) (Kato124One M)`** (PROVED). -/
theorem htor_of_hmodh {ℓ N : ℕ} [NeZero ℓ] (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (hmodh : KatoModularWith (qtwist (Ecurve ℓ) (fam.h x)) (Kato124One (ellFamilyM ℓ fam))) :
    ∀ hc : KatoContinuous (ellTate (Ecurve ℓ) Qb)
        (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)),
      KatoH2Torsion (katoNATH (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) hc) := by
  intro hc
  have hh : ((fam.h x : ℤ) : ℚ) ≠ 0 := by
    have h0 : fam.h x ≠ 0 := by
      intro h0
      simpa [h0] using fam.odd x
    exact_mod_cast h0
  exact katoH2Torsion_ecurve (ellFamilyM ℓ fam) (Nat.pos_of_ne_zero (NeZero.ne ℓ)) hh
    (familySqrt Qb fam x) (familySqrt_sq Qb fam x) (familySqrt_ne_zero Qb fam x) hmodh hc

end ZInQ.Contrib.K16KatoTwist

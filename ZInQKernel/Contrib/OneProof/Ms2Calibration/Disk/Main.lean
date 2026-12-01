import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.Torsion
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.SelH0
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.CoefInvariants

/-!
# `DiskArith` of the address from the printed leaves and one glue statement

Proposition `ex:arith-central-calibration` (`diophantine_zq.tex`, tex 4005–4021).

`diskArith_of_prints`: for a totally imaginary `K`, `DiskArith G tA shaA` with
`tA = |E^{(h)}(K)_tors|` (the genuine torsion subgroup of the `K`-points of the twist) follows from

* `InvariantsCount G` (GLUE: `|M_i^{G_{K,S}}| = |E^{(h)}(K)[2^i]|^i`);
* `SelDualityPrint G` (PRINT, UNREAD: duality for the self-dual Kummer Selmer complexes);
* `SelH1Selmer G shaA` (GLUE + PRINT, UNREAD: `H¹ = Sel_{2^i} ⊗ A_i`, Selmer sequence, `|Ш| = shaA`);
* `MordellWeilRankOne G` (PRINT, UNREAD: `E^{(h)}(K) ≅ ℤ × T`, `T` finite).

The degree-zero step (`H⁰` of the Selmer complex is `H⁰(G_{K,S}, M_i) = M_i^{G_{K,S}}`) and the
stable torsion are PROVED (`selH0Invariants_of_invariants`, `torsionStable_of_rankOne`).

`diskArith_of_twist`: the same with `InvariantsCount G` replaced by the smaller
`TwistInvariantsCount G` (GLUE: the `χ_h`-eigenpoints of `E[2^i](K_S)` are `E^{(h)}(K)[2^i]`);
the passage `(A_i ⊗ E[2^i])(χ_h)^G ≅ (E[2^i]^{χ_h})^i` is PROVED (`invariantsCount_of_twist`).
PROVED from the stated inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Disk

open NumberField ZInQ.Contrib.RC53Assist.Calibration
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ}

/-- **`DiskArith` with `tA = |E^{(h)}(K)_tors|`** from the invariants count, duality, the Selmer
sequence and Mordell–Weil with rank one. PROVED from the stated inputs. -/
theorem diskArith_of_prints {G : GenuineKummerData K E₀ hZ} {shaA : ℕ}
    (hK : ∀ w : InfinitePlace K, w.IsComplex) (hInv : InvariantsCount G)
    (hD : SelDualityPrint G) (hS : SelH1Selmer G shaA) (hMW : MordellWeilRankOne G) :
    DiskArith G (Nat.card (AddCommGroup.torsion (twistPts G))) shaA :=
  diskArith_of_rankOne hK (selH0Invariants_of_invariants G hInv) hD hS hMW

/-- **`DiskArith` with `tA = |E^{(h)}(K)_tors|`** from the twist eigenpoint count, duality, the
Selmer sequence and Mordell–Weil with rank one. PROVED from the stated inputs. -/
theorem diskArith_of_twist {G : GenuineKummerData K E₀ hZ} {shaA : ℕ}
    (hK : ∀ w : InfinitePlace K, w.IsComplex) (hTw : TwistInvariantsCount G)
    (hD : SelDualityPrint G) (hS : SelH1Selmer G shaA) (hMW : MordellWeilRankOne G) :
    DiskArith G (Nat.card (AddCommGroup.torsion (twistPts G))) shaA :=
  diskArith_of_prints hK (invariantsCount_of_twist G hTw) hD hS hMW

end ZInQ.Contrib.OneProof.Ms2Calibration.Disk

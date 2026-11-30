import ZInQKernel.Contrib.OneProof.K16KatoPeriodDatum
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalContRat
import ZInQKernel.Contrib.PAdicHodge.DeRham

/-!
# The period datum with Kato's de Rham comparison (P2 stage 1)

`KatoPeriodDatumDR W` extends `KatoPeriodDatum W` by a reference lattice `L₀` of `W.V` and Kato's comparison

  `cmpF : ℚ₂ ⊗_ℚ S(f) ≃ₗ[ℚ₂] Fil⁰ D_dR(V(f)(1))`,

stated on the native `G_{ℚ₂}`-representation `katoVf1 L₀ = ℚ₂ ⊗_{ℤ₂} L₀(1)` (C2's `katoRVV` of `katoL1Rep W L₀`, the
restriction along `katoLCIota`), with P1's `D_dR` and `Fil` (Kato 9.3's objects on main's `B_dR`).

Reading (Kato, Astérisque 295, 9.4, p. 188, PRINTED): "V_{F_λ}(f) is a de Rham representation
of Gal(ℚ̄_p/ℚ_p), D^i_dR(V_{F_λ}(f)) = D_dR(V_{F_λ}(f)) for i ⩽ 0, D^i_dR(V_{F_λ}(f)) = 0 for i ⩾ k, and as a quotient of
D^i_dR(V_{k,ℚ_p}(Y_1(N))) = M_k(X_1(N)) ⊗ ℚ_p (1 ⩽ i ⩽ k − 1), we have D^i_dR(V_{F_λ}(f)) = S(f) ⊗_F F_λ for
1 ⩽ i ⩽ k − 1", with the twist rule on the same page, D⁰_dR(V(i)) = D^i_dR(V). For `k = 2`, `F = ℚ`, `λ = 2`:
`S(f) ⊗ ℚ₂ = Fil¹ D_dR(V(f)) = Fil⁰ D_dR(V(f)(1))`. The field `cmpF` is read as that identification (an N1-class node
reading, like the other fields of the period datum). The reference lattice is immaterial: every lattice gives the same
`ℚ₂`-representation via `KatoLattice.baseChangeEquiv` (stage 0).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'}

/-- **`V(f)(1) = ℚ₂ ⊗_{ℤ₂} L(1)` as a topological `ℚ₂`-representation of `G_{ℚ₂} = GK 2 ⊥`.** -/
def katoVf1 (L : KatoLattice W) : TopRep.{0} ℚ_[2] (GK 2 ⊥) := katoRVV (katoL1Rep W L)

/-- **The period datum with Kato's de Rham comparison** (module docstring for the reading of `cmpF`). -/
structure KatoPeriodDatumDR (W : KatoNewformRep E') extends KatoPeriodDatum W where
  /-- A reference `Gal(ℚ̄/ℚ)`-stable lattice of `W.V`. -/
  L₀ : KatoLattice W
  /-- **Kato 9.4, p. 188**: `S(f) ⊗ ℚ₂ = Fil⁰ D_dR(V(f)(1))`. -/
  cmpF : TensorProduct ℚ ℚ_[2] Sf ≃ₗ[ℚ_[2]] Fil (katoVf1 L₀) 0

end ZInQ.Manuscript.RC.KatoSupport

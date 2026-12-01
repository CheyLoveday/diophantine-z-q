import ZInQKernel.Contrib.OneProof.Ms2AppE.K3Genuine
import ZInQKernel.Contrib.OneProof.Ms2AppE.WedgeGenuine

/-!
# The family scalar of (E.4): the remaining statement of Proposition `ex:app-even-scalar`

Manuscript App. E, Proposition `ex:app-even-scalar` (tex 7367–7385) and its proof (tex 7386–7611),
with the central specialization of the scalar (tex 7532–7543, 7653–7658, 7776–7779).

For one admissible family the manuscript defines a single scalar `u^{ev} ∈ Λ[1/2][G]` by
`u^{ev} θ = 2^{−c_E} a ∧ b` (E.4), against a basis `θ` of the inverse determinant line of the
positive complex `C⁺` over the family coefficients: `a` is the connecting class of the fixed real
invariant generator and `b` an integral positive lift of `2^{c_E+1} F_E Z_F`. It proves
`2^{c_E} u^{ev} ∈ Λ[G]` ((E.3)–(E.5)), and that character evaluation followed by the derived
central specialization `t ↦ 0` carries (E.4) to the same wedge for the central positive complex
`C_h⁺` ("Character evaluation and derived central specialization preserve this equality and its
cone maps", tex 7539–7541).

In this development the retained central class is the integral `zRet = 2^{c_E} F_E (Z_F)_x(0)`
(`K3Genuine.lean`), so the scalar recorded here is `u' = 2^{c_E} u^{ev}`: its central frame is
`(a, w)` with `w` a lift of `2 · zRet` along the positive cone, `u'_h(0)` has the valuation of the
coordinate of `a ∧ w` on the inverse determinant line of a finite free model of `C_h⁺`
(`vuCentral`, `WedgeGenuine.lean`), and `u'` has group-basis coefficients in `Λ` up to a fixed
power of two. The factor `2^{c_E}` changes `v₂ u_h(0)` by the fixed `c_E`, so (3.2) for `u'` and for
`u^{ev}` are the same statement up to the constant.

## The statement (isolated, not proved here)

`FamilyDeterminantScalar` asserts, for every admissible family, one scalar `u'` (by its
group-basis coefficients) with
* `2^{C} u'_g ∈ Λ` for every `g` (E.5), with `C` fixed before the family;
* at every corank-zero constituent, `u'_h(0) = 0` exactly when `zRet` is torsion (the frame is
  rationally degenerate exactly then: `a` is primitive and the central rational positive complex
  has rank-two `H¹`, tex 7777);
* at every corank-zero constituent, for every finite free Smith model `M` of `C_h⁺`, every
  generator `t` of `H⁰(ℝ, T)` and every lift `w` of `2 · zRet`, the valuation of `u'_h(0)` is
  `vuCentral M (a t) w` (`CentralScalarIsDeterminant`).

What it would take: the construction of `u^{ev}` on the `Λ[G]`-perfect model of the tree
(`famTower_lambdaGPerfect`), the computation (E.3) `C⁺ ⊗ 𝒪[G] ≃ 𝒪[G]²[−1]` of the residual positive
complex (tex 7429–7518), the integrality (E.4a)–(E.5) from (K2) at the height-one primes and the
coefficientwise intersection `A ∩ 𝒪 = Λ`, and the base change of determinant lines along
`Λ[G] → ℤ₂` (character, then `t ↦ 0`) compatible with the cone maps (Knudsen–Mumford
functoriality of the determinant; Knudsen–Mumford, Math. Scand. 39 (1976), UNREAD).

Kinds: a definition (the isolated statement).
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open NumberField IsDedekindDomain Module
open ZInQ.Manuscript.MsAppELengths ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.SelmerComplex

/-- **The family scalar of (E.4) and its central specialization** (Proposition
`ex:app-even-scalar`, tex 7367–7385, 7519–7543, 7591–7611; central form tex 7653–7658,
7776–7779). Isolated statement; see the module docstring for what it asserts and what proving
it requires. The argument `hfin2` supplies the finiteness of `E^h(ℚ₂)[2^∞]` used to build the
positive-cone sequence `posConeOne`. -/
def FamilyDeterminantScalar (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) (hN : N ≠ 0)
    (D : FEData E N) (P : KatoRetainedPrint E N)
    (hM : ∀ fam : BinaryFamily N, MilneADTI415All (familyPlaces fam))
    (hfin2 : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      Finite (H0Dloc E fam hN x placeTwo)) : Prop :=
  ∃ C : ℕ, ∀ fam : BinaryFamily N, ∃ u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2],
    (∀ g, InLam ((2 : ℚ_[2]) ^ C • u g)) ∧
    ∀ x : Fin fam.b → ZMod 2, CorankZero E (fam.h x) →
      (central (charEval u x) = 0 ↔
        zRet E fam hN x D P (one_le_eRet N) (factorization_le_eRet N) ∈
          Submodule.torsion ℤ (HGlob E fam hN x 1)) ∧
      ∀ (σ ρ : Type) [Fintype σ] [Fintype ρ] [DecidableEq σ] [DecidableEq ρ]
        (M : CentralPosModel E fam hN x σ ρ) (t : HReal E fam hN x 0) (w : PosH E fam hN x 1),
        Submodule.span ℤ_[2] {t} = ⊤ →
        (@posConeOne E N fam hN x _ (hM fam) (hfin2 fam x)).b w =
          2 • zRet E fam hN x D P (one_le_eRet N) (factorization_le_eRet N) →
        CentralScalarIsDeterminant M ((@posConeOne E N fam hN x _ (hM fam) (hfin2 fam x)).a t) w
          (central (charEval u x)).valuation

end ZInQ.Manuscript.Ms2AppE

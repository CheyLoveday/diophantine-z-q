import ZInQKernel.Contrib.OneProof.K16KatoH2TorsionEll
import ZInQKernel.Contrib.CloudB3E1NoCM.Invariance

/-! # Non-CM of the curves `E_ℓ^{(h)}`: one named OPEN input for the base curve `E₁`

**The OPEN input `EllNoCMOpen`** (not proved, never assumed silently): the curve
`E₁ : y² = x(x − 1)(x + 3)` has no complex multiplication over `ℚ̄`, in the form "every isogeny
endomorphism of `E₁/ℚ̄` is `n • id` for some `n ∈ ℤ`", i.e. `End_{ℚ̄}(E₁) = ℤ`. This is the
non-CM condition of Serre 1972 (Invent. Math. 15, p. 259: "supposons que E n'a pas de
multiplication complexe", the ring of `K̄`-endomorphisms being `ℤ`) and of Milne, *Elliptic
Curves*, 5.12 ("without complex multiplication over ℚ^al").

It is the manuscript's standing assumption, tex 6835–6837: "Fix a non-CM elliptic curve
$E/\mathbf Q$ of conductor $N$, its weight-two newform $f$, $T=T_2E$, and $V=T\otimes\mathbf Q_2$.
In the application $E=E_\ell$ is fixed first." (also tex 2836: "Fix the non-CM elliptic curve
$E/\mathbf Q$, its conductor $N$, …"). It is used at tex 7228–7232 (Kato 13.4 (iv), (v)).

Evidence and missing leaf: `j(E_ℓ) = c₄³/Δ = 35152/9 = 2⁴·13³/3²` for every `ℓ ≠ 0`, not integral
at `3`. "CM ⇒ `j` integral (equivalently, potentially good reduction everywhere)" would close it;
it is printed only in Milne's unrefereed *Complex Multiplication* notes (Prop. 7.12, p. 55);
Silverman's *Advanced Topics* (II.6.1, VII.5.5) and Serre–Tate 1968 were not accessible; Milne
*Elliptic Curves* III states integrality of `j(τ)` only for maximal orders. So the statement stays
OPEN.

PROVED here: **`ellNoCM_qtwist_ecurve`**: `EllNoCMOpen` implies the same for every
`qtwist (Ecurve ℓ) h = W_{ℓh}`, `ℓ h ≠ 0`, by transport along the change of variables
`u = 1/√(ℓh)` over `ℚ̄` (`noCM_variableChange`).

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open WeierstrassCurve
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3E1NoCM

/-- **`End_{ℚ̄}(E) = ℤ`**: every isogeny endomorphism of `E` over `ℚ̄ = AlgebraicClosure ℚ` is an
integer multiple of the identity. -/
def EllNoCMQbar (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  ∀ f : TauCeti.Isogeny.Hom (E.baseChange katoGTOmega).toAffine (E.baseChange katoGTOmega).toAffine,
    ∃ n : ℤ, f = n • TauCeti.Isogeny.Hom.id (E.baseChange katoGTOmega).toAffine

/-- **OPEN input: `E₁ : y² = x(x − 1)(x + 3)` has no CM** (see the module docstring). -/
def EllNoCMOpen : Prop := @EllNoCMQbar (ellWa 1) (ellWa_isElliptic one_ne_zero)

theorem katoTw_ellWa_baseChange_isElliptic {a : ℚ} (ha : a ≠ 0) :
    ((ellWa a).baseChange katoGTOmega).IsElliptic := by
  have := ellWa_isElliptic ha
  infer_instance

/-- `W_a = C • W_1` over `ℚ̄`, `u = s⁻¹`, `s² = a`. -/
theorem katoTw_ellWa_variableChange (a : ℚ) (s : katoGTOmega)
    (hs : s ^ 2 = algebraMap ℚ katoGTOmega a) (hs0 : s ≠ 0) :
    (⟨Units.mk0 s⁻¹ (inv_ne_zero hs0), 0, 0, 0⟩ : VariableChange katoGTOmega) •
      ((ellWa 1).baseChange katoGTOmega) = (ellWa a).baseChange katoGTOmega := by
  have ha : ((a : ℚ) : katoGTOmega) = s ^ 2 := by rw [hs]; simp
  ext <;> simp [ellWa, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, baseChange, ha] <;> field_simp

/-- Transport of "every endomorphism is `n • id`" along `C • W = V`. -/
theorem katoNoCM_of_eq {W V : WeierstrassCurve katoGTOmega} [W.IsElliptic] [V.IsElliptic]
    (C : VariableChange katoGTOmega) (h : C • W = V)
    (hW : ∀ f : TauCeti.Isogeny.Hom W.toAffine W.toAffine,
      ∃ n : ℤ, f = n • TauCeti.Isogeny.Hom.id W.toAffine) :
    ∀ f : TauCeti.Isogeny.Hom V.toAffine V.toAffine,
      ∃ n : ℤ, f = n • TauCeti.Isogeny.Hom.id V.toAffine := by
  subst h
  exact noCM_variableChange W C hW

/-- **Non-CM for `W_a`, `a ≠ 0`, from `EllNoCMOpen`.** -/
theorem ellNoCM_ellWa (h1 : EllNoCMOpen) {a : ℚ} (ha : a ≠ 0) :
    @EllNoCMQbar (ellWa a) (ellWa_isElliptic ha) := by
  have := ellWa_isElliptic (one_ne_zero (α := ℚ))
  have := ellWa_isElliptic ha
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ katoGTOmega a) (by norm_num : 0 < 2)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, map_eq_zero] at hs
    exact ha hs
  have e := katoTw_ellWa_variableChange a s hs hs0
  unfold EllNoCMQbar
  exact katoNoCM_of_eq _ e h1

/-- **Non-CM for every `E_ℓ^{(h)} = qtwist (Ecurve ℓ) h`**, `ℓ > 0`, `h ≠ 0`, from `EllNoCMOpen`. -/
theorem ellNoCM_qtwist_ecurve (h1 : EllNoCMOpen) {ℓ : ℕ} (hℓ : 0 < ℓ) {h : ℚ} (hh : h ≠ 0) :
    @EllNoCMQbar (qtwist (Ecurve ℓ) h) (katoTw_qtwist_ecurve_isElliptic hℓ hh) := by
  have e := katoTw_qtwist_ecurve ℓ h
  have h2 := ellNoCM_ellWa h1 (mul_ne_zero (by exact_mod_cast hℓ.ne' : (ℓ : ℚ) ≠ 0) hh)
  revert h2
  generalize katoTw_qtwist_ecurve_isElliptic hℓ hh = I
  revert I
  rw [e]
  intro I h2
  exact h2

/-- **Non-CM for every `E_ℓ = Ecurve ℓ`**, `ℓ > 0`, from `EllNoCMOpen`. -/
theorem ellNoCM_ecurve (h1 : EllNoCMOpen) {ℓ : ℕ} (hℓ : 0 < ℓ) (I : (Ecurve ℓ).IsElliptic) :
    @EllNoCMQbar (Ecurve ℓ) I := by
  have e : Ecurve ℓ = ellWa (ℓ : ℚ) := by
    ext <;> simp [Ecurve, ZInQ.Manuscript.curve, ellWa]
  have h2 := ellNoCM_ellWa h1 (by exact_mod_cast hℓ.ne' : (ℓ : ℚ) ≠ 0)
  revert I h2
  rw [e]
  intro I h2
  exact h2

end ZInQ.Contrib.K16KatoTwist

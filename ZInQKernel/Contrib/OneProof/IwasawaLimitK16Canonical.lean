import ZInQKernel.Contrib.OneProof.KatoEtaleK16Naturality
import ZInQKernel.Contrib.OneProof.IwasawaLimitComposable

/-!
# Lane L3c, canonical form: inverse limits of the canonical K16 sequences in degree two

The coefficient-reduction lane gives the K16 sequence at the odd places as a functor of the
coefficient sheaf (`katoK16Ladder`):
`H²(Y, j_* F) ⟶ H²(U, F) ⟶ H²(⨁_v RΓ(Spec K^h_v, tU_v^* F))`, with canonical maps, exact for
torsion `F` (`katoK16Ladder_obj_exact`), and `T / 2^b` with the reductions
`T / 2^{b+1} ⟶ T / 2^b` (`etaleK16TwoPowerSystem`). This file uses these as the source of the
inverse systems, in place of abstract hypotheses.

* `katoK16TwoPower_lim_exact` (one field, limit over the coefficients `T / 2^b`): if every
  `H²(Y, j_*(T / 2^b))` is finite, the limit sequence `lim_b H²(Y, j_*(T/2^b)) ⟶
  lim_b H²(U, T/2^b) ⟶ lim_b H²(loc)` is exact at the middle term.
* `katoK16Tower_lim_exact` (the diagonal tower `k ↦ (K_k, T_k / 2^k)`): transitions are
  `cor k ∘ ladder(reduction)`, where the reduction part is the canonical ladder map of
  `T_{k+1} / 2^{k+1} ⟶ T_{k+1} / 2^k` over `K_{k+1}`. The corestriction part
  `cor k : ladder_{K_{k+1}}(T_{k+1} / 2^k) ⟶ ladder_{K_k}(T_k / 2^k)` is an explicit input; it is
  being built in another lane and is kept as an explicit hypothesis here. If every
  `H²(Y_k, j_*(T_k / 2^k))` is finite, the limit sequence is exact at `lim_k H²(U_k, T_k / 2^k)`.

The finiteness hypotheses are kept local, as in `IwasawaLimitK16Glue.lean`, and are to be replaced
by the shared finiteness statement (lane L1) once that file is available. The groups here are
abelian groups (`ℤ`-modules). Exactness is a property of the underlying maps, so it holds for any
`Λ`-module structure on these limits for which the limit maps are `Λ`-linear. That structure (the
Galois action through the finite quotients of `Λ`) is not part of the canonical ladder and is a
remaining input for the base change to `A_𝔭` (`appE_cone_inputs_of_flat`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ZInQ.Manuscript.RC.KatoSupport

namespace ZInQ.Manuscript.RC.IwasawaLimit

universe u

section Coefficient

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
  (T : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))

/-- The canonical K16 sequence of `T / 2^b`. -/
def katoK16TwoPowerLES (b : ℕ) : ComposableArrows AddCommGrpCat.{u} 2 :=
  (etaleK16TwoPowerSystem T ⋙ katoK16Ladder K (M := M)).obj (Opposite.op b)

/-- Its transition maps, induced by the reductions `T / 2^{b+1} ⟶ T / 2^b`. -/
def katoK16TwoPowerLESTrans (b : ℕ) :
    katoK16TwoPowerLES K (M := M) T (b + 1) ⟶ katoK16TwoPowerLES K (M := M) T b :=
  (etaleK16TwoPowerSystem T ⋙ katoK16Ladder K (M := M)).map (homOfLE (Nat.le_succ b)).op

/-- The terms of `katoK16TwoPowerLES` are `H²(Y, j_*(T/2^b))`, `H²(U, T/2^b)` and the local term,
with the canonical maps. -/
theorem katoK16TwoPowerLES_terms (b : ℕ) :
    (katoK16TwoPowerLES K (M := M) T b).obj' 0 =
        (katoK16H2Y K (M := M)).obj (etaleK16TwoPowerQuotient T b) ∧
      (katoK16TwoPowerLES K (M := M) T b).obj' 1 =
        (katoK16H2U K (M := M)).obj (etaleK16TwoPowerQuotient T b) ∧
      (katoK16TwoPowerLES K (M := M) T b).obj' 2 =
        (katoK16H2Loc K (M := M)).obj (etaleK16TwoPowerQuotient T b) :=
  ⟨rfl, rfl, rfl⟩

/-- **Limit over the coefficients `T / 2^b` at one field.** -/
theorem katoK16TwoPower_lim_exact
    (hfin : ∀ b, Finite ((katoK16TwoPowerLES K (M := M) T b).obj' 0)) :
    Function.Exact (caLimFirst (katoK16TwoPowerLES K (M := M) T) (katoK16TwoPowerLESTrans K T))
      (caLimSecond (katoK16TwoPowerLES K (M := M) T) (katoK16TwoPowerLESTrans K T)) :=
  ca_lim_exact _ _ (fun b => katoK16TwoPowerSystem_exact K T b) hfin

end Coefficient

section Tower

variable (Kf : ℕ → Type u) [∀ n, Field (Kf n)] [∀ n, NumberField (Kf n)] (M : ℕ) [NeZero M]
  (T : ∀ n, EtaleAb (Spec (CommRingCat.of
    (Localization.Away ((2 : 𝓞 (Kf n)) * (M : 𝓞 (Kf n)))))))

/-- The canonical K16 sequence at the diagonal level `(K_k, T_k / 2^k)`. -/
def katoK16TowerLES (k : ℕ) : ComposableArrows AddCommGrpCat.{u} 2 :=
  (katoK16Ladder (Kf k) (M := M)).obj (etaleK16TwoPowerQuotient (T k) k)

/-- The transition maps of the diagonal tower: the canonical ladder map of the reduction
`T_{k+1} / 2^{k+1} ⟶ T_{k+1} / 2^k` over `K_{k+1}`, followed by the corestriction `cor k`. -/
def katoK16TowerTrans
    (cor : ∀ k, (katoK16Ladder (Kf (k + 1)) (M := M)).obj
        (etaleK16TwoPowerQuotient (T (k + 1)) k) ⟶
      (katoK16Ladder (Kf k) (M := M)).obj (etaleK16TwoPowerQuotient (T k) k)) (k : ℕ) :
    katoK16TowerLES Kf M T (k + 1) ⟶ katoK16TowerLES Kf M T k :=
  (katoK16Ladder (Kf (k + 1)) (M := M)).map (etaleK16TwoPowerReduction (T (k + 1)) k) ≫ cor k

/-- The terms of `katoK16TowerLES` are `H²(Y_k, j_*(T_k/2^k))`, `H²(U_k, T_k/2^k)` and the local
term. -/
theorem katoK16TowerLES_terms (k : ℕ) :
    (katoK16TowerLES Kf M T k).obj' 0 =
        (katoK16H2Y (Kf k) (M := M)).obj (etaleK16TwoPowerQuotient (T k) k) ∧
      (katoK16TowerLES Kf M T k).obj' 1 =
        (katoK16H2U (Kf k) (M := M)).obj (etaleK16TwoPowerQuotient (T k) k) ∧
      (katoK16TowerLES Kf M T k).obj' 2 =
        (katoK16H2Loc (Kf k) (M := M)).obj (etaleK16TwoPowerQuotient (T k) k) :=
  ⟨rfl, rfl, rfl⟩

/-- **Limit over the diagonal tower** `k ↦ (K_k, T_k / 2^k)`, corestriction explicit. -/
theorem katoK16Tower_lim_exact
    (cor : ∀ k, (katoK16Ladder (Kf (k + 1)) (M := M)).obj
        (etaleK16TwoPowerQuotient (T (k + 1)) k) ⟶
      (katoK16Ladder (Kf k) (M := M)).obj (etaleK16TwoPowerQuotient (T k) k))
    (hfin : ∀ k, Finite ((katoK16TowerLES Kf M T k).obj' 0)) :
    Function.Exact (caLimFirst (katoK16TowerLES Kf M T) (katoK16TowerTrans Kf M T cor))
      (caLimSecond (katoK16TowerLES Kf M T) (katoK16TowerTrans Kf M T cor)) :=
  ca_lim_exact _ _ (fun k => katoK16Ladder_obj_exact (Kf k) (etaleK16TwoPowerQuotient (T k) k)
    (2 ^ k) (Nat.pos_of_ne_zero (pow_ne_zero k two_ne_zero))
    (etaleK16TwoPowerQuotient_nsmul (T k) k)) hfin

end Tower

end ZInQ.Manuscript.RC.IwasawaLimit

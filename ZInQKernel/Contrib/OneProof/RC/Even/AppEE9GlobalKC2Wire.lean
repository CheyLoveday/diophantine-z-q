import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalKC2
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalX3Desc

/-!
# ELLIOT E9, file 5 wiring: the KC2 comparison at the six-term lane's `ε₁` (PROVED)

At lane (e)'s descents `e9DescX L`, the level maps of file 5 (`e9ConeXPhiOf`) are the six-term
lane's `e9XPhi1` (`rfl`), and its transitions / actions (`e9XTA`, `e9XAct`, `e9XHAct`, `e9XPhi1_t`,
`e9XPhi1_a`) fill file 5's binders. Hence `e9X3Mfull_eq_coneRoute`: the six-term lane's `ε₁` at
`(x, 𝔭)`, `e9X3Mfull`, sends `1 ⊗ (chain classes)` to `C.f₁ ((katoELConeMj …).symm (1 ⊗ y))`.
-/

noncomputable section

open CategoryTheory Abelian
open scoped TensorProduct
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.GaloisPT
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16Finiteness

namespace ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] katoK16Ell_isElliptic katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {N₀ : ℕ} (ℓ : ℕ) [NeZero ℓ] (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
  [NeZero (ellFamilyM ℓ fam)] {D : PosTowerData (k16S (ellFamilyM ℓ fam)) fam.b}
  (L : E9XLink D (Ecurve ℓ) (familyChar Qb fam x) x)
  (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
    EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1)

/-- **File 5's level maps are the six-term lane's** (PROVED, `rfl`). -/
theorem e9ConeXPhiOf_eq_e9XPhi1 (k : ℕ) :
    e9ConeXPhiOf x (isOpen_ker_familyChar Qb fam x) L hB1 k =
      e9XPhi1 hB1 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
        (e9DescX L (isOpen_ker_familyChar Qb fam x)) k :=
  AddEquiv.ext fun _ => rfl

/-- File 3's transition hypothesis for `e9ConeXPhiOf`, from the six-term lane's `e9XPhi1_t`. -/
theorem e9ConeXPhiOf_t (k : ℕ) (a : Abelian.Ext (trivialZS (GS (k16S (ellFamilyM ℓ fam))))
    (towMxDisc D x (k + 1)) 1) :
    e9ConeXPhiOf x (isOpen_ker_familyChar Qb fam x) L hB1 k
        (e9XTA (A := fun k => (concS (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x)).mod (k + 1)) (q := 1)
          (fun k => (concS (Ecurve ℓ) (familyChar Qb fam x)
            (isOpen_ker_familyChar Qb fam x)).trans (k + 1))
          (e9DescX L (isOpen_ker_familyChar Qb fam x))
          (e9DescX_transHom L (isOpen_ker_familyChar Qb fam x)) k a) =
      (katoGLGlueTower (ellFamilyM ℓ fam) (Ecurve ℓ) _ (isOpen_ker_familyChar Qb fam x)).pHf1
        (k + 1) (e9ConeXPhiOf x (isOpen_ker_familyChar Qb fam x) L hB1 (k + 1) a) := by
  rw [e9ConeXPhiOf_eq_e9XPhi1, e9ConeXPhiOf_eq_e9XPhi1]
  exact e9XPhi1_t hB1 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
    (e9DescX L (isOpen_ker_familyChar Qb fam x))
    (e9DescX_transHom L (isOpen_ker_familyChar Qb fam x)) k a

-- Matching `e9XPhi1_a` against the action binder needs recursion depth above the default 512.
set_option maxRecDepth 1000 in
/-- File 3's action hypothesis for `e9ConeXPhiOf`, from the six-term lane's `e9XPhi1_a`. -/
theorem e9ConeXPhiOf_a :
    E9HφaProp (katoGLGlueTower (ellFamilyM ℓ fam) (Ecurve ℓ) _ (isOpen_ker_familyChar Qb fam x))
      (A := fun k => Abelian.Ext (trivialZS (GS (k16S (ellFamilyM ℓ fam)))) (towMxDisc D x k) 1)
      (e9XAct (A := fun k => (concS (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x)).mod (k + 1)) (q := 1)
        (e9DescX L (isOpen_ker_familyChar Qb fam x))
        (e9DescX_actRing L (isOpen_ker_familyChar Qb fam x)))
      (e9ConeXPhiOf x (isOpen_ker_familyChar Qb fam x) L hB1) := by
  intro k l a
  rw [e9ConeXPhiOf_eq_e9XPhi1]
  exact e9XPhi1_a hB1 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
    (e9DescX L (isOpen_ker_familyChar Qb fam x))
    (e9DescX_actRing L (isOpen_ker_familyChar Qb fam x))
    (e9DescX_actHom L (isOpen_ker_familyChar Qb fam x))
    (e9DescX_actHom_fN L (isOpen_ker_familyChar Qb fam x)) k l a

variable {χ₀ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin fam.b → ZMod 2)}
  (hc : KatoContinuous (famTate fam.b (Ecurve ℓ)) (famRep χ₀ ψ))
  (heq : familyChar Qb fam x = χ₀ * (sgnChar x).comp ψ)
  (F : E9FamLink D (Ecurve ℓ) χ₀ ψ)

include heq in
-- Matching the six-term lane's `ε₁` against file 5's needs recursion depth above the default 512
-- and unfolding `e9X3Mfull` needs more than the default heartbeats (within the 800000 cap).
set_option maxRecDepth 1000 in
set_option maxHeartbeats 800000 in
/-- **KC2 comparison at the six-term lane's `ε₁`** (PROVED): `e9X3Mfull (1 ⊗ a) =
C.f₁ ((katoELConeMj …).symm (1 ⊗ y))` for the chain classes `a` of the family classes `w k` and
Kato's class `y` whose `(k+1, k+1)` entries are their `ε_x`-specializations. -/
theorem e9X3Mfull_eq_coneRoute (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hLF : ∀ k t, e9XPt L k (F.φT k t) = katoRTLevelEquiv (Ecurve ℓ) _
      (isOpen_ker_familyChar Qb fam x) (k + 1) (Submodule.Quotient.mk t))
    (a : e9LimMod (A := e9XLevA (A := fun k =>
          (concS (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x)).mod (k + 1)) 1
        (e9DescX L (isOpen_ker_familyChar Qb fam x)))
      (e9XTA (A := fun k => (concS (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x)).mod (k + 1)) (q := 1)
        (fun k => (concS (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x)).trans (k + 1))
        (e9DescX L (isOpen_ker_familyChar Qb fam x))
        (e9DescX_transHom L (isOpen_ker_familyChar Qb fam x)))
      (e9XAct (A := fun k => (concS (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x)).mod (k + 1))
        (q := 1)
        (e9DescX L (isOpen_ker_familyChar Qb fam x))
        (e9DescX_actRing L (isOpen_ker_familyChar Qb fam x)))
      (e9XHAct (A := fun k => (concS (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x)).mod (k + 1))
        (q := 1) (fun k => (concS (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x)).trans (k + 1))
        (e9DescX L (isOpen_ker_familyChar Qb fam x))
        (e9DescX_transHom L (isOpen_ker_familyChar Qb fam x))
        (e9DescX_actRing L (isOpen_ker_familyChar Qb fam x))
        (e9DescX_act_trans L (isOpen_ker_familyChar Qb fam x))))
    (w : ∀ k, katoKOLevel (ellFamilyM ℓ fam) 1
      (fun m => katoNATA (famTate fam.b (Ecurve ℓ)) (famRep χ₀ ψ) hc m) (k + 1) (k + 1))
    (ha : ∀ k, a.1 k = e9ChainLev x hc F hB1 k (w k))
    (y : katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) 1)
    (hy : ∀ k, ((katoNAHModAddEquiv (ellFamilyM ℓ fam) 1 (concτA (Ecurve ℓ) _
        (isOpen_ker_familyChar Qb fam x)) (katoGL_concA_tors (Ecurve ℓ) _
          (isOpen_ker_familyChar Qb fam x))).symm y).1 (k + 1) (k + 1) =
      (katoKOKatoMap (ellFamilyM ℓ fam) 1 (k + 1) ((katoKOSheaf (ellFamilyM ℓ fam)).map
        (e9FamSpecAOf x hc heq (isOpen_ker_familyChar Qb fam x) (k + 1)))).hom (w k)) :
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    e9X3Mfull ℓ (NeZero.ne ℓ) fam x 𝔭 L hB1 (1 ⊗ₜ a) =
      (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).f₁
        ((katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭).symm (1 ⊗ₜ y)) := by
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  refine Eq.trans ?_ (e9ChainX_eq_coneRoute_atPrime ℓ fam x 𝔭 hc heq F L hLF hB1 _ _ _
    (e9ConeXPhiOf_t ℓ fam x L hB1) (e9ConeXPhiOf_a ℓ fam x L hB1) a w ha y hy)
  unfold e9X3Mfull e9XEpsAtPrime1
  rw [e9EpsAtPrime1_tmul]
  exact congrArg (fun v => (1 : Localization.AtPrime 𝔭) ⊗ₜ[cycIwasawaRing] v)
    (e9LimHf1_ext _ _ _ fun _ => rfl)

end ZInQ.Manuscript.RC.Even.AppE

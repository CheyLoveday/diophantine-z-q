import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalX3Inst
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9DescWrap

/-! # E9 global chain: ε₁, ε₂ at a character through the descents `e9DescX`

For a link `L : E9XLink D (Ecurve ℓ) (familyChar Qb fam x) x` from a positive-tower datum `D` at
`S = k16S (ellFamilyM ℓ fam)`, the descents `e9DescX L hχo k` (`N = towMx D x k`) with their transition and
action squares feed the engine instantiation: for every height-one prime `𝔭` of `lamHalf`,

* `e9X3Mfull : A_𝔭 ⊗ lim_k Ext¹_{G_S}(ℤ, towMx D x k) ≃ₗ[A_𝔭] (katoK16EllConeData ℓ hℓ fam x 𝔭).Mfull`,
* `e9X3H2full : A_𝔭 ⊗ lim_k Ext²_{G_S}(ℤ, towMx D x k) ≃ₗ[A_𝔭] (katoK16EllConeData ℓ hℓ fam x 𝔭).H2full`,

with `cycIwasawaRing` acting on the limit through the levelwise `cycLevel (k + 1)`-action of `towMx`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.MilneII29Printed ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16Finiteness
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53

variable {N₀ nb : ℕ} (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
  (𝔭 : Ideal lamHalf) [𝔭.IsPrime] [NeZero (ellFamilyM ℓ fam)] [(Ecurve ℓ).IsElliptic]
  {D : PosTowerData (k16S (ellFamilyM ℓ fam)) fam.b}
  (L : E9XLink D (Ecurve ℓ) (familyChar Qb fam x) x)

/-- **ε₁ at `𝔭` through the descents `e9DescX`.** -/
def e9X3Mfull
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1) :=
  e9XEpsAtPrime1 ℓ hℓ fam x 𝔭 hB1 (e9DescX L (isOpen_ker_familyChar Qb fam x))
    (e9DescX_transHom L (isOpen_ker_familyChar Qb fam x))
    (e9DescX_actRing L (isOpen_ker_familyChar Qb fam x))
    (e9DescX_actHom L (isOpen_ker_familyChar Qb fam x))
    (e9DescX_actHom_fN L (isOpen_ker_familyChar Qb fam x))
    (e9DescX_act_trans L (isOpen_ker_familyChar Qb fam x))

/-- **ε₂ at `𝔭` through the descents `e9DescX`.** -/
def e9X3H2full
    (hB2 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 2) :=
  e9XEpsAtPrime2 ℓ hℓ fam x 𝔭 hB2 (e9DescX L (isOpen_ker_familyChar Qb fam x))
    (e9DescX_transHom L (isOpen_ker_familyChar Qb fam x))
    (e9DescX_actRing L (isOpen_ker_familyChar Qb fam x))
    (e9DescX_actHom L (isOpen_ker_familyChar Qb fam x))
    (e9DescX_actHom_fN L (isOpen_ker_familyChar Qb fam x))
    (e9DescX_act_trans L (isOpen_ker_familyChar Qb fam x))

end ZInQ.Manuscript.RC.Even.AppE

import ZInQKernel.Contrib.OneProof.AppEK1.IwasawaHypothesisLeaves
import ZInQKernel.Contrib.OneProof.RC.LambdaCoef.HeightOne

/-!
# `H¹_Iw` free of rank one at `𝔭`, from torsion-freeness and rank one

Manuscript tex 7239–7249: "Its localization away from two is torsion-free … Thus `𝐇¹_𝔭` is free
of rank one." The commutative algebra behind "thus": at a height-one prime `𝔭 ∌ 2` of
`Λ = ℤ₂[[t]]`, `Λ_𝔭` is a discrete valuation ring (`Λ` is a UFD, so `𝔭 = (g)` is principal and
`Λ_𝔭` is a noetherian local domain with principal nonzero maximal ideal:
`isDiscreteValuationRing_localization`), and a finitely generated torsion-free module over a
principal ideal domain is free. Hence `FreeRankOneAt` follows from

* `KatoFiniteH1Iw` (PRINT, UNREAD): `H¹_Iw` is finitely generated,
* `TorsionFreeAt 𝔭`: `H¹_Iw(Tχ_x)_𝔭` is torsion-free over `Λ_𝔭`, and
* `RankOneAt 𝔭`: its rank over `Λ_𝔭` is one (the generic rank of `H¹_Iw`, from Kato's Euler
  characteristic (12.2.2), p. 220, and the torsion of `H²_Iw`),

(`freeRankOneAt_of_leaves`), and (K2) follows with these leaves in place of `FreeRankOneAt`
(`k2_divisibility_of_leaves'`).
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
open ZInQ.Manuscript.RC.Uniform (Lambda)

/-- **`Λ_𝔭` is a discrete valuation ring** at every height-one prime `𝔭 ∌ 2` of `Λ = ℤ₂[[t]]`. -/
theorem isDiscreteValuationRing_localization (𝔭 : Ideal Lambda) [𝔭.IsPrime] (hht : 𝔭.height = 1)
    (h2 : (2 : Lambda) ∉ 𝔭) : IsDiscreteValuationRing (Localization.AtPrime 𝔭) := by
  have hne : 𝔭 ≠ Ideal.span {2} := fun h => h2 (h ▸ Ideal.mem_span_singleton_self 2)
  obtain ⟨g, -, hg, -⟩ := exists_prime_eq_span_of_height_one hht hne
  have : IsDomain (Localization.AtPrime 𝔭) :=
    IsLocalization.isDomain_localization 𝔭.primeCompl_le_nonZeroDivisors
  have hnf : ¬ IsField (Localization.AtPrime 𝔭) := by
    intro hf
    have hbot : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) = ⊥ :=
      (IsLocalRing.isField_iff_maximalIdeal_eq).mp hf
    have h1 := IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime 𝔭) 𝔭
    rw [hbot] at h1
    change Ideal.comap (algebraMap Lambda (Localization.AtPrime 𝔭)) ⊥ = 𝔭 at h1
    rw [← RingHom.ker_eq_comap_bot] at h1
    have hinj : Function.Injective (algebraMap Lambda (Localization.AtPrime 𝔭)) :=
      IsLocalization.injective _ 𝔭.primeCompl_le_nonZeroDivisors
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj] at h1
    rw [← h1, Ideal.height_bot] at hht
    exact zero_ne_one hht
  refine ((IsDiscreteValuationRing.TFAE (Localization.AtPrime 𝔭) hnf).out 1 5).mpr ?_
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭]
  have hm : Ideal.map (algebraMap Lambda (Localization.AtPrime 𝔭)) 𝔭 =
      Ideal.span {algebraMap Lambda (Localization.AtPrime 𝔭) g} := by
    have key : ∀ I : Ideal Lambda, I = Ideal.span {g} →
        Ideal.map (algebraMap Lambda (Localization.AtPrime 𝔭)) I =
          Ideal.span {algebraMap Lambda (Localization.AtPrime 𝔭) g} := by
      intro I hI
      rw [hI, Ideal.map_span, Set.image_singleton]
    exact key 𝔭 hg
  rw [hm]
  exact ⟨⟨_, rfl⟩⟩

section Leaves

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **Leaf: `H¹_Iw(Tχ_x)_𝔭` is torsion-free over `Λ_𝔭`** (manuscript tex 7240–7247: a torsion
element would come from invariants of the rational coefficient algebra at that prime, excluded by
the open commutator subgroup acting on `Vχ` without fixed vectors). -/
def TorsionFreeAt (𝔭 : Ideal Lambda) [𝔭.IsPrime] : Prop :=
  Module.IsTorsionFree (Localization.AtPrime 𝔭)
    (LocalizedModule 𝔭.primeCompl (IwHPrim E fam hN x 1))

/-- **Leaf: `H¹_Iw(Tχ_x)_𝔭` has rank one over `Λ_𝔭`** (manuscript tex 7237–7239: generic rank one,
from Kato's finiteness and Euler characteristic (12.2.1)–(12.2.2), p. 220). -/
def RankOneAt (𝔭 : Ideal Lambda) [𝔭.IsPrime] : Prop :=
  Module.finrank (Localization.AtPrime 𝔭) (LocalizedModule 𝔭.primeCompl (IwHPrim E fam hN x 1)) = 1

/-- **Free of rank one at `𝔭` from finiteness, torsion-freeness and rank one.** -/
theorem freeRankOneAt_of_leaves (hfin : KatoFiniteH1Iw E fam hN x) (𝔭 : Ideal Lambda) [𝔭.IsPrime]
    (hht : 𝔭.height = 1) (h2 : (2 : Lambda) ∉ 𝔭) (htf : TorsionFreeAt E fam hN x 𝔭)
    (hrk : RankOneAt E fam hN x 𝔭) : FreeRankOneAt E fam hN x 𝔭 := by
  have : IsDiscreteValuationRing (Localization.AtPrime 𝔭) :=
    isDiscreteValuationRing_localization 𝔭 hht h2
  have : IsDomain (Localization.AtPrime 𝔭) :=
    IsLocalization.isDomain_localization 𝔭.primeCompl_le_nonZeroDivisors
  have : Module.Finite Lambda (IwHPrim E fam hN x 1) := hfin
  have : Module.Finite (Localization.AtPrime 𝔭)
      (LocalizedModule 𝔭.primeCompl (IwHPrim E fam hN x 1)) :=
    Module.Finite.of_isLocalizedModule 𝔭.primeCompl
      (LocalizedModule.mkLinearMap 𝔭.primeCompl (IwHPrim E fam hN x 1))
  have : Module.IsTorsionFree (Localization.AtPrime 𝔭)
      (LocalizedModule 𝔭.primeCompl (IwHPrim E fam hN x 1)) := htf
  have : Module.Free (Localization.AtPrime 𝔭)
      (LocalizedModule 𝔭.primeCompl (IwHPrim E fam hN x 1)) :=
    Module.free_of_finite_type_torsion_free'
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [hrk, Module.finrank_self])⟩

end Leaves

/-- **(K2) from the print and the leaves**, with `FreeRankOneAt` replaced by `TorsionFreeAt` and
`RankOneAt`. -/
theorem k2_divisibility_of_leaves' {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ}
    (hK : KatoThm13_4Iw E N) (hE : HasNoCM E) (P : KatoRetainedPrint E N) (fam : BinaryFamily N)
    (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) {e : ℕ} (he : 1 ≤ e) (hv : N.factorization 2 ≤ e)
    (hI : KatoHypI E fam hN x (iwClass fam hN x P he hv)) (hV : KatoHypV E fam hN x)
    (h2 : LocalTwoLeaf E N) (hb : OldPlaceLeaf E N) (hgood : GoodPlaceLeaf E fam hN x)
    (hfin : KatoFiniteH1Iw E fam hN x)
    (𝔭 : Ideal Lambda) [𝔭.IsPrime] (hht : 𝔭.height = 1) (h2p : (2 : Lambda) ∉ 𝔭)
    (htf : TorsionFreeAt E fam hN x 𝔭) (hrk : RankOneAt E fam hN x 𝔭) :
    lenAt 𝔭 (HCSx E fam hN x 2) ≤
      lenAt 𝔭 (HCSx E fam hN x 1 ⧸
        Submodule.span Lambda {(feDataOfLeaves E N h2 hb).FE • ZFx fam hN x P he hv}) :=
  k2_divisibility_of_leaves hK hE P fam hN x he hv hI hV h2 hb hgood hfin 𝔭 hht h2p
    (freeRankOneAt_of_leaves E fam hN x hfin 𝔭 hht h2p htf hrk)

end ZInQ.Manuscript.AppEK1

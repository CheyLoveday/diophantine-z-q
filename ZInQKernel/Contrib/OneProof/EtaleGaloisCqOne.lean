import ZInQKernel.Contrib.OneProof.EtaleGaloisExactE
import ZInQKernel.Contrib.OneProof.EtaleGaloisCanonicalMapCor
import ZInQKernel.Contrib.OneProof.HochschildSerreExtExactFunctor
import ZInQKernel.Contrib.OneProof.KatoK16HqUSheafH

/-! # The canonical map in degree one: injectivity, and bijectivity by counting

Setting: `U = Spec ℤ[1/(2M)]` (`katoTowU M`), `G_S = GS (k16S M)`, `F_N = k16SModuleSheaf M N`,
and the canonical map `c_q = etaleGaloisCq M hE N q : H^q(G_S, N) → H^q(U, F_N)`.

## Injectivity in degree one (proved, every discrete `G_S`-module)

`etaleGaloisCq_one_injective`: `c₁` is injective for every discrete `G_S`-module `N`. Proof by
effaceability: embed `N ↪ I` with `I` injective, `0 → N → I → Q → 0`. Every class of `H¹(G_S, N)`
is `x₃ ∘ δ` for some `x₃ ∈ H⁰(G_S, Q)`. Since `N ↦ F_N` is exact, `c₁(x₃ ∘ δ) = c₀(x₃) ∘ δ_F`;
if this vanishes, `c₀(x₃)` comes from `H⁰(U, F_I)`, hence (degree `0` is bijective and `c` is
natural) `x₃` comes from `H⁰(G_S, I)`, and then `x₃ ∘ δ = 0`.

## Bijectivity by counting (our step)

`etaleGaloisCqBij_one_of`: for `N` finite of `2`-power order, if
* `F_N` is finite locally constant of `2`-power order (`hF`),
* `e` identifies the generic stalk of `F_N` with the inflation of `N`,
* the finiteness statement of Milne, ADT (2nd ed.), II, Theorem 2.13(a), p. 174, holds for `F_N`
  (`ADTII213aGlobal`, the statement of the `global` field of the finiteness input, verbatim), and
* the printed instance of Milne, ADT II, Proposition 2.9, p. 170, holds in degree `1`
  (`MilneADTII29Printed … 1`: an abstract isomorphism, no map),

then `c₁` is bijective: it is injective, and `H¹(U, F_N)` is finite of the same cardinality as
`H¹(G_S, N)`. -/

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Contrib.GaloisPT ZInQ.Contrib.MilneII29Printed ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.K16Finiteness

/-- Milne, ADT (2nd ed.), II, Theorem 2.13(a), p. 174, on `U = Spec 𝓞_K[1/(2M)]`, for finite
locally constant sheaves of `2`-power order: the statement of the `global` field of the
finiteness input `FinitenessLiterature`, verbatim (in universe `0`). -/
def ADTII213aGlobal : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (M : ℕ), M ≠ 0 →
    ∀ (F : Sheaf (k16U K M).smallEtaleTopology AddCommGrpCat.{0}),
      IsFiniteLocallyConstantTwoPower F → ∀ q : ℕ, Finite (Sheaf.H F q)

/-- The finiteness input gives `ADTII213aGlobal` (its `global` field). -/
theorem adtII213aGlobal_of_finitenessLiterature (h : FinitenessLiterature.{0}) :
    ADTII213aGlobal :=
  h.global

/-- **Injectivity in degree one.** For every discrete `G_S`-module `N`, the canonical map
`H¹(G_S, N) → H¹(U, F_N)` is injective. -/
theorem etaleGaloisCq_one_injective (M : ℕ) [NeZero M] (hE : EtaleGaloisExactE M)
    (N : DiscreteModCat (GS (k16S M))) :
    Function.Injective (etaleGaloisCq M hE N 1) := by
  have : PreservesFiniteColimits (k16SModuleSheaf M) := hE
  have : EnoughInjectives (DiscreteModCat (GS (k16S M))) :=
    inferInstanceAs (EnoughInjectives (ZInQ.Contrib.HochschildSerre.DiscMod (GS (k16S M))))
  have : PreservesFiniteLimits (k16SModuleSheaf M) :=
    sModuleSheaf_preservesFiniteLimits (katoGTEtaQ M) katoGTOmega (resKS (k16S M))
      (continuous_resKS (k16S M))
  have : (k16SModuleSheaf M).Additive :=
    sModuleSheaf_additive (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M))
  have hc0 : ∀ X, Function.Bijective (etaleGaloisCq M hE X 0) := fun X =>
    etaleCq_zero_bijective (katoGTEtaQ M) katoGTOmega (resKS (k16S M))
      (continuous_resKS (k16S M)) (surjective_resKS (k16S M)) X
  let f := Injective.ι N
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel f) }
  have hFS : (S.map (k16SModuleSheaf M)).ShortExact := hS.map_of_exact (k16SModuleSheaf M)
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx
  rw [AddSubgroup.mem_bot]
  have hxI : x.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x hxI (zero_add 1)
  have key : etaleGaloisCq M hE N 1 (x₃.comp hS.extClass (zero_add 1)) =
      (etaleGaloisCq M hE S.X₃ 0 x₃).comp hFS.extClass (zero_add 1) := by
    show (Ext.mk₀ (cqUnit (katoGTEtaQ M) katoGTOmega (resKS (k16S M))
        (continuous_resKS (k16S M)))).comp
        ((x₃.comp hS.extClass (zero_add 1)).mapExactFunctor (k16SModuleSheaf M)) (zero_add 1) =
      ((Ext.mk₀ (cqUnit (katoGTEtaQ M) katoGTOmega (resKS (k16S M))
        (continuous_resKS (k16S M)))).comp
        (x₃.mapExactFunctor (k16SModuleSheaf M)) (zero_add 0)).comp hFS.extClass (zero_add 1)
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.comp_assoc _ _ _ (add_zero 0) (zero_add 1) (by simp)]
  rw [key] at hx
  obtain ⟨y₂, hy₂⟩ := Ext.covariant_sequence_exact₃ _ hFS _ (zero_add 1) hx
  obtain ⟨z₂, rfl⟩ := (hc0 S.X₂).2 y₂
  have hz : etaleGaloisCq M hE S.X₃ 0 (z₂.comp (Ext.mk₀ S.g) (add_zero 0)) =
      etaleGaloisCq M hE S.X₃ 0 x₃ := by
    rw [etaleGaloisCq_natural]
    exact hy₂
  rw [← (hc0 S.X₃).1 hz, Ext.comp_assoc _ _ _ (add_zero 0) (zero_add 1) (by simp),
    hS.comp_extClass, Ext.comp_zero]

/-- **Bijectivity in degree one by counting**, from local constancy `hF` of `F_N`, the generic
stalk identification `e`, the finiteness statement ADT II 2.13(a) and the printed instance of
ADT II 2.9 in degree `1`. -/
theorem etaleGaloisCqBij_one_of (M : ℕ) [NeZero M] (hE : EtaleGaloisExactE M)
    (hFin : ADTII213aGlobal) (N : DiscreteModCat (GS (k16S M)))
    (hF : IsFiniteTwoPower N → IsFiniteLocallyConstantTwoPower ((k16SModuleSheaf M).obj N))
    (e : Nonempty ((genericStalk (katoGTEtaQ M) katoGTOmega).obj ((k16SModuleSheaf M).obj N) ≅
      (k16Infl M).obj N))
    (hP : ∀ hN : IsFiniteTwoPower N,
      MilneADTII29Printed M ((k16SModuleSheaf M).obj N) (hF hN) N e 1) :
    EtaleGaloisCqBij M hE N 1 := by
  intro hN
  have hfin : Finite (Sheaf.H ((k16SModuleSheaf M).obj N) 1) :=
    hFin ℚ M (NeZero.ne M) ((k16SModuleSheaf M).obj N) (hF hN) 1
  obtain ⟨φ⟩ := milneII29_integral M ((k16SModuleSheaf M).obj N) (hF hN) N hN e 1 (hP hN)
  have hfin' : Finite (Ext (trivialZS (GS (k16S M))) N 1) := Finite.of_equiv _ φ.toEquiv
  exact Function.Injective.bijective_of_nat_card_le (etaleGaloisCq_one_injective M hE N)
    (Nat.card_congr φ.toEquiv).le

/-- The tower form of `etaleGaloisCqBij_one_of`, at every level of a tower of coefficients. -/
theorem etaleGaloisCqBij_one_of_tower (M : ℕ) [NeZero M] (hE : EtaleGaloisExactE M)
    (hFin : ADTII213aGlobal) (N : ℕ → DiscreteModCat (GS (k16S M)))
    (hF : ∀ n, IsFiniteTwoPower (N n) →
      IsFiniteLocallyConstantTwoPower ((k16SModuleSheaf M).obj (N n)))
    (e : ∀ n, Nonempty ((genericStalk (katoGTEtaQ M) katoGTOmega).obj
      ((k16SModuleSheaf M).obj (N n)) ≅ (k16Infl M).obj (N n)))
    (hP : ∀ n (hN : IsFiniteTwoPower (N n)),
      MilneADTII29Printed M ((k16SModuleSheaf M).obj (N n)) (hF n hN) (N n) (e n) 1) :
    ∀ n, EtaleGaloisCqBij M hE (N n) 1 := fun n =>
  etaleGaloisCqBij_one_of M hE hFin (N n) (hF n) (e n) (hP n)

end ZInQ.Contrib.EtaleGaloisComparison

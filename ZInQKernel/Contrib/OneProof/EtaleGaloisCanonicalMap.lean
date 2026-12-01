import ZInQKernel.Contrib.OneProof.MilneADTII29Printed

/-! # The canonical comparison map `H^q(G_S, N) → H^q(U_ét, F_N)`

Setting: a scheme `U`, a field `K` with `η : Spec K ⟶ U`, a separable closure `Ω` of `K`, a
topological group `H` and a continuous `π : Gal(Ω/K) →* H`; `F_N = sModuleSheaf N = η_*(Ñ)` for a
discrete `H`-module `N` (inflated to `Gal(Ω/K)`).

## The map (native)

If the functor `N ↦ F_N` is exact (it is always left exact; right exactness is the hypothesis
`PreservesFiniteColimits`), it induces maps on `Ext` groups, and with the canonical morphism
`ι : ℤ_U ⟶ F_ℤ` (the adjunction transpose of `η^* ℤ_U ≅ ℤ`) we define

  `etaleCq N q : H^q(H, N) = Ext^q(ℤ, N) → Ext^q(ℤ_U, F_N) = H^q(U, F_N)`,
  `e ↦ ι ∘ F(e)`.

It is natural in `N` (`etaleCq_natural`); followed by the restriction to the generic point
`galoisComparison` it is inflation `H^q(H, N) → H^q(Gal(Ω/K), N)` (`etaleCq_inflation`); for `π`
surjective, in degree `0` it is the inverse of the proved isomorphism `degreeZeroEquiv`
(`etaleCq_zero`, `etaleCq_zero_bijective`). If it is bijective for the modules satisfying `P`, it
yields the hypothesis structure `MilneII29` of the comparison file, with all its fields proved
(`milneII29OfCq`): naturality and the compatibility with inflation come from functoriality.

## The K16 instance

`U = Spec ℤ[1/(2M)]` (`katoTowU M`), `H = G_S = GS (k16S M)` (`S` = primes dividing `2M`, the
archimedean place included), `π = resKS`. Two named propositions:

* `EtaleGaloisExactE M` (**open**, not proved here): `N ↦ F_N` is right exact on discrete
  `G_S`-modules. It is true because `K_S` is unramified outside `S`: `F_N` is then locally constant,
  trivialised on the finite étale covers `U_L → U` (`L ⊂ K_S` finite Galois), so sections lift
  locally. This is the same geometric input as `GaloisSheafLocallyConstant` of the printed-leaf file.
* `EtaleGaloisCqBij M hE N q` (**cited**, per module and degree): for `N` finite of `2`-power order,
  `etaleGaloisCq` is bijective. This is Milne's Proposition II.2.9 for this map; see below.

Proved: naturality (`etaleGaloisCq_natural`), the transitions of a tower of coefficients
(`etaleGaloisCq_transition`), inflation (`etaleGaloisCq_inflation`), degree `0` (`etaleGaloisCq_zero`), the
hypothesis structure `MilneII29` (`etaleGaloisMilneII29`), and the assembly over a tower:
`lim_n H¹(G_S, N_n) ≃ lim_n H¹(U, F_{N_n})` (`etaleGaloisCqLim`), whose `n`-th component is
`etaleGaloisCq` (`etaleGaloisCqLim_apply`). Compatibility with corestriction along the cyclotomic
Galois covers `U_n → U` is in `EtaleGaloisCanonicalMapCor`.

## Milne's map (transcription, two readings)

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., II, §2. Verbatim quotations: the setting,
p. 170: "Let U be an affine open subset of X, and let S be the set of primes of K not
corresponding to a point of U." … "We write Ũ for the normalization of U in K_S; thus
Ũ = Spec R_S where, as in (I 4), R_S is the integral closure of R_{K,S} in K_S." The statement,
p. 170: "PROPOSITION 2.9 Let F be a locally constant ℤ-constructible sheaf on an open affine
subscheme U of X, and let M = F_η̄. Then H^r(U, F) is a torsion group for all r ⩾ 1, and
H^r(U, F)(ℓ) = H^r(G_S, M)(ℓ) for all r if ℓ is invertible on U or ℓ = char(K)." The proof
opening, p. 171: "PROOF. The Hochschild-Serre spectral sequence for Ũ/U is
H^r(G_S, H^s(Ũ, F|Ũ)) ⟹ H^{r+s}(U, F). As H⁰(Ũ, F) = M, we have to show that H^s(Ũ, F|Ũ) is
torsion for s > 0 and that H^s(Ũ, F|Ũ)(ℓ) = 0 if ℓ is invertible on U or equals char(K)."

Milne prints neither the words "edge map" nor an explicit arrow `H^r(G_S, M) → H^r(U, F)`.

* **Transcription 1 (our reading of Milne).** Milne's isomorphism is the edge map
  `H^r(G_S, H⁰(Ũ, F)) = H^r(G_S, M) → H^r(U, F)` of the quoted spectral sequence, made an
  isomorphism on `ℓ`-parts by the vanishing he proves.
* **Transcription 2 (our identification).** That edge map is `etaleGaloisCq`, the map on `Ext`
  induced by the exact functor `N ↦ F_N` (the pullback along `U_ét → B G_S`). This standard
  identification is not proved here.

Under these two readings, `EtaleGaloisCqBij` is Milne's statement for `M = N` of `2`-power order
(`ℓ = 2` is invertible on `U`, and both groups are `2`-primary).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian

noncomputable section

universe u v

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois

/-! ## The canonical map, in general -/

section Generic

variable {U : Scheme.{u}} {K : Type u} [Field K] (η : Spec (CommRingCat.of K) ⟶ U)
  (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : (Ω ≃ₐ[K] Ω) →* H) (hπ : Continuous π)

/-- `N ↦ F_N` is left exact: inflation is exact and `galoisSheaf` is a right adjoint. -/
theorem sModuleSheaf_preservesFiniteLimits : PreservesFiniteLimits (sModuleSheaf η Ω π hπ) := by
  have := (genericAdjunction η Ω).rightAdjoint_preservesLimits
  have : PreservesFiniteLimits (galoisSheaf η Ω) := inferInstance
  exact comp_preservesFiniteLimits (inflation π hπ) (galoisSheaf η Ω)

/-- `N ↦ F_N` is additive. -/
theorem sModuleSheaf_additive : (sModuleSheaf η Ω π hπ).Additive := by
  have := sModuleSheaf_preservesFiniteLimits η Ω π hπ
  exact Functor.additive_of_preserves_binary_products _

attribute [local instance] sModuleSheaf_preservesFiniteLimits sModuleSheaf_additive

/-- The canonical morphism `ι : ℤ_U ⟶ F_ℤ`: the adjunction transpose of
`η^* ℤ_U ≅ ℤ ≅ inflation ℤ`. -/
def cqUnit : constZ U ⟶ (sModuleSheaf η Ω π hπ).obj (trivialZS H) :=
  ((genericAdjunction η Ω).homEquiv _ _)
    ((genericStalkConstIso η Ω).hom ≫ (inflationTrivialIso π hπ).inv)

omit [IsTopologicalGroup H] in
theorem genericStalk_map_cqUnit_counit :
    (genericStalk η Ω).map (cqUnit η Ω π hπ) ≫
        (genericAdjunction η Ω).counit.app ((inflation π hπ).obj (trivialZS H)) =
      (genericStalkConstIso η Ω).hom ≫ (inflationTrivialIso π hπ).inv := by
  calc _ = ((genericAdjunction η Ω).homEquiv _ _).symm (cqUnit η Ω π hπ) :=
        ((genericAdjunction η Ω).homEquiv_counit (g := cqUnit η Ω π hπ)).symm
    _ = _ := Equiv.symm_apply_apply _ _

variable [PreservesFiniteColimits (sModuleSheaf η Ω π hπ)]

/-- **The canonical comparison map** `H^q(H, N) → H^q(U_ét, F_N)`, `e ↦ ι ∘ F(e)`, for `N ↦ F_N`
exact. -/
def etaleCq (N : DiscreteModCat H) (q : ℕ) :
    Ext (trivialZS H) N q →+ Sheaf.H ((sModuleSheaf η Ω π hπ).obj N) q where
  toFun e := (Ext.mk₀ (cqUnit η Ω π hπ)).comp (e.mapExactFunctor (sModuleSheaf η Ω π hπ))
    (zero_add q)
  map_zero' := by simp
  map_add' a b := by simp [Ext.mapExactFunctor_add]

theorem etaleCq_apply (N : DiscreteModCat H) (q : ℕ) (e : Ext (trivialZS H) N q) :
    etaleCq η Ω π hπ N q e = (Ext.mk₀ (cqUnit η Ω π hπ)).comp
      (e.mapExactFunctor (sModuleSheaf η Ω π hπ)) (zero_add q) :=
  rfl

/-- **Naturality** of the canonical map in the module. -/
theorem etaleCq_natural {N N' : DiscreteModCat H} (f : N ⟶ N') {q : ℕ}
    (e : Ext (trivialZS H) N q) :
    etaleCq η Ω π hπ N' q (e.comp (Ext.mk₀ f) (add_zero q)) =
      Sheaf.H.map ((sModuleSheaf η Ω π hπ).map f) q (etaleCq η Ω π hπ N q e) := by
  have hH : Sheaf.H.map ((sModuleSheaf η Ω π hπ).map f) q (etaleCq η Ω π hπ N q e) =
      (etaleCq η Ω π hπ N q e).comp (Ext.mk₀ ((sModuleSheaf η Ω π hπ).map f)) (add_zero q) :=
    rfl
  rw [hH, etaleCq_apply, etaleCq_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

/-- **Compatibility with inflation.** The canonical map followed by the restriction to the generic
point is inflation `H^q(H, N) → H^q(Gal(Ω/K), N)`. -/
theorem etaleCq_inflation (N : DiscreteModCat H) {q : ℕ} (e : Ext (trivialZS H) N q) :
    galoisComparison η Ω ((inflation π hπ).obj N) q (etaleCq η Ω π hπ N q e) =
      inflationExt π hπ N q e := by
  let τ : sModuleSheaf η Ω π hπ ⋙ genericStalk η Ω ⟶ inflation π hπ :=
    Functor.whiskerLeft (inflation π hπ) (genericAdjunction η Ω).counit
  have key : ((e.mapExactFunctor (sModuleSheaf η Ω π hπ)).mapExactFunctor (genericStalk η Ω)).comp
      (Ext.mk₀ ((genericAdjunction η Ω).counit.app ((inflation π hπ).obj N))) (add_zero q) =
      (Ext.mk₀ ((genericAdjunction η Ω).counit.app ((inflation π hπ).obj (trivialZS H)))).comp
        (e.mapExactFunctor (inflation π hπ)) (zero_add q) := by
    have h2 := Ext.mapExactFunctor_comp_mk₀_natTransApp e τ
    rw [Ext.comp_mapExactFunctor] at h2
    exact h2
  calc galoisComparison η Ω ((inflation π hπ).obj N) q (etaleCq η Ω π hπ N q e)
      = (Ext.mk₀ (genericStalkConstIso η Ω).inv).comp
          (((etaleCq η Ω π hπ N q e).mapExactFunctor (genericStalk η Ω)).comp
            (Ext.mk₀ ((genericAdjunction η Ω).counit.app ((inflation π hπ).obj N))) (add_zero q))
          (zero_add q) := galoisComparison_apply η Ω _ q _
    _ = (Ext.mk₀ ((genericStalkConstIso η Ω).inv ≫ (genericStalk η Ω).map (cqUnit η Ω π hπ))).comp
          (((e.mapExactFunctor (sModuleSheaf η Ω π hπ)).mapExactFunctor (genericStalk η Ω)).comp
            (Ext.mk₀ ((genericAdjunction η Ω).counit.app ((inflation π hπ).obj N))) (add_zero q))
          (zero_add q) := by
        rw [etaleCq_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
          Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc]
    _ = (Ext.mk₀ ((genericStalkConstIso η Ω).inv ≫ (genericStalk η Ω).map (cqUnit η Ω π hπ))).comp
          ((Ext.mk₀ ((genericAdjunction η Ω).counit.app ((inflation π hπ).obj (trivialZS H)))).comp
            (e.mapExactFunctor (inflation π hπ)) (zero_add q)) (zero_add q) := by
        rw [key]
    _ = (Ext.mk₀ (((genericStalkConstIso η Ω).inv ≫ (genericStalk η Ω).map (cqUnit η Ω π hπ)) ≫
          (genericAdjunction η Ω).counit.app ((inflation π hπ).obj (trivialZS H)))).comp
            (e.mapExactFunctor (inflation π hπ)) (zero_add q) := Ext.mk₀_comp_mk₀_assoc _ _ _
    _ = inflationExt π hπ N q e := by
        have h3 : ((genericStalkConstIso η Ω).inv ≫ (genericStalk η Ω).map (cqUnit η Ω π hπ)) ≫
            (genericAdjunction η Ω).counit.app ((inflation π hπ).obj (trivialZS H)) =
              (inflationTrivialIso π hπ).inv :=
          calc _ = (genericStalkConstIso η Ω).inv ≫ ((genericStalk η Ω).map (cqUnit η Ω π hπ) ≫
                (genericAdjunction η Ω).counit.app ((inflation π hπ).obj (trivialZS H))) :=
                Category.assoc _ _ _
            _ = (genericStalkConstIso η Ω).inv ≫
                ((genericStalkConstIso η Ω).hom ≫ (inflationTrivialIso π hπ).inv) :=
                congrArg _ (genericStalk_map_cqUnit_counit η Ω π hπ)
            _ = _ := Iso.inv_hom_id_assoc _ _
        exact (congrArg (fun f => (Ext.mk₀ f).comp (e.mapExactFunctor (inflation π hπ))
          (zero_add q)) h3).trans (inflationExt_apply π hπ N q e).symm

/-- **Degree `0`.** For `π` surjective, the canonical map in degree `0` is the inverse of the
proved isomorphism `degreeZeroEquiv`. -/
theorem etaleCq_zero (hsurj : Function.Surjective π) (N : DiscreteModCat H)
    (e : Ext (trivialZS H) N 0) :
    degreeZeroEquiv η Ω π hπ hsurj N (etaleCq η Ω π hπ N 0 e) = e := by
  apply (inflationExt_zero_bijective π hπ hsurj N).1
  rw [inflationExt_degreeZeroEquiv, etaleCq_inflation]

/-- In degree `0` the canonical map is bijective (for `π` surjective). -/
theorem etaleCq_zero_bijective (hsurj : Function.Surjective π) (N : DiscreteModCat H) :
    Function.Bijective (etaleCq η Ω π hπ N 0) := by
  refine ⟨Function.LeftInverse.injective (etaleCq_zero η Ω π hπ hsurj N), fun y => ?_⟩
  refine ⟨degreeZeroEquiv η Ω π hπ hsurj N y, ?_⟩
  apply (degreeZeroEquiv η Ω π hπ hsurj N).injective
  rw [etaleCq_zero]

/-- If the canonical map is bijective for the modules satisfying `P`, the hypothesis structure
`MilneII29` holds, with the canonical map as its isomorphism. -/
def milneII29OfCq (P : DiscreteModCat H → Prop)
    (hB : ∀ N, P N → ∀ q, Function.Bijective (etaleCq η Ω π hπ N q)) :
    MilneII29 η Ω π hπ P where
  equiv N hN q := (AddEquiv.ofBijective (etaleCq η Ω π hπ N q) (hB N hN q)).symm
  inflationExt_equiv N hN q x := by
    obtain ⟨e, rfl⟩ := (hB N hN q).2 x
    have : (AddEquiv.ofBijective (etaleCq η Ω π hπ N q) (hB N hN q)).symm
        (etaleCq η Ω π hπ N q e) = e :=
      (AddEquiv.ofBijective (etaleCq η Ω π hπ N q) (hB N hN q)).symm_apply_apply e
    rw [this, etaleCq_inflation]
  naturality {N N'} hN hN' f q x := by
    obtain ⟨e, rfl⟩ := (hB N hN q).2 x
    have h1 : (AddEquiv.ofBijective (etaleCq η Ω π hπ N q) (hB N hN q)).symm
        (etaleCq η Ω π hπ N q e) = e :=
      (AddEquiv.ofBijective (etaleCq η Ω π hπ N q) (hB N hN q)).symm_apply_apply e
    rw [h1, ← etaleCq_natural]
    exact (AddEquiv.ofBijective (etaleCq η Ω π hπ N' q) (hB N' hN' q)).symm_apply_apply _

end Generic

/-! ## Inverse limits of abelian groups -/

section InvLim

variable {G : ℕ → Type u} {G' : ℕ → Type v} [∀ n, AddCommGroup (G n)] [∀ n, AddCommGroup (G' n)]

/-- The inverse limit `lim_n G_n` of a tower of abelian groups: compatible families. -/
def invLimSubgroup (f : ∀ n, G (n + 1) →+ G n) : AddSubgroup (∀ n, G n) where
  carrier := {y | ∀ n, f n (y (n + 1)) = y n}
  add_mem' {a b} ha hb n := by
    change f n (a (n + 1) + b (n + 1)) = a n + b n
    rw [map_add, ha n, hb n]
  zero_mem' n := map_zero (f n)
  neg_mem' {a} ha n := by
    change f n (-a (n + 1)) = -a n
    rw [map_neg, ha n]

/-- Levelwise isomorphisms commuting with the transitions induce an isomorphism of the inverse
limits. -/
def invLimEquiv (f : ∀ n, G (n + 1) →+ G n) (f' : ∀ n, G' (n + 1) →+ G' n)
    (e : ∀ n, G n ≃+ G' n) (he : ∀ n x, e n (f n x) = f' n (e (n + 1) x)) :
    invLimSubgroup f ≃+ invLimSubgroup f' where
  toFun y := ⟨fun n => e n (y.1 n), fun n => by
    change f' n (e (n + 1) (y.1 (n + 1))) = e n (y.1 n)
    rw [← he, y.2 n]⟩
  invFun z := ⟨fun n => (e n).symm (z.1 n), fun n => by
    change f n ((e (n + 1)).symm (z.1 (n + 1))) = (e n).symm (z.1 n)
    apply (e n).injective
    rw [he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, z.2 n]⟩
  left_inv y := Subtype.ext (funext fun n => (e n).symm_apply_apply (y.1 n))
  right_inv z := Subtype.ext (funext fun n => (e n).apply_symm_apply (z.1 n))
  map_add' a b := Subtype.ext (funext fun n => map_add (e n) (a.1 n) (b.1 n))

theorem invLimEquiv_apply (f : ∀ n, G (n + 1) →+ G n) (f' : ∀ n, G' (n + 1) →+ G' n)
    (e : ∀ n, G n ≃+ G' n) (he : ∀ n x, e n (f n x) = f' n (e (n + 1) x))
    (y : invLimSubgroup f) (n : ℕ) : (invLimEquiv f f' e he y).1 n = e n (y.1 n) :=
  rfl

end InvLim

/-! ## The K16 instance -/

section K16

open ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.GaloisPT

variable (M : ℕ) [NeZero M]

/-- `N ↦ F_N` on discrete `G_S`-modules, `U = Spec ℤ[1/(2M)]`. -/
abbrev k16SModuleSheaf :
    DiscreteModCat (GS (k16S M)) ⥤ Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0} :=
  sModuleSheaf (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M))

/-- `F_N` is the Galois sheaf (`katoKOSheaf M`, an abbreviation of `galoisSheaf`) of the inflation. -/
theorem k16SModuleSheaf_obj (N : DiscreteModCat (GS (k16S M))) :
    (k16SModuleSheaf M).obj N = (galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((k16Infl M).obj N) :=
  rfl

theorem k16SModuleSheaf_map {N N' : DiscreteModCat (GS (k16S M))} (f : N ⟶ N') :
    (k16SModuleSheaf M).map f = (galoisSheaf (katoGTEtaQ M) katoGTOmega).map ((k16Infl M).map f) :=
  rfl

/-- **(E), open.** `N ↦ F_N` is right exact on discrete `G_S`-modules. True because `K_S` is
unramified outside `S`, so `F_N` is locally constant, trivialised on the finite étale covers
`U_L → U` for finite Galois `L ⊂ K_S`; this is the geometric input of
`GaloisSheafLocallyConstant`. Not proved here. -/
def EtaleGaloisExactE : Prop :=
  PreservesFiniteColimits (k16SModuleSheaf M)

/-- **The canonical comparison map** `H^q(G_S, N) → H^q(U, F_N)` at `U = Spec ℤ[1/(2M)]`. -/
def etaleGaloisCq (hE : EtaleGaloisExactE M) (N : DiscreteModCat (GS (k16S M))) (q : ℕ) :
    Ext (trivialZS (GS (k16S M))) N q →+ Sheaf.H ((k16SModuleSheaf M).obj N) q :=
  haveI : PreservesFiniteColimits (k16SModuleSheaf M) := hE
  etaleCq (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M)) N q

/-- **(B), cited.** For `N` finite of `2`-power order, the canonical map is bijective in degree
`q`: Milne, ADT II, Proposition 2.9, for this map (under the two transcriptions of the module
docstring). Milne's hypothesis is that `F = F_N` is a locally constant ℤ-constructible sheaf with
generic stalk `N` (`M = F_η̄`); this is the same geometric input as (E), `EtaleGaloisExactE`.
Milne compares `ℓ`-primary parts; the passage to the whole groups is OUR step: both groups are
`2`-primary, being killed by `|N|`, and `ℓ = 2` is invertible on `U`. -/
def EtaleGaloisCqBij (hE : EtaleGaloisExactE M) (N : DiscreteModCat (GS (k16S M))) (q : ℕ) :
    Prop :=
  IsFiniteTwoPower N → Function.Bijective (etaleGaloisCq M hE N q)

variable (hE : EtaleGaloisExactE M)

/-- Naturality in the module. -/
theorem etaleGaloisCq_natural {N N' : DiscreteModCat (GS (k16S M))} (f : N ⟶ N') {q : ℕ}
    (e : Ext (trivialZS (GS (k16S M))) N q) :
    etaleGaloisCq M hE N' q (e.comp (Ext.mk₀ f) (add_zero q)) =
      Sheaf.H.map ((k16SModuleSheaf M).map f) q (etaleGaloisCq M hE N q e) :=
  haveI : PreservesFiniteColimits (k16SModuleSheaf M) := hE
  etaleCq_natural (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M)) f e

/-- Compatibility with the transitions of a tower of coefficients. -/
theorem etaleGaloisCq_transition {N : ℕ → DiscreteModCat (GS (k16S M))}
    (t : ∀ n, N (n + 1) ⟶ N n) (n : ℕ) {q : ℕ} (e : Ext (trivialZS (GS (k16S M))) (N (n + 1)) q) :
    etaleGaloisCq M hE (N n) q (e.comp (Ext.mk₀ (t n)) (add_zero q)) =
      Sheaf.H.map ((k16SModuleSheaf M).map (t n)) q (etaleGaloisCq M hE (N (n + 1)) q e) :=
  etaleGaloisCq_natural M hE (t n) e

/-- Compatibility with inflation: followed by the restriction to the generic point, the canonical
map is inflation `H^q(G_S, N) → H^q(Gal(ℚ̄/ℚ), N)`. -/
theorem etaleGaloisCq_inflation (N : DiscreteModCat (GS (k16S M))) {q : ℕ}
    (e : Ext (trivialZS (GS (k16S M))) N q) :
    galoisComparison (katoGTEtaQ M) katoGTOmega ((k16Infl M).obj N) q
        (etaleGaloisCq M hE N q e) =
      inflationExt (resKS (k16S M)) (continuous_resKS (k16S M)) N q e :=
  haveI : PreservesFiniteColimits (k16SModuleSheaf M) := hE
  etaleCq_inflation (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M)) N e

/-- Degree `0`: the canonical map is the inverse of `degreeZeroEquiv`. -/
theorem etaleGaloisCq_zero (N : DiscreteModCat (GS (k16S M)))
    (e : Ext (trivialZS (GS (k16S M))) N 0) :
    degreeZeroEquiv (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M))
        (surjective_resKS (k16S M)) N (etaleGaloisCq M hE N 0 e) = e :=
  haveI : PreservesFiniteColimits (k16SModuleSheaf M) := hE
  etaleCq_zero (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M))
    (surjective_resKS (k16S M)) N e

/-- In degree `0`, (B) holds (proved). -/
theorem etaleGaloisCqBij_zero (N : DiscreteModCat (GS (k16S M))) :
    EtaleGaloisCqBij M hE N 0 := fun _ =>
  haveI : PreservesFiniteColimits (k16SModuleSheaf M) := hE
  etaleCq_zero_bijective (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M))
    (surjective_resKS (k16S M)) N

/-- From (E) and (B) in every degree: the hypothesis structure `MilneII29` for
`U = Spec ℤ[1/(2M)]`, `G_S` and the finite modules of `2`-power order, with the canonical map as
its isomorphism. -/
def etaleGaloisMilneII29 (hB : ∀ N q, EtaleGaloisCqBij M hE N q) :
    MilneII29 (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M))
      IsFiniteTwoPower :=
  haveI : PreservesFiniteColimits (k16SModuleSheaf M) := hE
  milneII29OfCq (katoGTEtaQ M) katoGTOmega (resKS (k16S M)) (continuous_resKS (k16S M))
    IsFiniteTwoPower fun N hN q => hB N q hN

/-! ### Assembly over a tower of coefficients -/

/-- The transition `Ext^q(ℤ, N_{n+1}) → Ext^q(ℤ, N_n)` along `t n`. -/
def extTransition {N : ℕ → DiscreteModCat (GS (k16S M))} (t : ∀ n, N (n + 1) ⟶ N n) (q n : ℕ) :
    Ext (trivialZS (GS (k16S M))) (N (n + 1)) q →+ Ext (trivialZS (GS (k16S M))) (N n) q where
  toFun e := e.comp (Ext.mk₀ (t n)) (add_zero q)
  map_zero' := by simp
  map_add' a b := by simp

/-- The transition `H^q(U, F_{N_{n+1}}) → H^q(U, F_{N_n})`. -/
def sheafHTransition {N : ℕ → DiscreteModCat (GS (k16S M))} (t : ∀ n, N (n + 1) ⟶ N n)
    (q n : ℕ) :
    Sheaf.H ((k16SModuleSheaf M).obj (N (n + 1))) q →+ Sheaf.H ((k16SModuleSheaf M).obj (N n)) q :=
  Sheaf.H.map ((k16SModuleSheaf M).map (t n)) q

/-- **The limit form.** Given (E) and (B) in degree `1` at every level of a tower of finite
`2`-power-order modules: `lim_n H¹(G_S, N_n) ≃ lim_n H¹(U, F_{N_n})`, componentwise the canonical
map (`etaleGaloisCqLim_apply`). -/
def etaleGaloisCqLim {N : ℕ → DiscreteModCat (GS (k16S M))} (t : ∀ n, N (n + 1) ⟶ N n)
    (hN : ∀ n, IsFiniteTwoPower (N n)) (hB : ∀ n, EtaleGaloisCqBij M hE (N n) 1) :
    invLimSubgroup (G := fun n => Ext (trivialZS (GS (k16S M))) (N n) 1) (extTransition M t 1) ≃+
      invLimSubgroup (G := fun n => Sheaf.H ((k16SModuleSheaf M).obj (N n)) 1)
        (sheafHTransition M t 1) :=
  invLimEquiv _ _ (fun n => AddEquiv.ofBijective _ (hB n (hN n)))
    (fun n x => etaleGaloisCq_transition M hE t n x)

theorem etaleGaloisCqLim_apply {N : ℕ → DiscreteModCat (GS (k16S M))}
    (t : ∀ n, N (n + 1) ⟶ N n) (hN : ∀ n, IsFiniteTwoPower (N n))
    (hB : ∀ n, EtaleGaloisCqBij M hE (N n) 1)
    (y : invLimSubgroup (G := fun n => Ext (trivialZS (GS (k16S M))) (N n) 1) (extTransition M t 1))
    (n : ℕ) :
    (etaleGaloisCqLim M hE t hN hB y).1 n = etaleGaloisCq M hE (N n) 1 (y.1 n) :=
  rfl

end K16

end ZInQ.Contrib.EtaleGaloisComparison

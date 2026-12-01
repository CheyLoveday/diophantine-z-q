import ZInQKernel.Contrib.OneProof.MsAppELengths.PosNatural
import ZInQKernel.Contrib.OneProof.MsAppELengths.LimitExact

/-!
# The positive-cone sequences of (E.6)–(E.7) at the central level, passed to the limit

Manuscript App. E, tex 7734–7741: "the long exact sequence of the positive cone" at the central
level, at every finite precision `2^i`, passed to the limit over `i`. This file constructs, on the
genuine objects of `CentralObjects.lean`, the maps

* `posA : H⁰(ℝ, T) → H¹(C_h⁺)`, `posB : H¹(C_h⁺) → H¹(ℚ_S, T)` (the limits of `iH`, `gH`),
* `posDelta : H¹(ℝ, T) → H²(C_h⁺)`, its factorization `posPhi` through
  `coker(H¹(ℚ_S, T) → H¹(ℝ, T))`, and `posPsi : H²(C_h⁺) → H²(ℚ_S, T)`,

from the finite-level long exact sequence (`PosLES.lean`, Mathlib's homology sequence of
`posSES`) and its naturality (`PosNatural.lean`), and proves the exactness statements of lane F's
`PosConeOne` and `PosConeTwo` at the limit, using that inverse limits of exact sequences with
finite sources are exact (`limit_exact_at`). The finiteness of the finite-level groups comes from

* the finiteness of `E(ℚ_S)[2^i]` (`WeierstrassCurve.finite_torsionBy`), hence of the central
  modules `M_{2,i}`;
* the finiteness of the cohomology of the finite group `G_ℝ` with finite coefficients (cochains);
* the printed leaf `MilneADTI415All` (finiteness of `H^r(G_S, M)`).

Kinds: definitions, the printed leaf `MilneADTI415All` (READ), and PROVED.
-/

open CategoryTheory Limits HomologicalComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.Even
open ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.CoefModules
open NumberField IsDedekindDomain Module

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

/-! ### Finiteness -/

section Finite

theorem finite_homology_of_finite_X {ι : Type} {c : ComplexShape ι}
    (C : HomologicalComplex (ModuleCat.{0} ℤ) c) (i : ι) [Finite (C.X i)] :
    Finite (C.homology i) := by
  have : Finite (C.cycles i) :=
    Finite.of_injective _ ((ModuleCat.mono_iff_injective (C.iCycles i)).1 inferInstance)
  exact Finite.of_surjective _ ((ModuleCat.epi_iff_surjective (C.homologyπ i)).1 inferInstance)

/-- In an exact sequence `A → B → C` with `A` and `C` finite, `B` is finite. -/
theorem finite_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (h : Function.Exact f g) [Finite A] [Finite C] : Finite B := by
  have hker : Finite (g.ker) := by
    have : g.ker = f.range := by
      ext b; exact (h b).trans (by simp [AddMonoidHom.mem_range])
    rw [this]; exact Finite.of_surjective (f.rangeRestrict) (f.rangeRestrict_surjective)
  have : Finite (B ⧸ g.ker) :=
    Finite.of_injective (QuotientAddGroup.kerLift g) (QuotientAddGroup.kerLift_injective g)
  exact Finite.of_equiv _ (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := g.ker)).symm

theorem finite_contCochains_X {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Type) [AddCommGroup N] [DistribMulAction G N] [TopologicalSpace N] [DiscreteTopology N]
    [ContinuousAdd N] [ContinuousSMul G N] [Finite N] (n : ℕ) [Finite (Fin n → G)] :
    Finite ((contCochains ℤ G N).X n) := by
  change Finite (contCochain ℤ G N n)
  exact Finite.of_injective (β := (Fin n → G) → N) (fun x => x.1) Subtype.val_injective

/-- **The cohomology of `G_ℝ` with finite coefficients is finite** (`G_ℝ` has order two, so the
groups of cochains are finite). PROVED. -/
instance finite_realH (S : Set (HeightOneSpectrum (𝓞 ℚ)))
    (M : Type) [AddCommGroup M] [DistribMulAction (GKS ℚ S) M] [TopologicalSpace M]
    [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (GKS ℚ S) M] [Finite M] (q : ℕ) :
    Finite ((KR S M).homology q) := by
  have : Finite (ResMod (realLocMap S) M) := inferInstanceAs (Finite M)
  have := finite_contCochains_X (G := GR) (ResMod (realLocMap S) M) q
  exact finite_homology_of_finite_X _ _

/-- `H⁰(G, M)` is finite for a finite discrete module `M`. PROVED. -/
theorem finite_H0 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Type) [AddCommGroup N] [DistribMulAction G N] [TopologicalSpace N] [DiscreteTopology N]
    [ContinuousAdd N] [ContinuousSMul G N] [Finite N] :
    Finite ((contCochains ℤ G N).homology 0) := by
  have := finite_contCochains_X (G := G) N 0
  exact finite_homology_of_finite_X _ _

end Finite

/-! ### The printed leaf: finiteness of `H^r(G_S, M)` -/

/-- **PRINT — READ. Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006), Ch. I, Cor. 4.15,
p. 62**: if `S` is finite and `M` is a finite `G_S`-module whose order is a unit in `R_{K,S}`,
then the groups `H^r(G_S, M)` are finite for all `r`. Here `K = ℚ`, `G_S = GKS ℚ S`, and "the
order of `M` is a unit in `R_{K,S}`" is: every prime dividing `#M` lies below a place of `S`. -/
def MilneADTI415All (S : Set (HeightOneSpectrum (𝓞 ℚ))) : Prop :=
  S.Finite → ∀ (M : Type) [AddCommGroup M] [DistribMulAction (GKS ℚ S) M] [TopologicalSpace M]
    [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (GKS ℚ S) M] [Finite M],
    (∀ p : ℕ, p.Prime → p ∣ Nat.card M → ∃ v ∈ S, (p : 𝓞 ℚ) ∈ v.asIdeal) →
      ∀ r : ℕ, Finite (contCohomology ℤ (GKS ℚ S) M r)

/-! ### The central modules `M_{2,i} = E(ℚ_S)[2^i](χ_h)` -/

section Central

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- The central module at precision `2^i`. -/
abbrev posCM (i : ℕ) : Type := (primTower E fam hN x).M 0 i

instance finite_CM [E.IsElliptic] (i : ℕ) : Finite (posCM E fam hN x i) := by
  have : Finite (Lev ℚ (familyPlaces fam) E i) :=
    (E.baseChange (KS ℚ (familyPlaces fam))).finite_torsionBy (by positivity)
  exact Finite.of_equiv _ (centralCollapse E fam hN x i).symm.toEquiv

theorem two_pow_smul_CM (i : ℕ) (m : posCM E fam hN x i) : (2 ^ i : ℤ) • m = 0 := by
  have key : ∀ m' : PrimMod E fam hN x 0 i, (2 ^ i : ℤ) • m' = 0 := by
    intro m'
    apply (centralCollapse E fam hN x i).injective
    rw [map_zsmul, map_zero]
    apply Subtype.ext
    simp
  exact key m

theorem prime_dvd_card_CM [E.IsElliptic] (i : ℕ) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ Nat.card (posCM E fam hN x i)) : p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := exists_prime_addOrderOf_dvd_card' (G := posCM E fam hN x i) p hd
  have h2 : addOrderOf m ∣ 2 ^ i := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    have := two_pow_smul_CM E fam hN x i m
    exact_mod_cast this
  rw [hm] at h2
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2)

include hN in
theorem two_mem_familyPlaces_pos :
    ∃ v ∈ familyPlaces fam, ((2 : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
  refine ⟨placeTwo, ⟨2, ?_, ?_⟩, ?_⟩
  · rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_mul_right 2 N) _, ?_⟩
    exact mul_ne_zero (mul_ne_zero two_ne_zero hN) (supportProduct_ne_zero fam)
  · exact_mod_cast exists_placeTwo.choose_spec
  · exact_mod_cast exists_placeTwo.choose_spec

/-- **`H^q(G_{ℚ,S}, M_{2,i})` is finite**, from the printed leaf. PROVED. -/
theorem finite_globH [E.IsElliptic] (hM : MilneADTI415All (familyPlaces fam)) (q i : ℕ) :
    Finite ((KG (familyPlaces fam) (posCM E fam hN x i)).homology q) :=
  hM (finite_familyPlaces fam) (posCM E fam hN x i) (fun p hp hd => by
    rw [prime_dvd_card_CM E fam hN x i p hp hd]
    exact two_mem_familyPlaces_pos fam hN) q

end Central


/-! ### The limit maps -/

section Limit

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **`H¹(C_h⁺) → H¹(ℚ_S, T)`**, the limit of `gH`. -/
def posB : PosH E fam hN x 1 →+ HGlob E fam hN x 1 where
  toFun c := ⟨fun i => gH (familyPlaces fam) (posCM E fam hN x i) 1 (c.1 i), fun i =>
    (gH_natural (familyPlaces fam) ((primTower E fam hN x).prec 0 i)
        ((primTower E fam hN x).prec_smul 0 i) 1 (c.1 (i + 1))).symm.trans
      (congrArg (gH (familyPlaces fam) (posCM E fam hN x i) 1) (c.2 i))⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

/-- **`H⁰(ℝ, T) → H¹(C_h⁺)`**, the limit of `iH` in degree `0`. -/
def posA : HReal E fam hN x 0 →+ PosH E fam hN x 1 where
  toFun c := ⟨fun i => iH (familyPlaces fam) (posCM E fam hN x i) 0
    (show (KR (familyPlaces fam) (posCM E fam hN x i)).homology 0 from c.1 i), fun i =>
    (iH_natural (familyPlaces fam) ((primTower E fam hN x).prec 0 i)
        ((primTower E fam hN x).prec_smul 0 i) 0
      (show (KR (familyPlaces fam) (posCM E fam hN x (i + 1))).homology 0
        from c.1 (i + 1))).symm.trans
      (congrArg (iH (familyPlaces fam) (posCM E fam hN x i) 0) (c.2 i))⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

/-- **`H¹(ℝ, T) → H²(C_h⁺)`**, the limit of `iH` in degree `1`. -/
def posDelta : HReal E fam hN x 1 →+ PosH E fam hN x 2 where
  toFun c := ⟨fun i => iH (familyPlaces fam) (posCM E fam hN x i) 1
    (show (KR (familyPlaces fam) (posCM E fam hN x i)).homology 1 from c.1 i), fun i =>
    (iH_natural (familyPlaces fam) ((primTower E fam hN x).prec 0 i)
        ((primTower E fam hN x).prec_smul 0 i) 1
      (show (KR (familyPlaces fam) (posCM E fam hN x (i + 1))).homology 1
        from c.1 (i + 1))).symm.trans
      (congrArg (iH (familyPlaces fam) (posCM E fam hN x i) 1) (c.2 i))⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

/-- **`H²(C_h⁺) → H²(ℚ_S, T)`**, the limit of `gH` in degree `2`. -/
def posPsi : PosH E fam hN x 2 →+ HGlob E fam hN x 2 where
  toFun c := ⟨fun i => gH (familyPlaces fam) (posCM E fam hN x i) 2 (c.1 i), fun i =>
    (gH_natural (familyPlaces fam) ((primTower E fam hN x).prec 0 i)
        ((primTower E fam hN x).prec_smul 0 i) 2 (c.1 (i + 1))).symm.trans
      (congrArg (gH (familyPlaces fam) (posCM E fam hN x i) 2) (c.2 i))⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem realLocH_val (q : ℕ) (z : HGlob E fam hN x q) (i : ℕ) :
    (realLocH E fam hN x q z).1 i = rH (familyPlaces fam) (posCM E fam hN x i) q (z.1 i) := rfl

variable [E.IsElliptic]

/-- **Exactness at `H¹(C_h⁺)`**: `H⁰(ℝ, T) → H¹(C_h⁺) → H¹(ℚ_S, T)`. PROVED. -/
theorem posA_posB_exact : Function.Exact (posA E fam hN x) (posB E fam hN x) := by
  intro p
  constructor
  · intro hp
    obtain ⟨a, ha, hfa⟩ := limit_exact_at
      (A := fun i => (KR (familyPlaces fam) (posCM E fam hN x i)).homology 0)
      (B := fun i => posTowerH (primTower E fam hN x) 1 0 i)
      (C := fun i => (KG (familyPlaces fam) (posCM E fam hN x i)).homology 1)
      (fun i => (homologyMap (posRealMap ((primTower E fam hN x).prec 0 i)
          ((primTower E fam hN x).prec_smul 0 i)) 0).hom.toAddMonoidHom)
      (fun i => (posPrecH (primTower E fam hN x) 1 0 i).toAddMonoidHom)
      (fun i => (iH (familyPlaces fam) (posCM E fam hN x i) 0).toAddMonoidHom)
      (fun i => (gH (familyPlaces fam) (posCM E fam hN x i) 1).toAddMonoidHom)
      (fun i a => iH_natural (familyPlaces fam) ((primTower E fam hN x).prec 0 i)
          ((primTower E fam hN x).prec_smul 0 i) 0 a)
      (fun i => exact_iH_gH (familyPlaces fam) (posCM E fam hN x i) 0)
      p.1 p.2 (fun i => congrArg (fun z => z.1 i) hp)
    exact ⟨⟨a, ha⟩, Subtype.ext (funext hfa)⟩
  · rintro ⟨y, rfl⟩
    refine Subtype.ext (funext fun i => ?_)
    exact (exact_iH_gH (familyPlaces fam) (posCM E fam hN x i) 0 _).2 ⟨y.1 i, rfl⟩

theorem finite_posH (hM : MilneADTI415All (familyPlaces fam)) (q i : ℕ) :
    Finite (posTowerH (primTower E fam hN x) ((q : ℤ) + 1) 0 i) := by
  have := finite_globH E fam hN x hM (q + 1) i
  exact finite_of_exact (iH (familyPlaces fam) (posCM E fam hN x i) q).toAddMonoidHom
    (gH (familyPlaces fam) (posCM E fam hN x i) (q + 1)).toAddMonoidHom
    (exact_iH_gH (familyPlaces fam) (posCM E fam hN x i) q)

/-- **The image of `H¹(C_h⁺)` in `H¹(ℚ_S, T)` is `K = ker(H¹(ℚ_S, T) → H¹(ℝ, T))`**. PROVED
(from the printed finiteness leaf). -/
theorem posB_range (hM : MilneADTI415All (familyPlaces fam)) :
    LinearMap.range (posB E fam hN x).toIntLinearMap = Kker E fam hN x := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    refine Subtype.ext (funext fun i => ?_)
    exact (exact_gH_rH (familyPlaces fam) (posCM E fam hN x i) 1 _).2 ⟨p.1 i, rfl⟩
  · intro hz
    have hz' : realLocH E fam hN x 1 z = 0 := hz
    have hfin : ∀ i, Finite (posTowerH (primTower E fam hN x) 1 0 i) :=
        fun i => finite_posH E fam hN x hM 0 i
    obtain ⟨a, ha, hfa⟩ := limit_exact_at
      (A := fun i => posTowerH (primTower E fam hN x) 1 0 i)
      (B := fun i => (KG (familyPlaces fam) (posCM E fam hN x i)).homology 1)
      (C := fun i => (KR (familyPlaces fam) (posCM E fam hN x i)).homology 1)
      (fun i => (posPrecH (primTower E fam hN x) 1 0 i).toAddMonoidHom)
      (fun i => ((primTower E fam hN x).precH 1 0 i).toAddMonoidHom)
      (fun i => (gH (familyPlaces fam) (posCM E fam hN x i) 1).toAddMonoidHom)
      (fun i => (rH (familyPlaces fam) (posCM E fam hN x i) 1).toAddMonoidHom)
      (fun i a => gH_natural (familyPlaces fam) ((primTower E fam hN x).prec 0 i)
          ((primTower E fam hN x).prec_smul 0 i) 1 a)
      (fun i => exact_gH_rH (familyPlaces fam) (posCM E fam hN x i) 1)
      z.1 z.2 (fun i => congrArg (fun w => w.1 i) hz')
    exact ⟨⟨a, ha⟩, Subtype.ext (funext hfa)⟩

/-- `H¹(ℝ, T) → H²(C_h⁺)` kills the image of `H¹(ℚ_S, T)`. -/
theorem posDelta_realLocH (z : HGlob E fam hN x 1) :
    posDelta E fam hN x (realLocH E fam hN x 1 z) = 0 :=
  Subtype.ext (funext fun i => (exact_rH_iH (familyPlaces fam) (posCM E fam hN x i) 1 _).2
      ⟨z.1 i, rfl⟩)

/-- **`coker(H¹(ℚ_S, T) → H¹(ℝ, T)) → H²(C_h⁺)`**, induced by `posDelta`. -/
def posPhi : cokerR E fam hN x →+ PosH E fam hN x 2 :=
  QuotientAddGroup.lift _ (posDelta E fam hN x) (by
    rintro _ ⟨z, rfl⟩
    exact posDelta_realLocH E fam hN x z)

/-- **`coker → H²(C_h⁺)` is injective.** PROVED (from the printed finiteness leaf). -/
theorem posPhi_injective (hM : MilneADTI415All (familyPlaces fam)) :
    Function.Injective (posPhi E fam hN x) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  induction w using QuotientAddGroup.induction_on with
  | H y =>
    have hy : posDelta E fam hN x y = 0 := hw
    have hfin : ∀ i, Finite ((KG (familyPlaces fam) (posCM E fam hN x i)).homology 1) :=
      fun i => finite_globH E fam hN x hM 1 i
    obtain ⟨a, ha, hfa⟩ := limit_exact_at
      (A := fun i => (KG (familyPlaces fam) (posCM E fam hN x i)).homology 1)
      (B := fun i => (KR (familyPlaces fam) (posCM E fam hN x i)).homology 1)
      (C := fun i => posTowerH (primTower E fam hN x) 2 0 i)
      (fun i => ((primTower E fam hN x).precH 1 0 i).toAddMonoidHom)
      (fun i => (homologyMap (posRealMap ((primTower E fam hN x).prec 0 i)
          ((primTower E fam hN x).prec_smul 0 i)) 1).hom.toAddMonoidHom)
      (fun i => (rH (familyPlaces fam) (posCM E fam hN x i) 1).toAddMonoidHom)
      (fun i => (iH (familyPlaces fam) (posCM E fam hN x i) 1).toAddMonoidHom)
      (fun i a => (rH_natural (familyPlaces fam) ((primTower E fam hN x).prec 0 i)
          ((primTower E fam hN x).prec_smul 0 i) 1 a))
      (fun i => exact_rH_iH (familyPlaces fam) (posCM E fam hN x i) 1)
      y.1 y.2 (fun i => congrArg (fun w => w.1 i) hy)
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨⟨a, ha⟩, Subtype.ext (funext hfa)⟩

/-- **Exactness at `H²(C_h⁺)`**: `coker → H²(C_h⁺) → H²(ℚ_S, T)`. PROVED. -/
theorem posPhi_posPsi_exact : Function.Exact (posPhi E fam hN x) (posPsi E fam hN x) := by
  intro z
  constructor
  · intro hz
    obtain ⟨a, ha, hfa⟩ := limit_exact_at
      (A := fun i => (KR (familyPlaces fam) (posCM E fam hN x i)).homology 1)
      (B := fun i => posTowerH (primTower E fam hN x) 2 0 i)
      (C := fun i => (KG (familyPlaces fam) (posCM E fam hN x i)).homology 2)
      (fun i => (homologyMap (posRealMap ((primTower E fam hN x).prec 0 i)
          ((primTower E fam hN x).prec_smul 0 i)) 1).hom.toAddMonoidHom)
      (fun i => (posPrecH (primTower E fam hN x) 2 0 i).toAddMonoidHom)
      (fun i => (iH (familyPlaces fam) (posCM E fam hN x i) 1).toAddMonoidHom)
      (fun i => (gH (familyPlaces fam) (posCM E fam hN x i) 2).toAddMonoidHom)
      (fun i a => iH_natural (familyPlaces fam) ((primTower E fam hN x).prec 0 i)
          ((primTower E fam hN x).prec_smul 0 i) 1 a)
      (fun i => exact_iH_gH (familyPlaces fam) (posCM E fam hN x i) 1)
      z.1 z.2 (fun i => congrArg (fun w => w.1 i) hz)
    exact ⟨QuotientAddGroup.mk ⟨a, ha⟩, Subtype.ext (funext hfa)⟩
  · rintro ⟨w, rfl⟩
    induction w using QuotientAddGroup.induction_on with
    | H y =>
      refine Subtype.ext (funext fun i => ?_)
      exact (exact_iH_gH (familyPlaces fam) (posCM E fam hN x i) 1 _).2 ⟨y.1 i, rfl⟩

/-- **Exactness at `H²(ℚ_S, T)`**: `H²(C_h⁺) → H²(ℚ_S, T) → H²(ℝ, T)`. PROVED (from the printed
finiteness leaf). -/
theorem posPsi_realLocH_exact (hM : MilneADTI415All (familyPlaces fam)) :
    Function.Exact (posPsi E fam hN x) (realLocH E fam hN x 2) := by
  intro z
  constructor
  · intro hz
    have hfin : ∀ i, Finite (posTowerH (primTower E fam hN x) 2 0 i) :=
        fun i => finite_posH E fam hN x hM 1 i
    obtain ⟨a, ha, hfa⟩ := limit_exact_at
      (A := fun i => posTowerH (primTower E fam hN x) 2 0 i)
      (B := fun i => (KG (familyPlaces fam) (posCM E fam hN x i)).homology 2)
      (C := fun i => (KR (familyPlaces fam) (posCM E fam hN x i)).homology 2)
      (fun i => (posPrecH (primTower E fam hN x) 2 0 i).toAddMonoidHom)
      (fun i => ((primTower E fam hN x).precH 2 0 i).toAddMonoidHom)
      (fun i => (gH (familyPlaces fam) (posCM E fam hN x i) 2).toAddMonoidHom)
      (fun i => (rH (familyPlaces fam) (posCM E fam hN x i) 2).toAddMonoidHom)
      (fun i a => gH_natural (familyPlaces fam) ((primTower E fam hN x).prec 0 i)
          ((primTower E fam hN x).prec_smul 0 i) 2 a)
      (fun i => exact_gH_rH (familyPlaces fam) (posCM E fam hN x i) 2)
      z.1 z.2 (fun i => congrArg (fun w => w.1 i) hz)
    exact ⟨⟨a, ha⟩, Subtype.ext (funext hfa)⟩
  · rintro ⟨w, rfl⟩
    refine Subtype.ext (funext fun i => ?_)
    exact (exact_gH_rH (familyPlaces fam) (posCM E fam hN x i) 2 _).2 ⟨w.1 i, rfl⟩

end Limit



end ZInQ.Manuscript.MsAppELengths

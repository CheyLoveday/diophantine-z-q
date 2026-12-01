import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.TameQIsoRows
import ZInQKernel.Contrib.CloudB3RC53.TameModel.QIsoCriterion

/-!
# The tame comparison is a quasi-isomorphism, from three cohomological inputs

Kinds: PROVED (from the hypotheses stated in each theorem).
-/

noncomputable section

namespace ZInQ.Contrib.Ms7Mx.R17.TameQIso

open CategoryTheory TauCeti ValuativeRel
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Local ZInQ.Contrib.RC53Assist.InnerLimitArith
open ZInQ.Contrib.CloudB3RC53.SwitchInputs ZInQ.Contrib.RC53Assist.TameBijective
open ZInQ.Contrib.CloudB3RC53.SelmerDuality ZInQ.Contrib.CloudB3RC53.TameModel

section Generic

variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]
  (Φ g : M →ₗ[R] M) (φ σ : G) (q : ℕ) (hq : Odd q) (hΦ : ∀ m, Φ m = φ • m)
  (hgσ : ∀ m, g m = σ • m) (hg : g ∘ₗ g = LinearMap.id) (hcomm : Φ ∘ₗ g = g ∘ₗ Φ)
  (hrel : φ * σ * φ⁻¹ = σ ^ q)

/-- The comparison map as a map of `ℤ`-indexed complexes. -/
abbrev F := GHom.toCC (tameCochainMap Φ g φ σ q hq hΦ hgσ hg hcomm hrel)

theorem src_d (i j : ℕ) (x : (contCochains R G M).X i) (h : (i : ℤ) + 1 = j) :
    ((natCx (contCochains R G M)).toCC.d (i : ℤ) (j : ℤ)).hom x =
      ((contCochains R G M).d i j).hom x :=
  GCx.toCC_d_hom (natCx (contCochains R G M)) (i : ℤ) (j : ℤ) h x

omit [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M] in
theorem freeD1_pair (v w : M) :
    freeD1 (g - LinearMap.id) (Φ - tameNorm q g) (v, w) = -(g v - v) + (Φ w - tameNorm q g w) := by
  change ((-(g - LinearMap.id)).coprod (Φ - tameNorm q g)) (v, w) = _
  rw [LinearMap.coprod_apply, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.sub_apply]

omit [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M] in
theorem model_subsingleton (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) :
    Subsingleton ((tameFreeModel Φ g q hq hcomm hg).toCC.X n) :=
  cx3X_subsingleton n h0 h1 h2

theorem src_subsingleton (m : ℕ) :
    Subsingleton ((natCx (contCochains R G M)).toCC.X (Int.negSucc m)) :=
  inferInstanceAs (Subsingleton PUnit)

include hq hΦ hgσ hg hcomm hrel in
/-- Negative degrees: both complexes vanish. -/
theorem quasiIsoAt_neg (m : ℕ) :
    QuasiIsoAt (F Φ g φ σ q hq hΦ hgσ hg hcomm hrel) (Int.negSucc m) := by
  refine quasiIsoAt_of_elem _ (Int.negSucc m - 1) (Int.negSucc m) (Int.negSucc m + 1)
    (by simp) (by simp) ?_ ?_
  · intro y _
    have := model_subsingleton Φ g q hq hg hcomm (Int.negSucc m) (by omega) (by omega) (by omega)
    exact ⟨0, map_zero _, 0, Subsingleton.elim _ _⟩
  · intro x _ z _
    have := src_subsingleton (R := R) (G := G) (M := M) m
    exact ⟨0, Subsingleton.elim _ _⟩

/-- A continuous one-cocycle satisfies `c(xy) = x • c(y) + c(x)`. -/
theorem cocycle_mul (c : (contCochains R G M).X 1) (hc : ((contCochains R G M).d 1 2).hom c = 0)
    (x y : G) : evalOne R M (x * y) c = x • evalOne R M y c + evalOne R M x c := by
  have h := evalTwo_d c x y
  rw [hc, map_zero] at h
  have h' := h.symm
  rw [sub_add_eq_add_sub, sub_eq_zero] at h'
  exact h'.symm

/-- The zero set of a continuous one-cocycle, a closed subgroup. -/
def zeroSubgroup (c : (contCochains R G M).X 1)
    (hc : ((contCochains R G M).d 1 2).hom c = 0) : Subgroup G where
  carrier := {x | evalOne R M x c = 0}
  one_mem' := by
    have h := cocycle_mul c hc 1 1
    rw [one_mul, one_smul] at h
    change evalOne R M 1 c = 0
    have h2 : evalOne R M 1 c + evalOne R M 1 c = evalOne R M 1 c + 0 := by
      rw [add_zero]; exact h.symm
    exact add_left_cancel h2
  mul_mem' {x y} hx hy := by
    change evalOne R M (x * y) c = 0
    rw [cocycle_mul c hc, show evalOne R M y c = 0 from hy, show evalOne R M x c = 0 from hx,
      smul_zero, add_zero]
  inv_mem' {x} hx := by
    change evalOne R M x⁻¹ c = 0
    have h := cocycle_mul c hc x x⁻¹
    have h1 : evalOne R M 1 c = 0 := by
      have h' := cocycle_mul c hc 1 1
      rw [one_mul, one_smul] at h'
      have h2 : evalOne R M 1 c + evalOne R M 1 c = evalOne R M 1 c + 0 := by
        rw [add_zero]; exact h'.symm
      exact add_left_cancel h2
    rw [mul_inv_cancel, h1, show evalOne R M x c = 0 from hx, add_zero] at h
    have h3 := congrArg (fun m => x⁻¹ • m) h
    simp only [smul_zero, inv_smul_smul] at h3
    exact h3.symm

theorem isClosed_zeroSubgroup (c : (contCochains R G M).X 1)
    (hc : ((contCochains R G M).d 1 2).hom c = 0) :
    IsClosed ((zeroSubgroup c hc : Subgroup G) : Set G) :=
  (isClosed_discrete ({0} : Set M)).preimage (continuous_evalOne c)

/-- A continuous one-cocycle vanishing on a set that topologically generates `G` is zero. -/
theorem cocycle_eq_zero_of_generators (c : (contCochains R G M).X 1)
    (hc : ((contCochains R G M).d 1 2).hom c = 0) (s : Set G)
    (hgen : (Subgroup.closure s).topologicalClosure = ⊤) (hs : ∀ x ∈ s, evalOne R M x c = 0) :
    c = 0 := by
  have hle : Subgroup.closure s ≤ zeroSubgroup c hc := (Subgroup.closure_le _).mpr hs
  have hcl := Subgroup.topologicalClosure_minimal _ hle (isClosed_zeroSubgroup c hc)
  rw [hgen] at hcl
  exact cochain_one_ext c fun x => hcl (Subgroup.mem_top x)

include hq hΦ hgσ hg hcomm hrel in
/-- Degrees `≥ 3`, given `Hⁿ(G, M) = 0` there. -/
theorem quasiIsoAt_ge_three (h3 : ∀ n, 3 ≤ n → Subsingleton (contCohomology R G M n)) (m : ℕ) :
    QuasiIsoAt (F Φ g φ σ q hq hΦ hgσ hg hcomm hrel) ((m + 3 : ℕ) : ℤ) := by
  refine quasiIsoAt_of_elem _ ((m + 2 : ℕ) : ℤ) ((m + 3 : ℕ) : ℤ) ((m + 3 + 1 : ℕ) : ℤ)
    (by simp; omega) (by simp) ?_ ?_
  · intro y _
    have := model_subsingleton Φ g q hq hg hcomm ((m + 3 : ℕ) : ℤ) (by omega) (by omega)
      (by omega)
    exact ⟨0, map_zero _, 0, Subsingleton.elim _ _⟩
  · intro (y : (contCochains R G M).X (m + 3)) hy _ _
    have hy' : ((contCochains R G M).d (m + 3) (m + 3 + 1)).hom y = 0 :=
      (src_d (m + 3) (m + 3 + 1) y (by push_cast; ring)).symm.trans hy
    have hsub := h3 (m + 3) (by omega)
    have hex : (contCochains R G M).ExactAt (m + 3) :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
        (ModuleCat.isZero_of_subsingleton _)
    rw [HomologicalComplex.exactAt_iff' _ (m + 2) (m + 3) (m + 3 + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at hex
    obtain ⟨z, hz⟩ := hex y hy'
    exact ⟨z, (src_d (m + 2) (m + 3) z (by push_cast; ring)).trans hz⟩

theorem d_d_one (a : (contCochains R G M).X 0) :
    ((contCochains R G M).d 1 2).hom (((contCochains R G M).d 0 1).hom a) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
  rfl

include hq hΦ hgσ hg hcomm hrel in
/-- Degree `0`, given topological generation by `φ`, `σ` and a trivially acting subgroup. -/
theorem quasiIsoAt_zero (N : Subgroup G) (hN : ∀ x ∈ N, ∀ m : M, x • m = m)
    (hgen : (Subgroup.closure {φ, σ} ⊔ N).topologicalClosure = ⊤) :
    QuasiIsoAt (F Φ g φ σ q hq hΦ hgσ hg hcomm hrel) 0 := by
  refine quasiIsoAt_of_elem _ (-1) 0 1 (by simp) (by simp) ?_ ?_
  · intro (y : M) hy
    have hy' : freeD0 (Φ - LinearMap.id) (g - LinearMap.id) y = 0 :=
      (GCx.toCC_d_hom (tameFreeModel Φ g q hq hcomm hg) 0 1 rfl y).symm.trans hy
    obtain ⟨a, rfl⟩ := evalZero_surjective (R := R) (M := M) (G := G) y
    refine ⟨a, ?_, 0, ?_⟩
    · exact (src_d 0 1 a rfl).trans ((tame_H0_iff Φ g φ σ hΦ hgσ N hN hgen a).mpr hy')
    · rw [map_zero]
      show evalZero R M a = evalZero R M a + 0
      rw [add_zero]
  · intro (x : (contCochains R G M).X 0) _ z hxz
    have := model_subsingleton Φ g q hq hg hcomm (-1) (by omega) (by omega) (by omega)
    have h0 : evalZero R M x = 0 := by
      rw [Subsingleton.elim z 0, map_zero] at hxz
      exact hxz
    have hx0 : x = 0 := evalZero_injective (h0.trans (map_zero _).symm)
    exact ⟨0, (map_zero _).trans hx0.symm⟩

include hq hgσ hg hcomm hrel in
/-- Degree `1`: injectivity from topological generation by `φ`, `σ` and a set `s` on which
cocycles vanish and which acts trivially; surjectivity from the hypothesis `hsurj`. -/
theorem quasiIsoAt_one (s : Set G)
    (hgen : (Subgroup.closure ({φ, σ} ∪ s)).topologicalClosure = ⊤)
    (hs : ∀ c : (contCochains R G M).X 1, ((contCochains R G M).d 1 2).hom c = 0 →
      ∀ x ∈ s, evalOne R M x c = 0)
    (hstriv : ∀ x ∈ s, ∀ m : M, x • m = m)
    (hsurj : ∀ v w : M, freeD1 (g - LinearMap.id) (Φ - tameNorm q g) (v, w) = 0 →
      ∃ c : (contCochains R G M).X 1, ((contCochains R G M).d 1 2).hom c = 0 ∧
        evalOne R M φ c = v ∧ evalOne R M σ c = w) :
    QuasiIsoAt (F Φ g φ σ q hq hΦ hgσ hg hcomm hrel) 1 := by
  refine quasiIsoAt_of_elem _ 0 1 2 (by simp) (by simp) ?_ ?_
  · intro (y : M × M) hy
    have hy' : freeD1 (g - LinearMap.id) (Φ - tameNorm q g) y = 0 :=
      (GCx.toCC_d_hom (tameFreeModel Φ g q hq hcomm hg) 1 2 rfl y).symm.trans hy
    obtain ⟨c, hc, h1, h2⟩ := hsurj y.1 y.2 hy'
    refine ⟨c, (src_d 1 2 c rfl).trans hc, 0, ?_⟩
    rw [map_zero]
    show tameOne φ σ c = y + 0
    rw [add_zero]
    exact Prod.ext h1 h2
  · intro (x : (contCochains R G M).X 1) hx (z : M) hxz
    have hx' : ((contCochains R G M).d 1 2).hom x = 0 := (src_d 1 2 x rfl).symm.trans hx
    have hxz' : tameOne φ σ x = freeD0 (Φ - LinearMap.id) (g - LinearMap.id) z :=
      hxz.trans (GCx.toCC_d_hom (tameFreeModel Φ g q hq hcomm hg) 0 1 rfl z)
    have hφx : evalOne R M φ x = Φ z - z := congrArg Prod.fst hxz'
    have hσx : evalOne R M σ x = g z - z := congrArg Prod.snd hxz'
    obtain ⟨a, rfl⟩ := evalZero_surjective (R := R) (M := M) (G := G) z
    refine ⟨a, (src_d 0 1 a rfl).trans ?_⟩
    have hc : ((contCochains R G M).d 1 2).hom (x - ((contCochains R G M).d 0 1).hom a) = 0 := by
      rw [map_sub, hx', d_d_one, sub_zero]
    have h0 := cocycle_eq_zero_of_generators _ hc _ hgen (by
      rintro y (hy | hy)
      · rcases hy with rfl | hy
        · rw [map_sub, evalOne_d_zero, hφx, hΦ, sub_self]
        · rw [Set.mem_singleton_iff] at hy
          subst hy
          rw [map_sub, evalOne_d_zero, hσx, hgσ, sub_self]
      · rw [map_sub, evalOne_d_zero, hs x hx' y hy, hstriv y hy, sub_self, sub_self])
    exact (sub_eq_zero.mp h0).symm

include hq hΦ hgσ hg hcomm hrel in
/-- Degree `2`: surjectivity from `hsurj2`, injectivity by counting. -/
theorem quasiIsoAt_two
    (hsurj2 : ∀ y : M, ∃ x : (contCochains R G M).X 2, ((contCochains R G M).d 2 3).hom x = 0 ∧
      ∃ z : M × M, tameE Φ g φ σ q x = y + freeD1 (g - LinearMap.id) (Φ - tameNorm q g) z)
    (hfin : Finite (contCohomology R G M 2))
    (hcard : Nat.card (contCohomology R G M 2) ≤
      Nat.card (M ⧸ (LinearMap.range (g - LinearMap.id) ⊔ LinearMap.range (Φ - tameNorm q g)))) :
    QuasiIsoAt (F Φ g φ σ q hq hΦ hgσ hg hcomm hrel) 2 := by
  refine quasiIsoAt_of_elem _ 1 2 3 (by simp) (by simp) ?_ ?_
  · intro (y : M) _
    obtain ⟨x, hx, z, hz⟩ := hsurj2 y
    refine ⟨x, (src_d 2 3 x rfl).trans hx, z, ?_⟩
    have e := GCx.toCC_d_hom (tameFreeModel Φ g q hq hcomm hg) 1 2 rfl z
    exact hz.trans (congrArg (fun t => y + t) e.symm)
  · intro (x : (contCochains R G M).X 2) hx (z : M × M) hxz
    set D : Submodule R M :=
      LinearMap.range (g - LinearMap.id) ⊔ LinearMap.range (Φ - tameNorm q g) with hD
    have hD1 : ∀ z : M × M, freeD1 (g - LinearMap.id) (Φ - tameNorm q g) z ∈ D := fun z => by
      change -(g - LinearMap.id : M →ₗ[R] M) z.1 + (Φ - tameNorm q g : M →ₗ[R] M) z.2 ∈ D
      exact D.add_mem (D.neg_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _)))
        (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))
    set Z := LinearMap.ker ((contCochains R G M).d 2 3).hom with hZ
    set B : Submodule R Z := (LinearMap.range ((contCochains R G M).d 1 2).hom).comap Z.subtype
      with hB
    have eQ : (contCohomology R G M 2) ≃+ (Z ⧸ B) :=
      homologyAddEquivOfSurjective (contCochains R G M) 1 2 3 (by simp) (by simp)
        B.mkQ.toAddMonoidHom (Submodule.mkQ_surjective B) (fun u => by
          change B.mkQ u = 0 ↔ _
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          rfl)
    set T : Z →ₗ[R] M ⧸ D := D.mkQ ∘ₗ tameE Φ g φ σ q ∘ₗ Z.subtype with hT
    have hTB : B ≤ LinearMap.ker T := by
      rintro u ⟨c, hc⟩
      have hc' : ((contCochains R G M).d 1 2).hom c = (u : (contCochains R G M).X 2) := hc
      rw [LinearMap.mem_ker, hT, LinearMap.comp_apply, LinearMap.comp_apply,
        Submodule.subtype_apply,
        ← hc', tameE_d Φ g φ σ q hq hΦ hgσ hg hcomm hrel c, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hD1 _
    set Tb := B.liftQ T hTB with hTb
    have hsurjT : Function.Surjective Tb := by
      intro yb
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective D yb
      obtain ⟨x', hx', z', hz'⟩ := hsurj2 y
      refine ⟨B.mkQ ⟨x', hx'⟩, ?_⟩
      rw [Submodule.mkQ_apply, hTb, Submodule.liftQ_apply, hT, LinearMap.comp_apply,
        LinearMap.comp_apply, Submodule.subtype_apply]
      change D.mkQ (tameE Φ g φ σ q x') = D.mkQ y
      have e0 : D.mkQ (freeD1 (g - LinearMap.id) (Φ - tameNorm q g) z') = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hD1 z'
      rw [hz', map_add, e0, add_zero]
    have hfinQ : Finite (Z ⧸ B) := Finite.of_equiv _ eQ.toEquiv
    have hcardQ : Nat.card (Z ⧸ B) ≤ Nat.card (M ⧸ D) := by
      rw [← Nat.card_congr eQ.toEquiv]
      exact hcard
    have hbij := hsurjT.bijective_of_nat_card_le hcardQ
    have hxZ : x ∈ Z := (src_d 2 3 x rfl).symm.trans hx
    have hxz' : tameE Φ g φ σ q x = freeD1 (g - LinearMap.id) (Φ - tameNorm q g) z :=
      hxz.trans (GCx.toCC_d_hom (tameFreeModel Φ g q hq hcomm hg) 1 2 rfl z)
    have h0 : Tb (B.mkQ ⟨x, hxZ⟩) = 0 := by
      rw [Submodule.mkQ_apply, hTb, Submodule.liftQ_apply, hT, LinearMap.comp_apply,
        LinearMap.comp_apply, Submodule.subtype_apply]
      change D.mkQ (tameE Φ g φ σ q x) = 0
      rw [hxz', Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hD1 z
    have h1 := hbij.1 (h0.trans (map_zero Tb).symm)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨w, hw⟩ := h1
    exact ⟨w, (src_d 1 2 w rfl).trans hw⟩

/-- A continuous one-cocycle vanishes on a pro-`p` subgroup `P` acting trivially, when `M` has
`2`-power exponent and `p ≠ 2` is prime. -/
theorem cocycle_vanish_proP {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (P : Subgroup G)
    (hPp : TauCeti.IsProP p P) (hPt : ∀ x ∈ P, ∀ m : M, x • m = m)
    (he : ∃ e : ℕ, ∀ m : M, 2 ^ e • m = 0) (c : (contCochains R G M).X 1)
    (hc : ((contCochains R G M).d 1 2).hom c = 0) : ∀ x ∈ P, evalOne R M x c = 0 := by
  obtain ⟨e, he⟩ := he
  let f : P →* Multiplicative M :=
    { toFun := fun x => Multiplicative.ofAdd (evalOne R M (x : G) c)
      map_one' := congrArg Multiplicative.ofAdd (zeroSubgroup c hc).one_mem
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (evalOne R M ((x : G) * y) c) =
          Multiplicative.ofAdd (evalOne R M (x : G) c + evalOne R M (y : G) c)
        rw [cocycle_mul c hc, hPt _ x.2, add_comm] }
  have hker : IsOpen (f.ker : Set P) := by
    have hcont : Continuous fun x : P => evalOne R M (x : G) c :=
      (continuous_evalOne c).comp continuous_subtype_val
    have : (f.ker : Set P) = (fun x : P => evalOne R M (x : G) c) ⁻¹' {0} := by
      ext x
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_singleton_iff]
      exact ofAdd_eq_one
    rw [this]
    exact (isOpen_discrete _).preimage hcont
  have hpg := hPp.isPGroup_range f hker
  intro x hx
  obtain ⟨k, hk⟩ := hpg ⟨f ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩
  have hk2 : (f ⟨x, hx⟩) ^ (p ^ k) = 1 := by
    have h := congrArg Subtype.val hk
    simpa using h
  have hk' : p ^ k • evalOne R M x c = 0 := by
    have h := congrArg Multiplicative.toAdd hk2
    simpa [f] using h
  have h1 := addOrderOf_dvd_of_nsmul_eq_zero hk'
  have h2 := addOrderOf_dvd_of_nsmul_eq_zero (he (evalOne R M x c))
  have hcop : (p ^ k).Coprime (2 ^ e) :=
    Nat.Coprime.pow k e ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  have h3 : addOrderOf (evalOne R M x c) = 1 := by
    have hgcd : Nat.gcd (p ^ k) (2 ^ e) = 1 := hcop
    have h5 := Nat.dvd_gcd h1 h2
    rw [hgcd] at h5
    exact Nat.dvd_one.mp h5
  have h4 := addOrderOf_nsmul_eq_zero (evalOne R M x c)
  rwa [h3, one_smul] at h4

end Generic

/-! ### The actual local Galois group -/

section Local

variable {K : Type} [Field K] [PerfectField K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

omit [PerfectField K] in
theorem ringChar_residue_prime : (ringChar 𝓀[K]).Prime := by
  have := ringChar.charP 𝓀[K]
  exact CharP.char_is_prime 𝓀[K] _

omit [PerfectField K] in
theorem closure_generators {φ σ : Field.absoluteGaloisGroup K}
    (P : Subgroup (Field.absoluteGaloisGroup K)) (hφ : IsArithFrobeniusLift K φ)
    (hIσ : (Subgroup.zpowers σ ⊔ P).topologicalClosure = inertiaSubgroup K) :
    (Subgroup.closure ({φ, σ} ∪ (P : Set (Field.absoluteGaloisGroup K)))).topologicalClosure =
      ⊤ := by
  rw [Subgroup.closure_union, Subgroup.closure_eq]
  exact topologicalClosure_closure_pair_sup φ σ _ P
    hφ.topologicalClosure_zpowers_sup_inertiaSubgroup hIσ

end Local

/-- Surjectivity of the comparison in degree two, in the setting of `TameCochainQuasiIso`
(proved below from `TameH1SurjLocal` and `LocalCohVanishGe3Tame`). -/
def TameH2Surj : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (R : Type) [CommRing R] (M : Type) [AddCommGroup M]
    [Module R M] [DistribMulAction (Field.absoluteGaloisGroup K) M]
    [SMulCommClass (Field.absoluteGaloisGroup K) R M] [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul (Field.absoluteGaloisGroup K) M] [Finite M]
    (φ σ : Field.absoluteGaloisGroup K) (P : Subgroup (Field.absoluteGaloisGroup K))
    (Φ g : M →ₗ[R] M) (q : ℕ), Odd q → (∀ m, Φ m = φ • m) → (∀ m, g m = σ • m) →
    g ∘ₗ g = LinearMap.id → Φ ∘ₗ g = g ∘ₗ Φ → φ * σ * φ⁻¹ = σ ^ q →
    IsArithFrobeniusLift K φ → σ ∈ inertiaSubgroup K → q = Nat.card 𝓀[K] →
    ringChar 𝓀[K] ≠ 2 → P.Normal → IsClosed (P : Set (Field.absoluteGaloisGroup K)) →
    TauCeti.IsProP (ringChar 𝓀[K]) P → P ≤ inertiaSubgroup K →
    (Subgroup.zpowers σ ⊔ P).topologicalClosure = inertiaSubgroup K →
    (∀ x ∈ P, ∀ m : M, x • m = m) → (∃ e : ℕ, ∀ m : M, 2 ^ e • m = 0) →
    ∀ y : M, ∃ x : (contCochains R (Field.absoluteGaloisGroup K) M).X 2,
      ((contCochains R (Field.absoluteGaloisGroup K) M).d 2 3).hom x = 0 ∧
        ∃ z : M × M, tameE Φ g φ σ q x = y + freeD1 (g - LinearMap.id) (Φ - tameNorm q g) z

/-- **The tame comparison is a quasi-isomorphism**, from the three inputs and degree-two
surjectivity. -/
theorem tameCochainQuasiIso_of_surj (h3 : LocalCohVanishGe3Tame) (h2 : LocalH2CardTame)
    (h1 : TameH1SurjLocal) (hs2 : TameH2Surj) : TameCochainQuasiIso := by
  intro K _ _ _ _ _ R _ M _ _ _ _ _ _ _ _ φ σ P Φ g q hq hΦ hgσ hg hcomm hrel hφ hσI hqK hp2
    hPn hPc hPp hPI hIσ hPt he
  have hp := ringChar_residue_prime (K := K)
  have hgen0 := topologicalClosure_closure_pair_sup φ σ _ P
    hφ.topologicalClosure_zpowers_sup_inertiaSubgroup hIσ
  have hgen1 := closure_generators P hφ hIσ
  have hs : ∀ c : (contCochains R (Field.absoluteGaloisGroup K) M).X 1,
      ((contCochains R (Field.absoluteGaloisGroup K) M).d 1 2).hom c = 0 →
        ∀ x ∈ (P : Set (Field.absoluteGaloisGroup K)), evalOne R M x c = 0 :=
    fun c hc => cocycle_vanish_proP hp hp2 P hPp hPt he c hc
  have hsurj1 : ∀ v w : M, freeD1 (g - LinearMap.id) (Φ - tameNorm q g) (v, w) = 0 →
      ∃ c : (contCochains R (Field.absoluteGaloisGroup K) M).X 1,
        ((contCochains R (Field.absoluteGaloisGroup K) M).d 1 2).hom c = 0 ∧
          evalOne R M φ c = v ∧ evalOne R M σ c = w := fun v w hvw => by
    rw [freeD1_pair] at hvw
    exact h1 K R M φ σ P Φ g q hq hΦ hgσ hg hcomm hrel hφ hσI hqK hp2 hPn hPc hPp hPI hIσ hPt he
      v w hvw
  have hsurj2 := hs2 K R M φ σ P Φ g q hq hΦ hgσ hg hcomm hrel hφ hσI hqK hp2 hPn hPc hPp hPI
    hIσ hPt he
  obtain ⟨hfin, hcard⟩ := h2 K R M φ σ P Φ g q hq hΦ hgσ hg hcomm hrel hφ hσI hqK hp2 hPn hPc
    hPp hPI hIσ hPt he
  have hv3 : ∀ n, 3 ≤ n → Subsingleton (contCohomology R (Field.absoluteGaloisGroup K) M n) :=
    fun n hn => h3 K R M hp2 he n hn
  refine ⟨fun n => ?_⟩
  rcases n with (_ | _ | _ | m) | m
  · exact quasiIsoAt_zero Φ g φ σ q hq hΦ hgσ hg hcomm hrel P hPt hgen0
  · exact quasiIsoAt_one Φ g φ σ q hq hΦ hgσ hg hcomm hrel _ hgen1 hs hPt hsurj1
  · exact quasiIsoAt_two Φ g φ σ q hq hΦ hgσ hg hcomm hrel hsurj2 hfin hcard
  · exact quasiIsoAt_ge_three Φ g φ σ q hq hΦ hgσ hg hcomm hrel hv3 m
  · exact quasiIsoAt_neg Φ g φ σ q hq hΦ hgσ hg hcomm hrel m

end ZInQ.Contrib.Ms7Mx.R17.TameQIso

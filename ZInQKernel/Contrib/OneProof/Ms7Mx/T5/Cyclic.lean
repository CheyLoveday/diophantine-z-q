import ZInQKernel.Contrib.OneProof.Ms7Mx.T5.Bridge

/-!
# The bridge of NSW (3.4.4) for cyclic coefficients, and at `P = {2}`

Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed., (3.4.4), p. 185. With
`ℤ/m′ = ℤ/mk` carrying the trivial action of a profinite group `G` and
`H^{n+1}(G, ℤ/k) = H^{n+1}(G, ℤ/m) = 0`:

* **`cycRed_surjective`**, **`cycRed_eq_zero_iff`** (PROVED): the reduction
  `Hⁿ(G, ℤ/mk) → Hⁿ(G, ℤ/m)` is surjective, with kernel `m • Hⁿ(G, ℤ/mk)`;
* **`dualCyc_injective`**, **`dualCyc_mem_range`** (PROVED): its dual
  `Hⁿ(G, ℤ/m)^∨ → Hⁿ(G, ℤ/mk)^∨` (into `ℚ/ℤ`) is injective, with image the `m`-torsion;
* **`two_cycRed_surjective`**, **`two_cycRed_eq_zero_iff`**, **`two_dualCyc_injective`**,
  **`two_dualCyc_mem_range`** (PROVED): the case `m = 2^a`, `mk = 2^(a+c)`, from the vanishing of
  `H^{n+1}(G, ℤ/2^j)` for all `j`. The group `G` is arbitrary profinite, so each statement applies
  to every open subgroup `V` of a given group, with the vanishing hypothesis for that `V`.

The proofs transport `redMap_surjective`, `redMap_eq_zero_iff` and the dual statements of
`T5.Bridge` along the isomorphisms `ℤ/k ≅ m(ℤ/mk)`, `ℤ/m ≅ (ℤ/mk)[m]` and
`(ℤ/mk) ⧸ m(ℤ/mk) ≅ ℤ/m`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.T5

open CategoryTheory TauCeti TauCeti.ContCohomology

section Trivial

variable (G : Type) [Monoid G]

/-- The trivial action of `G` on `ZMod N`. Kind: definition. -/
abbrev trivAct (N : ℕ) : DistribMulAction G (ZMod N) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

end Trivial

attribute [local instance] mulSubAct torSubAct quotAct trivAct

section Transfer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem trivAct_continuousSMul (N : ℕ) : ContinuousSMul G (ZMod N) :=
  ⟨continuous_snd⟩

/-- **Cohomology along an equivariant isomorphism**: `Hʲ(G, N) = 0` gives `Hʲ(G, M) = 0`.
Kind: PROVED. -/
theorem subsingleton_of_equiv {M N : Type} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [AddCommGroup N] [TopologicalSpace N]
    [DiscreteTopology N] [DistribMulAction G N] (e : M ≃+ N)
    (he : ∀ (g : G) (x : M), e (g • x) = g • e x) (j : ℕ)
    [Subsingleton (continuousCohomology j (ofDiscreteModule ℤ G N)).toModuleCat] :
    Subsingleton (continuousCohomology j (ofDiscreteModule ℤ G M)).toModuleCat := by
  have he' : ∀ (g : G) (y : N), e.symm (g • y) = g • e.symm y := fun g y => by
    apply e.injective
    rw [he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have hcomp : ofDiscreteModuleMap (R := ℤ) e.toAddMonoidHom.toIntLinearMap he ≫
      ofDiscreteModuleMap (R := ℤ) e.symm.toAddMonoidHom.toIntLinearMap he' =
      𝟙 (ofDiscreteModule ℤ G M) := by
    refine TopRep.hom_ext (DFunLike.ext _ _ fun x => ?_)
    exact (TopRep.comp_apply _ _ x).trans (e.symm_apply_apply x)
  have hinj : Function.Injective (ConcreteCategory.hom (ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap (R := ℤ) e.toAddMonoidHom.toIntLinearMap he) j)) := by
    refine Function.LeftInverse.injective (g := ConcreteCategory.hom (ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap (R := ℤ) e.symm.toAddMonoidHom.toIntLinearMap he') j)) fun x => ?_
    rw [← ConcreteCategory.comp_apply, ← ContinuousCohomology.coeffMap_comp, hcomp,
      ContinuousCohomology.coeffMap_id]
    rfl
  exact ⟨fun x y => hinj (Subsingleton.elim _ _)⟩

end Transfer

section ZModMaps

variable (m k : ℕ)

/-- `ℤ/k → ℤ/mk`, `a ↦ m a`. Kind: definition. -/
def mulInc : ZMod k →+ ZMod (m * k) :=
  ZMod.lift k ⟨(AddMonoidHom.mulLeft (m : ZMod (m * k))).comp (Int.castAddHom _), by
    simp [← Nat.cast_mul]⟩

/-- `ℤ/m → ℤ/mk`, `a ↦ k a`. Kind: definition. -/
def torInc : ZMod m →+ ZMod (m * k) :=
  ZMod.lift m ⟨(AddMonoidHom.mulLeft (k : ZMod (m * k))).comp (Int.castAddHom _), by
    simp [← Nat.cast_mul, mul_comm]⟩

theorem mulInc_intCast (a : ℤ) : mulInc m k (a : ZMod k) = (m : ZMod (m * k)) * a :=
  ZMod.lift_coe _ _ a

theorem torInc_intCast (a : ℤ) : torInc m k (a : ZMod m) = (k : ZMod (m * k)) * a :=
  ZMod.lift_coe _ _ a

theorem mem_mulSub_iff (x : ZMod (m * k)) :
    x ∈ mulSub (B := ZMod (m * k)) m ↔ ∃ a : ℤ, x = (m : ZMod (m * k)) * a := by
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective b
    exact ⟨a, nsmul_eq_mul _ _⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, nsmul_eq_mul _ _⟩

theorem mulInc_injective (hm : m ≠ 0) : Function.Injective (mulInc m k) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective y
  rw [mulInc_intCast, ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    at hy
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Nat.cast_mul] at hy
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hm)).1 hy

theorem torInc_injective (hk : k ≠ 0) : Function.Injective (torInc m k) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective y
  rw [torInc_intCast, ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    at hy
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Nat.cast_mul, mul_comm] at hy
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hk)).1 hy

theorem mulInc_mem (y : ZMod k) : mulInc m k y ∈ mulSub (B := ZMod (m * k)) m := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective y
  exact (mem_mulSub_iff m k _).2 ⟨a, mulInc_intCast m k a⟩

theorem torInc_mem (y : ZMod m) : torInc m k y ∈ torSub (B := ZMod (m * k)) m := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective y
  change m • torInc m k (a : ZMod m) = 0
  rw [torInc_intCast, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- `ℤ/k ≅ m(ℤ/mk)`. Kind: definition. -/
def mulEquiv (hm : m ≠ 0) : ZMod k ≃+ mulSub (B := ZMod (m * k)) m :=
  AddEquiv.ofBijective ((mulInc m k).codRestrict _ (mulInc_mem m k))
    ⟨fun _ _ h => mulInc_injective m k hm (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := (mem_mulSub_iff m k x).1 hx
      exact ⟨a, Subtype.ext (mulInc_intCast m k a)⟩⟩

/-- `ℤ/m ≅ (ℤ/mk)[m]`. Kind: definition. -/
def torEquiv (hm : m ≠ 0) (hk : k ≠ 0) : ZMod m ≃+ torSub (B := ZMod (m * k)) m :=
  AddEquiv.ofBijective ((torInc m k).codRestrict _ (torInc_mem m k))
    ⟨fun _ _ h => torInc_injective m k hk (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      have h0 : ((m * a : ℤ) : ZMod (m * k)) = 0 := by
        have : m • ((a : ℤ) : ZMod (m * k)) = 0 := hx
        rwa [nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul] at this
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul] at h0
      obtain ⟨b, hb⟩ := (mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hm)).1 h0
      refine ⟨(b : ZMod m), Subtype.ext ?_⟩
      change torInc m k (b : ZMod m) = (a : ZMod (m * k))
      rw [torInc_intCast, hb, Int.cast_mul, Int.cast_natCast]⟩

/-- The reduction `ℤ/mk → ℤ/m`. Kind: definition. -/
abbrev castRed : ZMod (m * k) →+ ZMod m :=
  (ZMod.castHom (dvd_mul_right m k) (ZMod m)).toAddMonoidHom

theorem castRed_ker : (castRed m k).ker = mulSub (B := ZMod (m * k)) m := by
  ext x
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  rw [AddMonoidHom.mem_ker, mem_mulSub_iff]
  change ZMod.castHom (dvd_mul_right m k) (ZMod m) (a : ZMod (m * k)) = 0 ↔ _
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, by rw [Int.cast_mul, Int.cast_natCast]⟩
  · rintro ⟨b, hb⟩
    rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub] at hb
    obtain ⟨c, hc⟩ := hb
    rw [Nat.cast_mul] at hc
    have ha : a = m * (b - k * c) := by linear_combination -hc
    exact ⟨b - k * c, ha⟩

/-- `(ℤ/mk) ⧸ m(ℤ/mk) ≅ ℤ/m`. Kind: definition. -/
def quotEquiv : (ZMod (m * k) ⧸ mulSub (B := ZMod (m * k)) m) ≃+ ZMod m :=
  (QuotientAddGroup.quotientAddEquivOfEq (castRed_ker m k).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (ZMod.castHom_surjective (dvd_mul_right m k)))

theorem quotEquiv_mk (x : ZMod (m * k)) :
    quotEquiv m k (QuotientAddGroup.mk x) = castRed m k x := rfl

end ZModMaps

section Cyclic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

attribute [local instance] trivAct_continuousSMul

/-- An equivariant isomorphism induces a bijection in cohomology. Kind: PROVED. -/
theorem coeffMap_equiv_leftInverse {M N : Type} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [AddCommGroup N] [TopologicalSpace N]
    [DiscreteTopology N] [DistribMulAction G N] (e : M ≃+ N)
    (he : ∀ (g : G) (x : M), e (g • x) = g • e x)
    (he' : ∀ (g : G) (y : N), e.symm (g • y) = g • e.symm y)
    (j : ℕ) :
    Function.LeftInverse
      (ConcreteCategory.hom (ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (R := ℤ) e.symm.toAddMonoidHom.toIntLinearMap he') j))
      (ConcreteCategory.hom (ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (R := ℤ) e.toAddMonoidHom.toIntLinearMap he) j)) := by
  have hcomp : ofDiscreteModuleMap (R := ℤ) e.toAddMonoidHom.toIntLinearMap he ≫
      ofDiscreteModuleMap (R := ℤ) e.symm.toAddMonoidHom.toIntLinearMap he' =
      𝟙 (ofDiscreteModule ℤ G M) := by
    refine TopRep.hom_ext (DFunLike.ext _ _ fun x => ?_)
    exact (TopRep.comp_apply _ _ x).trans (e.symm_apply_apply x)
  intro x
  rw [← ConcreteCategory.comp_apply, ← ContinuousCohomology.coeffMap_comp, hcomp,
    ContinuousCohomology.coeffMap_id]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem quotEquiv_equivariant (m k : ℕ) (g : G) (q : ZMod (m * k) ⧸ mulSub (B := ZMod (m * k)) m) :
    quotEquiv m k (g • q) = g • quotEquiv m k q := by
  induction q using QuotientAddGroup.induction_on
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem quotEquiv_symm_equivariant (m k : ℕ) (g : G) (y : ZMod m) :
    (quotEquiv m k).symm (g • y) = g • (quotEquiv m k).symm y := by
  apply (quotEquiv m k).injective
  rw [quotEquiv_equivariant, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- `Hⁿ(G, (ℤ/mk) ⧸ m(ℤ/mk)) → Hⁿ(G, ℤ/m)` along `quotEquiv`. Kind: definition. -/
def quotHom (m k n : ℕ) :
    (continuousCohomology n
      (ofDiscreteModule ℤ G (ZMod (m * k) ⧸ mulSub (B := ZMod (m * k)) m))).toModuleCat →+
      (continuousCohomology n (ofDiscreteModule ℤ G (ZMod m))).toModuleCat :=
  AddMonoidHom.mk' (ConcreteCategory.hom (ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap (R := ℤ) (quotEquiv m k).toAddMonoidHom.toIntLinearMap
      (quotEquiv_equivariant m k)) n)) (map_add _)

theorem quotHom_bijective (m k n : ℕ) : Function.Bijective (quotHom (G := G) m k n) := by
  have h₁ := coeffMap_equiv_leftInverse (quotEquiv m k) (quotEquiv_equivariant (G := G) m k)
    (quotEquiv_symm_equivariant m k) n
  have h₂ := coeffMap_equiv_leftInverse (quotEquiv m k).symm
    (quotEquiv_symm_equivariant (G := G) m k)
    (quotEquiv_equivariant m k) n
  exact ⟨h₁.injective, h₂.surjective⟩

/-- **The reduction `Hⁿ(G, ℤ/mk) → Hⁿ(G, ℤ/m)`** (trivial actions). Kind: definition. -/
def cycRed (m k n : ℕ) :
    (continuousCohomology n (ofDiscreteModule ℤ G (ZMod (m * k)))).toModuleCat →+
      (continuousCohomology n (ofDiscreteModule ℤ G (ZMod m))).toModuleCat :=
  AddMonoidHom.mk' (ConcreteCategory.hom (ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap (R := ℤ) (castRed m k).toIntLinearMap (fun _ _ => rfl)) n)) (map_add _)

theorem cycRed_eq (m k n : ℕ)
    (x : (continuousCohomology n (ofDiscreteModule ℤ G (ZMod (m * k)))).toModuleCat) :
    cycRed m k n x = quotHom m k n (redHom (B := ZMod (m * k)) m n x) := by
  have hmor : ofDiscreteModuleMap (R := ℤ)
        (mulSES (G := G) (B := ZMod (m * k)) m).proj.toIntLinearMap
        (mulSES (G := G) (B := ZMod (m * k)) m).proj_equivariant ≫
      ofDiscreteModuleMap (R := ℤ) (quotEquiv m k).toAddMonoidHom.toIntLinearMap
        (quotEquiv_equivariant m k) =
      ofDiscreteModuleMap (R := ℤ) (castRed m k).toIntLinearMap (fun _ _ => rfl) := by
    refine TopRep.hom_ext (DFunLike.ext _ _ fun b => ?_)
    exact (TopRep.comp_apply _ _ b).trans rfl
  change _ = ConcreteCategory.hom (ContinuousCohomology.coeffMap _ n)
    (ConcreteCategory.hom (ContinuousCohomology.coeffMap _ n) x)
  rw [← ConcreteCategory.comp_apply, ← ContinuousCohomology.coeffMap_comp, hmor]
  rfl

/-- `H^{n+1}(G, ℤ/k) = 0` gives `H^{n+1}(G, m(ℤ/mk)) = 0`. Kind: PROVED. -/
theorem subsingleton_mulSub (m k n : ℕ) (hm : m ≠ 0)
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G (ZMod k))).toModuleCat] :
    Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ G (mulSub (B := ZMod (m * k)) m))).toModuleCat :=
  subsingleton_of_equiv (mulEquiv m k hm).symm (fun _ _ => rfl) (n + 1)

/-- `H^{n+1}(G, ℤ/m) = 0` gives `H^{n+1}(G, (ℤ/mk)[m]) = 0`. Kind: PROVED. -/
theorem subsingleton_torSub (m k n : ℕ) (hm : m ≠ 0) (hk : k ≠ 0)
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G (ZMod m))).toModuleCat] :
    Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ G (torSub (B := ZMod (m * k)) m))).toModuleCat :=
  subsingleton_of_equiv (torEquiv m k hm hk).symm (fun _ _ => rfl) (n + 1)

/-- **T5a, cyclic: the reduction `Hⁿ(G, ℤ/mk) → Hⁿ(G, ℤ/m)` is surjective** when
`H^{n+1}(G, ℤ/k) = 0`. Kind: PROVED. -/
theorem cycRed_surjective [CompactSpace G] (m k n : ℕ) (hm : m ≠ 0)
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G (ZMod k))).toModuleCat] :
    Function.Surjective (cycRed (G := G) m k n) := by
  have := subsingleton_mulSub (G := G) m k n hm
  intro z
  obtain ⟨w, rfl⟩ := (quotHom_bijective (G := G) m k n).2 z
  obtain ⟨x, rfl⟩ := redMap_surjective (G := G) (B := ZMod (m * k)) m n w
  exact ⟨x, cycRed_eq m k n x⟩

/-- **T5a, cyclic: the kernel of the reduction is `m • Hⁿ(G, ℤ/mk)`** when
`H^{n+1}(G, ℤ/k) = H^{n+1}(G, ℤ/m) = 0`. Kind: PROVED. -/
theorem cycRed_eq_zero_iff [CompactSpace G] (m k n : ℕ) (hm : m ≠ 0) (hk : k ≠ 0)
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G (ZMod k))).toModuleCat]
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G (ZMod m))).toModuleCat]
    (x : (continuousCohomology n (ofDiscreteModule ℤ G (ZMod (m * k)))).toModuleCat) :
    cycRed (G := G) m k n x = 0 ↔ ∃ y, x = m • y := by
  have := subsingleton_torSub (G := G) m k n hm hk
  rw [cycRed_eq, ← redMap_eq_zero_iff (B := ZMod (m * k)) m n x,
    ← map_zero (quotHom (G := G) m k n)]
  exact (quotHom_bijective (G := G) m k n).1.eq_iff

/-- **The dual of the cyclic reduction**: `φ ↦ φ ∘ red`, `Hⁿ(G, ℤ/m)^∨ → Hⁿ(G, ℤ/mk)^∨`.
Kind: definition. -/
def dualCyc (m k n : ℕ) :
    ((continuousCohomology n (ofDiscreteModule ℤ G (ZMod m))).toModuleCat →+ QZ) →+
      ((continuousCohomology n (ofDiscreteModule ℤ G (ZMod (m * k)))).toModuleCat →+ QZ) where
  toFun φ := φ.comp (cycRed m k n)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **T5b′, cyclic: the dual of the reduction is injective** when `H^{n+1}(G, ℤ/k) = 0`.
Kind: PROVED. -/
theorem dualCyc_injective [CompactSpace G] (m k n : ℕ) (hm : m ≠ 0)
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G (ZMod k))).toModuleCat] :
    Function.Injective (dualCyc (G := G) m k n) := by
  intro φ ψ h
  ext z
  obtain ⟨y, rfl⟩ := cycRed_surjective (G := G) m k n hm z
  exact DFunLike.congr_fun h y

/-- **T5b′, cyclic: the image of the dual of the reduction is the `m`-torsion** of
`Hⁿ(G, ℤ/mk)^∨`, when `H^{n+1}(G, ℤ/k) = H^{n+1}(G, ℤ/m) = 0`. Kind: PROVED. -/
theorem dualCyc_mem_range [CompactSpace G] (m k n : ℕ) (hm : m ≠ 0) (hk : k ≠ 0)
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G (ZMod k))).toModuleCat]
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G (ZMod m))).toModuleCat]
    (ψ : (continuousCohomology n (ofDiscreteModule ℤ G (ZMod (m * k)))).toModuleCat →+ QZ) :
    (∃ φ, dualCyc (G := G) m k n φ = ψ) ↔ m • ψ = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩
    ext x
    change m • φ (cycRed m k n x) = 0
    rw [← map_nsmul, ← map_nsmul, (cycRed_eq_zero_iff m k n hm hk (m • x)).mpr ⟨x, rfl⟩,
      map_zero]
  · intro h
    have hs := cycRed_surjective (G := G) m k n hm
    have hker : (cycRed (G := G) m k n).ker ≤ ψ.ker := by
      intro x hx
      obtain ⟨y, rfl⟩ := (cycRed_eq_zero_iff m k n hm hk x).mp hx
      change ψ (m • y) = 0
      rw [map_nsmul]
      exact DFunLike.congr_fun h y
    refine ⟨(cycRed m k n).liftOfRightInverse (Function.surjInv hs)
      (Function.rightInverse_surjInv hs) ⟨ψ, hker⟩, ?_⟩
    ext x
    exact (cycRed m k n).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs) _ x

/-! ### `P = {2}` -/

/-- **T5a at `P = {2}`: `Hⁿ(G, ℤ/2^(a)·2^(c)) → Hⁿ(G, ℤ/2^a)` is surjective** when
`H^{n+1}(G, ℤ/2^j) = 0` for all `j`. Kind: PROVED. -/
theorem two_cycRed_surjective [CompactSpace G] (a c n : ℕ)
    (hcd : ∀ j : ℕ,
      Subsingleton (continuousCohomology (n + 1)
        (ofDiscreteModule ℤ G (ZMod (2 ^ j)))).toModuleCat) :
    Function.Surjective (cycRed (G := G) (2 ^ a) (2 ^ c) n) :=
  have := hcd c
  cycRed_surjective _ _ n (pow_ne_zero a two_ne_zero)

/-- **T5a at `P = {2}`: the kernel is `2^a • Hⁿ(G, ℤ/2^a·2^c)`** when `H^{n+1}(G, ℤ/2^j) = 0`
for all `j`. Kind: PROVED. -/
theorem two_cycRed_eq_zero_iff [CompactSpace G] (a c n : ℕ)
    (hcd : ∀ j : ℕ,
      Subsingleton (continuousCohomology (n + 1)
        (ofDiscreteModule ℤ G (ZMod (2 ^ j)))).toModuleCat)
    (x : (continuousCohomology n (ofDiscreteModule ℤ G (ZMod (2 ^ a * 2 ^ c)))).toModuleCat) :
    cycRed (G := G) (2 ^ a) (2 ^ c) n x = 0 ↔ ∃ y, x = 2 ^ a • y :=
  have := hcd c
  have := hcd a
  cycRed_eq_zero_iff _ _ n (pow_ne_zero a two_ne_zero) (pow_ne_zero c two_ne_zero) x

/-- **T5b′ at `P = {2}`: the dual of the reduction is injective.** Kind: PROVED. -/
theorem two_dualCyc_injective [CompactSpace G] (a c n : ℕ)
    (hcd : ∀ j : ℕ,
      Subsingleton (continuousCohomology (n + 1)
        (ofDiscreteModule ℤ G (ZMod (2 ^ j)))).toModuleCat) :
    Function.Injective (dualCyc (G := G) (2 ^ a) (2 ^ c) n) :=
  have := hcd c
  dualCyc_injective _ _ n (pow_ne_zero a two_ne_zero)

/-- **T5b′ at `P = {2}`: the image of the dual of the reduction is the `2^a`-torsion.**
Kind: PROVED. -/
theorem two_dualCyc_mem_range [CompactSpace G] (a c n : ℕ)
    (hcd : ∀ j : ℕ,
      Subsingleton (continuousCohomology (n + 1)
        (ofDiscreteModule ℤ G (ZMod (2 ^ j)))).toModuleCat)
    (ψ : (continuousCohomology n (ofDiscreteModule ℤ G (ZMod (2 ^ a * 2 ^ c)))).toModuleCat →+ QZ) :
    (∃ φ, dualCyc (G := G) (2 ^ a) (2 ^ c) n φ = ψ) ↔ 2 ^ a • ψ = 0 :=
  have := hcd c
  have := hcd a
  dualCyc_mem_range _ _ n (pow_ne_zero a two_ne_zero) (pow_ne_zero c two_ne_zero) ψ

end Cyclic

end ZInQ.Contrib.OneProof.Ms7Mx.T5

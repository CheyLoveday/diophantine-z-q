import ZInQKernel.Contrib.OneProof.RC.HCMV21.PrimeModelReach

/-! Teeth for `IsSeparableMor`: the representation of Silverman's "separable map"
(`VoightCandidates.lean`) can fail.

* `not_isSeparable_of_pow_mem`: a ring map out of a field of exponential characteristic `q`, into a
  domain, whose range contains every `q`-th power and which is not surjective is not separable (pure
  inseparability, then Mathlib's `IsPurelyInseparable.surjective_algebraMap_of_isSeparable`).
* `not_isSeparableMor_frobenius_affineLine`: the `k`-linear Frobenius `X ↦ X^q`
  of the affine line over a field of characteristic `q` is not `IsSeparableMor`.
* `not_isSeparableMor_primeFrobBC` (teeth (b)): the `q`-power Frobenius `primeFrobBC` of a
  one-dimensional `A_k` (`A` over `F_q`, `k = F_q^al`) is not `IsSeparableMor`; with
  `isNonconstant_primeFrobBC`, `r = 0` fails in `SilvermanII212PrimeModel` at an admissible
  `ψ`. Inputs: the factorization `Fr = primeFrobBC ≫ (id × Fr_k)` with `id × Fr_k` an
  isomorphism (`k` perfect), teeth (a) for the generic point, and
  `not_forall_exists_pow_eq_functionField` (a uniformizer of the DVR stalk at the origin
  has no `q`-th root in the function field).

Lean, ON THE SPOT (provenance (c)). The generic point of `Spec k[X]` is fixed by the
Frobenius (`expand` is injective); on fractions its stalk map is `a/s ↦ a(X^q)/s(X^q)`;
every `q`-th power `a^q/s^q` is `(a')(X^q)/(s')(X^q)` with `a'` the coefficientwise
`q`-th power of `a` (`Polynomial.map_frobenius_expand`), and `X` is not in the range
(degrees: `1 + q·deg h ≠ q·deg g`). -/

noncomputable section

namespace ZInQ.Manuscript.RC.HCMV21

open CategoryTheory AlgebraicGeometry Limits

set_option linter.style.haveILetI false

/-- A ring map out of a field, into a domain, whose range contains every `q`-th power
(`q` the exponential characteristic) and which is not surjective, is not separable. -/
theorem not_isSeparable_of_pow_mem {A K : Type*} [CommRing A] [CommRing K] [IsDomain K]
    (hA : IsField A) (q : ℕ) (hq : ExpChar A q) (g : A →+* K)
    (hpow : ∀ x : K, x ^ q ∈ g.range) (hs : ¬ Function.Surjective g) :
    ¬ (letI := g.toAlgebra; Algebra.IsSeparable A K) := by
  letI := g.toAlgebra
  letI : Field A := hA.toField
  intro hsep
  haveI : IsPurelyInseparable A K :=
    (isPurelyInseparable_iff_pow_mem A q).2 fun x => ⟨1, by rw [pow_one]; exact hpow x⟩
  exact hs (IsPurelyInseparable.surjective_algebraMap_of_isSeparable A K)

/-- The affine line over `k`, as a `k`-scheme. -/
def affineLine (k : Type) [Field k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))

instance isIntegral_affineLine (k : Type) [Field k] : IsIntegral (affineLine k).left :=
  inferInstanceAs (IsIntegral (Spec (CommRingCat.of (Polynomial k))))

/-- The `k`-linear Frobenius `X ↦ X^q` of the affine line. -/
def frobeniusAffineLine (q : ℕ) (k : Type) [Field k] : affineLine k ⟶ affineLine k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.expand k q).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (AlgHom.comp_algebraMap (Polynomial.expand k q)))

/-- Every `q`-th power of a polynomial is in the image of `expand`. -/
theorem pow_eq_expand {q : ℕ} [Fact q.Prime] {k : Type} [Field k] [CharP k q]
    (a : Polynomial k) :
    a ^ q = Polynomial.expand k q (a.map (frobenius k q)) := by
  rw [← Polynomial.map_expand, Polynomial.map_frobenius_expand]

/-- `X` is not `g(X^q) / h(X^q)`. -/
theorem X_mul_expand_ne {q : ℕ} (hq : q.Prime) {k : Type} [Field k] (g h : Polynomial k)
    (hh : h ≠ 0) : Polynomial.X * Polynomial.expand k q h ≠ Polynomial.expand k q g := by
  intro he
  have hq0 : 0 < q := hq.pos
  have hexp : Polynomial.expand k q h ≠ 0 := by
    intro h0
    exact hh (Polynomial.expand_injective hq0 (h0.trans (map_zero _).symm))
  have hd := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hexp, Polynomial.natDegree_X,
    Polynomial.natDegree_expand, Polynomial.natDegree_expand] at hd
  have hm := congrArg (· % q) hd
  simp only [Nat.add_mul_mod_self_right, Nat.mul_mod_left,
    Nat.mod_eq_of_lt hq.one_lt] at hm
  exact one_ne_zero hm

/-- **`IsSeparableMor` can fail.** The `k`-linear Frobenius `X ↦ X^q` of the affine line
over a field of characteristic `q` is not separable on function fields: the extension
`k(X) / k(X^q)` is purely inseparable. -/
theorem not_isSeparableMor_frobenius_affineLine {q : ℕ} [Fact q.Prime] {k : Type} [Field k]
    [CharP k q] : ¬ IsSeparableMor (frobeniusAffineLine q k) := by
  have hq : q.Prime := Fact.out
  let R := CommRingCat.of (Polynomial k)
  let φ : Polynomial k →+* Polynomial k := (Polynomial.expand k q).toRingHom
  let η : PrimeSpectrum (Polynomial k) := genericPoint (affineLine k).left
  let b : PrimeSpectrum (Polynomial k) := PrimeSpectrum.comap φ η
  have hη : η = ⊥ := genericPoint_eq_bot_of_affine R
  have hpt : (frobeniusAffineLine q k).left.base (genericPoint (affineLine k).left) =
      genericPoint (affineLine k).left := by
    change PrimeSpectrum.comap φ η = η
    rw [hη]
    ext1
    exact Ideal.comap_bot_of_injective _ (Polynomial.expand_injective hq.pos)
  letI : Algebra (Polynomial k)
      ((affineLine k).left.presheaf.stalk (genericPoint (affineLine k).left)) :=
    StructureSheaf.stalkAlgebra (Polynomial k) η
  haveI : IsLocalization.AtPrime
      ((affineLine k).left.presheaf.stalk (genericPoint (affineLine k).left)) η.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (Polynomial k) η
  letI : Algebra (Polynomial k) ((affineLine k).left.presheaf.stalk
      ((frobeniusAffineLine q k).left.base (genericPoint (affineLine k).left))) :=
    StructureSheaf.stalkAlgebra (Polynomial k) b
  haveI : IsLocalization.AtPrime ((affineLine k).left.presheaf.stalk
      ((frobeniusAffineLine q k).left.base (genericPoint (affineLine k).left))) b.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (Polynomial k) b
  let tη : Polynomial k →+*
      (affineLine k).left.presheaf.stalk (genericPoint (affineLine k).left) := algebraMap _ _
  let tb : Polynomial k →+* (affineLine k).left.presheaf.stalk
      ((frobeniusAffineLine q k).left.base (genericPoint (affineLine k).left)) := algebraMap _ _
  set g := ((frobeniusAffineLine q k).left.stalkMap (genericPoint (affineLine k).left)).hom
    with hg
  -- the stalk map on `toStalk` (Mathlib's `stalkMap_toStalk`)
  have hsq : ∀ a : Polynomial k, g (tb a) = tη (Polynomial.expand k q a) := fun a =>
    stalkMap_toStalk_apply (CommRingCat.ofHom φ) η a
  have hne : ∀ (p : PrimeSpectrum (Polynomial k)) (s : Polynomial k), s ∉ p.asIdeal → s ≠ 0 :=
    fun p s hs h0 => hs (h0 ▸ p.asIdeal.zero_mem)
  have hinj : Function.Injective tη :=
    IsLocalization.injective (M := η.asIdeal.primeCompl) _
      (fun s hs => mem_nonZeroDivisors_of_ne_zero (hne η s hs))
  have hF : IsField ((affineLine k).left.presheaf.stalk
      ((frobeniusAffineLine q k).left.base (genericPoint (affineLine k).left))) := by
    rw [hpt]
    letI : Field ((affineLine k).left.presheaf.stalk (genericPoint (affineLine k).left)) :=
      inferInstanceAs (Field (affineLine k).left.functionField)
    exact Field.toIsField _
  haveI : ExpChar ((affineLine k).left.presheaf.stalk (genericPoint (affineLine k).left)) q :=
    expChar_of_injective_ringHom hinj q
  letI : Field ((affineLine k).left.presheaf.stalk
      ((frobeniusAffineLine q k).left.base (genericPoint (affineLine k).left))) := hF.toField
  have hexp : ExpChar ((affineLine k).left.presheaf.stalk
      ((frobeniusAffineLine q k).left.base (genericPoint (affineLine k).left))) q :=
    g.expChar g.injective q
  unfold IsSeparableMor
  refine not_isSeparable_of_pow_mem hF q hexp g ?_ ?_
  · intro x
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective η.asIdeal.primeCompl x
    have hs : (s : Polynomial k) ^ q ∉ η.asIdeal := fun h => s.2 (η.isPrime.mem_of_pow_mem _ h)
    have hu : IsUnit (tη ((s : Polynomial k) ^ q)) :=
      IsLocalization.map_units _ (⟨_, hs⟩ : η.asIdeal.primeCompl)
    have hb0 : tb ((s : Polynomial k).map (frobenius k q)) ≠ 0 := by
      intro h0
      apply hu.ne_zero
      rw [pow_eq_expand, ← hsq, h0, map_zero]
    refine ⟨tb (a.map (frobenius k q)) * (tb ((s : Polynomial k).map (frobenius k q)))⁻¹, ?_⟩
    apply hu.mul_right_cancel
    have h1 : IsLocalization.mk'
        ((affineLine k).left.presheaf.stalk (genericPoint (affineLine k).left)) a s *
        tη s = tη a :=
      IsLocalization.mk'_spec _ a s
    have e1 : IsLocalization.mk'
        ((affineLine k).left.presheaf.stalk (genericPoint (affineLine k).left)) a s ^ q *
        tη ((s : Polynomial k) ^ q) = tη (a ^ q) := by
      rw [map_pow, ← mul_pow, h1, map_pow]
    rw [e1, pow_eq_expand (s : Polynomial k), ← hsq, ← map_mul, mul_assoc,
      inv_mul_cancel₀ hb0, mul_one, hsq, ← pow_eq_expand]
  · rintro hsurj
    obtain ⟨y, hy⟩ := hsurj (tη Polynomial.X)
    obtain ⟨⟨g0, h⟩, rfl⟩ := IsLocalization.mk'_surjective b.asIdeal.primeCompl y
    have h1 : IsLocalization.mk' ((affineLine k).left.presheaf.stalk
        ((frobeniusAffineLine q k).left.base (genericPoint (affineLine k).left))) g0 h *
        tb h = tb g0 :=
      IsLocalization.mk'_spec _ g0 h
    have h2 := congrArg g h1
    rw [map_mul, hy, hsq, hsq, ← map_mul] at h2
    exact X_mul_expand_ne hq g0 h (hne b h h.2) (hinj h2)

/-! ## Teeth (b): `primeFrobBC` is not `IsSeparableMor` on a one-dimensional `A_k` -/

/-- The `q`-power Frobenius of a one-dimensional `A_k` is nonconstant: it is surjective,
and `A_k` has two distinct points. -/
theorem isNonconstant_primeFrobBC {q : ℕ} [Fact q.Prime] {k : Type} [Field k]
    [Algebra (ZMod q) k] (A : PkgI3.AbVar (ZMod q)) (hA : (A.baseChange k).dim = 1) :
    IsNonconstant (primeFrobBC q k A).hom := by
  obtain ⟨x, y, hxy⟩ := exists_ne_of_dim_eq_one hA
  have hs := (surjective_primeFrobBC k A).surj
  obtain ⟨x', rfl⟩ := hs x
  obtain ⟨y', rfl⟩ := hs y
  exact ⟨x', y', hxy⟩

/-- **Not every element of the function field of a one-dimensional abelian variety is a `q`-th power
(`q` prime; for `k` of characteristic `q`, the function field is not perfect).** The stalk at the origin
is a discrete valuation ring (dimension and embedding dimension one, `LF2.InfraSmoothDim.originPt_dims`),
integrally closed, with fraction field the function field; a `q`-th root (`q ≥ 2`) in the function field
of a uniformizer would lie in the stalk, and a uniformizer is not a `q`-th power there. -/
theorem not_forall_exists_pow_eq_functionField {k : Type} [Field k] {q : ℕ} (hq : q.Prime)
    (B : PkgI3.AbVar k) (hB : B.dim = 1) :
    haveI : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
    ¬ ∀ x : B.X.left.functionField, ∃ y, y ^ q = x := by
  haveI : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  haveI : IsLocallyNoetherian B.X.left := LocallyOfFiniteType.isLocallyNoetherian B.X.hom
  obtain ⟨hd, hsp⟩ := LF2.InfraSmoothDim.originPt_dims B
  rw [hB] at hd
  have hnf : ¬ IsField (B.X.left.presheaf.stalk (LF2.HodgeLattice.originPt B)) := by
    intro hF
    rw [ringKrullDim_eq_zero_of_isField hF] at hd
    exact absurd hd (by decide)
  rw [← hd] at hsp
  have hsp1 : (IsLocalRing.maximalIdeal
      (B.X.left.presheaf.stalk (LF2.HodgeLattice.originPt B))).spanFinrank = 1 := by
    exact_mod_cast hsp
  obtain ⟨⟨⟨π, hπ⟩⟩, -⟩ := (Submodule.spanFinrank_eq_one_iff _).mp hsp1
  have hP : (IsLocalRing.maximalIdeal
      (B.X.left.presheaf.stalk (LF2.HodgeLattice.originPt B))).IsPrincipal := ⟨⟨π, hπ⟩⟩
  haveI : IsDiscreteValuationRing (B.X.left.presheaf.stalk (LF2.HodgeLattice.originPt B)) :=
    ((IsDiscreteValuationRing.TFAE _ hnf).out 5 1).mp hP
  have hπ0 : π ≠ 0 := by
    rintro rfl
    apply hnf
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hπ]
    simp
  have hirr : Irreducible π :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π hπ0 hπ
  intro hall
  obtain ⟨y, hy⟩ := hall (algebraMap _ B.X.left.functionField π)
  have hint : IsIntegral (B.X.left.presheaf.stalk (LF2.HodgeLattice.originPt B)) (y ^ q) := by
    rw [hy]; exact isIntegral_algebraMap
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hq.pos hint
  have hzq : z ^ q = π :=
    IsFractionRing.injective _ B.X.left.functionField (by rw [map_pow, hz, hy])
  have hz1 : ¬ IsUnit z := fun hu => hirr.not_isUnit (hzq ▸ hu.pow q)
  have hsplit : π = z * z ^ (q - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hq.one_le, hzq]
  rcases hirr.isUnit_or_isUnit hsplit with h | h
  · exact hz1 h
  · exact hz1 ((isUnit_pow_iff (Nat.sub_ne_zero_of_lt hq.one_lt)).mp h)

/-- **Teeth (b).** The `q`-power Frobenius `primeFrobBC` of a one-dimensional `A_k`
(`A` over `F_q`, `k = F_q^al`) is not `IsSeparableMor`. Lean, ON THE SPOT
(provenance (c)); the mathematics is Silverman AEC Prop. II.2.11 (from memory,
UNVERIFIED). The absolute Frobenius `Fr` of `A_k` is `primeFrobBC ≫ (id × Fr_k)`, and
`id × Fr_k` is an isomorphism (`k` is perfect); `primeFrobBC` fixes the generic point
(teeth (a)), so its stalk map there has range `K^q` (`K = k(A_k)`): it contains every
`q`-th power, so the extension is purely inseparable, and it is not all of `K`, since `K`
is not perfect (`not_forall_exists_pow_eq_functionField`). -/
theorem not_isSeparableMor_primeFrobBC {q : ℕ} [Fact q.Prime] {k : Type} [Field k]
    [Algebra (ZMod q) k] [IsAlgClosure (ZMod q) k] (A : PkgI3.AbVar (ZMod q))
    (hA : (A.baseChange k).dim = 1) :
    haveI : IsIntegral (A.baseChange k).X.left :=
      GeometricallyIntegral.isIntegral_of_subsingleton (A.baseChange k).X.hom
    ¬ IsSeparableMor (primeFrobBC q k A).hom := by
  haveI : IsIntegral (A.baseChange k).X.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (A.baseChange k).X.hom
  have hq : q.Prime := Fact.out
  haveI := charP_of_isAlgClosure q k
  haveI := isAlgClosed_of_isAlgClosure q k
  have hpt : (primeFrobBC q k A).hom.left.base (genericPoint (A.baseChange k).X.left) =
      genericPoint (A.baseChange k).X.left :=
    base_genericPoint_of_isNonconstant hA _ (isNonconstant_primeFrobBC A hA)
  -- the Frobenius of `Spec k` and the factorization `Fr = primeFrobBC ≫ G`
  have hk0 : (q : k) = 0 := natCast_field k
  have hXq : (q : Γ((A.baseChange k).X.left, ⊤)) = 0 :=
    AbsFrobDef.natCast_of_hom q hk0 (A.baseChange k).X.hom
  have hbij : Function.Bijective (AbsFrobDef.powHom q k hk0) := bijective_frobenius k q
  haveI : IsIso (CommRingCat.ofHom (AbsFrobDef.powHom q k hk0)) :=
    (RingEquiv.ofBijective _ hbij).toCommRingCatIso.isIso_hom
  have hsK : Spec.map (CommRingCat.ofHom (AbsFrobDef.powHom q k hk0)) ≫
      ZInQ.Contrib.AbVarBC.sK (ZMod q) k = ZInQ.Contrib.AbVarBC.sK (ZMod q) k ≫ 𝟙 _ := by
    have h := AbsFrobDef.fr_naturality q (ZInQ.Contrib.AbVarBC.sK (ZMod q) k)
      (AbsFrobDef.natCast_Spec q (CommRingCat.of (ZMod q)) (ZMod.natCast_self q))
      (AbsFrobDef.natCast_Spec q (CommRingCat.of k) hk0)
    rw [AbsFrobDef.fr_Spec_zmod, AbsFrobDef.fr_Spec q _ hk0] at h
    exact h.symm
  let G : (A.baseChange k).X.left ⟶ (A.baseChange k).X.left :=
    pullback.map A.X.hom (ZInQ.Contrib.AbVarBC.sK (ZMod q) k) A.X.hom
      (ZInQ.Contrib.AbVarBC.sK (ZMod q) k) (𝟙 _)
      (Spec.map (CommRingCat.ofHom (AbsFrobDef.powHom q k hk0))) (𝟙 _)
      (by rw [Category.id_comp, Category.comp_id]) hsK.symm
  haveI : IsIso (Spec.map (CommRingCat.ofHom (AbsFrobDef.powHom q k hk0))) := inferInstance
  haveI : IsIso G := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have hFr : AbsFrobDef.fr q (A.baseChange k).X.left hXq = (primeFrobBC q k A).hom.left ≫ G := by
    apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, Category.comp_id, primeFrobBC_left_fst]
      exact (AbsFrobDef.fr_naturality q _ _ _).symm
    · have hw := Over.w (primeFrobBC q k A).hom
      erw [Category.assoc, pullback.lift_snd, ← Category.assoc, hw,
        ← AbsFrobDef.fr_Spec q (CommRingCat.of k) hk0]
      exact (AbsFrobDef.fr_naturality q _ _ _).symm
  -- the stalk maps
  have hkey : ∀ y : (A.baseChange k).X.left.presheaf.stalk (genericPoint (A.baseChange k).X.left),
      (AbsFrobDef.fr q (A.baseChange k).X.left hXq).stalkMap
        (genericPoint (A.baseChange k).X.left) y = y ^ q :=
    fun y => AbsFrobDef.frob_stalkMap q _ hXq _ y
  have hcomp := Scheme.Hom.stalkMap_congr_hom _ _ hFr (genericPoint (A.baseChange k).X.left)
  rw [Scheme.Hom.stalkMap_comp] at hcomp
  set c := ((A.baseChange k).X.left.presheaf.stalkCongr
    (.of_eq (hFr ▸ rfl : AbsFrobDef.fr q (A.baseChange k).X.left hXq
      (genericPoint (A.baseChange k).X.left) =
      ((primeFrobBC q k A).hom.left ≫ G) (genericPoint (A.baseChange k).X.left)))).hom
  have hc : Function.Bijective c := ConcreteCategory.bijective_of_isIso c
  have hGs : Function.Surjective (G.stalkMap ((primeFrobBC q k A).hom.left
      (genericPoint (A.baseChange k).X.left))) := by
    haveI := ((isIso_iff_isIso_stalkMap G).mp inferInstance).2
      ((primeFrobBC q k A).hom.left (genericPoint (A.baseChange k).X.left))
    exact (ConcreteCategory.bijective_of_isIso _).2
  have heq : ∀ y, (primeFrobBC q k A).hom.left.stalkMap (genericPoint (A.baseChange k).X.left)
      (G.stalkMap _ (c y)) = y ^ q := fun y => by
    have h1 := hkey y
    rw [hcomp] at h1
    exact h1
  -- field and exponential characteristic
  set K := (A.baseChange k).X.left.presheaf.stalk (genericPoint (A.baseChange k).X.left)
  letI : Field K := inferInstanceAs (Field (A.baseChange k).X.left.functionField)
  have hKq : (q : K) = 0 := by
    have := congrArg ((A.baseChange k).X.left.presheaf.germ ⊤ (genericPoint (A.baseChange k).X.left)
      trivial).hom hXq
    rwa [map_natCast, map_zero] at this
  haveI : CharP K q := (CharP.charP_iff_prime_eq_zero hq).2 hKq
  have hF : IsField ((A.baseChange k).X.left.presheaf.stalk
      ((primeFrobBC q k A).hom.left.base (genericPoint (A.baseChange k).X.left))) := by
    rw [hpt]; exact Field.toIsField K
  letI : Field ((A.baseChange k).X.left.presheaf.stalk
      ((primeFrobBC q k A).hom.left.base (genericPoint (A.baseChange k).X.left))) := hF.toField
  set g := ((primeFrobBC q k A).hom.left.stalkMap (genericPoint (A.baseChange k).X.left)).hom
  have hexp : ExpChar ((A.baseChange k).X.left.presheaf.stalk
      ((primeFrobBC q k A).hom.left.base (genericPoint (A.baseChange k).X.left))) q :=
    g.expChar g.injective q
  unfold IsSeparableMor
  refine not_isSeparable_of_pow_mem hF q hexp g (fun x => ⟨_, heq x⟩) ?_
  intro hsurj
  apply not_forall_exists_pow_eq_functionField hq (A.baseChange k) hA
  intro x
  obtain ⟨z, hz⟩ := hsurj x
  obtain ⟨w, rfl⟩ := hGs z
  obtain ⟨y, rfl⟩ := hc.2 w
  exact ⟨y, (heq y).symm.trans hz⟩

end ZInQ.Manuscript.RC.HCMV21

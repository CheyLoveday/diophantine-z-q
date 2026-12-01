import ZInQKernel.Contrib.OneProof.Ms7Mx.R8.Defs
import ZInQKernel.Contrib.OneProof.Ms7Mx.R8.Classes
import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.PoitouTate

/-!
# The compact cone at a finite level, from the Poitou–Tate tail

At level `k`, with `M = ℤ/2^k(1)` and the trivial module `N = ℤ/2^k`, the Poitou–Tate tail in
degree two gives local maps `H²(G_v, M) → H⁰(G_v, N)^∨`. Evaluating at the class of the constant
cochain `1` identifies `H²(G_v, M)` with `ℤ/2^k` (`levelLocal_two_equiv`), and the exactness of
the tail together with `H³(G_S, M) = 0` shows that the inclusion of one local complex into the
compact cone is a quasi-isomorphism in degree three (`levelLocalToCompact_quasiIsoAt`).
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.R8

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.FibreDuality
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.CoefModules ZInQ.Contrib.RC53Assist.Finiteness

/-! ### Additive maps of `ℤ/n` -/

private theorem zmod_hom_apply {n : ℕ} [NeZero n] (φ : ZMod n →+ ZMod n) (y : ZMod n) :
    φ y = y * φ 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val y, ← nsmul_one]
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

private theorem bij_mul_flip {n : ℕ} [NeZero n] :
    Function.Bijective (fun m : ZMod n => (AddMonoidHom.mul.flip m : ZMod n →+ ZMod n)) := by
  refine ⟨fun m m' h => ?_, fun φ => ⟨φ 1, AddMonoidHom.ext fun y => ?_⟩⟩
  · have := DFunLike.congr_fun h 1
    simpa using this
  · change y * φ 1 = φ y
    rw [zmod_hom_apply φ y]

private theorem bij_mul {n : ℕ} [NeZero n] :
    Function.Bijective (fun y : ZMod n => (AddMonoidHom.mul y : ZMod n →+ ZMod n)) := by
  refine ⟨fun m m' h => ?_, fun φ => ⟨φ 1, AddMonoidHom.ext fun y => ?_⟩⟩
  · have := DFunLike.congr_fun h 1
    simpa using this
  · change φ 1 * y = φ y
    rw [zmod_hom_apply φ y, mul_comm]

private theorem equiv_aux {n : ℕ} (a c y m : ZMod n) (ha : a = 1) :
    a * y * (c * m) = c * (y * m) := by
  rw [ha, one_mul, mul_left_comm]

private theorem rcompat_aux {n : ℕ} (r : ℤ) (y m : ZMod n) : y * (r • m) = (r • y) * m := by
  rw [mul_smul_comm, smul_mul_assoc]

private theorem zmod_val_nsmul {n : ℕ} [NeZero n] (a : ZMod n) : a.val • (1 : ZMod n) = a := by
  rw [nsmul_one, ZMod.natCast_zmod_val]

/-! ### Degree zero with trivial coefficients -/

section DegreeZero

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : Type} [AddCommGroup P] [DistribMulAction G P] [TopologicalSpace P] [DiscreteTopology P]
  [ContinuousSMul G P]

/-- The complex of continuous cochains. -/
private noncomputable abbrev C0 (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Type) [AddCommGroup P] [DistribMulAction G P] [TopologicalSpace P] [DiscreteTopology P]
    [ContinuousSMul G P] : GCx ℤ :=
  natCx (contCochains ℤ G P)

private theorem d0_zero' (htriv : ∀ (g : G) (p : P), g • p = p)
    (x : (contCochains ℤ G P).X 0) : ((contCochains ℤ G P).d 0 (0 + 1)).hom x = 0 := by
  apply cochain_ext
  intro g
  obtain ⟨v, hv⟩ : ∃ v, ∀ a : Fin 0 → G, cochainFun (j := 0) x a = v :=
    ⟨_, fun a => congrArg _ (Subsingleton.elim a Fin.elim0)⟩
  rw [cochainFun_d, cochainFun_zero]
  simp [hv, htriv]

private theorem d0_zero (htriv : ∀ (g : G) (p : P), g • p = p) (x : (C0 G P).X 0) :
    (C0 G P).d 0 (0 + 1) rfl x = 0 :=
  (natCx_d (contCochains ℤ G P) 0 x).trans (d0_zero' htriv x)

private theorem cls0_eq_zero_iff (z : LinearMap.ker ((C0 G P).d 0 (0 + 1) rfl)) :
    gcxCls (C0 G P) 0 z = 0 ↔ z = 0 := by
  rw [gcxCls_eq_zero_iff]
  constructor
  · rintro ⟨w, hw⟩
    apply Subtype.ext
    rw [← hw]
    rfl
  · rintro rfl
    exact ⟨0, map_zero _⟩

private theorem bij0 : Function.Bijective (gcxCls (C0 G P) 0) := by
  refine ⟨fun a b h => ?_, gcxCls_surjective _ 0⟩
  rw [← sub_eq_zero, ← map_sub, cls0_eq_zero_iff] at h
  exact sub_eq_zero.mp h

private theorem cochainFun_nsmul (m : ℕ) {j : ℕ} (c : (contCochains ℤ G P).X j)
    (x : Fin j → G) : cochainFun (m • c) x = m • cochainFun c x := by
  induction m with
  | zero => rw [zero_nsmul, zero_nsmul, cochainFun_zero]
  | succ m ih => rw [succ_nsmul, succ_nsmul, cochainFun_add, ih]

/-- The value of a `0`-cochain. -/
private noncomputable def val0 (c : (C0 G P).X 0) : P :=
  cochainFun (j := 0) c Fin.elim0

private theorem val0_add (a b : (C0 G P).X 0) : val0 (a + b) = val0 a + val0 b :=
  cochainFun_add (j := 0) a b Fin.elim0

private theorem val0_nsmul (m : ℕ) (a : (C0 G P).X 0) : val0 (m • a) = m • val0 a :=
  cochainFun_nsmul m (j := 0) a Fin.elim0

private theorem eq_of_val0 (a b : (C0 G P).X 0) (h : val0 a = val0 b) : a = b :=
  cochain_ext (j := 0) fun x => (congrArg _ (Subsingleton.elim x Fin.elim0)).trans
    (h.trans (congrArg _ (Subsingleton.elim Fin.elim0 x)))

variable {n : ℕ} [NeZero n]

/-- The constant cochain with value the generator. -/
private noncomputable def oneCochain (ε : P ≃+ ZMod n) : (C0 G P).X 0 :=
  mkCochain (fun _ => ε.symm 1) continuous_const

omit [NeZero n] in
private theorem val0_one (ε : P ≃+ ZMod n) : val0 (oneCochain (G := G) ε) = ε.symm 1 :=
  congrFun (cochainFun_mkCochain _ _) _

/-- The class of the constant cochain with value the generator. -/
private noncomputable def one0 (htriv : ∀ (g : G) (p : P), g • p = p) (ε : P ≃+ ZMod n) :
    (C0 G P).toCC.homology 0 :=
  gcxCls (C0 G P) 0 ⟨oneCochain ε, d0_zero htriv _⟩

private theorem eq_nsmul_one0 (htriv : ∀ (g : G) (p : P), g • p = p) (ε : P ≃+ ZMod n)
    (y : (C0 G P).toCC.homology 0) : ∃ m : ℕ, y = m • one0 htriv ε := by
  obtain ⟨z, rfl⟩ := gcxCls_surjective _ 0 y
  refine ⟨(ε (val0 z.1)).val, ?_⟩
  rw [one0, ← map_nsmul]
  congr 1
  apply Subtype.ext
  refine eq_of_val0 _ _ ?_
  change val0 z.1 = val0 (_ • oneCochain ε)
  rw [val0_nsmul, val0_one, ← map_nsmul, nsmul_one, ZMod.natCast_zmod_val,
    AddEquiv.symm_apply_apply]

/-- An additive map on degree-zero cohomology vanishing on the generator vanishes. -/
private theorem hom_ext0 {A : Type} [AddCommGroup A] (htriv : ∀ (g : G) (p : P), g • p = p)
    (ε : P ≃+ ZMod n) (φ : (C0 G P).toCC.homology 0 →+ A) (h : φ (one0 htriv ε) = 0)
    (y : (C0 G P).toCC.homology 0) : φ y = 0 := by
  obtain ⟨m, rfl⟩ := eq_nsmul_one0 htriv ε y
  rw [map_nsmul, h, nsmul_zero]

/-- The value map on degree-zero cohomology. -/
private noncomputable def ev0 (ε : P ≃+ ZMod n) : (C0 G P).toCC.homology 0 →+ ZMod n :=
  (AddMonoidHom.mk' (fun z : LinearMap.ker ((C0 G P).d 0 (0 + 1) rfl) => ε (val0 z.1))
      (fun a b => by
        change ε (val0 (a.1 + b.1)) = _
        rw [val0_add, map_add])).comp
    (LinearEquiv.ofBijective (gcxCls (C0 G P) 0) bij0).symm.toLinearMap.toAddMonoidHom

omit [NeZero n] in
private theorem ev0_one0 (htriv : ∀ (g : G) (p : P), g • p = p) (ε : P ≃+ ZMod n) :
    ev0 ε (one0 htriv ε) = 1 := by
  have h : (LinearEquiv.ofBijective (gcxCls (C0 G P) 0) bij0).symm (one0 htriv ε) =
      ⟨oneCochain ε, d0_zero htriv _⟩ :=
    LinearEquiv.ofBijective_symm_apply_apply _ _
  change ε (val0 ((LinearEquiv.ofBijective (gcxCls (C0 G P) 0) bij0).symm
    (one0 htriv ε)).1) = 1
  rw [h]
  change ε (val0 (oneCochain ε)) = 1
  rw [val0_one, AddEquiv.apply_symm_apply]

end DegreeZero

/-! ### The trivial coefficients `ℤ/2^k` -/

/-- The trivial module `ℤ/2^k`. -/
private noncomputable abbrev NN (K : Type) [Field K] (S : Set (HeightOneSpectrum (𝓞 K)))
    (k : ℕ) : Type :=
  CharMod (ZMod (2 ^ k)) (1 : GKS K S →* (ZMod (2 ^ k))ˣ)

private theorem htrivS {K : Type} [Field K] {S : Set (HeightOneSpectrum (𝓞 K))} (k : ℕ)
    (g : GKS K S) (p : NN K S k) : g • p = p :=
  one_mul (show ZMod (2 ^ k) from p)

private theorem htrivL {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    (k : ℕ) (v : Places K S) (g : Gloc K v.1) (p : ResMod (locMap K S v.1) (NN K S k)) :
    g • p = p :=
  htrivS k (locMap K S v.1 g) p

private noncomputable def εS (K : Type) [Field K] (S : Set (HeightOneSpectrum (𝓞 K)))
    (k : ℕ) : NN K S k ≃+ ZMod (2 ^ k) :=
  { Equiv.refl (ZMod (2 ^ k)) with map_add' := fun _ _ => rfl }

private noncomputable def εL (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (k : ℕ) (v : Places K S) :
    ResMod (locMap K S v.1) (NN K S k) ≃+ ZMod (2 ^ k) :=
  { Equiv.refl (ZMod (2 ^ k)) with map_add' := fun _ _ => rfl }

/-- The generator of `H⁰(G_S, ℤ/2^k)`. -/
private noncomputable abbrev oneS (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (k : ℕ) :=
  one0 (G := GKS K S) (P := NN K S k) (htrivS k) (εS K S k)

/-- The generator of `H⁰(G_v, ℤ/2^k)`. -/
private noncomputable abbrev oneL (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (k : ℕ) (v : Places K S) :=
  one0 (G := Gloc K v.1) (P := ResMod (locMap K S v.1) (NN K S k)) (htrivL k v) (εL K S k v)

private theorem res_oneS {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (k : ℕ) (v : Places K S) :
    (HomologicalComplex.homologyMap (GHom.toCC (natHom (resCochains (k := ℤ)
      (M := NN K S k) (locMap K S v.1)))) 0).hom (oneS K S k) = oneL K S k v := by
  rw [oneS, one0, homologyMap_gcxCls]
  unfold oneL one0
  congr 1

/-- Restriction of a degree-zero class, in terms of the local generator. -/
private theorem cls_res_eq {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (k : ℕ) (u : Places K S)
    (z : LinearMap.ker ((C0 (GKS K S) (NN K S k)).d 0 (0 + 1) rfl)) :
    gcxCls _ 0 (gcxKerMap (natHom (resCochains (k := ℤ) (M := NN K S k) (locMap K S u.1))) 0 z) =
      ((εS K S k) (val0 (G := GKS K S) z.1)).val • oneL K S k u := by
  rw [oneL, one0, ← map_nsmul]
  congr 1
  apply Subtype.ext
  have h1 : val0 (G := Gloc K u.1) (P := ResMod (locMap K S u.1) (NN K S k))
      (((εS K S k) (val0 (G := GKS K S) z.1)).val • oneCochain (εL K S k u)) =
      val0 (G := GKS K S) z.1 := by
    rw [val0_nsmul, val0_one]
    exact zmod_val_nsmul (n := 2 ^ k) _
  have h2 : val0 (G := Gloc K u.1) (P := ResMod (locMap K S u.1) (NN K S k))
      ((natHom (resCochains (k := ℤ) (M := NN K S k) (locMap K S u.1))).f 0 0 rfl z.1) =
      val0 (G := GKS K S) z.1 :=
    (contCochainsMap_apply _ _ _ _ 0 z.1 Fin.elim0).trans
      (congrArg (cochainFun (j := 0) (z.1 : (contCochains ℤ (GKS K S) (NN K S k)).X 0))
        (Subsingleton.elim _ Fin.elim0))
  exact eq_of_val0 _ _ (h2.trans h1.symm)

/-! ### The level data -/

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  [HasTwoPowerRoots K S]

/-- The Poitou–Tate tail at level `k`, for `M = ℤ/2^k(1)` and `N = ℤ/2^k`. -/
private theorem pt_level (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (hK : IsTotallyComplex K) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (k : ℕ) :
    ∃ lam : ∀ v : Places K S,
        (levelLocalCx K S k v).toCC.homology 2 →+
          (ZInQ.Contrib.OneProof.Ms7Mx.E6.contH ℤ (Gloc K v.1)
            (ResMod (locMap K S v.1) (NN K S k)) 0 →+ ZMod (2 ^ k)),
      (∀ v, Function.Bijective (lam v)) ∧
      (∀ c : ∀ v : Places K S, (levelLocalCx K S k v).toCC.homology 2,
        (∃ z : ZInQ.Contrib.OneProof.Ms7Mx.E6.contH ℤ (GKS K S)
            (FiniteCyclotomicLine K S k) 2, ∀ v,
            (HomologicalComplex.homologyMap (GHom.toCC (natHom (resCochains (k := ℤ)
              (M := FiniteCyclotomicLine K S k) (locMap K S v.1)))) 2).hom z = c v) ↔
          ∀ y : ZInQ.Contrib.OneProof.Ms7Mx.E6.contH ℤ (GKS K S) (NN K S k) 0,
            ∑ᶠ v, lam v (c v) ((HomologicalComplex.homologyMap (GHom.toCC (natHom
              (resCochains (k := ℤ) (M := NN K S k) (locMap K S v.1)))) 0).hom y) = 0) := by
  obtain ⟨lam, h1, -, h3, -⟩ := hPT K hK S hS h2 k ℤ (FiniteCyclotomicLine K S k) (NN K S k)
    (FiniteCyclotomicLine K S k) inferInstance inferInstance (CharMod.equiv _ _).toAddEquiv
    (fun g a => by
      rw [toZModPow_cyc2 k (HasTwoPowerRoots.roots k) g]
      rfl)
    ((AddMonoidHom.mul : ZMod (2 ^ k) →+ ZMod (2 ^ k) →+ ZMod (2 ^ k)).flip)
    (fun g m y => equiv_aux (n := 2 ^ k) ((1 : GKS K S →* (ZMod (2 ^ k))ˣ) g) _ y m
      (by rw [MonoidHom.one_apply, Units.val_one]))
    (fun r m y => rcompat_aux (n := 2 ^ k) r y m)
    bij_mul_flip bij_mul
  exact ⟨lam, h1, h3⟩

/-- The local maps evaluated at the generator. -/
private theorem lam_eval_bijective {k : ℕ} {v : Places K S}
    (lam : (levelLocalCx K S k v).toCC.homology 2 →+
          (ZInQ.Contrib.OneProof.Ms7Mx.E6.contH ℤ (Gloc K v.1)
            (ResMod (locMap K S v.1) (NN K S k)) 0 →+ ZMod (2 ^ k)))
    (hlam : Function.Bijective lam) : Function.Bijective (lam.flip (oneL K S k v)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => hlam.1 ?_, fun t => ?_⟩
  · rw [map_zero]
    refine AddMonoidHom.ext fun y => ?_
    obtain ⟨m, rfl⟩ := eq_nsmul_one0 (htrivL k v) (εL K S k v) y
    rw [map_nsmul, AddMonoidHom.zero_apply]
    change m • lam c (oneL K S k v) = 0
    rw [show lam c (oneL K S k v) = 0 from hc, nsmul_zero]
  · obtain ⟨c, hc⟩ := hlam.2 ((AddMonoidHom.mulLeft t).comp (ev0 (εL K S k v)))
    refine ⟨c, ?_⟩
    change lam c (oneL K S k v) = t
    rw [hc, AddMonoidHom.comp_apply, ev0_one0, AddMonoidHom.coe_mulLeft, mul_one]

/-- Pairing with all of `H⁰(G_S, ℤ/2^k)` reduces to pairing with the generator. -/
private theorem pair_all {k : ℕ} [Fintype (Places K S)]
    (lam : ∀ v : Places K S, (levelLocalCx K S k v).toCC.homology 2 →+
      (ZInQ.Contrib.OneProof.Ms7Mx.E6.contH ℤ (Gloc K v.1)
        (ResMod (locMap K S v.1) (NN K S k)) 0 →+ ZMod (2 ^ k)))
    (c : ∀ u : Places K S, (levelLocalCx K S k u).toCC.homology 2)
    (hc : ∑ u, lam u (c u) (oneL K S k u) = 0)
    (y : ZInQ.Contrib.OneProof.Ms7Mx.E6.contH ℤ (GKS K S) (NN K S k) 0) :
    ∑ᶠ u, lam u (c u) ((HomologicalComplex.homologyMap (GHom.toCC (natHom
      (resCochains (k := ℤ) (M := NN K S k) (locMap K S u.1)))) 0).hom y) = 0 := by
  obtain ⟨z, hz⟩ := gcxCls_surjective (C0 (GKS K S) (NN K S k)) 0 y
  have hterm : ∀ u, lam u (c u) ((HomologicalComplex.homologyMap (GHom.toCC (natHom
      (resCochains (k := ℤ) (M := NN K S k) (locMap K S u.1)))) 0).hom y) =
      ((εS K S k) (val0 (G := GKS K S) z.1)).val • lam u (c u) (oneL K S k u) := by
    intro u
    rw [← hz, homologyMap_gcxCls, cls_res_eq, map_nsmul]
  rw [finsum_congr hterm, finsum_eq_sum_of_fintype, ← Finset.smul_sum, hc, smul_zero]

open scoped Classical in
private theorem inj_part (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (hK : IsTotallyComplex K) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (k : ℕ) (v : Places K S) :
    ∀ z : (shiftDown (levelLocalCx K S k v)).X 3,
      (shiftDown (levelLocalCx K S k v)).d 3 4 rfl z = 0 →
      ∀ y : (levelCompactTarget K S k).X 2,
        (levelCompactTarget K S k).d 2 3 rfl y = (levelLocalToCompact K S k v).f 3 3 rfl z →
        ∃ x : (shiftDown (levelLocalCx K S k v)).X 2,
          (shiftDown (levelLocalCx K S k v)).d 2 3 rfl x = z := by
    have : Fintype (Places K S) := hS.fintype
    obtain ⟨lam, hbij, hexact⟩ := pt_level hPT hK hS h2 k
    have hlv := fun u => lam_eval_bijective (lam u) (hbij u)
    have hres := fun u => res_oneS (K := K) (S := S) k u
    intro (z : (levelLocalCx K S k v).X 2) hz
      (y : (globalCx ℤ (GKS K S) (FiniteCyclotomicLine K S k)).X 2 ×
        (∀ u : Places K S, (levelLocalCx K S k u).X 1)) hy
    have hz' : (levelLocalCx K S k v).d 2 (2 + 1) rfl z = 0 := neg_eq_zero.mp hz
    obtain ⟨y1, y2⟩ := y
    have hy' := hy.trans (levelLocalToCompact_three K S k v z)
    have h1 : (globalCx ℤ (GKS K S) (FiniteCyclotomicLine K S k)).d 2 (2 + 1) rfl y1 = 0 :=
      congrArg Prod.fst hy'
    have h2' : ∀ u, (natHom (resCochains (k := ℤ) (M := FiniteCyclotomicLine K S k)
        (locMap K S u.1))).f 2 2 rfl y1 - (levelLocalCx K S k u).d 1 2 rfl (y2 u) =
        (Pi.single v z : ∀ u, (levelLocalCx K S k u).X 2) u :=
      fun u => congrFun (congrArg Prod.snd hy') u
    have hclaim : ∀ u, (HomologicalComplex.homologyMap (GHom.toCC (natHom (resCochains
        (k := ℤ) (M := FiniteCyclotomicLine K S k) (locMap K S u.1)))) 2).hom
        (gcxCls _ 2 ⟨y1, h1⟩) = (Pi.single v (gcxCls (levelLocalCx K S k v) 2 ⟨z, hz'⟩) :
          ∀ u : Places K S, (levelLocalCx K S k u).toCC.homology 2) u := by
      intro u
      rw [homologyMap_gcxCls]
      by_cases hu : u = v
      · subst hu
        rw [Pi.single_eq_same, gcxCls_eq_iff]
        refine ⟨y2 u, ?_⟩
        have h := h2' u
        rw [Pi.single_eq_same] at h
        rw [gcxKerMap_coe]
        change _ = _ - z
        rw [← h]
        exact (sub_sub_cancel _ _).symm
      · rw [Pi.single_eq_of_ne hu, gcxCls_eq_zero_iff]
        refine ⟨y2 u, ?_⟩
        have h := h2' u
        rw [Pi.single_eq_of_ne hu] at h
        rw [gcxKerMap_coe]
        exact (sub_eq_zero.mp h).symm
    have hsum := (hexact _).1 ⟨_, hclaim⟩ (oneS K S k)
    simp only [hres] at hsum
    rw [finsum_eq_single _ v (fun u hu => by
      rw [Pi.single_eq_of_ne hu]
      exact DFunLike.congr_fun (map_zero (lam u)) _), Pi.single_eq_same] at hsum
    have hX : gcxCls (levelLocalCx K S k v) 2 ⟨z, hz'⟩ = 0 :=
      (hlv v).1 (hsum.trans (map_zero _).symm)
    obtain ⟨x, hx⟩ := (gcxCls_eq_zero_iff _ 2 _).1 hX
    refine ⟨-x, ?_⟩
    change -((levelLocalCx K S k v).d 1 2 rfl (-x)) = z
    rw [map_neg, neg_neg]
    exact hx
open scoped Classical in
private theorem surj_part (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex K) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (k : ℕ) (v : Places K S) :
    ∀ w : (levelCompactTarget K S k).X 3, (levelCompactTarget K S k).d 3 4 rfl w = 0 →
      ∃ z : (shiftDown (levelLocalCx K S k v)).X 3,
        (shiftDown (levelLocalCx K S k v)).d 3 4 rfl z = 0 ∧
        ∃ y : (levelCompactTarget K S k).X 2,
          (levelLocalToCompact K S k v).f 3 3 rfl z - w =
            (levelCompactTarget K S k).d 2 3 rfl y := by
    have : Fintype (Places K S) := hS.fintype
    obtain ⟨lam, hbij, hexact⟩ := pt_level hPT hK hS h2 k
    have hlv := fun u => lam_eval_bijective (lam u) (hbij u)
    intro (w : (globalCx ℤ (GKS K S) (FiniteCyclotomicLine K S k)).X 3 ×
        (∀ u : Places K S, (levelLocalCx K S k u).X 2)) hw
    obtain ⟨a, b⟩ := w
    have ha : (globalCx ℤ (GKS K S) (FiniteCyclotomicLine K S k)).d 3 (3 + 1) rfl a = 0 :=
      congrArg Prod.fst hw
    have hb : ∀ u, (natHom (resCochains (k := ℤ) (M := FiniteCyclotomicLine K S k)
        (locMap K S u.1))).f (2 + 1) (2 + 1) rfl a -
        (levelLocalCx K S k u).d 2 (2 + 1) rfl (b u) = 0 :=
      fun u => congrFun (congrArg Prod.snd hw) u
    have := global_level_subsingleton hGD hK hS h2 k 3 (by norm_num)
    obtain ⟨(a' : (globalCx ℤ (GKS K S) (FiniteCyclotomicLine K S k)).X 2), ha'⟩ :=
      (gcxCls_eq_zero_iff _ 3 ⟨a, ha⟩).1 (Subsingleton.elim _ _)
    have ha'' : (globalCx ℤ (GKS K S) (FiniteCyclotomicLine K S k)).d 2 (2 + 1) rfl a' = a :=
      ha'
    have hc : ∀ u, b u - (natHom (resCochains (k := ℤ) (M := FiniteCyclotomicLine K S k)
        (locMap K S u.1))).f 2 2 rfl a' ∈
        LinearMap.ker ((levelLocalCx K S k u).d 2 (2 + 1) rfl) := by
      intro u
      rw [LinearMap.mem_ker, map_sub, ← (natHom (resCochains (k := ℤ)
        (M := FiniteCyclotomicLine K S k) (locMap K S u.1))).comm 2 (2 + 1) 2 (2 + 1)
        rfl rfl rfl rfl a', ha'']
      exact sub_eq_zero.mpr (sub_eq_zero.mp (hb u)).symm
    obtain ⟨X, hX⟩ := (hlv v).2 (∑ u, lam u (gcxCls (levelLocalCx K S k u) 2 ⟨_, hc u⟩)
      (oneL K S k u))
    obtain ⟨⟨x, hx⟩, rfl⟩ := gcxCls_surjective (levelLocalCx K S k v) 2 X
    have hx0 : (levelLocalCx K S k v).d 2 (2 + 1) rfl x = 0 := LinearMap.mem_ker.1 hx
    have hs : ∀ u, (Pi.single v x : ∀ u, (levelLocalCx K S k u).X 2) u ∈
        LinearMap.ker ((levelLocalCx K S k u).d 2 (2 + 1) rfl) := by
      intro u
      rw [LinearMap.mem_ker]
      by_cases hu : u = v
      · subst hu
        rw [Pi.single_eq_same]
        exact hx0
      · rw [Pi.single_eq_of_ne hu, map_zero]
    obtain ⟨cc, hcc⟩ : ∃ cc : ∀ u, (levelLocalCx K S k u).X 2, ∀ u, cc u = b u -
        (natHom (resCochains (k := ℤ) (M := FiniteCyclotomicLine K S k)
          (locMap K S u.1))).f 2 2 rfl a' - (Pi.single v x : ∀ u, (levelLocalCx K S k u).X 2) u :=
      ⟨_, fun _ => rfl⟩
    have hcoc : ∀ u, cc u ∈ LinearMap.ker ((levelLocalCx K S k u).d 2 (2 + 1) rfl) :=
      fun u => (hcc u).symm ▸ Submodule.sub_mem _ (hc u) (hs u)
    have hsplit : ∀ u, gcxCls (levelLocalCx K S k u) 2 ⟨cc u, hcoc u⟩ =
        gcxCls (levelLocalCx K S k u) 2 ⟨_, hc u⟩ - gcxCls (levelLocalCx K S k u) 2 ⟨_, hs u⟩ :=
      fun u => by
        rw [← map_sub]
        exact congrArg _ (Subtype.ext (hcc u))
    have hzero : ∀ u, u ≠ v →
        lam u (gcxCls (levelLocalCx K S k u) 2 ⟨_, hs u⟩) (oneL K S k u) = 0 := by
      intro u hu
      have h0 : (⟨_, hs u⟩ : LinearMap.ker ((levelLocalCx K S k u).d 2 (2 + 1) rfl)) = 0 :=
        Subtype.ext (show (Pi.single v x : ∀ u, (levelLocalCx K S k u).X 2) u = 0 by
          rw [Pi.single_eq_of_ne hu])
      rw [h0, map_zero]
      exact DFunLike.congr_fun (map_zero (lam u)) _
    have hone : lam v (gcxCls (levelLocalCx K S k v) 2 ⟨_, hs v⟩) (oneL K S k v) =
        lam v (gcxCls (levelLocalCx K S k v) 2 ⟨x, hx⟩) (oneL K S k v) := by
      have h0 : (⟨_, hs v⟩ : LinearMap.ker ((levelLocalCx K S k v).d 2 (2 + 1) rfl)) =
          ⟨x, hx⟩ := Subtype.ext (show (Pi.single v x : ∀ u, (levelLocalCx K S k u).X 2) v = x
            by rw [Pi.single_eq_same])
      rw [h0]
    have hsum0 : ∑ u, lam u (gcxCls (levelLocalCx K S k u) 2 ⟨cc u, hcoc u⟩)
        (oneL K S k u) = 0 := by
      simp only [hsplit, map_sub, AddMonoidHom.sub_apply, Finset.sum_sub_distrib]
      rw [Fintype.sum_eq_single v hzero, hone]
      exact sub_eq_zero.mpr hX.symm
    have hpair := pair_all lam (fun u => gcxCls (levelLocalCx K S k u) 2 ⟨cc u, hcoc u⟩) hsum0
    obtain ⟨Z, hZ⟩ := (hexact _).2 hpair
    obtain ⟨⟨ã, hã⟩, rfl⟩ := gcxCls_surjective _ 2 Z
    have he : ∀ u, ∃ e : (levelLocalCx K S k u).X 1,
        (levelLocalCx K S k u).d 1 2 rfl e = (natHom (resCochains (k := ℤ)
          (M := FiniteCyclotomicLine K S k) (locMap K S u.1))).f 2 2 rfl ã - cc u := by
      intro u
      have hZu := hZ u
      rw [homologyMap_gcxCls] at hZu
      obtain ⟨e, he⟩ := (gcxCls_eq_iff _ 2 _ _).1 hZu
      rw [gcxKerMap_coe] at he
      exact ⟨e, he⟩
    choose e he using he
    refine ⟨x, ?_, (-ã - a', fun u => -e u), ?_⟩
    · change -((levelLocalCx K S k v).d 2 (2 + 1) rfl x) = 0
      rw [hx0, neg_zero]
    · rw [levelLocalToCompact_three]
      refine Prod.ext ?_ (funext fun u => ?_)
      · change 0 - a = (globalCx ℤ (GKS K S) (FiniteCyclotomicLine K S k)).d 2 (2 + 1) rfl
          (-ã - a')
        rw [map_sub, map_neg, LinearMap.mem_ker.1 hã, ha'', neg_zero]
      · change (Pi.single v x : ∀ u, (levelLocalCx K S k u).X 2) u - b u =
          (natHom (resCochains (k := ℤ) (M := FiniteCyclotomicLine K S k)
            (locMap K S u.1))).f 2 2 rfl (-ã - a') - (levelLocalCx K S k u).d 1 2 rfl (-e u)
        rw [map_sub, map_neg, map_neg, he u, hcc u]
        abel

theorem levelLocalToCompact_quasiIsoAt (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex K) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (k : ℕ) (v : Places K S) :
    QuasiIsoAt (GHom.toCC (levelLocalToCompact K S k v)) 3 :=
  ZInQ.Manuscript.RC.Local.quasiIsoAt_toCC_of_elementwise _ 2 3 4 rfl rfl
    (inj_part hPT hK hS h2 k v) (surj_part hPT hGD hK hS h2 k v)

theorem levelLocal_two_equiv (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (hK : IsTotallyComplex K) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (k : ℕ) (v : Places K S) :
    Nonempty ((levelLocalCx K S k v).toCC.homology 2 ≃+ ZMod (2 ^ k)) := by
  obtain ⟨lam, hbij, -⟩ := pt_level hPT hK hS h2 k
  exact ⟨AddEquiv.ofBijective _ (lam_eval_bijective (lam v) (hbij v))⟩

end ZInQ.Contrib.OneProof.Ms7Mx.R8


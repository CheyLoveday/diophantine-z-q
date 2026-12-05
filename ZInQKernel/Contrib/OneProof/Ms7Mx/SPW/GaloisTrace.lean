import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.CohClass
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ConeTrace

/-!
# The cone trace input from Poitou–Tate data (S2, lane a1-T, Galois part)

Manuscript `diophantine_zq.tex`, the global trace on the compactly supported cochains
(tex 3750–3752, 3820–3831, 3980–3981); J. S. Milne, *Arithmetic Duality Theorems*, I.4.10(b), (c)
(the counted rows `PoitouTateH2Tail` and `MilneGlobalDimensionTwo`).

For the restriction `res_S : C(G_{K,S}, M) → ⊕_{v ∈ S} C(G_v, M)` over the places of `S`:

* `PTLam` (data): the output of the Poitou–Tate tail for `M` and a dual `N` (local maps `lam_v`,
  `R`-compatible, exact at `⊕_v H²(G_v, M)` and onto `H⁰(G_S, N)^∨`), together with an `R`-compatible
  bijection `Ψ : R ≅ H⁰(G_S, N)^∨`;
* `PTLam.coneTraceInput` (definition): with `H³(G_S, M) = 0` on cycles, the functional
  `x ↦ Ψ⁻¹(Σ_v lam_v([x_v]) ∘ res_v)` on the local degree-two cycles is a `ConeTraceInput` for
  `res_S` (its kernel is `res_S(Z²) + d(⊕_v C¹)`, and it takes the value `1`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.SelmerDuality ZInQ.Contrib.OneProof.Ms7Mx.E6

section Helpers

variable {R : Type} [CommRing R] (C : GCx R) (n : ℤ)

/-- Two cycles whose difference is a coboundary have the same class. PROVED. -/
theorem cls_eq_of_sub (x y : cyc C n) (u : C.X (n - 1)) (hu : C.d (n - 1) n (by omega) u = x.1 - y.1) :
    cls C n x = cls C n y := by
  rw [← sub_eq_zero, ← map_sub, cls_eq_zero_iff]
  exact ⟨u, hu⟩

end Helpers

section Galois

variable (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
  {ι : Type} (pr : ι → HeightOneSpectrum (𝓞 K))
  (R : Type) [CommRing R]
  (M : Type) [AddCommGroup M] [Module R M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) R M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (GKS K S) M]
  (N : Type) [AddCommGroup N] [Module R N] [DistribMulAction (GKS K S) N]
  [SMulCommClass (GKS K S) R N] [TopologicalSpace N] [DiscreteTopology N]
  [ContinuousSMul (GKS K S) N] (n : ℕ)

/-- The local sum `⊕_{v ∈ S} C(G_v, M)`. -/
abbrev locSumS : GCx R :=
  localSumCx R (GKS K S) (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M

/-- The restriction `res_S`. -/
abbrev resSS : GHom (globalCx R (GKS K S) M) (locSumS K S pr R M) :=
  resS R (GKS K S) (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M

/-- `res_v` on `H²(G_S, M)`. -/
abbrev resH2 (p : HeightOneSpectrum (𝓞 K)) :=
  (HomologicalComplex.homologyMap
    (GHom.toCC (natHom (resCochains (k := R) (M := M) (locMap K S p)))) 2).hom

/-- `res_v` on `H⁰(G_S, N)`. -/
abbrev resH0 (p : HeightOneSpectrum (𝓞 K)) :=
  (HomologicalComplex.homologyMap
    (GHom.toCC (natHom (resCochains (k := R) (M := N) (locMap K S p)))) 0).hom

/-- **Poitou–Tate data in degree two** (data): the conclusion of `PoitouTateH2Tail` for `M` and
`N`, and an `R`-compatible bijection `Ψ : R ≅ Hom(H⁰(G_S, N), ℤ/2ⁿ)`. -/
structure PTLam where
  /-- the local maps `lam_v : H²(G_v, M) → H⁰(G_v, N)^∨` -/
  lam : ∀ v : ι, contH R (Gloc K (pr v)) (ResMod (locMap K S (pr v)) M) 2 →+
    (contH R (Gloc K (pr v)) (ResMod (locMap K S (pr v)) N) 0 →+ ZMod (2 ^ n))
  /-- they are `R`-compatible -/
  hsmul : ∀ v (r : R) c y, lam v (r • c) y = lam v c (r • y)
  /-- exactness at `⊕_v H²(G_v, M)` -/
  hexact : ∀ c : ∀ v : ι, contH R (Gloc K (pr v)) (ResMod (locMap K S (pr v)) M) 2,
    (∃ z : contH R (GKS K S) M 2, ∀ v, resH2 K S R M (pr v) z = c v) ↔
      ∀ y : contH R (GKS K S) N 0, ∑ᶠ v, lam v (c v) (resH0 K S R N (pr v) y) = 0
  /-- surjectivity onto `H⁰(G_S, N)^∨` -/
  hsurj : ∀ φ : contH R (GKS K S) N 0 →+ ZMod (2 ^ n),
    ∃ c : ∀ v : ι, contH R (Gloc K (pr v)) (ResMod (locMap K S (pr v)) M) 2,
      ∀ y, ∑ᶠ v, lam v (c v) (resH0 K S R N (pr v) y) = φ y
  /-- the identification `R ≅ H⁰(G_S, N)^∨` -/
  Ψ : R →+ (contH R (GKS K S) N 0 →+ ZMod (2 ^ n))
  /-- it is bijective -/
  hΨ : Function.Bijective Ψ
  /-- it is `R`-compatible -/
  hΨsmul : ∀ (r a : R) y, Ψ (r * a) y = Ψ a (r • y)

variable {K S pr R M N n}

/-- The local cycles in degree two, at a place. -/
theorem locZ2_mem (x : locZ2 (locSumS K S pr R M)) (v : ι) :
    (show (localCx R (GKS K S) (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M v).X 2
      from x.1 v) ∈ cyc (localCx R (GKS K S) (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M v) 2 := by
  refine (cyc_iff _ 2 _).2 ?_
  have h : (locSumS K S pr R M).d (3 - 1) (4 - 1) (by norm_num) x.1 = 0 := x.2
  have h' := congrArg (fun F : (∀ w : ι, (localCx R (GKS K S)
    (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M w).X (4 - 1)) => F v) h
  exact h'

/-- The class at `v` of a local degree-two cycle. -/
def lcls (x : locZ2 (locSumS K S pr R M)) (v : ι) :
    contH R (Gloc K (pr v)) (ResMod (locMap K S (pr v)) M) 2 :=
  cls _ 2 ⟨_, locZ2_mem x v⟩

theorem lcls_add (x y : locZ2 (locSumS K S pr R M)) (v : ι) :
    lcls (x + y) v = lcls x v + lcls y v := by
  rw [lcls, lcls, lcls, ← map_add]
  rfl

theorem lcls_smul (r : R) (x : locZ2 (locSumS K S pr R M)) (v : ι) :
    lcls (r • x) v = r • lcls x v := by
  rw [lcls, lcls, ← map_smul]
  rfl

variable [Finite ι] (P : PTLam K S pr R M N n)

/-- `x ↦ Σ_v lam_v([x_v]) ∘ res_v`. -/
def PTLam.sig (x : locZ2 (locSumS K S pr R M)) : contH R (GKS K S) N 0 →+ ZMod (2 ^ n) where
  toFun y := ∑ᶠ v, P.lam v (lcls x v) (resH0 K S R N (pr v) y)
  map_zero' := by simp
  map_add' y y' := by
    simp only [map_add]
    exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

theorem PTLam.sig_apply (x : locZ2 (locSumS K S pr R M)) (y : contH R (GKS K S) N 0) :
    P.sig x y = ∑ᶠ v, P.lam v (lcls x v) (resH0 K S R N (pr v) y) :=
  rfl

theorem PTLam.sig_add (x x' : locZ2 (locSumS K S pr R M)) : P.sig (x + x') = P.sig x + P.sig x' := by
  ext y
  simp only [PTLam.sig_apply, AddMonoidHom.add_apply, lcls_add, map_add, AddMonoidHom.add_apply]
  exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

theorem PTLam.sig_smul (r : R) (x : locZ2 (locSumS K S pr R M)) (y : contH R (GKS K S) N 0) :
    P.sig (r • x) y = P.sig x (r • y) := by
  simp only [PTLam.sig_apply, lcls_smul, P.hsmul, map_smul]

/-- **The cokernel functional** `x ↦ Ψ⁻¹(Σ_v lam_v([x_v]) ∘ res_v)`. -/
def PTLam.phi : locZ2 (locSumS K S pr R M) →ₗ[R] R where
  toFun x := (Equiv.ofBijective P.Ψ P.hΨ).symm (P.sig x)
  map_add' x x' := by
    apply P.hΨ.1
    simp only [map_add, Equiv.ofBijective_apply_symm_apply, P.sig_add]
  map_smul' r x := by
    apply P.hΨ.1
    ext y
    simp only [Equiv.ofBijective_apply_symm_apply, RingHom.id_apply, smul_eq_mul, P.hΨsmul,
      P.sig_smul]

theorem PTLam.Ψ_phi (x : locZ2 (locSumS K S pr R M)) : P.Ψ (P.phi x) = P.sig x :=
  Equiv.ofBijective_apply_symm_apply P.Ψ P.hΨ (P.sig x)

omit [Finite ι] in
/-- The restriction of a global degree-two cycle is a local cycle. PROVED. -/
theorem res_mem (b : cyc (globalCx R (GKS K S) M) 2) (v : ι) :
    (show (localCx R (GKS K S) (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M v).X 2
      from (resSS K S pr R M).f 2 2 rfl b.1 v) ∈
      cyc (localCx R (GKS K S) (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M v) 2 := by
  refine (cyc_iff _ 2 _).2 ?_
  have hb : (globalCx R (GKS K S) M).d 2 3 rfl b.1 = 0 := (cyc_iff _ 2 _).1 b.2
  have h := (natHom (resCochains (k := R) (M := M) (locMap K S (pr v)))).comm 2 3 2 3 rfl rfl rfl rfl b.1
  rw [hb, map_zero] at h
  exact h.symm

omit [Finite ι] in
/-- **`res_v` on classes is the class of the restriction.** PROVED. -/
theorem resH2_cls (b : cyc (globalCx R (GKS K S) M) 2) (v : ι) :
    resH2 K S R M (pr v) (cls _ 2 b) = cls _ 2 ⟨_, res_mem b v⟩ :=
  cls_natural _ 2 (natHom (resCochains (k := R) (M := M) (locMap K S (pr v)))) b (res_mem b v)

/-- **The kernel of the cokernel functional** is `res_S(Z²) + d(⊕_v C¹)`. PROVED. -/
theorem PTLam.phi_eq_zero_iff (x : locZ2 (locSumS K S pr R M)) :
    P.phi x = 0 ↔ ∃ b : (globalCx R (GKS K S) M).X 2, (globalCx R (GKS K S) M).d 2 3 rfl b = 0 ∧
      ∃ y : (locSumS K S pr R M).X (2 - 1), (resSS K S pr R M).f 2 (3 - 1) (by norm_num) b -
        (locSumS K S pr R M).d (2 - 1) (3 - 1) (by norm_num) y = x.1 := by
  have h1 : P.phi x = 0 ↔ P.sig x = 0 := by
    rw [← P.Ψ_phi]
    constructor
    · intro h
      rw [h, map_zero]
    · intro h
      exact P.hΨ.1 (h.trans (map_zero P.Ψ).symm)
  rw [h1, DFunLike.ext_iff]
  simp only [AddMonoidHom.zero_apply, P.sig_apply]
  rw [← P.hexact (lcls x)]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨b, rfl⟩ := cls_surjective _ 2 z
    have hu : ∀ v : ι, ∃ u : (localCx R (GKS K S) (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M v).X (2 - 1),
        (localCx R (GKS K S) (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M v).d
          (2 - 1) 2 (by omega) u = (show (localCx R (GKS K S) (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M v).X 2 from x.1 v) - (resSS K S pr R M).f 2 2 rfl b.1 v := by
      intro v
      have h := hz v
      rw [resH2_cls, lcls] at h
      have h0 : cls (localCx R (GKS K S) (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M v) 2
          ((⟨_, locZ2_mem x v⟩ : cyc (localCx R (GKS K S) (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M v) 2) - ⟨_, res_mem b v⟩) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact h.symm
      exact (cls_eq_zero_iff _ 2 _).1 h0
    choose u hu using hu
    refine ⟨b.1, (cyc_iff _ 2 _).1 b.2, fun v => -u v, ?_⟩
    funext v
    show (resSS K S pr R M).f 2 2 rfl b.1 v -
      (localCx R (GKS K S) (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M v).d
        (2 - 1) 2 (by omega) (-u v) = x.1 v
    rw [map_neg, sub_neg_eq_add, hu v]
    exact add_sub_cancel _ _
  · rintro ⟨b, hb, Y, hY⟩
    refine ⟨cls _ 2 ⟨b, (cyc_iff _ 2 _).2 hb⟩, fun v => ?_⟩
    rw [resH2_cls, lcls]
    refine cls_eq_of_sub _ 2 _ _ (Y v) ?_
    have hv := congrArg (fun F : (∀ w : ι, (localCx R (GKS K S)
      (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M w).X (3 - 1)) => F v) hY
    show (localCx R (GKS K S) (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M v).d
        (2 - 1) 2 (by omega) (Y v) = (resSS K S pr R M).f 2 2 rfl b v -
          (show (localCx R (GKS K S) (fun w : ι => Gloc K (pr w)) (fun w => locMap K S (pr w)) M v).X 2 from x.1 v)
    rw [← hv]
    exact (sub_sub_cancel _ _).symm

/-- **The cokernel functional takes the value `1`.** PROVED. -/
theorem PTLam.exists_phi_eq_one : ∃ x : locZ2 (locSumS K S pr R M), P.phi x = 1 := by
  obtain ⟨c, hc⟩ := P.hsurj (P.Ψ 1)
  choose x hx using fun v => cls_surjective _ 2 (c v)
  have hX : (show (locSumS K S pr R M).X (3 - 1) from fun v => (x v).1) ∈ locZ2 (locSumS K S pr R M) := by
    refine LinearMap.mem_ker.2 ?_
    funext v
    exact (cyc_iff _ 2 _).1 (x v).2
  refine ⟨⟨_, hX⟩, P.hΨ.1 ?_⟩
  rw [P.Ψ_phi]
  ext y
  rw [P.sig_apply, ← hc y]
  congr 1
  funext v
  rw [← hx v]
  rfl

/-- **The cone trace input from Poitou–Tate data** (definition). -/
def PTLam.coneTraceInput
    (hE3 : ∀ a : (globalCx R (GKS K S) M).X 3, (globalCx R (GKS K S) M).d 3 4 rfl a = 0 →
      ∃ b : (globalCx R (GKS K S) M).X 2, (globalCx R (GKS K S) M).d 2 3 rfl b = a) :
    ConeTraceInput (resSS K S pr R M) where
  hE3 := hE3
  φ := P.phi
  hφ := P.phi_eq_zero_iff
  hφ1 := P.exists_phi_eq_one

end Galois

section Reindex

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {R : Type} [CommRing R]
  {M : Type} [AddCommGroup M] [Module R M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) R M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (GKS K S) M]
  {N : Type} [AddCommGroup N] [Module R N] [DistribMulAction (GKS K S) N]
  [SMulCommClass (GKS K S) R N] [TopologicalSpace N] [DiscreteTopology N]
  [ContinuousSMul (GKS K S) N] {n : ℕ} {ι : Type} {pr : ι → HeightOneSpectrum (𝓞 K)}

/-- **Poitou–Tate data reindexed along a bijection onto the places of `S`** (definition): the
places of a presentation (e.g. `Places K S₀ ⊕ (ι × Bool)` with `presPrime`) in bijection with the
places of `S`. -/
def PTLam.reindex (P : PTLam K S (fun v : Places K S => v.1) R M N n) (hmem : ∀ w, pr w ∈ S)
    (hb : Function.Bijective (fun w => (⟨pr w, hmem w⟩ : Places K S))) : PTLam K S pr R M N n :=
  let e : ι ≃ Places K S := Equiv.ofBijective _ hb
  have hsum : ∀ (c' : ∀ w : ι, contH R (Gloc K (pr w)) (ResMod (locMap K S (pr w)) M) 2) y,
      ∑ᶠ w, P.lam (e w) (c' w) (resH0 K S R N (pr w) y) =
        ∑ᶠ v, P.lam v (Equiv.piCongrLeft (fun v : Places K S =>
          contH R (Gloc K v.1) (ResMod (locMap K S v.1) M) 2) e c' v) (resH0 K S R N v.1 y) := by
    intro c' y
    rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    exact congrArg (fun t => P.lam (e w) t (resH0 K S R N (pr w) y))
      (Equiv.piCongrLeft_apply_apply (fun v : Places K S => contH R (Gloc K v.1) (ResMod (locMap K S v.1) M) 2) e c' w).symm
  { lam := fun w => P.lam (e w)
    hsmul := fun w => P.hsmul (e w)
    hexact := fun c' => by
      have h2 : (∀ y, ∑ᶠ w, P.lam (e w) (c' w) (resH0 K S R N (pr w) y) = 0) ↔
          (∀ y, ∑ᶠ v, P.lam v (Equiv.piCongrLeft (fun v : Places K S =>
            contH R (Gloc K v.1) (ResMod (locMap K S v.1) M) 2) e c' v)
              (resH0 K S R N v.1 y) = 0) := forall_congr' fun y => by rw [hsum]
      refine Iff.trans ?_ h2.symm
      refine Iff.trans ?_ (P.hexact _)
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨z, fun v => ?_⟩
        obtain ⟨w, rfl⟩ := e.surjective v
        exact (hz w).trans (Equiv.piCongrLeft_apply_apply (fun v : Places K S => contH R (Gloc K v.1) (ResMod (locMap K S v.1) M) 2) e c' w).symm
      · rintro ⟨z, hz⟩
        exact ⟨z, fun w => (hz (e w)).trans (Equiv.piCongrLeft_apply_apply (fun v : Places K S => contH R (Gloc K v.1) (ResMod (locMap K S v.1) M) 2) e c' w)⟩
    hsurj := fun φ => by
      obtain ⟨c, hc⟩ := P.hsurj φ
      refine ⟨fun w => c (e w), fun y => ?_⟩
      rw [← hc y, ← finsum_comp_equiv e]
      rfl
    Ψ := P.Ψ
    hΨ := P.hΨ
    hΨsmul := P.hΨsmul }

end Reindex

end ZInQ.Contrib.OneProof.Ms7Mx.SPW

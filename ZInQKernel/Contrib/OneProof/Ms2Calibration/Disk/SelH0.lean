import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.Arith

/-!
# Degree zero of a Selmer complex

Proposition `ex:arith-central-calibration` (`diophantine_zq.tex`, tex 4005–4008: "the local
degree-zero identifications").

For Selmer data `G --res--> L <--ι-- U` with all three complexes zero in negative degrees and a
local condition which is an isomorphism on degree-zero cocycles (`H⁰(U_v) ≅ H⁰(K_v, M)`, as for the
actual Kummer conditions), the degree-zero cohomology of the Selmer complex
`Cone(G ⊕ U → L)[−1]` has the order of `H⁰` of the global complex (`card_selH0_eq`). This is the
first step of `SelH0Invariants`. PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Disk

open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional

variable {R : Type} [CommRing R]

/-- In a `GCx` with subsingleton term in degree `n − 1`, `Hⁿ` has the order of the `n`-cocycles.
PROVED. -/
theorem card_homology_eq_card_ker (A : GCx R) (n : ℤ) (hsub : Subsingleton (A.X (n - 1))) :
    Nat.card ((A.toCC).homology n) = Nat.card (LinearMap.ker (A.d n (n + 1) rfl)) := by
  change Nat.card ((A.toCC.sc n).homology) = _
  rw [Nat.card_congr ((A.toCC.sc n).moduleCatHomologyIso).toLinearEquiv.toEquiv]
  have hr : LinearMap.range (A.toCC.sc n).moduleCatToCycles = ⊥ := by
    rw [LinearMap.range_eq_bot]
    have : Subsingleton ((A.toCC.sc n).X₁) := by
      change Subsingleton (A.X ((ComplexShape.up ℤ).prev n))
      rw [CochainComplex.prev]; exact hsub
    ext x
    rw [Subsingleton.elim x 0, map_zero]
    rfl
  change Nat.card (LinearMap.ker (A.toCC.sc n).g.hom ⧸
    LinearMap.range (A.toCC.sc n).moduleCatToCycles) = _
  rw [hr, Nat.card_congr (Submodule.quotEquivOfEqBot _ rfl).toEquiv]
  apply Nat.card_congr
  have hnext : (ComplexShape.up ℤ).next n = n + 1 := CochainComplex.next ℤ n
  have gen : ∀ (j : ℤ) (h : n + 1 = j) (y : A.X n), A.d n j h y = 0 ↔ A.d n (n + 1) rfl y = 0 := by
    intro j h y; subst h; rfl
  refine Equiv.subtypeEquivRight (fun x => ?_)
  change ((A.toCC).d n ((ComplexShape.up ℤ).next n)).hom x = 0 ↔ A.d n (n + 1) rfl x = 0
  rw [A.toCC_d_hom n _ (by rw [hnext]) x]
  exact gen _ _ x

/-- **`H⁰` of a Selmer complex is `H⁰` of the global complex** when all complexes vanish in
negative degrees and the local condition is bijective on degree-zero cocycles. PROVED. -/
theorem card_selH0_eq (D : SelData R)
    (hG : Subsingleton (D.G.X (0 - 1))) (hU : Subsingleton (D.U.X (0 - 1)))
    (hL : Subsingleton (D.L.X (0 - 1))) (hL' : Subsingleton (D.L.X (0 - 1 - 1)))
    (hinj : ∀ u : D.U.X 0, D.U.d 0 (0 + 1) rfl u = 0 → D.ι.f 0 (0 + 1 - 1) rfl u = 0 → u = 0)
    (hsurj : ∀ a : D.G.X 0, D.G.d 0 (0 + 1) rfl a = 0 →
      ∃ u : D.U.X 0, D.U.d 0 (0 + 1) rfl u = 0 ∧
        D.ι.f 0 (0 + 1 - 1) rfl u = D.res.f 0 (0 + 1 - 1) rfl a) :
    Nat.card ((selCx D).toCC.homology 0) = Nat.card (D.G.toCC.homology 0) := by
  have hS : Subsingleton ((selCx D).X (0 - 1)) := by
    change Subsingleton (D.G.X (0 - 1) × D.U.X (0 - 1) × D.L.X (0 - 1 - 1))
    infer_instance
  rw [card_homology_eq_card_ker _ 0 hS, card_homology_eq_card_ker _ 0 hG]
  apply Nat.card_congr
  -- the components of the Selmer differential in degree zero
  have hd : ∀ c : selT D 0, (selCx D).d 0 (0 + 1) rfl c =
      (D.G.d 0 (0 + 1) rfl c.1, D.U.d 0 (0 + 1) rfl c.2.1,
        D.res.f 0 (0 + 1 - 1) rfl c.1 - D.ι.f 0 (0 + 1 - 1) rfl c.2.1 -
          D.L.d (0 - 1) (0 + 1 - 1) (by omega) c.2.2) := fun c => rfl
  have key : ∀ c : selT D 0, (selCx D).d 0 (0 + 1) rfl c = 0 ↔
      (D.G.d 0 (0 + 1) rfl c.1 = 0 ∧ D.U.d 0 (0 + 1) rfl c.2.1 = 0 ∧
        D.res.f 0 (0 + 1 - 1) rfl c.1 - D.ι.f 0 (0 + 1 - 1) rfl c.2.1 -
          D.L.d (0 - 1) (0 + 1 - 1) (by omega) c.2.2 = 0) := by
    intro c
    rw [hd c]
    exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg (fun z => z.2.1) h,
      congrArg (fun z => z.2.2) h⟩, fun ⟨h1, h2, h3⟩ => Prod.ext h1 (Prod.ext h2 h3)⟩
  have hx0 : ∀ x : D.L.X (0 - 1), D.L.d (0 - 1) (0 + 1 - 1) (by omega) x = 0 := by
    intro x; rw [Subsingleton.elim x 0, map_zero]
  choose u hu1 hu2 using hsurj
  refine
    { toFun := fun c => ⟨c.1.1, ?_⟩
      invFun := fun a => ⟨(a.1, u a.1 a.2, 0), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact ((key c.1).1 c.2).1
  · refine (key (a.1, u a.1 a.2, 0)).2 ⟨a.2, hu1 _ _, ?_⟩
    have e : D.ι.f 0 (0 + 1 - 1) rfl (u a.1 a.2) = D.res.f 0 (0 + 1 - 1) rfl a.1 := hu2 _ _
    have e0 : D.L.d (0 - 1) (0 + 1 - 1) (by omega) (0 : D.L.X (0 - 1)) = 0 := map_zero _
    change D.res.f 0 (0 + 1 - 1) rfl a.1 - D.ι.f 0 (0 + 1 - 1) rfl (u a.1 a.2) -
      D.L.d (0 - 1) (0 + 1 - 1) _ 0 = 0
    rw [e0, sub_zero, e, sub_self]
  · intro c
    obtain ⟨⟨a, v, x⟩, hc⟩ := c
    obtain ⟨h1, h2, h3⟩ := (key (a, v, x)).1 hc
    rw [hx0, sub_zero, sub_eq_zero] at h3
    have hv : u a h1 = v := by
      rw [← sub_eq_zero]
      apply hinj
      · rw [map_sub, hu1, h2, sub_zero]
      · rw [map_sub, hu2, h3, sub_self]
    apply Subtype.ext
    change (a, u a h1, (0 : D.L.X (0 - 1))) = (a, v, x)
    rw [hv, Subsingleton.elim (0 : D.L.X (0 - 1)) x]
  · intro a
    rfl

/-- **`H⁰` of a Selmer complex is `H⁰` of the global complex** when all complexes vanish in
negative degrees and the local condition map is bijective in degree zero and injective in degree
one (a subcomplex equal to the full local complex in degree zero). PROVED. -/
theorem card_selH0_eq_of_bij (D : SelData R)
    (hG : Subsingleton (D.G.X (0 - 1))) (hU : Subsingleton (D.U.X (0 - 1)))
    (hL : Subsingleton (D.L.X (0 - 1))) (hL' : Subsingleton (D.L.X (0 - 1 - 1)))
    (hbij : Function.Bijective (D.ι.f 0 0 rfl)) (hinj1 : Function.Injective (D.ι.f 1 1 rfl)) :
    Nat.card ((selCx D).toCC.homology 0) = Nat.card (D.G.toCC.homology 0) := by
  refine card_selH0_eq D hG hU hL hL' (fun u _ hu => hbij.1 (hu.trans (map_zero _).symm))
    (fun a ha => ?_)
  obtain ⟨u, hu⟩ := hbij.2 (D.res.f 0 0 rfl a)
  refine ⟨u, ?_, hu⟩
  apply hinj1
  have e1 := D.ι.comm 0 (0 + 1) 0 1 rfl rfl rfl rfl u
  have e2 := D.res.comm 0 (0 + 1) 0 1 rfl rfl rfl rfl a
  rw [map_zero]
  change D.ι.f (0 + 1) 1 rfl (D.U.d 0 (0 + 1) rfl u) = 0
  rw [e1, hu, ← e2, ha, map_zero]

/-! ### The reduction of `SelH0Invariants` -/

section Reduction

open NumberField ZInQ.Contrib.RC53Assist.Calibration

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ}

/-- The genuine finite-level Kummer Selmer data of the address at precision `i`. -/
abbrev kumData (G : GenuineKummerData K E₀ hZ) (i : ℕ) : SelData (ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef i) :=
  centralKummerSelData G.W G.s G.hs G.hs0 G.hFull i

/-- **The hypotheses of `card_selH0_eq_of_bij` for the genuine Kummer Selmer data** (PROVED
below, `kummerDegZero`): the global, local-condition and local complexes vanish in negative degrees
(they are extensions by zero of `ℕ`-indexed complexes, and the Kummer condition has `Uⁿ = 0` for
`n < 0`), and the Kummer condition is bijective on degree-zero cocycles (its degree-zero term is
all of `C⁰(G_{K_v}, M_i)`). -/
def KummerDegZero (G : GenuineKummerData K E₀ hZ) (i : ℕ) : Prop :=
  Subsingleton ((kumData G i).G.X (0 - 1)) ∧ Subsingleton ((kumData G i).U.X (0 - 1)) ∧
    Subsingleton ((kumData G i).L.X (0 - 1)) ∧ Subsingleton ((kumData G i).L.X (0 - 1 - 1)) ∧
    Function.Bijective ((kumData G i).ι.f 0 0 rfl) ∧
    Function.Injective ((kumData G i).ι.f 1 1 rfl)

/-- **GLUE: the global invariants** `H⁰(G_{K,S}, (E[2^i] ⊗ A_i)(χ_h)) = E^{(h)}(K)[2^i] ⊗ A_i`, in
order form: `|H⁰(C^•_cont(G_{K,S}, M_i))| = |E^{(h)}(K)[2^i]|^i`. -/
def GlobalH0Count (G : GenuineKummerData K E₀ hZ) : Prop :=
  ∀ i : ℕ, Nat.card ((kumData G i).G.toCC.homology 0) = Nat.card (tors2 G i) ^ i

section DegZero

open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex IsDedekindDomain

/-- A product of maps bijective in degree `n` is bijective in degree `n`. PROVED. -/
theorem piMap_bij {k : Type} [CommRing k] {ι : Type} {A B : ι → GCx k}
    (f : ∀ v, GHom (A v) (B v)) (n : ℤ) (h : ∀ v, Function.Bijective ((f v).f n n rfl)) :
    Function.Bijective ((piMap f).f n n rfl) := by
  constructor
  · intro x y hxy
    funext v
    exact (h v).1 (congrFun hxy v)
  · intro y
    choose x hx using fun v => (h v).2 (y v)
    exact ⟨x, funext hx⟩

/-- A product of maps injective in degree `n` is injective in degree `n`. PROVED. -/
theorem piMap_inj {k : Type} [CommRing k] {ι : Type} {A B : ι → GCx k}
    (f : ∀ v, GHom (A v) (B v)) (n : ℤ) (h : ∀ v, Function.Injective ((f v).f n n rfl)) :
    Function.Injective ((piMap f).f n n rfl) := by
  intro x y hxy
  funext v
  exact (h v) (congrFun hxy v)

/-- A cocycle condition `[C⁰ → Z ⊔ B¹]` includes bijectively in degree zero and injectively in
degree one. PROVED. -/
theorem condAt_cocycle_bij {S : Set (HeightOneSpectrum (𝓞 K))} {k : Type} [CommRing k] {M : Type}
    [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M] [SMulCommClass (GKS K S) k M]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (GKS K S) M] {v : Places K S}
    (c : CondAt K S k M v)
    (Z : Submodule k (contCochain k (Gloc K v.1) (ResMod (locMap K S v.1) M) 1))
    (hZc : ∀ z ∈ Z, contD k (Gloc K v.1) (ResMod (locMap K S v.1) M) 1 z = 0)
    (h : c = ⟨cocycleCondition Z hZc, cocycleConditionι Z hZc⟩) :
    Function.Bijective (c.i.f 0 0 rfl) ∧ Function.Injective (c.i.f 1 1 rfl) := by
  subst h
  exact ⟨⟨cocycleConditionι_injective Z hZc 0, fun y => ⟨ofCondZero Z hZc y, rfl⟩⟩,
    cocycleConditionι_injective Z hZc 1⟩

/-- **The degree-zero hypotheses hold for the genuine Kummer Selmer data.** PROVED (the
complexes are extensions by zero; at every place of `S` the condition is the actual Kummer
cocycle condition, whose degree-zero term is all of `C⁰(G_{K_v}, M_i)`). -/
theorem kummerDegZero (G : GenuineKummerData K E₀ hZ) (i : ℕ) : KummerDegZero G i := by
  refine ⟨inferInstanceAs (Subsingleton PUnit), ?_,
    inferInstanceAs (Subsingleton (Places K G.S → PUnit)),
    inferInstanceAs (Subsingleton (Places K G.S → PUnit)), ?_, ?_⟩
  · refine @Pi.instSubsingleton _ _ (fun v => ?_)
    simp only [actualConditions, ofCondAt, urOutside]
    rw [dite_eq_left v.2, dite_eq_left v.2]
    exact inferInstanceAs (Subsingleton PUnit)
  · apply piMap_bij
    intro v
    refine (condAt_cocycle_bij ⟨_, _⟩ ?Z1 ?hZ1 ?h1).1
    case h1 =>
      simp only [actualConditions, ofCondAt, urOutside]
      rw [dite_eq_left v.2, dite_eq_left v.2]
      rfl
  · apply piMap_inj
    intro v
    refine (condAt_cocycle_bij ⟨_, _⟩ ?Z2 ?hZ2 ?h2).2
    case h2 =>
      simp only [actualConditions, ofCondAt, urOutside]
      rw [dite_eq_left v.2, dite_eq_left v.2]
      rfl

/-- `H⁰` of the continuous cochains is the invariants: `ker d⁰ ≅ M^G` (a `0`-cochain is its
value). PROVED. -/
theorem card_ker_contD_zero {k : Type} [CommRing k] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [ContinuousMul Γ] {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction Γ M]
    [SMulCommClass Γ k M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M]
    [ContinuousSMul Γ M] :
    Nat.card (LinearMap.ker (contD k Γ M 0)) = Nat.card (invariantsSub k Γ M) := by
  refine Nat.card_congr
    { toFun := fun c => ⟨cfun c.1 default, (contD_zero_eq_zero_iff c.1).1 c.2⟩
      invFun := fun t => ⟨constCochain t.1, (contD_zero_eq_zero_iff _).2 t.2⟩
      left_inv := fun c => Subtype.ext (eq_constCochain c.1).symm
      right_inv := fun t => rfl }

/-- **GLUE: the global invariants count** `|M_i^{G_{K,S}}| = |E^{(h)}(K)[2^i]|^i` for
`M_i = (E[2^i] ⊗ A_i)(χ_h)` (through the twist identification `E^{(h)}[2^i] ≅ E[2^i]` over `K_S`,
Galois descent of `K_S`-points, and `A_i ≅ (ℤ/2^i)^i`). -/
def InvariantsCount (G : GenuineKummerData K E₀ hZ) : Prop :=
  ∀ i : ℕ, Nat.card (invariantsSub (ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef i) (GKS K G.S)
    (MinS (subset_refl G.S) G.W i (centralChar i G.s G.hs G.hs0))) = Nat.card (tors2 G i) ^ i

/-- **`GlobalH0Count` from the invariants count.** PROVED. -/
theorem globalH0Count_of_invariants (G : GenuineKummerData K E₀ hZ) (h : InvariantsCount G) :
    GlobalH0Count G := by
  intro i
  rw [card_homology_eq_card_ker _ 0 (inferInstanceAs (Subsingleton PUnit)), ← h i]
  exact card_ker_contD_zero

end DegZero

/-- **`SelH0Invariants` from the global invariants alone.** PROVED. -/
theorem selH0Invariants_of_global (G : GenuineKummerData K E₀ hZ) (hC : GlobalH0Count G) :
    SelH0Invariants G := by
  intro i
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := kummerDegZero G i
  exact (card_selH0_eq_of_bij (kumData G i) h1 h2 h3 h4 h5 h6).trans (hC i)

/-- **`SelH0Invariants` from the invariants count alone.** PROVED. -/
theorem selH0Invariants_of_invariants (G : GenuineKummerData K E₀ hZ) (h : InvariantsCount G) :
    SelH0Invariants G :=
  selH0Invariants_of_global G (globalH0Count_of_invariants G h)

/-- **`SelH0Invariants` from the degree-zero hypotheses and the global invariants.** PROVED. -/
theorem selH0Invariants_of (G : GenuineKummerData K E₀ hZ) (hK : ∀ i, KummerDegZero G i)
    (hC : GlobalH0Count G) : SelH0Invariants G := by
  intro i
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hK i
  exact (card_selH0_eq_of_bij (kumData G i) h1 h2 h3 h4 h5 h6).trans (hC i)

end Reduction

end ZInQ.Contrib.OneProof.Ms2Calibration.Disk

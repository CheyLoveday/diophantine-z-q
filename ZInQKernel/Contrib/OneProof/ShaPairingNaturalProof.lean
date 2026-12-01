import ZInQKernel.Contrib.OneProof.GaloisCompactSelmer
import ZInQKernel.Contrib.OneProof.ExplicitShaPairing

/-! # Naturality of the Poitou–Tate pairing, from the explicit pairing

Let `D : GSData` with profinite `G`, `G_v`, and let `u : Y ⟶ X` be a morphism of finite
`G`-modules of `2`-power order, with dual `u^D : X′ → Y′`, `φ ↦ φ ∘ u` (`dualModMap`).

1. **Naturality of the explicit pairing** (`shaPairing_natural`): for `[y′] ∈ Ш¹(X′)` and
   `[x] ∈ Ш²(Y)`, `⟨[y′], u_*[x]⟩_X = ⟨u^D_*[y′], [x]⟩_Y`. On representatives the global
   `3`-cochains agree, `y′ ∪_X (u ∘ x) = (u^D ∘ y′) ∪_Y x`, because
   `ev_X(φ, u a) = φ(u a) = ev_Y(φ ∘ u, a)` and `u` is equivariant. Hence a cochain `z` with
   `d² z = y′ ∪ (u ∘ x)` serves for both sides, the local cochains `u^D(y′_v)` serve on the right
   when `y′_v` serve on the left, and the local brackets `y′_v ∪ (u ∘ x)_v − z_v` and
   `u^D(y′_v) ∪ x_v − z_v` coincide. Both values are then given by `shaPairing_apply` on the
   same data. No exchange of the two factors of the cup product occurs.
2. **The isomorphisms** `eOfPerfect : Ш²(A) ≃ Ш¹(A′)^∨` from the perfectness leaf
   `ShaPairingPerfect` (the flipped pairing is bijective), transported to `Ext` along
   `shaH1Equiv`, `shaH2Equiv`; and **`shaPairingNatural_of_perfect`**: these isomorphisms satisfy
   `ShaPairingNatural` along every tower, by 1 and the naturality of the comparison isomorphisms
   `ext1Equiv`, `ext2Equiv` (`ext1Equiv_extMap`, `ext2Equiv_extMap`).
3. **The concrete data** `gsDataS`: the local groups `Gal(ℚ̄_p/ℚ_p)` are compact, Hausdorff and
   totally disconnected (Krull topology), so is the finite subgroup `HrealS S` of the Hausdorff
   group `G_S`, and `μ_{2^∞}(K_S)` satisfies `MuTwoPrimary` outright.
4. **The rewired headline** `centralLength_ell_corankZero_perfect`: the central length input of
   the constituent `E_ℓ^{(h)}` at corank zero with `ShaPairingNatural` no longer a hypothesis.
-/

universe w

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.TopDegreeDescent TauCeti.ContCohomology Cup ExplicitSha Abelian

namespace GSData

variable (D : GSData)

/-! ### The global and local cochains agree -/

section Cochains

variable {X Y : DiscMod D.G} (hX : IsFinTwo X) (hY : IsFinTwo Y) (u : Y ⟶ X)

/-- `ev_Y(φ ∘ u, a) = ev_X(φ, u a)`. -/
lemma evPair_dualModMap (φ : DiscMod.tauV (dualTwo X hX.1 D.μ)) (a : DiscMod.tauV Y) :
    evPair Y D.μ hY.1 (DiscMod.tauMap (D.dualModMap hX.1 hY.1 u) φ) a =
      evPair X D.μ hX.1 φ (DiscMod.tauMap u a) := rfl

/-- The global `3`-cochains agree: `y′ ∪_X (u ∘ x) = (u^D ∘ y′) ∪_Y x`. -/
lemma cup12_dualModMap (y : D.G → DiscMod.tauV (dualTwo X hX.1 D.μ))
    (x : D.G × D.G → DiscMod.tauV Y) :
    cup12 (evPair X D.μ hX.1) y (fun q => DiscMod.tauMap u (x q)) =
      cup12 (evPair Y D.μ hY.1) (fun g => DiscMod.tauMap (D.dualModMap hX.1 hY.1 u) (y g)) x := by
  funext q
  change evPair X D.μ hX.1 (y q.1) (q.1 • DiscMod.tauMap u (x q.2)) =
    evPair Y D.μ hY.1 (DiscMod.tauMap (D.dualModMap hX.1 hY.1 u) (y q.1)) (q.1 • x q.2)
  refine (congrArg (evPair X D.μ hX.1 (y q.1))
    ((DiscMod.tauMap u).map_smul q.1 (x q.2))).symm.trans ?_
  rfl

variable {H : Type} [Group H] [TopologicalSpace H] (φ : H →ₜ* D.G)

/-- The dual map `φ ↦ φ ∘ u` on the modules pulled back along a local map `H → G`. -/
def dualRes : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo X hX.1 D.μ)) →+
    DiscMod.tauV ((pullbackDisc φ).obj (dualTwo Y hY.1 D.μ)) :=
  (DiscMod.tauMap (D.dualModMap hX.1 hY.1 u)).toAddMonoidHom

lemma dualRes_smul (h : H) (y : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo X hX.1 D.μ))) :
    D.dualRes hX hY u φ (h • y) = h • D.dualRes hX hY u φ y :=
  (DiscMod.tauMap (D.dualModMap hX.1 hY.1 u)).map_smul (φ h) y

/-- The dual map commutes with `d⁰`. -/
lemma d0_dualRes (y : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo X hX.1 D.μ))) :
    d0 H _ (D.dualRes hX hY u φ y) = fun h => D.dualRes hX hY u φ (d0 H _ y h) := by
  funext h
  rw [d0_apply, d0_apply, map_sub, dualRes_smul]

end Cochains

/-! ### Naturality of the explicit pairing -/

section Natural

variable [CompactSpace D.G] [T2Space D.G] [TotallyDisconnectedSpace D.G]
  [∀ v, CompactSpace (D.Gv v)] [∀ v, T2Space (D.Gv v)] [∀ v, TotallyDisconnectedSpace (D.Gv v)]
  {X Y : DiscMod D.G} (hX : IsFinTwo X) (hY : IsFinTwo Y) (u : Y ⟶ X)

/-- **Naturality of the explicit Poitou–Tate pairing** along `u : Y ⟶ X`: for `[y′] ∈ Ш¹(X′)`,
`[x] ∈ Ш²(Y)`, and the classes `a = u_*[x] ∈ Ш²(X)`, `b = u^D_*[y′] ∈ Ш¹(Y′)`,
`⟨[y′], a⟩_X = ⟨b, [x]⟩_Y`. -/
theorem shaPairing_natural (hH3 : D.H3RealInjective) (hPT : D.PoitouTate410b)
    (hμ : D.MuTwoPrimary) (y : D.ShaH1 (dualTwo X hX.1 D.μ)) (x : D.ShaH2 Y) (a : D.ShaH2 X)
    (ha : a.1 = DiscMod.H2Map u x.1) (b : D.ShaH1 (dualTwo Y hY.1 D.μ))
    (hb : b.1 = DiscMod.H1Map (D.dualModMap hX.1 hY.1 u) y.1) :
    D.shaPairing X hX hH3 hPT hμ y a = D.shaPairing Y hY hH3 hPT hμ b x := by
  obtain ⟨Y', hY'⟩ := y
  obtain ⟨Xc, hXc⟩ := x
  obtain ⟨c', rfl⟩ := QuotientAddGroup.mk_surjective Y'
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective Xc
  obtain ⟨a, ha'⟩ := a
  obtain ⟨b, hb'⟩ := b
  dsimp only at ha hb
  rw [DiscMod.H2Map, explicitCoeff2_mk] at ha
  rw [H1Map_mk] at hb
  subst ha
  subst hb
  obtain ⟨z, yv, yR, hadm⟩ :=
    D.exists_adm X hX hH3 hμ (D.shaZ1_of_mem c' hY') (D.shaZ2_of_mem _ ha').1
  have hadm' : D.Adm Y hY (cocMap (D.dualModMap hX.1 hY.1 u) c') c z
      (fun v => D.dualRes hX hY u (D.φv v) (yv v)) (D.dualRes hX hY u D.φR yR) := by
    refine ⟨hadm.1, hadm.2.1.trans (D.cup12_dualModMap hX hY u (c' : D.G → _) (c : D.G × D.G → _)),
      fun v => ?_, ?_⟩
    · rw [d0_dualRes, hadm.2.2.1 v]
      rfl
    · rw [d0_dualRes, hadm.2.2.2]
      rfl
  rw [D.shaPairing_apply X hX hH3 hPT hμ c' hY' _ ha' hadm,
    D.shaPairing_apply Y hY hH3 hPT hμ _ hb' c hXc hadm']
  rfl

end Natural

/-! ### Explicit `Ш` is preserved by the induced maps -/

section ShaMaps

variable [CompactSpace D.G] [T2Space D.G] [TotallyDisconnectedSpace D.G]
  [∀ v, CompactSpace (D.Gv v)] [∀ v, T2Space (D.Gv v)] [∀ v, TotallyDisconnectedSpace (D.Gv v)]
  {X Y : DiscMod D.G}

/-- `H¹(f)` preserves explicit `Ш¹` (through `ext1Equiv` and `shaMap`). -/
lemma H1Map_mem_ShaH1 (f : Y ⟶ X) {y : DiscMod.H1 Y} (hy : y ∈ D.ShaH1 Y) :
    DiscMod.H1Map f y ∈ D.ShaH1 X := by
  have h := ((D.shaMap 1 f (D.shaH1Equiv Y ⟨y, hy⟩)).2)
  rw [D.ext1_mem_Sha_iff, coe_shaMap, ext1Equiv_extMap] at h
  change DiscMod.H1Map f (ext1Equiv D.G Y ((ext1Equiv D.G Y).symm y)) ∈ _ at h
  rwa [AddEquiv.apply_symm_apply] at h

/-- `H²(f)` preserves explicit `Ш²` (through `ext2Equiv` and `shaMap`). -/
lemma H2Map_mem_ShaH2 (f : Y ⟶ X) {x : DiscMod.H2 Y} (hx : x ∈ D.ShaH2 Y) :
    DiscMod.H2Map f x ∈ D.ShaH2 X := by
  have h := ((D.shaMap 2 f (D.shaH2Equiv Y ⟨x, hx⟩)).2)
  rw [D.ext2_mem_Sha_iff, coe_shaMap, ext2Equiv_extMap] at h
  change DiscMod.H2Map f (ext2Equiv D.G Y ((ext2Equiv D.G Y).symm x)) ∈ _ at h
  rwa [AddEquiv.apply_symm_apply] at h

/-- The map `Ш¹(Y) → Ш¹(X)` on explicit `Ш` induced by `f : Y ⟶ X`. -/
def shaH1Map (f : Y ⟶ X) : D.ShaH1 Y →+ D.ShaH1 X :=
  ((DiscMod.H1Map f).comp (D.ShaH1 Y).subtype).codRestrict _ fun y => D.H1Map_mem_ShaH1 f y.2

/-- The map `Ш²(Y) → Ш²(X)` on explicit `Ш` induced by `f : Y ⟶ X`. -/
def shaH2Map (f : Y ⟶ X) : D.ShaH2 Y →+ D.ShaH2 X :=
  ((DiscMod.H2Map f).comp (D.ShaH2 Y).subtype).codRestrict _ fun x => D.H2Map_mem_ShaH2 f x.2

/-- **Naturality of the explicit pairing**, with the induced maps on explicit `Ш`:
`⟨y′, u_* x⟩_X = ⟨u^D_* y′, x⟩_Y`. -/
theorem shaPairing_shaMap (hX : IsFinTwo X) (hY : IsFinTwo Y) (u : Y ⟶ X)
    (hH3 : D.H3RealInjective) (hPT : D.PoitouTate410b) (hμ : D.MuTwoPrimary)
    (y : D.ShaH1 (dualTwo X hX.1 D.μ)) (x : D.ShaH2 Y) :
    D.shaPairing X hX hH3 hPT hμ y (D.shaH2Map u x) =
      D.shaPairing Y hY hH3 hPT hμ (D.shaH1Map (D.dualModMap hX.1 hY.1 u) y) x :=
  D.shaPairing_natural hX hY u hH3 hPT hμ y x _ rfl _ rfl

/-- `shaH2Equiv` carries `shaH2Map` to `shaMap`. -/
lemma shaH2Equiv_symm_shaMap (f : Y ⟶ X) (x : D.Sha 2 Y) :
    ((D.shaH2Equiv X).symm (D.shaMap 2 f x)).1 = DiscMod.H2Map f ((D.shaH2Equiv Y).symm x).1 :=
  ext2Equiv_extMap f x.1

/-- `shaH1Equiv` carries `shaH1Map` to `shaMap`. -/
lemma shaH1Equiv_symm_shaMap (f : Y ⟶ X) (y : D.Sha 1 Y) :
    ((D.shaH1Equiv X).symm (D.shaMap 1 f y)).1 = DiscMod.H1Map f ((D.shaH1Equiv Y).symm y).1 :=
  ext1Equiv_extMap f y.1

end ShaMaps

/-! ### The Poitou–Tate isomorphisms from the perfectness leaf -/

section Perfect

variable [CompactSpace D.G] [T2Space D.G] [TotallyDisconnectedSpace D.G]
  [∀ v, CompactSpace (D.Gv v)] [∀ v, T2Space (D.Gv v)] [∀ v, TotallyDisconnectedSpace (D.Gv v)]

/-- **The Poitou–Tate isomorphism** `Ш²(A) ≃ Ш¹(A′)^∨` in `Ext` form, from the perfectness leaf:
`x ↦ (y ↦ ⟨y, x⟩)`, the flipped explicit pairing (bijective by `ShaPairingPerfect`), transported
along `shaH2Equiv` and `shaH1Equiv`. -/
def eOfPerfect (hP : D.ShaPairingPerfect) (hH3 : D.H3RealInjective) (hPT : D.PoitouTate410b)
    (hμ : D.MuTwoPrimary) (A : DiscMod D.G) (hA : IsFinTwo A) :
    D.Sha 2 A ≃+ (D.Sha 1 (dualTwo A hA.1 D.μ) →+ Λ₂) :=
  (D.shaH2Equiv A).symm.trans ((AddEquiv.ofBijective (D.shaPairing A hA hH3 hPT hμ).flip
    (hP hH3 hPT hμ A hA).1).trans (AddEquiv.addMonoidHomCongrLeft (D.shaH1Equiv _)))

lemma eOfPerfect_apply (hP : D.ShaPairingPerfect) (hH3 : D.H3RealInjective)
    (hPT : D.PoitouTate410b) (hμ : D.MuTwoPrimary) (A : DiscMod D.G) (hA : IsFinTwo A)
    (x : D.Sha 2 A) (y : D.Sha 1 (dualTwo A hA.1 D.μ)) :
    D.eOfPerfect hP hH3 hPT hμ A hA x y =
      D.shaPairing A hA hH3 hPT hμ ((D.shaH1Equiv _).symm y) ((D.shaH2Equiv A).symm x) := rfl

/-- **`ShaPairingNatural` holds for the isomorphisms `eOfPerfect`**, along every tower: for
`x ∈ Ш²(A (n+1))` and `y ∈ Ш¹(A n ′)`, `⟨y, u_* x⟩ₙ = ⟨u^D_* y, x⟩ₙ₊₁` by
`shaPairing_natural`, the maps `u_*`, `u^D_*` corresponding to `shaMap` under the comparison
isomorphisms (`ext2Equiv_extMap`, `ext1Equiv_extMap`). -/
theorem shaPairingNatural_of_perfect (hP : D.ShaPairingPerfect) (hH3 : D.H3RealInjective)
    (hPT : D.PoitouTate410b) (hμ : D.MuTwoPrimary) (T : GSTower D) :
    D.ShaPairingNatural T.A T.hA T.u (fun n => D.eOfPerfect hP hH3 hPT hμ (T.A n) (T.hA n)) := by
  intro n x
  ext y
  rw [AddMonoidHom.comp_apply, eOfPerfect_apply, eOfPerfect_apply]
  exact D.shaPairing_natural (T.hA n) (T.hA (n + 1)) (T.u n) hH3 hPT hμ _ _ _
    (D.shaH2Equiv_symm_shaMap (T.u n) x) _ (D.shaH1Equiv_symm_shaMap _ y)

/-- The same data with other invariant maps `invv′`, `invR′`. -/
def withInv (invv' : ∀ v, Ext.{0} (trivialZDisc (D.Gv v)) ((pullbackDisc (D.φv v)).obj D.μ) 2 →+ Λ₂)
    (invR' : Ext.{0} (trivialZDisc D.GR) ((pullbackDisc D.φR).obj D.μ) 2 →+ Λ₂) : GSData :=
  { D with invv := invv', invR := invR' }

/-- **Natural Poitou–Tate isomorphisms for every choice of invariant maps.** The groups `Ш^q`,
the tower and the maps `shaMap`, `dualModMap` do not involve the invariant maps, so the
isomorphisms `eOfPerfect` of `D` satisfy `ShaPairingNatural` for `D.withInv invv′ invR′`. -/
theorem exists_shaPairingNatural_withInv (hP : D.ShaPairingPerfect) (hH3 : D.H3RealInjective)
    (hPT : D.PoitouTate410b) (hμ : D.MuTwoPrimary) (T : GSTower D)
    (invv' : ∀ v, Ext.{0} (trivialZDisc (D.Gv v)) ((pullbackDisc (D.φv v)).obj D.μ) 2 →+ Λ₂)
    (invR' : Ext.{0} (trivialZDisc D.GR) ((pullbackDisc D.φR).obj D.μ) 2 →+ Λ₂) :
    ∃ e : ∀ n, (D.withInv invv' invR').Sha 2 (T.A n) ≃+
      ((D.withInv invv' invR').Sha 1 (dualTwo (T.A n) (T.hA n).1 (D.withInv invv' invR').μ) →+ Λ₂),
      (D.withInv invv' invR').ShaPairingNatural T.A T.hA T.u e :=
  ⟨fun n => D.eOfPerfect hP hH3 hPT hμ (T.A n) (T.hA n), by
    intro n x
    ext y
    change D.Sha 2 (T.A (n + 1)) at x
    change D.Sha 1 (dualTwo (T.A n) (T.hA n).1 D.μ) at y
    change D.eOfPerfect hP hH3 hPT hμ (T.A n) (T.hA n) (D.shaMap 2 (T.u n) x) y =
      D.eOfPerfect hP hH3 hPT hμ (T.A (n + 1)) (T.hA (n + 1)) x
        (D.shaMap 1 (D.dualModMap (T.hA n).1 (T.hA (n + 1)).1 (T.u n)) y)
    exact congrFun (congrArg DFunLike.coe (D.shaPairingNatural_of_perfect hP hH3 hPT hμ T n x)) y⟩

end Perfect

end GSData

/-! ### The concrete data over `G_S` -/

section Concrete

variable (S : Finset ℕ)
  (invv : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)

/-- `Gal(ℚ̄_p/ℚ_p)` is compact (Krull topology of an algebraic extension). -/
theorem gvS_compactSpace (v : placesS S) : CompactSpace (GvS S v) := inferInstance

/-- `Gal(ℚ̄_p/ℚ_p)` is Hausdorff. -/
theorem gvS_t2Space (v : placesS S) : T2Space (GvS S v) := inferInstance

/-- `Gal(ℚ̄_p/ℚ_p)` is totally disconnected. -/
theorem gvS_totallyDisconnectedSpace (v : placesS S) : TotallyDisconnectedSpace (GvS S v) :=
  inferInstance

/-- The real decomposition group is compact (it is finite). -/
instance hrealS_compactSpace : CompactSpace (HrealS S) := Finite.compactSpace

/-- The real decomposition group is Hausdorff (a subgroup of the Hausdorff group `G_S`). -/
theorem hrealS_t2Space : T2Space (HrealS S) := inferInstance

/-- The real decomposition group is totally disconnected (it is discrete). -/
theorem hrealS_totallyDisconnectedSpace : TotallyDisconnectedSpace (HrealS S) := inferInstance

/-- `G_S`, as the group of `gsDataS`, is compact. -/
instance gsDataS_G_compactSpace : CompactSpace (gsDataS S invv invR).G := GS_compactSpace S

/-- `G_S`, as the group of `gsDataS`, is Hausdorff. -/
instance gsDataS_G_t2Space : T2Space (gsDataS S invv invR).G := GS_t2Space S

/-- `G_S`, as the group of `gsDataS`, is totally disconnected. -/
instance gsDataS_G_totallyDisconnectedSpace : TotallyDisconnectedSpace (gsDataS S invv invR).G :=
  GS_totallyDisconnectedSpace S

/-- The local groups of `gsDataS` are compact. -/
instance gsDataS_Gv_compactSpace (v : (gsDataS S invv invR).ι) :
    CompactSpace ((gsDataS S invv invR).Gv v) :=
  gvS_compactSpace S v

/-- The local groups of `gsDataS` are Hausdorff. -/
instance gsDataS_Gv_t2Space (v : (gsDataS S invv invR).ι) :
    T2Space ((gsDataS S invv invR).Gv v) :=
  gvS_t2Space S v

/-- The local groups of `gsDataS` are totally disconnected. -/
instance gsDataS_Gv_totallyDisconnectedSpace (v : (gsDataS S invv invR).ι) :
    TotallyDisconnectedSpace ((gsDataS S invv invR).Gv v) :=
  gvS_totallyDisconnectedSpace S v

/-- **`μ_{2^∞}(K_S)` is `2`-primary with finite `2^m`-torsion**: every element is a `2`-power
root of unity (definition of `twoPowUnits`), and the finiteness is `μS_fin`. -/
theorem gsDataS_muTwoPrimary : (gsDataS S invv invR).MuTwoPrimary := by
  refine ⟨fun x => ?_, μS_fin S⟩
  change Additive (twoPowUnits (KS S)) at x
  obtain ⟨k, hk⟩ := (mem_twoPowUnits _).1 (Additive.toMul x).2
  refine ⟨k, ?_⟩
  change Additive.ofMul (Additive.toMul x ^ (2 ^ k : ℕ)) =
    Additive.ofMul 1
  exact congrArg Additive.ofMul (Subtype.ext ((Subgroup.coe_pow _ _ _).trans hk))

/-- **Poitou–Tate isomorphisms satisfying `ShaPairingNatural`, for every choice of invariant
maps**, from the perfectness leaf at one choice `(invv₁, invR₁)`: the groups `Ш^q`, the tower and
the maps `shaMap`, `dualModMap` do not involve the invariant maps, so `eOfPerfect` at
`(invv₁, invR₁)` serves for every choice. The leaves `H3RealInjective` and `PoitouTate410b` are
printed for modules of order in `ℕ(S)`; they are taken here only for `S ∋ 2` (`_h2`). -/
theorem exists_shaPairingNatural (_h2 : 2 ∈ S) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (invv₁ : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR₁ : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (hP : (gsDataS S invv₁ invR₁).ShaPairingPerfect)
    (hH3 : (gsDataS S invv₁ invR₁).H3RealInjective)
    (hPT : (gsDataS S invv₁ invR₁).PoitouTate410b) :
    ∃ e : ∀ n, (gsDataS S invv invR).Sha 2 ((gsTowerS S E invv invR).A n) ≃+
      ((gsDataS S invv invR).Sha 1 (dualTwo ((gsTowerS S E invv invR).A n)
        ((gsTowerS S E invv invR).hA n).1 (gsDataS S invv invR).μ) →+ Λ₂),
      (gsDataS S invv invR).ShaPairingNatural (gsTowerS S E invv invR).A
        (gsTowerS S E invv invR).hA (gsTowerS S E invv invR).u e := by
  exact (gsDataS S invv₁ invR₁).exists_shaPairingNatural_withInv hP hH3 hPT
    (gsDataS_muTwoPrimary S invv₁ invR₁) (gsTowerS S E invv₁ invR₁) invv invR

end Concrete

/-! ### The rewired headline -/

section Headline

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.SelmerTwoPower
  WeierstrassCurve

variable {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) {h : ℤ} (hh : h ≠ 0) (U : Finset ℕ)
  (hU : ∀ p ∈ U, p.Prime) [(ellE ℓ h).IsElliptic]

include hℓ hh hU in
/-- **The central length input of the constituent `E_ℓ^{(h)}` at corank zero, with
`ShaPairingNatural` proved.** The statement of `centralLength_ell_corankZero` without the
isomorphisms `e`, without their naturality `he` and without `hM3`:

* `ShaPairingNatural` is no longer a hypothesis: the isomorphisms `e` are `eOfPerfect`, built from
  the perfectness leaf `ShaPairingPerfect` (NSW (8.6.7) with (8.6.8)) of the witness, and their
  naturality along the tower is proved (`shaPairingNatural_of_perfect`) from the naturality of the
  explicit cocycle pairing (`shaPairing_natural`);
* `MilneADT_I_3_3` at the places of `S` is derived from the printed Lemma 3.3 `hpr`
  (`milneADT_I_3_3_of_printed`);
* the literature leaf `H3RealInjective` (NSW (8.6.10)(ii), injectivity half) is assumed for the
  data `gsDataS (ellS N h U) _ _` (it does not involve the invariant maps); it, and
  `PoitouTate410b` of the joint hypothesis (used in the reciprocity law of the explicit pairing),
  are printed for finite modules of order in `ℕ(S)` and are asserted here only for
  `S = ellS N h U`, which contains `2` (`two_mem_ellS`);
* the joint invariant hypothesis `hN` gains the conjunct `ShaPairingPerfect`; `MuTwoPrimary` of
  `μ_{2^∞}(K_S)` is proved (`gsDataS_muTwoPrimary`).

The conclusion is that of `centralLength_ell_corankZero`. -/
theorem centralLength_ell_corankZero_perfect [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
    (ep : ∀ n, WeilPairingData (ellS N h U) (ellE ℓ h) n) (hLvl : WeilLevelCompat _ _ ep)
    (h1 : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohGS)
    (hloc : (gsDataS (ellS N h U) (invv₀ _) (invR₀ _)).FiniteCohLocal)
    (hH3 : ∀ invv invR, (gsDataS (ellS N h U) invv invR).H3RealInjective)
    (hcz : CorankZero (Ecurve ℓ) h)
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hTop : ∀ v : placesS (ellS N h U), TopDegreeVanishing (GvS _ v))
    (hLR : MilneADT_I_3_7_real)
    (hN : ∃ invv invR, (∀ v, (gsDataS (ellS N h U) invv invR).LocalDualityH2 v) ∧
      (gsDataS _ invv invR).PoitouTate410b ∧ (∀ v, (gsDataS _ invv invR).LocalDualityH1 v) ∧
      (gsDataS _ invv invR).LocalDualityH1R ∧ (gsDataS _ invv invR).PoitouTate410b_one ∧
      KummerSelfAnnihilatingPR _ (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) ep invv invR ∧
      (gsDataS _ invv invR).ShaPairingPerfect) :
    ∃ invv invR, ((∀ v, (gsDataS (ellS N h U) invv invR).LocalDualityH2 v) ∧
      (gsDataS _ invv invR).PoitouTate410b ∧ (∀ v, (gsDataS _ invv invR).LocalDualityH1 v) ∧
      (gsDataS _ invv invR).LocalDualityH1R ∧ (gsDataS _ invv invR).PoitouTate410b_one ∧
      KummerSelfAnnihilatingPR _ (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) ep invv invR) ∧
      ∃ (h1' : (gsDataS (ellS N h U) invv invR).FiniteCohGS)
        (hloc' : (gsDataS (ellS N h U) invv invR).FiniteCohLocal) (C : CentralLengthGalois),
      C.s = shaLen (Ecurve ℓ) h ∧
      C.i = flen (L₂ (ellS N h U) (ellE ℓ h) invv invR hloc' (two_mem_ellS hNp.ne_zero h U) ⧸
        J₂ (ellS N h U) (ellE ℓ h) invv invR hloc' h1' (two_mem_ellS hNp.ne_zero h U)) ∧
      (C.G : ℤ) = ∑ p ∈ ellS N h U, (appEBdLocalTorsLen (ellE ℓ h) p : ℤ) ∧
      C.g = Nat.log 2 (Nat.card (AddCommGroup.primaryComponent (ellE ℓ h).toAffine.Point 2)) ∧
      C.r₁ ≤ 2 ∧
      ∀ (v2u vfree e₂ v2exp : ℤ)
        (wedge : v2u = ((C.aₛ : ℤ) + 1 + vfree - C.m) + ((C.p₀ : ℤ) - C.lH2p))
        (expStar : v2exp = vfree + C.i + e₂),
        (C.toInput v2u vfree e₂ v2exp wedge expStar).s = shaLen (Ecurve ℓ) h := by
  obtain ⟨invv₁, invR₁, hLD, hPT, hLD1, hLD1R, hPT1, hSA, hP⟩ := hN
  choose e he using fun invv invR => exists_shaPairingNatural (ellS N h U) invv invR
    (two_mem_ellS hNp.ne_zero h U) (ellE ℓ h) invv₁ invR₁ hP (hH3 invv₁ invR₁) hPT
  exact centralLength_ell_corankZero hℓ hNp hh U hU hM
    (fun v => milneADT_I_3_3_of_printed v.1 (hpr ⟨v.1, v.2.2⟩)) ep hLvl h1 hloc e he hcz hpr hTop
    hLR ⟨invv₁, invR₁, hLD, hPT, hLD1, hLD1R, hPT1, hSA⟩

end Headline

/-! ### The compact Selmer constituent without the unused Weil compatibility -/

section CompactSelmer

open ZInQ.Manuscript.RC.Even WeierstrassCurve ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Contrib.GaloisPT.ShaBridge ZInQ.Contrib.CloudB3RC53 TauCeti

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (hM : MilneEC2Prop81C E S) (Wm : WeierstrassCurve ℤ)
  (hW : Wm.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
  (invv : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
  (h1 : (gsDataS S invv invR).FiniteCohGS) (hloc : (gsDataS S invv invR).FiniteCohLocal)
  (ep : ∀ n, WeilPairingData S E n)

include hM hW hgood in
/-- **The compact Selmer group is torsion at corank zero**, without the Weil compatibility
`WeilTowerCompat`: the statement and proof of `compactSelmerTorsion_of_corankZero`, whose
compatibility binder is unused (module docstring of the compact Selmer file: each component is a
Selmer class, a uniform multiplier from the finiteness of `Sel_{2^∞}(E/ℚ)`, and the kernel bound
from `H⁰`). -/
theorem compactSelmerTorsion_of_corankZero'
    (hSA : KummerSelfAnnihilating S E h2 ep invv invR)
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hLR : MilneADT_I_3_7_real)
    (hcz : Z2Corank (selmerTwoPower E) 0) :
    ∀ m, (resv S E invv invR hloc h1 (placeTwo S h2)).lim m ∈ K₂ S E invv invR hloc h2 →
      m ∈ Submodule.torsion ℤ_[2] ((gsTowerS S E invv invR).sysH 1 h1).L := by
  intro m hm
  let mn : ∀ n, Ext.{0} (trivialZDisc (GS S)) (towerA S E n) 1 := fun n =>
    (gsTowerS S E invv invR).ev h1 1 m n
  let y : ∀ n, DiscMod.H1 (towerA S E n) := fun n => ext1Equiv (GS S) (towerA S E n) (mn n)
  have hy : ∀ n, h1Ext (towerA S E n) (y n) = mn n := fun n =>
    (ext1Equiv_symm_apply (towerA S E n) (y n)).symm.trans
      ((ext1Equiv (GS S) (towerA S E n)).symm_apply_apply (mn n))
  -- Step 1: each component is a Selmer class.
  have hL3 : ∀ v : placesS S, MilneADT_I_3_3_odd v.1 := fun v =>
    odd_of_printed v.1 (hpr ⟨v.1, v.2.2⟩)
  have hsel : ∀ n, y n ∈ SelH1 S E h2 n := by
    intro n
    rw [mem_SelH1_iff, hy n]
    refine ⟨fun v => ?_, ?_⟩
    · by_cases hv : v = placeTwo S h2
      · subst hv
        exact (mem_K₂ S E invv invR hloc h2 _).mp hm n
      · exact comp_mem_kummer S E invv invR hloc h2 hM Wm hW hgood ep hSA hL3
          (((gsTowerS S E invv invR).locG h1 hloc (finiteCohReal_S S invv invR)).lim m) n v hv
    · exact compR_mem_kummer S E invv invR hloc h2 hM Wm hW hgood ep hSA (hLR)
        (((gsTowerS S E invv invR).locG h1 hloc (finiteCohReal_S S invv invR)).lim m) n
  have hgen : ∀ n, inflGQ S E n (y n) ∈ selmerAt E n := fun n =>
    (inflGQ_mem_selmerAt_iff S E Wm hW h2 hgood (fun p _ => hpr p) n (y n)).mpr (hsel n)
  -- Step 2: a uniform multiplier from the finiteness of `Sel_{2^∞}`.
  obtain ⟨hfin, -, -⟩ := natCard_selmerTwoPower_of_z2Corank_zero E hcz
  set c₁ := Nat.card (selmerTwoPower E) with hc₁
  have hc₁0 : c₁ ≠ 0 := Nat.card_pos.ne'
  have hker : ∀ n, explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))
      (torsionToTwoPower E n) continuous_of_discreteTopology (inflGQ S E n (c₁ • y n)) = 0 := by
    intro n
    rw [map_nsmul, map_nsmul]
    exact congrArg Subtype.val
      (card_nsmul_eq_zero' (G := selmerTwoPower E) (x := selmerAtToTwoPower E n ⟨_, hgen n⟩))
  -- Step 3: the kernel bound.
  obtain ⟨B, hB⟩ := H0_card_bound S invv invR E h2 fun v =>
    milneADT_I_3_3_of_printed v.1 (hpr ⟨v.1, v.2.2⟩)
  have hkill : ∀ n, (2 ^ B : ℕ) • (c₁ • mn n) = 0 := by
    intro n
    obtain ⟨k, hk⟩ := exists_torsionCoeffMono_eq_zero E _ (hker n)
    have h0 : DiscMod.H1Map (towerInclLe S E (Nat.le_add_left n k)) (c₁ • y n) = 0 := by
      apply inflGQ_injective S E hM Wm hW h2 hgood (k + n)
      rw [inflGQ_H1Map_towerInclLe E S (Nat.le_add_left n k)
        (pow_dvd_pow 2 (Nat.le_add_left n k)), hk, map_zero]
    have h0' : extMap (trivialZDisc (GS S)) 1 (towerInclLe S E (Nat.le_add_left n k))
        (c₁ • mn n) = 0 := by
      rw [← hy n, ← map_nsmul, ← h1Ext_naturality, h0, map_zero]
    have e : (towerIncl_S S E invv invR hM Wm hW h2 hgood).ι n k =
        towerInclLe S E (Nat.le_add_left n k) :=
      gsTowerS_upOf_towerI S E invv invR n (k + n) (Nat.le_add_left n k)
    refine (towerIncl_S S E invv invR hM Wm hW h2 hgood).two_pow_nsmul_eq_zero_of_extMap_ι h1 hB
      n k _ ?_
    rw [e]
    exact h0'
  -- Conclusion.
  have hcm : (2 ^ B * c₁) • m = 0 := by
    apply Subtype.ext
    funext n
    change (2 ^ B * c₁) • mn n = 0
    rw [mul_smul]
    exact hkill n
  have hc0 : ((2 ^ B * c₁ : ℕ) : ℤ_[2]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) hc₁0)
  rw [Submodule.mem_torsion_iff]
  refine ⟨⟨((2 ^ B * c₁ : ℕ) : ℤ_[2]), mem_nonZeroDivisors_of_ne_zero hc0⟩, ?_⟩
  change ((2 ^ B * c₁ : ℕ) : ℤ_[2]) • m = 0
  rw [Nat.cast_smul_eq_nsmul]
  exact hcm

end CompactSelmer

section CompactSelmerEll

open ZInQ.Manuscript.RC.Even WeierstrassCurve ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Contrib.GaloisPT.ShaBridge ZInQ.Contrib.CloudB3RC53 TauCeti

variable {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) {h : ℤ} (hh : h ≠ 0) (U : Finset ℕ)
  [(ellE ℓ h).IsElliptic]

include hℓ hh in
/-- **The compact Selmer group of the constituent is torsion at corank zero**, the statement of
`compactSelmerTorsion_ell_of_corankZero` without the unused binder `WeilTowerCompat`. -/
theorem compactSelmerTorsion_ell_of_corankZero'
    (hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
    (invv : ∀ v : placesS (ellS N h U),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (ellS N h U)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
    (h1 : (gsDataS (ellS N h U) invv invR).FiniteCohGS)
    (hloc : (gsDataS (ellS N h U) invv invR).FiniteCohLocal)
    (ep : ∀ n, WeilPairingData (ellS N h U) (ellE ℓ h) n)
    (hSA : KummerSelfAnnihilating (ellS N h U) (ellE ℓ h) (two_mem_ellS hNp.ne_zero h U) ep
      invv invR)
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hLR : MilneADT_I_3_7_real)
    (hcz : CorankZero (Ecurve ℓ) h) :
    ∀ m, (resv (ellS N h U) (ellE ℓ h) invv invR hloc h1
        (placeTwo _ (two_mem_ellS hNp.ne_zero h U))).lim m ∈
        K₂ (ellS N h U) (ellE ℓ h) invv invR hloc (two_mem_ellS hNp.ne_zero h U) →
      m ∈ Submodule.torsion ℤ_[2] ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysH 1 h1).L :=
  compactSelmerTorsion_of_corankZero' (ellS N h U) (ellE ℓ h) hM (ecurveTwistZ ℓ h)
    (ecurveTwistZ_map ℓ h) (two_mem_ellS hNp.ne_zero h U) (hgood_ell hℓ hNp hh U) invv invR h1 hloc
    ep hSA hpr hLR hcz

end CompactSelmerEll

end ZInQ.Contrib.GaloisPT

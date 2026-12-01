import ZInQKernel.Contrib.OneProof.K16InvLiftComplete

/-!
# K16 bad places: the Frobenius on `W = coker (F - 1 | T^N)` at the `T` level

Setting: `G` a topological group, `N ≤ G`, `F ∈ G`, `T` a `G`-module. The base tree's
`badCokerFrob` (on `M^N ⧸ (F - 1) M^N`) uses discreteness of the action (open stabilisers) to
turn the tame relation `F⁻¹ ψ(F)^q ∈ N ⊔ U` (every open `U`) into `ψ(F)^q • y = F • y` on
`N`-invariants. On a `2`-adic module `T` (e.g. a finite free `ℤ₂`-module with a continuous
action) stabilisers are only closed; the minimal replacement used here is

* `IsTwoAdicDiscrete G T`: every element is fixed modulo `2ᵏ T` by an open subgroup (for each
  `k`), and `T` is `2`-adically Hausdorff (`⋂ₖ 2ᵏ T = 0`).

It holds as soon as the levels `T/2ᵏ` are realised by discrete `G`-modules
(`isTwoAdicDiscrete_of_levels`, `isTwoAdicDiscrete_of_basis`), the situation of
`badLevelCohEquivOfBasis`.

* `modPwStab t k`: the subgroup of `g` with `g • t ≡ t (mod 2ᵏ T)`.
* **`smul_eq_tameT`**: under `IsTwoAdicDiscrete`, the tame relation gives `ψ(F)^q • y = F • y`
  for `y ∈ T^N`.
* **`badCokerFrobT`**: the map induced on `badCoker N F T` by a twisted-equivariant
  `FrT : T →+ T` (`FrT (ψ g • t) = g • FrT t`, `ψ N ≤ N`): `FrT ((F - 1) y) = (F^q - 1) FrT y`
  and `F^q - 1 = (F - 1)(1 + F + ⋯ + F^{q-1})`.
* **`badCokerFrobZ2`**: the same as a `ℤ₂`-linear map on `invNSub N T ⧸ frobRangeSub N F T` for
  `ℤ₂`-linear `FrT`; `badCokerZ2Equiv_frobT` matches the two.
* `badCokerMap_frobT`: reduction along an equivariant `red : T →+ M` (`M` discrete) carries
  `badCokerFrobT` to the base tree's `badCokerFrob`.
* `badCokerFrobT_ofAction`: for a `G`-module `T` and `Φ ∈ G` with `Φ⁻¹ N Φ ≤ N`, the map
  induced by `t ↦ Φ • t` (`ψ = MulAut.conj Φ⁻¹`).
-/

universe u v w

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Contrib.TwoAdicCohomology

section Discrete

variable {G : Type u} [Group G] {T : Type v} [AddCommGroup T] [DistribMulAction G T]

/-- The stabiliser of the class of `t` in `T/2ᵏ T`. -/
def modPwStab (t : T) (k : ℕ) : Subgroup G where
  carrier := {g | g • t - t ∈ pw T k}
  one_mem' := by
    show (1 : G) • t - t ∈ pw T k
    rw [one_smul, sub_self]
    exact (pw T k).zero_mem
  mul_mem' := by
    intro a b ha hb
    show (a * b) • t - t ∈ pw T k
    have e : (a * b) • t - t = a • (b • t - t) + (a • t - t) := by
      rw [mul_smul, smul_sub]
      abel
    rw [e]
    exact (pw T k).add_mem (invLiftPw_smul_mem a hb) ha
  inv_mem' := by
    intro a ha
    show a⁻¹ • t - t ∈ pw T k
    have e : a⁻¹ • t - t = -(a⁻¹ • (a • t - t)) := by
      rw [smul_sub, inv_smul_smul]
      abel
    rw [e]
    exact (pw T k).neg_mem (invLiftPw_smul_mem _ ha)

theorem mem_modPwStab {t : T} {k : ℕ} {g : G} : g ∈ modPwStab t k ↔ g • t - t ∈ pw T k :=
  Iff.rfl

variable (G T) in
/-- **`2`-adic discreteness**: every `t` is fixed modulo `2ᵏ T` by an open subgroup, and `T` is
`2`-adically Hausdorff. Holds for a continuous action on a finite free `ℤ₂`-module. -/
structure IsTwoAdicDiscrete [TopologicalSpace G] : Prop where
  open_mod : ∀ (t : T) (k : ℕ), ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ g ∈ U, g • t - t ∈ pw T k
  haus : ∀ t : T, (∀ k : ℕ, t ∈ pw T k) → t = 0

variable [TopologicalSpace G]

/-- `IsTwoAdicDiscrete` from discrete levels: level-`k` reductions `red k : T →+ M k` with
discrete action, and `2`-adic Hausdorffness. -/
theorem isTwoAdicDiscrete_of_levels (M : ℕ → Type w) [∀ k, AddCommGroup (M k)]
    [∀ k, DistribMulAction G (M k)] (redk : ∀ k : ℕ, T →+ M k)
    (hrk : ∀ k : ℕ, IsLevelReduction (G := G) k (redk k))
    (hdisck : ∀ k : ℕ, IsDiscreteAction G (M k))
    (hhaus : ∀ t : T, (∀ k : ℕ, t ∈ pw T k) → t = 0) : IsTwoAdicDiscrete G T where
  open_mod t k := by
    refine ⟨MulAction.stabilizer G (redk k t), hdisck k _, fun g hg => ?_⟩
    have hg' : g • redk k t = redk k t := MulAction.mem_stabilizer_iff.mp hg
    obtain ⟨s, hs⟩ := ((hrk k).ker _).mp
      (show redk k (g • t - t) = 0 by rw [map_sub, (hrk k).equivariant, hg', sub_self])
    exact ⟨s, hs⟩
  haus := hhaus

/-- `IsTwoAdicDiscrete` for a `ℤ₂`-module with a basis whose levels are discrete. -/
theorem isTwoAdicDiscrete_of_basis [Module ℤ_[2] T] {ι : Type*} (b : Module.Basis ι ℤ_[2] T)
    (M : ℕ → Type w) [∀ k, AddCommGroup (M k)] [∀ k, DistribMulAction G (M k)]
    (redk : ∀ k : ℕ, T →+ M k) (hrk : ∀ k : ℕ, IsLevelReduction (G := G) k (redk k))
    (hdisck : ∀ k : ℕ, IsDiscreteAction G (M k)) : IsTwoAdicDiscrete G T :=
  isTwoAdicDiscrete_of_levels M redk hrk hdisck (twoAdicHaus_of_basis b)

/-- `IsTwoAdicDiscrete` from uniformly open level kernels (the shape `hopen` of the base tree). -/
theorem isTwoAdicDiscrete_of_uniform
    (hopen : ∀ k : ℕ, ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ g ∈ U, ∀ t : T, g • t - t ∈ pw T k)
    (hhaus : ∀ t : T, (∀ k : ℕ, t ∈ pw T k) → t = 0) : IsTwoAdicDiscrete G T where
  open_mod t k := by
    obtain ⟨U, hU, h⟩ := hopen k
    exact ⟨U, hU, fun g hg => h g hg t⟩
  haus := hhaus

/-- **The tame relation at the `T` level**: `ψ(F)^q • y = F • y` for `y ∈ T^N`. -/
theorem smul_eq_tameT (hT : IsTwoAdicDiscrete G T) {N : Subgroup G} {F : G} {ψ : G →* G}
    {q : ℕ} (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U) {y : T}
    (hy : y ∈ invN N T) : ψ F ^ q • y = F • y := by
  have hfix : (F⁻¹ * ψ F ^ q) • y = y := by
    rw [← sub_eq_zero]
    refine hT.haus _ fun k => ?_
    obtain ⟨U, hU, hUk⟩ := hT.open_mod y k
    have hle : N ⊔ U ≤ modPwStab y k := by
      refine sup_le (fun n hn => ?_) (fun g hg => hUk g hg)
      show n • y - y ∈ pw T k
      rw [hy n hn, sub_self]
      exact (pw T k).zero_mem
    exact hle (htame U hU)
  rw [mul_smul] at hfix
  have h' := congrArg (F • ·) hfix
  simpa using h'

end Discrete

section FrobT

variable {G : Type u} [Group G] [TopologicalSpace G] {T : Type v} [AddCommGroup T]
  [DistribMulAction G T] {N : Subgroup G} {F : G}

/-- **The Frobenius on `T^N ⧸ (F - 1) T^N`**, induced by a twisted-equivariant `FrT`, under
`ψ N ≤ N`, the tame relation and `2`-adic discreteness. -/
def badCokerFrobT (hN : N.Normal) (hT : IsTwoAdicDiscrete G T) {ψ : G →* G}
    (hψN : ∀ n ∈ N, ψ n ∈ N) (FrT : T →+ T) (hFr : ∀ (g : G) (t : T), FrT (ψ g • t) = g • FrT t)
    (q : ℕ) (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U) :
    badCoker N F T →+ badCoker N F T :=
  QuotientAddGroup.map _ _ (invNFrob hψN FrT hFr) (by
    rintro x ⟨y, hy⟩
    have hz : FrT (y : T) ∈ invN N T := frob_mem_invN hψN hFr y.2
    refine ⟨⟨frobNm F (FrT y) q, frobNm_mem hN hz q⟩, ?_⟩
    change FrT (x : T) = F • frobNm F (FrT y) q - frobNm F (FrT y) q
    rw [frobNm_telescope, hy, map_sub, ← smul_eq_tameT hT htame y.2, ← map_pow, hFr])

theorem badCokerFrobT_cokMk (hN : N.Normal) (hT : IsTwoAdicDiscrete G T) {ψ : G →* G}
    (hψN : ∀ n ∈ N, ψ n ∈ N) (FrT : T →+ T) (hFr : ∀ (g : G) (t : T), FrT (ψ g • t) = g • FrT t)
    (q : ℕ) (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U) {x : T}
    (hx : x ∈ invN N T) :
    badCokerFrobT hN hT hψN FrT hFr q htame (cokMk N F hx) =
      cokMk N F (frob_mem_invN hψN hFr hx) := rfl

theorem badCokerFrobT_mk (hN : N.Normal) (hT : IsTwoAdicDiscrete G T) {ψ : G →* G}
    (hψN : ∀ n ∈ N, ψ n ∈ N) (FrT : T →+ T) (hFr : ∀ (g : G) (t : T), FrT (ψ g • t) = g • FrT t)
    (q : ℕ) (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U)
    (x : invN N T) :
    badCokerFrobT hN hT hψN FrT hFr q htame (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨FrT x, frob_mem_invN hψN hFr x.2⟩ := rfl

/-- **Reduction compatibility**: along an equivariant `red : T →+ M` with `red ∘ FrT = FrM ∘ red`
(`M` discrete), `badCokerFrobT` reduces to the base tree's `badCokerFrob`. -/
theorem badCokerMap_frobT {M : Type w} [AddCommGroup M] [DistribMulAction G M]
    (hN : N.Normal) (hT : IsTwoAdicDiscrete G T) (hdisc : IsDiscreteAction G M) {ψ : G →* G}
    (hψN : ∀ n ∈ N, ψ n ∈ N) (FrT : T →+ T) (hFr : ∀ (g : G) (t : T), FrT (ψ g • t) = g • FrT t)
    (FrM : M →+ M) (hFrM : ∀ (g : G) (m : M), FrM (ψ g • m) = g • FrM m) (q : ℕ)
    (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U) (red : T →+ M)
    (hredG : ∀ (g : G) (t : T), red (g • t) = g • red t) (hred : ∀ t, red (FrT t) = FrM (red t))
    (x : badCoker N F T) :
    badCokerMap red hredG (badCokerFrobT hN hT hψN FrT hFr q htame x) =
      badCokerFrob hN hdisc hψN FrM hFrM q htame (badCokerMap red hredG x) := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    congr 1
    exact Subtype.ext (hred x)

/-- **The Frobenius of a `G`-module `T`**: `Φ ∈ G` with `Φ⁻¹ N Φ ≤ N` acts on `badCoker N F T`
by `t ↦ Φ • t` (here `ψ = MulAut.conj Φ⁻¹`, so the tame relation reads
`F⁻¹ (Φ⁻¹ F Φ)^q ∈ N ⊔ U`). -/
def badCokerFrobT_ofAction (hN : N.Normal) (hT : IsTwoAdicDiscrete G T) (Φ : G)
    (hΦN : ∀ n ∈ N, (MulAut.conj Φ⁻¹).toMonoidHom n ∈ N) (q : ℕ)
    (htame : ∀ U : Subgroup G, IsOpen (U : Set G) →
      F⁻¹ * (MulAut.conj Φ⁻¹).toMonoidHom F ^ q ∈ N ⊔ U) :
    badCoker N F T →+ badCoker N F T :=
  badCokerFrobT hN hT hΦN
    { toFun := fun t => Φ • t, map_zero' := smul_zero Φ, map_add' := smul_add Φ }
    (fun g t => by
      change Φ • ((Φ⁻¹ * g * Φ⁻¹⁻¹) • t) = g • Φ • t
      rw [smul_smul, inv_inv, smul_smul]
      congr 1
      group) q htame

end FrobT

section Z2

variable {G : Type u} [Group G] [TopologicalSpace G] {T : Type v} [AddCommGroup T]
  [Module ℤ_[2] T] [DistribMulAction G T] [SMulCommClass G ℤ_[2] T] {N : Subgroup G} {F : G}

/-- **The `ℤ₂`-linear Frobenius on `W = invNSub N T ⧸ frobRangeSub N F T`**, induced by a
`ℤ₂`-linear twisted-equivariant `FrT`. -/
def badCokerFrobZ2 (hN : N.Normal) (hT : IsTwoAdicDiscrete G T) {ψ : G →* G}
    (hψN : ∀ n ∈ N, ψ n ∈ N) (FrT : T →ₗ[ℤ_[2]] T)
    (hFr : ∀ (g : G) (t : T), FrT (ψ g • t) = g • FrT t) (q : ℕ)
    (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U) :
    (invNSub N T ⧸ frobRangeSub N F T) →ₗ[ℤ_[2]] (invNSub N T ⧸ frobRangeSub N F T) :=
  (frobRangeSub N F T).mapQ (frobRangeSub N F T)
    (FrT.restrict (p := invNSub N T) (q := invNSub N T)
      (fun _ hx => frob_mem_invN (Fr := FrT.toAddMonoidHom) hψN hFr hx))
    (by
      rintro x ⟨y, hy⟩
      have hy' : (y : T) ∈ invN N T := y.2
      have hz : FrT (y : T) ∈ invN N T := frob_mem_invN (Fr := FrT.toAddMonoidHom) hψN hFr hy'
      refine ⟨⟨frobNm F (FrT y) q, frobNm_mem hN hz q⟩, ?_⟩
      change FrT (x : T) = F • frobNm F (FrT y) q - frobNm F (FrT y) q
      rw [frobNm_telescope, hy, map_sub, ← smul_eq_tameT hT htame hy', ← map_pow, hFr])

theorem badCokerFrobZ2_mk (hN : N.Normal) (hT : IsTwoAdicDiscrete G T) {ψ : G →* G}
    (hψN : ∀ n ∈ N, ψ n ∈ N) (FrT : T →ₗ[ℤ_[2]] T)
    (hFr : ∀ (g : G) (t : T), FrT (ψ g • t) = g • FrT t) (q : ℕ)
    (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U) (x : invNSub N T) :
    badCokerFrobZ2 hN hT hψN FrT hFr q htame (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨FrT x, frob_mem_invN (Fr := FrT.toAddMonoidHom) hψN hFr x.2⟩ :=
  rfl

/-- **`badCokerZ2Equiv` intertwines `badCokerFrobT` and `badCokerFrobZ2`.** -/
theorem badCokerZ2Equiv_frobT (hN : N.Normal) (hT : IsTwoAdicDiscrete G T) {ψ : G →* G}
    (hψN : ∀ n ∈ N, ψ n ∈ N) (FrT : T →ₗ[ℤ_[2]] T)
    (hFr : ∀ (g : G) (t : T), FrT (ψ g • t) = g • FrT t) (q : ℕ)
    (htame : ∀ U : Subgroup G, IsOpen (U : Set G) → F⁻¹ * ψ F ^ q ∈ N ⊔ U)
    (x : badCoker N F T) :
    badCokerZ2Equiv N F T (badCokerFrobT hN hT hψN FrT.toAddMonoidHom hFr q htame x) =
      badCokerFrobZ2 hN hT hψN FrT hFr q htame (badCokerZ2Equiv N F T x) := by
  induction x using QuotientAddGroup.induction_on with
  | H x => rfl

end Z2

end ZInQ.Contrib.K16LocalCone

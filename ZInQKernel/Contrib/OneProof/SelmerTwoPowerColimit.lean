import ZInQKernel.Contrib.CloudB3RC53.KummerCorankZero.Basic

/-!
# `Sel_{2^∞}(E/ℚ)` as the colimit of the `Sel_{2^n}(E/ℚ)`, and `Sel_{2^∞} ≅ Ш[2^∞]` when finite

Piece P1 of the bridge between the length of the `2`-primary Selmer group and the length of
`Ш(E/ℚ)[2^∞]`. Throughout, `E : WeierstrassCurve ℚ` is elliptic, `G_ℚ = Gal(ℚˢ/ℚ)` acts on the
discrete modules `E[m] = E(ℚˢ)[m]`, `E[2^∞] = E(ℚˢ)[2^∞]` and `E(ℚˢ)`, and `H¹` is continuous
cohomology computed with continuous cocycles.

## The transition maps

For `m ∣ m'` the inclusion `E[m] ⊆ E[m']` is `G_ℚ`-equivariant (`torsionCoeffMono`). On `H¹` it
sends `Sel_{2^n}` into `Sel_{2^{n+k}}` (`selmerAtMapIter`, and `selmerAtMap` for `k = 1`): the
composite `E[2^n] → E[2^{n+k}] → E(ℚˢ)` is the inclusion `E[2^n] → E(ℚˢ)`, so both classes have
the same image in `H¹(G_ℚ, E(ℚˢ))`, and the Selmer condition is a condition on that image. For the
same reason the transition maps are compatible with the maps `Sel_{2^n} → Sel_{2^∞}`
(`selmerAtToTwoPower_selmerAtMapIter`).

## The colimit

* **Every class of `Sel_{2^∞}` comes from some `Sel_{2^n}`** (`exists_selmerAtToTwoPower_eq`).
  A continuous cocycle `z : G_ℚ → E[2^∞]` has finite image, `G_ℚ` being compact and `E[2^∞]`
  discrete, so one power `2^n` kills all of its values; then `z` is a cocycle with values in
  `E[2^n]`, and its class in `H¹(G_ℚ, E[2^n])` has the same image in `H¹(G_ℚ, E(ℚˢ))` as the class
  of `z`, hence satisfies the Selmer condition.
* **A class of `Sel_{2^n}` that dies in `Sel_{2^∞}` dies in some `Sel_{2^{n+k}}`**
  (`exists_selmerAtMapIter_eq_zero`). If `z(σ) = σT − T` with `T ∈ E[2^∞]`, then `2^k T = 0` for
  some `k`, so `T ∈ E[2^{n+k}]` and the image of `z` in `E[2^{n+k}]` is the coboundary of `T`.

## `Sel_{2^∞} → Ш[2^∞]`

The map `Sel_{2^∞} → Ш` (`selmerToSha`) is induced by `E[2^∞] ⊆ E(ℚˢ)`; it lands in `Ш` by the
definition of `Sel_{2^∞}`.

* **Its image is `Ш[2^∞]`** (`range_selmerToSha`). Every class of `Sel_{2^∞}` comes from some
  `Sel_{2^n}` and is therefore killed by `2^n`, so its image is in `Ш[2^∞]`. Conversely a class of
  `Ш` killed by `2^n` lifts to `H¹(G_ℚ, E[2^n])` by the Kummer sequence
  `0 → E[2^n] → E(ℚˢ) → E(ℚˢ) → 0` (multiplication by `2^n` on `E(ℚˢ)` is onto, `2` being
  invertible in `ℚ`), and the lift is in `Sel_{2^n}` since its image in `H¹(G_ℚ, E(ℚˢ))` is the
  given class of `Ш`.
* **Its kernel is `2`-divisible** (`exists_two_nsmul_eq_of_selmerToSha_eq_zero`). If the class of
  `z` maps to zero, then `z(σ) = σQ − Q` for some `Q ∈ E(ℚˢ)`. Choose `Q'` with `2 Q' = Q`. Then
  `w(σ) = σQ' − Q'` satisfies `2 w(σ) = z(σ) ∈ E[2^∞]`, so `w` takes values in `E[2^∞]`, its class
  maps to zero in `H¹(G_ℚ, E(ℚˢ))` (so it is in `Sel_{2^∞}` and in the kernel), and twice it is the
  class of `z`.
* **When `Sel_{2^∞}` is finite the map is injective** (`selmerToSha_injective`). The kernel `K` is
  then a finite group on which doubling is onto, hence one-to-one; every element of `K` is killed
  by a power of `2`, so `K = 0`.

Hence a finite `Sel_{2^∞}` is isomorphic to `Ш[2^∞]` (`selmerTwoPowerEquivShaPrimary`) and the two
have the same cardinality (`natCard_selmerTwoPower_eq`). Corank zero forces finiteness
(`finite_of_z2Corank_zero`), which gives `natCard_selmerTwoPower_of_z2Corank_zero`. Neither the
Mordell–Weil theorem nor any statement about the rank of `E(ℚ)` is used.
-/

noncomputable section

namespace ZInQ.Contrib.GaloisPT.ShaBridge

open ZInQ.Manuscript.SelmerTwoPower TauCeti TauCeti.ContCohomology

/-! ### Composites of coefficient maps -/

section Comp

variable {M N P : Type*}
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction (AbsoluteGaloisGroup ℚ) M] [ContinuousSMul (AbsoluteGaloisGroup ℚ) M]
  [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction (AbsoluteGaloisGroup ℚ) N] [ContinuousSMul (AbsoluteGaloisGroup ℚ) N]
  [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  [DistribMulAction (AbsoluteGaloisGroup ℚ) P] [ContinuousSMul (AbsoluteGaloisGroup ℚ) P]

/-- If the equivariant maps `f : M → N`, `q : N → P` compose to `g`, then the induced maps on
`H¹(G_ℚ, -)` compose to the map induced by `g`. -/
theorem explicitCoeff1_apply_of_comp_eq (f : M →+[AbsoluteGaloisGroup ℚ] N)
    (q : N →+[AbsoluteGaloisGroup ℚ] P) (g : M →+[AbsoluteGaloisGroup ℚ] P) (h : q.comp f = g)
    (hf : Continuous f) (hq : Continuous q) (hg : Continuous g)
    (x : H1 (AbsoluteGaloisGroup ℚ) M) :
    explicitCoeff1 (AbsoluteGaloisGroup ℚ) N q hq (explicitCoeff1 (AbsoluteGaloisGroup ℚ) M f hf x) =
      explicitCoeff1 (AbsoluteGaloisGroup ℚ) M g hg x := by
  subst h
  exact (DFunLike.congr_fun (explicitCoeff1_comp (AbsoluteGaloisGroup ℚ) M f q hf hq) x).symm

end Comp

variable (E : WeierstrassCurve ℚ)

/-! ### The inclusions `E[m] ⊆ E[m']` -/

/-- **The inclusion `E(ℚˢ)[m] → E(ℚˢ)[m']`** for `m ∣ m'`, a `G_ℚ`-equivariant map. -/
def torsionCoeffMono {m m' : ℕ} (h : m ∣ m') :
    E.TorsionCoeff m →+[AbsoluteGaloisGroup ℚ] E.TorsionCoeff m' where
  toFun P := ⟨P, by
    obtain ⟨k, rfl⟩ := h
    rw [AddSubgroup.torsionBy.nsmul_iff, mul_comm, mul_smul,
      AddSubgroup.torsionBy.nsmul_iff.1 P.2, smul_zero]⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' σ P := Subtype.ext (by simp)

/-- `2^n` divides `2^{n+k}`. -/
theorem two_pow_dvd_two_pow_add (n k : ℕ) : 2 ^ n ∣ 2 ^ (n + k) :=
  pow_dvd_pow 2 (Nat.le_add_right n k)

/-- **Membership in `Sel_{2^n}(E/ℚ)`**: the image in `H¹(G_ℚ, E(ℚˢ))` lies in `Ш(E/ℚ)`. -/
theorem mem_selmerAt_iff_mem_sha {n : ℕ}
    {x : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))} :
    x ∈ selmerAt E n ↔
      explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n)) (E.torsionCoeffIncl (2 ^ n))
        continuous_of_discreteTopology x ∈ sha E := by
  rw [selmerAt, AddSubgroup.mem_inf, WeierstrassCurve.mem_selmerGroup_iff,
    WeierstrassCurve.mem_selmerGroup_iff, sha, AddSubgroup.mem_inf]

/-- **Membership in `Sel_{2^n}(E/ℚ)` is read in `H¹(G_ℚ, E[2^∞])`**: a class of
`H¹(G_ℚ, E[2^n])` is Selmer exactly when its image in `H¹(G_ℚ, E[2^∞])` is in `Sel_{2^∞}(E/ℚ)`,
both conditions being on the common image in `H¹(G_ℚ, E(ℚˢ))`. -/
theorem mem_selmerAt_iff {n : ℕ} {x : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))} :
    x ∈ selmerAt E n ↔
      explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n)) (torsionToTwoPower E n)
        continuous_of_discreteTopology x ∈ selmerTwoPower E := by
  rw [mem_selmerAt_iff_mem_sha, selmerTwoPower, AddSubgroup.mem_comap,
    explicitCoeff1_apply_of_comp_eq (torsionToTwoPower E n) (twoPowerCoeffIncl E)
      (E.torsionCoeffIncl (2 ^ n)) (twoPowerCoeffIncl_comp_torsionToTwoPower E n)]

/-- The map `H¹(G_ℚ, E[2^n]) → H¹(G_ℚ, E[2^{n+k}])` sends `Sel_{2^n}(E/ℚ)` into
`Sel_{2^{n+k}}(E/ℚ)`: the two classes have the same image in `H¹(G_ℚ, E(ℚˢ))`. -/
theorem explicitCoeff1_torsionCoeffMono_mem {n : ℕ} (k : ℕ)
    {x : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))} (hx : x ∈ selmerAt E n) :
    explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))
      (torsionCoeffMono E (two_pow_dvd_two_pow_add n k)) continuous_of_discreteTopology x ∈
        selmerAt E (n + k) := by
  rw [mem_selmerAt_iff_mem_sha] at hx ⊢
  rwa [explicitCoeff1_apply_of_comp_eq (torsionCoeffMono E (two_pow_dvd_two_pow_add n k))
    (E.torsionCoeffIncl (2 ^ (n + k))) (E.torsionCoeffIncl (2 ^ n)) rfl]

/-! ### The transition maps `Sel_{2^n} → Sel_{2^{n+k}}` -/

/-- **The transition map `Sel_{2^n}(E/ℚ) → Sel_{2^{n+k}}(E/ℚ)`**, induced by the inclusion
`E[2^n] ⊆ E[2^{n+k}]`. -/
def selmerAtMapIter (n k : ℕ) : selmerAt E n →+ selmerAt E (n + k) where
  toFun c := ⟨explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))
      (torsionCoeffMono E (two_pow_dvd_two_pow_add n k)) continuous_of_discreteTopology c,
    explicitCoeff1_torsionCoeffMono_mem E k c.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- **The transition map `Sel_{2^n}(E/ℚ) → Sel_{2^{n+1}}(E/ℚ)`**, induced by the inclusion
`E[2^n] ⊆ E[2^{n+1}]`. -/
def selmerAtMap (n : ℕ) :=
  selmerAtMapIter E n 1

/-- The underlying class of the transition map. -/
theorem coe_selmerAtMapIter (n k : ℕ) (x : selmerAt E n) :
    (selmerAtMapIter E n k x : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ (n + k)))) =
      explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))
        (torsionCoeffMono E (two_pow_dvd_two_pow_add n k)) continuous_of_discreteTopology x :=
  rfl

/-- **Compatibility with `Sel_{2^∞}`**: `Sel_{2^n} → Sel_{2^{n+k}} → Sel_{2^∞}` is
`Sel_{2^n} → Sel_{2^∞}`, because `E[2^n] → E[2^{n+k}] → E[2^∞]` is the inclusion
`E[2^n] → E[2^∞]`. -/
theorem selmerAtToTwoPower_selmerAtMapIter (n k : ℕ) (x : selmerAt E n) :
    selmerAtToTwoPower E (n + k) (selmerAtMapIter E n k x) = selmerAtToTwoPower E n x :=
  Subtype.ext (explicitCoeff1_apply_of_comp_eq (torsionCoeffMono E (two_pow_dvd_two_pow_add n k))
    (torsionToTwoPower E (n + k)) (torsionToTwoPower E n) rfl _ _ _ _)

/-- The compatibility `selmerAtToTwoPower_selmerAtMapIter` as an equality of homomorphisms. -/
theorem selmerAtToTwoPower_comp_selmerAtMapIter (n k : ℕ) :
    (selmerAtToTwoPower E (n + k)).comp (selmerAtMapIter E n k) = selmerAtToTwoPower E n :=
  AddMonoidHom.ext (selmerAtToTwoPower_selmerAtMapIter E n k)

/-- **Compatibility with `Sel_{2^∞}`** for the one-step transition map. -/
theorem selmerAtToTwoPower_selmerAtMap (n : ℕ) (x : selmerAt E n) :
    selmerAtToTwoPower E (n + 1) (selmerAtMap E n x) = selmerAtToTwoPower E n x :=
  selmerAtToTwoPower_selmerAtMapIter E n 1 x

/-- The compatibility `selmerAtToTwoPower_selmerAtMap` as an equality of homomorphisms. -/
theorem selmerAtToTwoPower_comp_selmerAtMap (n : ℕ) :
    (selmerAtToTwoPower E (n + 1)).comp (selmerAtMap E n) = selmerAtToTwoPower E n :=
  selmerAtToTwoPower_comp_selmerAtMapIter E n 1

/-! ### `Sel_{2^∞}` is the colimit of the `Sel_{2^n}` -/

/-- **Every class of `Sel_{2^∞}(E/ℚ)` comes from some `Sel_{2^n}(E/ℚ)`.** A continuous cocycle
with values in the discrete `E[2^∞]` has finite image on the compact `G_ℚ`, so one `2^n` kills
its values and it is a cocycle with values in `E[2^n]`; the Selmer condition is a condition on
the common image in `H¹(G_ℚ, E(ℚˢ))`. -/
theorem exists_selmerAtToTwoPower_eq (c : selmerTwoPower E) :
    ∃ n : ℕ, ∃ x : selmerAt E n, selmerAtToTwoPower E n x = c := by
  obtain ⟨c, hc⟩ := c
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    obtain ⟨n, hn⟩ := CloudB3RC53.KummerCorankZero.exists_uniform_two_pow z
    let a : AbsoluteGaloisGroup ℚ → E.TorsionCoeff (2 ^ n) := fun σ =>
      ⟨(((z : AbsoluteGaloisGroup ℚ → TwoPowerCoeff E) σ : TwoPowerCoeff E) : E.PointCoeff),
        AddSubgroup.torsionBy.nsmul_iff.2 (hn σ)⟩
    have hinj : Function.Injective (torsionToTwoPower E n).toAddMonoidHom :=
      fun P Q h => Subtype.ext (congrArg (fun T : TwoPowerCoeff E => (T : E.PointCoeff)) h)
    have ha : a ∈ Z1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n)) :=
      mem_Z1_of_injective_comp_mem_Z1 (φ := (torsionToTwoPower E n).toAddMonoidHom) hinj
        (fun σ P => (torsionToTwoPower E n).map_smul σ P) (fun _ => rfl) z.2
    have himg : explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))
        (torsionToTwoPower E n) continuous_of_discreteTopology
        ((⟨a, ha⟩ : Z1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))) :
          H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))) =
        (z : H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E)) := by
      rw [explicitCoeff1_mk]
      rfl
    have hx : ((⟨a, ha⟩ : Z1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))) :
        H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))) ∈ selmerAt E n := by
      rw [mem_selmerAt_iff, himg]
      exact hc
    exact ⟨n, ⟨_, hx⟩, Subtype.ext himg⟩

/-- **A class of `Sel_{2^n}(E/ℚ)` that dies in `Sel_{2^∞}(E/ℚ)` dies in some
`Sel_{2^{n+k}}(E/ℚ)`.** If `z(σ) = σT − T` with `T ∈ E[2^∞]` and `2^k T = 0`, then
`T ∈ E[2^{n+k}]` and the image of `z` in `E[2^{n+k}]` is the coboundary of `T`. -/
theorem exists_selmerAtMapIter_eq_zero {n : ℕ} (x : selmerAt E n)
    (hx : selmerAtToTwoPower E n x = 0) : ∃ k : ℕ, selmerAtMapIter E n k x = 0 := by
  obtain ⟨x, hxS⟩ := x
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    have h0 : explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))
        (torsionToTwoPower E n) continuous_of_discreteTopology
        (z : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))) = 0 :=
      congrArg Subtype.val hx
    rw [explicitCoeff1_mk, H1pi_eq_zero_iff, mem_B1_iff] at h0
    obtain ⟨T, hT⟩ := h0
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp T.2
    have hTk : 2 ^ (n + k) • (T : E.PointCoeff) = 0 := by
      rw [pow_add, mul_smul, hk, smul_zero]
    refine ⟨k, Subtype.ext ?_⟩
    show explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))
      (torsionCoeffMono E (two_pow_dvd_two_pow_add n k)) continuous_of_discreteTopology
      (z : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))) = 0
    rw [explicitCoeff1_mk, H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨⟨(T : E.PointCoeff), AddSubgroup.torsionBy.nsmul_iff.2 hTk⟩, fun σ => Subtype.ext ?_⟩
    have hσ := congrArg (fun S : TwoPowerCoeff E => (S : E.PointCoeff)) (hT σ)
    simp only [AddSubgroup.coe_sub, coe_smul_twoPowerCoeff] at hσ
    simp only [AddSubgroup.coe_sub, WeierstrassCurve.coe_smul_torsionCoeff]
    exact hσ

/-- **Every class of `Sel_{2^∞}(E/ℚ)` is killed by a power of `2`**: it comes from some
`Sel_{2^n}(E/ℚ)`, and `2^n` kills `H¹(G_ℚ, E[2^n])`. -/
theorem exists_two_pow_nsmul_eq_zero (c : selmerTwoPower E) : ∃ n : ℕ, 2 ^ n • c = 0 := by
  obtain ⟨n, x, rfl⟩ := exists_selmerAtToTwoPower_eq E c
  refine ⟨n, ?_⟩
  have hx : 2 ^ n • x = 0 :=
    Subtype.ext (nsmul_H1_eq_zero (fun P => AddSubgroup.torsionBy.nsmul P)
      (x : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))))
  rw [← map_nsmul, hx, map_zero]

/-! ### The map `Sel_{2^∞} → Ш` -/

/-- **The map `Sel_{2^∞}(E/ℚ) → Ш(E/ℚ)`**, induced by the inclusion `E[2^∞] ⊆ E(ℚˢ)`; it lands in
`Ш(E/ℚ)` by the definition of `Sel_{2^∞}(E/ℚ)`. -/
def selmerToSha : selmerTwoPower E →+ sha E where
  toFun c := ⟨explicitCoeff1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E) (twoPowerCoeffIncl E)
      continuous_of_discreteTopology c, c.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The underlying class of `selmerToSha`. -/
theorem coe_selmerToSha (c : selmerTwoPower E) :
    (selmerToSha E c : H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff) =
      explicitCoeff1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E) (twoPowerCoeffIncl E)
        continuous_of_discreteTopology c :=
  rfl

/-- **The image of `Sel_{2^∞}(E/ℚ) → Ш(E/ℚ)` is `Ш(E/ℚ)[2^∞]`.** Classes of `Sel_{2^∞}` are
killed by powers of `2`; a class of `Ш` killed by `2^n` lifts to `H¹(G_ℚ, E[2^n])` by the Kummer
sequence for multiplication by `2^n`, the lift is in `Sel_{2^n}` because its image in
`H¹(G_ℚ, E(ℚˢ))` is the given class of `Ш`, and its image in `Sel_{2^∞}` maps to that class. -/
theorem range_selmerToSha [E.IsElliptic] :
    (selmerToSha E).range = AddCommGroup.primaryComponent (sha E) 2 := by
  ext s
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨n, hn⟩ := exists_two_pow_nsmul_eq_zero E c
    exact AddCommGroup.mem_primaryComponent.mpr ⟨n, by rw [← map_nsmul, hn, map_zero]⟩
  · intro hs
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hs
    have hm : IsUnit (((2 ^ k : ℕ) : ℚ)) := isUnit_iff_ne_zero.mpr (by positivity)
    have hsk : (s : H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff) ∈
        AddSubgroup.torsionBy (H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff) (2 ^ k) :=
      AddSubgroup.torsionBy.nsmul_iff.2 (congrArg Subtype.val hk)
    obtain ⟨d, hd⟩ := E.torsionCoeffInclH1_surjective (2 ^ k) hm ⟨_, hsk⟩
    have hdc : explicitCoeff1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ k))
        (E.torsionCoeffIncl (2 ^ k)) continuous_of_discreteTopology d = s :=
      (E.coe_torsionCoeffInclH1 (2 ^ k) d).symm.trans (congrArg Subtype.val hd)
    have hdS : d ∈ selmerAt E k := (mem_selmerAt_iff_mem_sha E).2 (hdc ▸ s.2)
    refine ⟨selmerAtToTwoPower E k ⟨d, hdS⟩, Subtype.ext ?_⟩
    rw [coe_selmerToSha]
    exact (explicitCoeff1_apply_of_comp_eq (torsionToTwoPower E k) (twoPowerCoeffIncl E)
      (E.torsionCoeffIncl (2 ^ k)) (twoPowerCoeffIncl_comp_torsionToTwoPower E k) _ _ _ d).trans
      hdc

/-- **The kernel of `Sel_{2^∞}(E/ℚ) → Ш(E/ℚ)` is `2`-divisible.** If the class of `z` dies in
`H¹(G_ℚ, E(ℚˢ))`, then `z(σ) = σQ − Q` for some `Q ∈ E(ℚˢ)`; with `2 Q' = Q`, the cocycle
`w(σ) = σQ' − Q'` takes values in `E[2^∞]` (as `2 w(σ) = z(σ)`), its class lies in the kernel,
and twice it is the class of `z`. -/
theorem exists_two_nsmul_eq_of_selmerToSha_eq_zero [E.IsElliptic] (c : selmerTwoPower E)
    (hc : selmerToSha E c = 0) :
    ∃ c' : selmerTwoPower E, selmerToSha E c' = 0 ∧ 2 • c' = c := by
  obtain ⟨c, hcS⟩ := c
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    have h0 : explicitCoeff1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E) (twoPowerCoeffIncl E)
        continuous_of_discreteTopology (z : H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E)) = 0 :=
      congrArg Subtype.val hc
    rw [explicitCoeff1_mk, H1pi_eq_zero_iff, mem_B1_iff] at h0
    obtain ⟨Q, hQ⟩ := h0
    have hQ' : ∀ σ : AbsoluteGaloisGroup ℚ, σ • Q - Q =
        (((z : AbsoluteGaloisGroup ℚ → TwoPowerCoeff E) σ : TwoPowerCoeff E) : E.PointCoeff) :=
      fun σ => hQ σ
    have h2 : IsUnit (((2 : ℕ) : ℚ)) := isUnit_iff_ne_zero.mpr (by norm_num)
    obtain ⟨R, hR⟩ := (E.kummerShortExact 2 h2).proj_surjective Q
    rw [WeierstrassCurve.kummerShortExact_proj, nsmulAddMonoidHom_apply] at hR
    have hdouble : ∀ σ : AbsoluteGaloisGroup ℚ, 2 • (σ • R - R) =
        (((z : AbsoluteGaloisGroup ℚ → TwoPowerCoeff E) σ : TwoPowerCoeff E) : E.PointCoeff) := by
      intro σ
      rw [smul_sub, smul_comm, hR, hQ' σ]
    have hmem : ∀ σ : AbsoluteGaloisGroup ℚ,
        σ • R - R ∈ AddCommGroup.primaryComponent E.PointCoeff 2 := by
      intro σ
      obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp
        ((z : AbsoluteGaloisGroup ℚ → TwoPowerCoeff E) σ).2
      refine AddCommGroup.mem_primaryComponent.mpr ⟨k + 1, ?_⟩
      rw [pow_succ, mul_smul, hdouble σ]
      exact hk
    let w : AbsoluteGaloisGroup ℚ → TwoPowerCoeff E := fun σ => ⟨σ • R - R, hmem σ⟩
    have hw : w ∈ Z1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E) :=
      mem_Z1_of_injective_comp_eq_d0
        (φ := (AddCommGroup.primaryComponent E.PointCoeff 2).subtype) Subtype.val_injective
        (fun σ P => coe_smul_twoPowerCoeff E σ P) (b := R) (fun _ => rfl)
    let c' : H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E) :=
      ((⟨w, hw⟩ : Z1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E)) :
        H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E))
    have hc'0 : explicitCoeff1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E) (twoPowerCoeffIncl E)
        continuous_of_discreteTopology c' = 0 := by
      simp only [c']
      rw [explicitCoeff1_mk, H1pi_eq_zero_iff, mem_B1_iff]
      exact ⟨R, fun _ => rfl⟩
    have hc'S : c' ∈ selmerTwoPower E := by
      rw [selmerTwoPower, AddSubgroup.mem_comap, hc'0]
      exact zero_mem _
    refine ⟨⟨c', hc'S⟩, Subtype.ext hc'0, Subtype.ext ?_⟩
    show 2 • c' = (z : H1 (AbsoluteGaloisGroup ℚ) (TwoPowerCoeff E))
    simp only [c']
    rw [← QuotientAddGroup.mk_nsmul]
    congr 1
    refine Subtype.ext (funext fun σ => Subtype.ext ?_)
    simp only [AddSubgroup.coe_nsmul, Pi.smul_apply]
    exact hdouble σ

/-- **`Sel_{2^∞}(E/ℚ) → Ш(E/ℚ)` is injective when `Sel_{2^∞}(E/ℚ)` is finite.** Its kernel is
then a finite group on which doubling is onto (`exists_two_nsmul_eq_of_selmerToSha_eq_zero`),
hence one-to-one; as every element is killed by a power of `2`, the kernel is trivial. -/
theorem selmerToSha_injective [E.IsElliptic] (hfin : Finite (selmerTwoPower E)) :
    Function.Injective (selmerToSha E) := by
  rw [injective_iff_map_eq_zero]
  have hK : Finite (selmerToSha E).ker := Finite.of_injective _ Subtype.val_injective
  let f : (selmerToSha E).ker → (selmerToSha E).ker := fun d => 2 • d
  have hsurj : Function.Surjective f := by
    rintro ⟨c, hc⟩
    obtain ⟨c', hc', h2⟩ := exists_two_nsmul_eq_of_selmerToSha_eq_zero E c hc
    exact ⟨⟨c', hc'⟩, Subtype.ext h2⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  have key : ∀ (n : ℕ) (d : (selmerToSha E).ker), 2 ^ n • d = 0 → d = 0 := by
    intro n
    induction n with
    | zero => intro d hd; simpa using hd
    | succ n ih =>
      intro d hd
      apply ih
      apply hinj
      show 2 • (2 ^ n • d) = 2 • 0
      rw [← mul_smul, ← pow_succ', hd, smul_zero]
  intro c hc
  obtain ⟨n, hn⟩ := exists_two_pow_nsmul_eq_zero E c
  exact congrArg Subtype.val (key n ⟨c, hc⟩ (Subtype.ext hn))

/-! ### `Sel_{2^∞} ≅ Ш[2^∞]` when finite -/

/-- **`Sel_{2^∞}(E/ℚ) ≅ Ш(E/ℚ)[2^∞]` when `Sel_{2^∞}(E/ℚ)` is finite**: `selmerToSha` is
injective with image `Ш(E/ℚ)[2^∞]`. -/
def selmerTwoPowerEquivShaPrimary [E.IsElliptic] (hfin : Finite (selmerTwoPower E)) :
    selmerTwoPower E ≃+ AddCommGroup.primaryComponent (sha E) 2 :=
  (AddMonoidHom.ofInjective (selmerToSha_injective E hfin)).trans
    (AddEquiv.addSubgroupCongr (range_selmerToSha E))

/-- **`#Sel_{2^∞}(E/ℚ) = #Ш(E/ℚ)[2^∞]` when `Sel_{2^∞}(E/ℚ)` is finite.** -/
theorem natCard_selmerTwoPower_eq [E.IsElliptic] (hfin : Finite (selmerTwoPower E)) :
    Nat.card (selmerTwoPower E) = Nat.card (AddCommGroup.primaryComponent (sha E) 2) :=
  Nat.card_congr (selmerTwoPowerEquivShaPrimary E hfin).toEquiv

/-- `Ш(E/ℚ)[2^∞]` is finite when `Sel_{2^∞}(E/ℚ)` is. -/
theorem finite_shaPrimary [E.IsElliptic] (hfin : Finite (selmerTwoPower E)) :
    Finite (AddCommGroup.primaryComponent (sha E) 2) :=
  Finite.of_equiv _ (selmerTwoPowerEquivShaPrimary E hfin).toEquiv

/-! ### Corank zero -/

/-- **Corank zero means finite**: `M ≅ (ℚ₂/ℤ₂)^0 × F` with `F` finite, and `(ℚ₂/ℤ₂)^0` is a
point. -/
theorem finite_of_z2Corank_zero {M : Type*} [AddCommGroup M] (h : Z2Corank M 0) : Finite M := by
  obtain ⟨F, _, hF, ⟨e⟩⟩ := h
  have h0 : Finite (Fin 0 → Q2Z2) := Finite.of_subsingleton
  exact Finite.of_equiv _ e.symm.toEquiv

/-- **`corank_{ℤ₂} Sel_{2^∞}(E/ℚ) = 0` gives `Sel_{2^∞}(E/ℚ)` finite, `Ш(E/ℚ)[2^∞]` finite, and
`#Sel_{2^∞}(E/ℚ) = #Ш(E/ℚ)[2^∞]`.** -/
theorem natCard_selmerTwoPower_of_z2Corank_zero [E.IsElliptic]
    (h : Z2Corank (selmerTwoPower E) 0) :
    Finite (selmerTwoPower E) ∧ Finite (AddCommGroup.primaryComponent (sha E) 2) ∧
      Nat.card (selmerTwoPower E) = Nat.card (AddCommGroup.primaryComponent (sha E) 2) :=
  have hfin := finite_of_z2Corank_zero h
  ⟨hfin, finite_shaPrimary E hfin, natCard_selmerTwoPower_eq E hfin⟩

end ZInQ.Contrib.GaloisPT.ShaBridge

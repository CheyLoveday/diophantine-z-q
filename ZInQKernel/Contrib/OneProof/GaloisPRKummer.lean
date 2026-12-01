import ZInQKernel.Contrib.OneProof.GaloisWeilCupScalar
import ZInQKernel.Contrib.OneProof.GaloisWeilScalar
import ZInQKernel.Contrib.OneProof.GaloisMuSCyclic

/-! # Kummer self-annihilation from the Poonen–Rains maximal-isotropy statement

`PRKummerAt S E h2` is the statement read from Poonen–Rains, Prop. 4.11, for `E` with good reduction
outside `S` (and `2 ∈ S`): at every finite place
`v ∈ S` and every level `n` (and at the real place), there is an alternating perfect equivariant
pairing `e'` on `E[2ⁿ]` for which the Kummer image is its own annihilator under the cup product
`weilCupLoc` (resp. `weilCupR`), with values in `Ext²(G_v, μS)`.

`kummerSelfAnnihilatingPR_of_PR` transports this, level by level, to the world's condition
`KummerSelfAnnihilatingPR S E h2 ep invv invR` for any alternating Weil pairing family `ep` and any
injective invariant maps: alternating perfect pairings on `E[2ⁿ] ≅ (ℤ/2ⁿ)²` differ by integer scalars
in both directions (`WeilScalar.exists_zsmul_of_alternating`, using that the `2ⁿ`-torsion of `μS`
is cyclic), the cup products scale with the pairing (`weilCupLoc_zsmul`, `weilCupR_zsmul`), and an
injective invariant map vanishes exactly at `0`.
-/

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory ZInQ.Contrib.HochschildSerre Abelian

/-- `E` has an integral Weierstrass model whose discriminant is a unit away from `S`, so `E` has good
reduction at every prime outside `S`. -/
def GoodRedOutside (S : Finset ℕ) (E : WeierstrassCurve ℚ) : Prop :=
  (∃ W : WeierstrassCurve ℤ, W.map (Int.castRingHom ℚ) = E) ∧
    ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0

/-- **The Poonen–Rains maximal-isotropy statement** at the prime set `S ∋ 2`, per place and level,
for `E` with good reduction outside `S`. -/
def PRKummerAt (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic] (h2 : 2 ∈ S) : Prop :=
  GoodRedOutside S E →
  (∀ (v : placesS S) (n : ℕ), ∃ e' : ∀ m, WeilPairingData S E m, (∀ a, (e' n).1 a a = 0) ∧
      ↑(kummerImage S E v n) =
        {x | ∀ y ∈ kummerImage S E v n, weilCupLoc S E e' v n x y = 0}) ∧
    ∀ n : ℕ, ∃ e' : ∀ m, WeilPairingData S E m, (∀ a, (e' n).1 a a = 0) ∧
      ↑(kummerImageR S E h2 n) =
        {x | ∀ y ∈ kummerImageR S E h2 n, weilCupR S E e' n x y = 0}

/-- Two alternating Weil pairing data at level `n` differ by integer scalars both ways. -/
theorem exists_zsmul_weilPairingData {S : Finset ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (n : ℕ) (b : (towerA S E n).obj.V ≃+ ZMod (2 ^ n) × ZMod (2 ^ n))
    (e e' : WeilPairingData S E n) (halt : ∀ a, e.1 a a = 0) (halt' : ∀ a, e'.1 a a = 0) :
    ∃ k k' : ℤ, (∀ a a', e'.1 a a' = k • e.1 a a') ∧ (∀ a a', e.1 a a' = k' • e'.1 a a') :=
  WeilScalar.exists_zsmul_of_alternating n b (muS_torsion_cyclic S n) e.1 e'.1 halt halt'
    e.2.1.1 e'.2.1.1

/-- **Kummer self-annihilation from Poonen–Rains**, for any alternating Weil pairing family and
injective invariant maps. -/
theorem kummerSelfAnnihilatingPR_of_PR {S : Finset ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (h2 : 2 ∈ S) (ep : ∀ n, WeilPairingData S E n) (halt : ∀ n a, (ep n).1 a a = 0)
    (hb : ∀ n, Nonempty ((towerA S E n).obj.V ≃+ ZMod (2 ^ n) × ZMod (2 ^ n)))
    (invv : ∀ v : placesS S,
      Ext (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext (trivialZDisc (HrealS S)) ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2
      →+ Λ₂)
    (hinjv : ∀ v, Function.Injective (invv v)) (hinjR : Function.Injective invR)
    (hgood : GoodRedOutside S E) (hPR : PRKummerAt S E h2) : KummerSelfAnnihilatingPR S E h2 ep invv invR := by
  have hPR' := hPR hgood
  refine ⟨fun v n => ?_, fun n => ?_⟩
  · obtain ⟨e', halt', hset⟩ := hPR'.1 v n
    obtain ⟨b⟩ := hb n
    obtain ⟨k, k', hk, hk'⟩ := exists_zsmul_weilPairingData n b (ep n) (e' n) (halt n) halt'
    rw [hset]
    ext x
    refine forall₂_congr fun y _ => ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rw [weilCupLoc_zsmul e' ep v n k' hk' x y, h0, smul_zero, map_zero, neg_zero]
    · have hc : weilCupLoc S E ep v n x y = 0 :=
        hinjv v (by rw [map_zero]; exact neg_eq_zero.1 h0)
      rw [weilCupLoc_zsmul ep e' v n k hk x y, hc, smul_zero]
  · obtain ⟨e', halt', hset⟩ := hPR'.2 n
    obtain ⟨b⟩ := hb n
    obtain ⟨k, k', hk, hk'⟩ := exists_zsmul_weilPairingData n b (ep n) (e' n) (halt n) halt'
    rw [hset]
    ext x
    refine forall₂_congr fun y _ => ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rw [weilCupR_zsmul e' ep n k' hk' x y, h0, smul_zero, map_zero, neg_zero]
    · have hc : weilCupR S E ep n x y = 0 :=
        hinjR (by rw [map_zero]; exact neg_eq_zero.1 h0)
      rw [weilCupR_zsmul ep e' n k hk x y, hc, smul_zero]

end ZInQ.Contrib.GaloisPT

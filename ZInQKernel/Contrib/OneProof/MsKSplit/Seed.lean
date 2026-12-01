import ZInQKernel.Contrib.OneProof.MsKSplit.Hint

/-!
# The `K`-split seed from the coefficient ring, `hint` and the packet models

Assembly of the seed inputs of `kSplitSeed_of_selection` (App G, tex 10288–10297,
10319–10344, 10437–10441):

* the ring `O` is `coefRing` (PROVED: `hodd`, `hz`, `hhalf`, `hηO`);
* `hint` is `Hp_mem_of_source` (PROVED), with `a_q ≡ q + 1 (mod 4)` from `apModFour_curve`
  (the curve of the source is `curve (k ℓ)`, `qtwist_Ecurve`) and the coprimality modulus
  `D.m₂` having exactly the support primes;
* the packets at the fresh `K`-split primes are the hypothesis `PacketModels`: the constituent
  model, Fourier data, stage, faithfulness, old span, shift, block realization, determinant,
  finite field with `htr`, and `hhecke` at every fresh `K`-split prime. This is the remaining
  manuscript content (NOT proved here).

Results (PROVED): `qtwist_Ecurve`, `srcAp_modFour`, `seedInputs_of_packetModels`,
`kSplitSeed_of_packetModels`, `coord_support_prime`, `coord_m₂_primes`,
`evenSeed_of_packetModels`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsKSplit

open ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KSplit
  ZInQ.Manuscript.RC.KSplitSeed ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.KSplitSeedDischarge ZInQ.Manuscript.RC.CompanionUnit
  ZInQ.Manuscript.RC.AddressLeaf

/-- The transported curve `E^k` is `curve (k ℓ)` (PROVED). -/
theorem qtwist_Ecurve (ℓ : ℕ) (k : ℤ) :
    ZInQ.Contrib.CloudB3RC53.qtwist (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (k : ℚ) =
      ZInQ.Manuscript.curve ((k * ℓ : ℤ) : ℚ) := by
  ext <;> simp [ZInQ.Contrib.CloudB3RC53.qtwist, ZInQ.Manuscript.curve, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> ring

/-- `a_q ≡ q + 1 (mod 4)` at the primes prime to `M`, when `M` contains the primes of `6 k ℓ`
(PROVED from `apModFour_curve`). -/
theorem srcAp_modFour (ℓ : ℕ) (k : ℤ) (M : ℕ)
    (hbad : ∀ q : ℕ, q.Prime → q ∣ 6 * (k * ℓ).natAbs → q ∣ M) (q : ℕ) (hq : q.Prime)
    (hqM : q.Coprime M) : srcAp ℓ k q ≡ q + 1 [ZMOD 4] := by
  unfold srcAp
  rw [qtwist_Ecurve]
  exact apModFour_curve (k * ℓ) M hbad q hq hqM

section Seed

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {hk : W.kfin < 0}
  {S : Finset ℕ} (G : GenuineEvenSource C hk S)

/-- **The remaining manuscript content**: a packet with inputs at every fresh `K`-split prime,
over the coefficient ring. -/
def PacketModels (B : ℕ) : Prop :=
  ∀ p : ℕ, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    p ∉ S → p.Coprime D.m₂ → jacobiSym W.kfin p = 1 →
      Nonempty (PacketInputs D G coefRing.toSubring B p)

/-- **The seed inputs from the packet models** (PROVED): the ring, its four conditions and
`hint` are discharged. -/
def seedInputs_of_packetModels
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    (hSp : ∀ q ∈ S, q.Prime) (hM : ∀ q, q.Prime → (q ∣ D.m₂ ↔ q ∈ S)) {B : ℕ}
    (hpk : PacketModels D G B) : SeedInputs D G B where
  O := coefRing.toSubring
  hodd := coefRing_odd_inv
  hz := hz_of_source G
  hhalf := coefRing_half_not_mem
  hηO := hηO_of_source G
  hint := by
    intro p hp hpS _ _ n
    refine Hp_mem_of_source G hlow hSp hM (fun q hq hqS => ?_) p hp hpS n
    refine srcAp_modFour ℓ W.kfin D.m₂ (fun q' hq' hd => D.bad₂ q' hq' hd) q hq ?_
    exact (Nat.Prime.coprime_iff_not_dvd hq).mpr fun h => hqS ((hM q hq).mp h)
  packets := hpk

/-- **The `K`-split seed from the selection and the packet models** (PROVED). -/
theorem kSplitSeed_of_packetModels {C₀ : CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar) (hkA : W.kfin = A.k)
    (hC : C.Lstar = C₀.Lstar) (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ S)
    (hSp : ∀ q ∈ S, q.Prime) (hM : ∀ q, q.Prime → (q ∣ D.m₂ ↔ q ∈ S)) {B : ℕ}
    (hpk : PacketModels D G B) : KSplitSeed W D (RevGen S G.r) :=
  kSplitSeed_of_selection D G A hkA hC hS
    (seedInputs_of_packetModels D G (hlow_of_selection_final A hk hkA G hC hS) hSp hM hpk)

end Seed

/-! ## The labels of the coordinate inputs -/

section Coord

variable {ℓ : ℕ} {W : WData ℓ}

theorem coord_support_prime (I : CoordInputs W) : ∀ q ∈ I.T, q.Prime := by
  intro q hq
  rcases Finset.mem_union.mp hq with h | h
  · exact I.support_prime q (I.unit_sub h)
  · exact Nat.prime_of_mem_primeFactors h

/-- The coprimality modulus of the coordinate labels has exactly the support primes, once `2`
is in the support (PROVED from `mem_of_prime_dvd_modOf`). -/
theorem coord_m₂_primes (I : CoordInputs W) (h2 : 2 ∈ I.T) :
    ∀ q, q.Prime → (q ∣ I.labelData.m₂ ↔ q ∈ I.T) := by
  intro q hq
  constructor
  · exact fun h => mem_of_prime_dvd_modOf (coord_support_prime I) h2 hq h
  · exact fun h => dvd_modOf_of_mem h

/-- **The even seed of the address leaf from the packet models** (PROVED): the hypothesis `hQ`
of `evenSeed_of_selection`, with the ring and `hint` discharged. -/
theorem evenSeed_of_packetModels (I : CoordInputs W)
    {C₀ : CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {Sold Tr : Finset ℕ}
    {hstar : ℤ} (A : Selection C₀ Sold Tr hstar) (hkA : W.kfin = A.k) (hC₀ : C₀.Lstar = W.Lstar)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ I.T) {B : ℕ}
    (hpk : ∀ (C : CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) (hk : W.kfin < 0)
      (G : GenuineEvenSource C hk I.T), C.Lstar = W.Lstar → PacketModels I.labelData G B) :
    ∀ (C : CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) (hk : W.kfin < 0)
      (G : GenuineEvenSource C hk I.T), C.Lstar = W.Lstar →
        KSplitSeed W I.labelData (RevGen I.T G.r) := by
  intro C hk G hC
  exact kSplitSeed_of_packetModels I.labelData G A hkA (hC.trans hC₀.symm) hS
    (coord_support_prime I) (coord_m₂_primes I (two_mem_support G)) (hpk C hk G hC)

end Coord

end ZInQ.Manuscript.RC.MsKSplit

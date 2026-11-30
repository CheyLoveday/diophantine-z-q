import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Euler

/-! # Kato 8.12 transport: from Kato's norm relation to `KatoNorm812c`

* `katoNorm812_transport` (generic `T, ρ`) and `katoNorm812c_of_kato` (for `KatoZetaData`): the
  world's norm relation `KatoNorm812c` follows from
  - a family `zK D n ∈ H¹(ℤ[ζ_{2^{n+2} D}, 1/2], T)` in Kato's ring-level cohomology (`katoH1Kato`),
  - its link `hzK` with the world's elements (`Ψ = katoWorldToKato` of the world's layer is the
    restriction of `zK` to the generic point),
  - Kato's Prop. 8.12 at the generic point `hPK`: the corestriction from `ℚ(μ_{m'})` to `ℚ(μ_m)` of
    `zK D'` is the Euler product (`katoEulerFProd`) applied to `zK D` — the reading of Kato's norm map
    as field corestriction along the injective restriction to the generic point (`KatoNormRel`), and
  - the C4 statement `KatoFrobCompat` for the conjugation family `conj`.
-/

open CategoryTheory
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.KatoGaloisCoinduction

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T] (ρ : Gal(katoGTOmega/ℚ) →* T →ₗ[ℤ_[2]] T)
  (hc : KatoContinuous T ρ) (M : ℕ) [NeZero M]

/-- **The transport** (generic coefficients). -/
theorem katoNorm812_transport (conj : KatoConjFamily T ρ hc)
    (hC4 : ∀ (D : ℕ+) (hodd : Odd (D : ℕ)), KatoFrobCompat T ρ hc M D hodd conj)
    (z : ∀ D : ℕ+, katoZSHgen T ρ hc M D) (a : ℕ → ℤ)
    (zK : ∀ (D : ℕ+) (n : ℕ), katoH1Kato (katoCycF (2 ^ (n + 2) * (D : ℕ))) T ρ hc)
    (hzK : ∀ (D : ℕ+) (hodd : Odd (D : ℕ)) (n k : ℕ),
      katoWorldToKato T ρ hc M D hodd n k (katoZSHComp T ρ hc M (z D) n k) =
        katoH1KatoRes (katoCycF (2 ^ (n + 2) * (D : ℕ))) T ρ hc (zK D n) k)
    {D D' : ℕ+} (h : (D : ℕ) ∣ D') (hD' : Odd (D' : ℕ)) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, Odd ℓ → ℓ.Prime ∧ ℓ.Coprime (D : ℕ))
    (hPK : ∀ n k : ℕ,
      letI := katoCycAlg n h
      haveI := katoCycAlg_tower n h
      haveI : Normal (katoCycF (2 ^ (n + 2) * (D : ℕ))) (katoCycF (2 ^ (n + 2) * (D' : ℕ))) :=
        Normal.tower_top_of_normal ℚ _ _
      katoFieldCor (katoCycF (2 ^ (n + 2) * (D : ℕ))) (katoCycF (2 ^ (n + 2) * (D' : ℕ))) T ρ hc k
          (katoH1KatoRes (katoCycF (2 ^ (n + 2) * (D' : ℕ))) T ρ hc (zK D' n) k) =
        katoEulerFProd T ρ hc conj D n k a S
          (katoH1KatoRes (katoCycF (2 ^ (n + 2) * (D : ℕ))) T ρ hc (zK D n) k)) :
    katoShapProjH T ρ hc M h (z D') = katoEulerProd T ρ hc M D a S (z D) := by
  have hodd : Odd (D : ℕ) := Odd.of_dvd_nat hD' h
  apply Subtype.ext
  funext n k
  change katoZSHComp T ρ hc M (katoShapProjH T ρ hc M h (z D')) n k =
    katoZSHComp T ρ hc M (katoEulerProd T ρ hc M D a S (z D)) n k
  apply katoWorldToKato_injective T ρ hc M D hodd n k
  rw [katoShapProjH_layer, katoEulerProd_layer,
    katoWorldToKato_eulerProd T ρ hc M conj D hodd (hC4 D hodd) n k a S hS, hzK D hodd n k]
  unfold katoShapProjLayer
  rw [katoWorldToKato_proj T ρ hc M n k hodd hD' h, hzK D' hD' n k]
  exact hPK n k

theorem katoNewPrimes_spec {E' : WeierstrassCurve ℚ} (W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E')
    (hN : W.N ≠ 0) {D D' : ℕ} (hD : D ≠ 0) {ℓ : ℕ} (hℓ : ℓ ∈ katoNewPrimes W D D') :
    ℓ.Prime ∧ ℓ.Coprime D := by
  unfold katoNewPrimes at hℓ
  rw [Finset.mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors] at hℓ
  obtain ⟨⟨hp, -, -⟩, hn⟩ := hℓ
  refine ⟨hp, (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => hn ⟨hp, ?_, ?_⟩⟩
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hd 2) W.N
  · exact mul_ne_zero (mul_ne_zero two_ne_zero hD) hN

/-- **Kato 8.12 transport (T1)**: `KatoNorm812c` for a `KatoZetaData`. The index set
`katoNewPrimes W D D'` = primes of `D'` not dividing `2 D N` is Kato's `S' ∖ S` (Prop. 8.12, p. 186)
for `S` = primes of `2 · 2^{n+2} D · N`, `S'` the same at `D'`: the zeta data's `ξ` is a combination
of elements of `SL₂(ℤ)` (`KatoZetaData.ξ`), for which Kato requires `S ⊇ prime(mN)` ((5.1.1),
p. 152), so no prime of `N` lies in `S' ∖ S` and no Euler factor is omitted. From Kato's element family
`zK`, its link `hzK` with the world's elements, Kato's Prop. 8.12 at the generic point `hPK`
(posited), and the C4 statement for the conjugation family `conj`. -/
theorem katoNorm812c_of_kato {E' : WeierstrassCurve ℚ} [E'.IsElliptic]
    {W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
    (hN : W.N ≠ 0) (conj : KatoConjFamily (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L))
    (hC4 : ∀ (D : ℕ+) (hodd : Odd (D : ℕ)),
      KatoFrobCompat (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L) M D hodd conj)
    (zK : ∀ (D : ℕ+) (n : ℕ),
      katoH1Kato (katoCycF (2 ^ (n + 2) * (D : ℕ))) (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L))
    (hzK : ∀ (D : ℕ+) (hodd : Odd (D : ℕ)) (n k : ℕ),
      katoWorldToKato (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L) M D hodd n k
          (katoZSHComp (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L) M (Z.z D) n k) =
        katoH1KatoRes (katoCycF (2 ^ (n + 2) * (D : ℕ))) (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L)
          (zK D n) k)
    (hPK : ∀ (D D' : ℕ+) (h : (D : ℕ) ∣ D'), Odd (D' : ℕ) → (D' : ℕ).Coprime (Z.c * Z.ds) →
      ∀ n k : ℕ,
        letI := katoCycAlg n h
        haveI := katoCycAlg_tower n h
        haveI : Normal (katoCycF (2 ^ (n + 2) * (D : ℕ))) (katoCycF (2 ^ (n + 2) * (D' : ℕ))) :=
          Normal.tower_top_of_normal ℚ _ _
        katoFieldCor (katoCycF (2 ^ (n + 2) * (D : ℕ))) (katoCycF (2 ^ (n + 2) * (D' : ℕ)))
            (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L) k
            (katoH1KatoRes (katoCycF (2 ^ (n + 2) * (D' : ℕ))) (↥Z.L.L) (katoL1Rep W Z.L)
              (katoL1Cont Z.L) (zK D' n) k) =
          katoEulerFProd (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L) conj D n k W.a
            (katoNewPrimes W D D')
            (katoH1KatoRes (katoCycF (2 ^ (n + 2) * (D : ℕ))) (↥Z.L.L) (katoL1Rep W Z.L)
              (katoL1Cont Z.L) (zK D n) k)) :
    KatoNorm812c Z := by
  intro _ D D' h hD' hcop
  exact katoNorm812_transport (↥Z.L.L) (katoL1Rep W Z.L) (katoL1Cont Z.L) M conj hC4 Z.z W.a zK hzK h
    hD' (katoNewPrimes W D D') (fun ℓ hℓ _ => katoNewPrimes_spec W hN D.ne_zero hℓ)
    (hPK D D' h hD' hcop)

end ZInQ.Manuscript.RC.KatoSupport

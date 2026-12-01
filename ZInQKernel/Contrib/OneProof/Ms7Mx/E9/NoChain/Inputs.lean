import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Pres
import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Class

/-!
# The Heegner inputs of a no-chain stage from the inputs of the producer

Manuscript `diophantine_zq.tex`: the companion leaf (tex 2595–2603), the finite character of `Δ_f`
(tex 2847–2855), the actual anchored Heegner points (tex 2914–2936) and the support of the stage
(tex 3455–3463), at a stage of the no-chain presentation (tex 4150).

`Ms7E9.NoChainE2Inputs N t` asks the inputs of lane E2's construction of the actual class at the
stage `t + 1` that do not follow from `N`. For the no-chain presentation `noChainPresOf I` they are
supplied as in the tree's `Ms4Repair.e2ChainInputsS_of_nil` (the base conductor is
`r_{t+1}` times the primes `q` with `λ_q(x) = 1`), over the text's support:

* **`noChainE2InputsOf`** (definition): the inputs, from the Cai–Chen–Liu data of the producer
  (its fields passed through unchanged), the companion fact and `r_{t+1} ∤ k`.

Kinds: definitions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.CloudB3E2.ChainActual

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- A graph prime with `λ_q(x) = 1` has its places in the text's support (tex 2847–2855,
3455–3463). Kind: PROVED. -/
theorem active_mem_noChain (I : NoChainInputs (D := D) (x := x) G) (s : ℕ) {q : ℕ}
    (hq : q ∈ F.Q) (h1 : F.lam q x = 1) (v : HeightOneSpectrum (𝓞 C.K))
    (hv : ((q : ℕ) : 𝓞 C.K) ∈ v.asIdeal) : v ∈ (noChainPresOf I).S₀ s := by
  obtain ⟨m, hm⟩ := dvd_h_of_used hq h1
  refine Or.inl (Or.inr ?_)
  change ((F.h x : ℤ) : 𝓞 C.K) ∈ v.asIdeal
  rw [hm, Int.cast_mul, Int.cast_natCast]
  exact v.asIdeal.mul_mem_right _ hv

/-- **The Heegner inputs of the stage `t + 1` of the no-chain presentation** (tex 2595–2603,
2847–2855, 2914–2936, 3455–3463): the construction of `Ms4Repair.e2ChainInputsS_of_nil` over the
text's support; the fields of the Cai–Chen–Liu data are passed through unchanged.
Kind: definition. -/
def noChainE2InputsOf (I : NoChainInputs (D := D) (x := x) G)
    (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C) (hcomp : CompanionFact D)
    (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (t : ℕ) :
    Ms7E9.NoChainE2Inputs (noChainPresOf I) t :=
  have hk0 : D.kfin < 0 := hcomp.1
  have hksq : Squarefree D.kfin := hcomp.2.1
  have hk4 : D.kfin % 4 = 1 := hcomp.2.2.2.2.2.1
  have hdisc : discr C.K = D.kfin := discr_of_sqrt (noChainPresOf I).hr (noChainPresOf I).hgen
    hk0 hksq hk4
  have hr := G.r_prime (t + 1)
  have hprime : ∀ q ∈ F.Q, Nat.Prime q ∧ q ≠ 2 := fun q hq => ⟨(I.hF q hq).1, (I.hF q hq).2.1⟩
  { cp := cd.cp
    emb := cd.emb
    κ := cd.κ
    print := cd.print
    hk0 := hk0
    hksq := hksq
    hk4 := hk4
    hk3 := hcomp.2.2.2.1
    hprime := hprime
    d := thetaCond F x (G.r (t + 1))
    hd := Nat.pos_of_ne_zero (thetaCond_ne_zero F x hr hprime)
    hd2 := by
      rw [hdisc]
      refine Nat.Coprime.mul_left (coprime_two_N_disc hr (G.r_not_twoN (t + 1)) (hrk t)) ?_
      refine Nat.Coprime.prod_left fun q hq => ?_
      have hqQ := Finset.mem_of_mem_filter q hq
      obtain ⟨hqp, -, hqS, -, -⟩ := I.hF q hqQ
      exact coprime_two_N_disc hqp (fun h => hqS (I.hS2N q hqp h))
        (fun hd => hqS (I.hkS q hqp hd))
    hfd := dvd_refl _
    hdS0 := by
      intro v hv
      have hv' : ((G.r (t + 1) : ℕ) : 𝓞 C.K) *
          ((∏ q ∈ F.Q.filter (fun q => F.lam q x = 1), q : ℕ) : 𝓞 C.K) ∈ v.asIdeal := by
        simpa [thetaCond, Nat.cast_mul] using hv
      rcases v.isPrime.mem_or_mem hv' with h1 | h1
      · apply (noChainPresOf I).hSr (t + 1)
        apply G.toFamily.Sr_r (t + 1)
        change (((G.r (t + 1) : ℕ) : ℤ) : 𝓞 C.K) ∈ v.asIdeal
        exact_mod_cast h1
      · rw [Nat.cast_prod] at h1
        obtain ⟨q, hq, hqv⟩ := (Ideal.IsPrime.prod_mem_iff (hp := v.isPrime)).1 h1
        exact active_mem_noChain I (t + 1) (Finset.mem_of_mem_filter q hq)
          (Finset.mem_filter.1 hq).2 v hqv
    hgood := fun v hv => goodReduction_off_pinned I.hℓ I.hN v hv }

end ZInQ.Contrib.OneProof.Ms7Mx.E9

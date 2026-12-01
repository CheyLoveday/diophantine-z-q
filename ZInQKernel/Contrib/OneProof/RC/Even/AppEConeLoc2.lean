import ZInQKernel.Contrib.OneProof.RC.Even.AppELocH2Compare
import ZInQKernel.Contrib.OneProof.RC.Even.AppELocWeilTorsion

/-!
# Appendix E, cone clause 2: the uniform local bound at 2

For `ℓ` and `N`, one power series `F₂` over `ℤ_[2]` with nonzero constant coefficient bounds the
length of the localised local cohomology `katoELH2loc ℓ _ fam x 𝔭` at every height-one prime `𝔭` of
`lamHalf`, uniformly in the members `(fam, x)` of the binary families of level `N`. All PROVED from
the cited row `NSWDualQ2` and the headline leaves `MilneEC2Prop81All`, `MilneADT_I_3_3 2` and the
Weil pairing data:
* `katoLocLim_poly_member` — (5) for each member, the bound on `Hom_{G₂}(A_k, μ)` coming from the
  Weil pairing;
* `ellCone_loc2_bound` — the deliverable: there are finitely many local quadratic types at `2`
  (`finite_locQuadType`); for each realised type a realising member gives `R_c`; members of the same
  type share the annihilator (`katoLocLim_kill_transfer_of_locQuadType`); `F₂ := ∏_c R_c²`.

P2 consumes the cited row NSWDualQ2 only; it does not use hSixW's LocalDualityH2 / invv at v = 2,
and asserts no compatibility between NSWDualQ2's isomorphism and the inv ∘ cup pairing.
-/

namespace ZInQ.Manuscript.RC.Even.LocDual

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.MilneII29Printed ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even.LocQuad

section ConeLoc2

attribute [local instance] katoGLTop katoGLDiscrete katoK16Ell_isElliptic katoK16EllM_neZero

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

/-- **(5) for one member of a binary family** (PROVED: `katoLocLim_poly` with the bound of
`katoLocHomInv_bounded`). -/
theorem katoLocLim_poly_member (hND : NSWDualQ2) (hM81 : MilneEC2Prop81All)
    (hM2 : MilneADT_I_3_3 2)
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    ∃ (R : Polynomial ℤ_[2]) (N₀ : ℕ), R.Monic ∧ R.natDegree ≤ 2 ∧ R.coeff 0 ≠ 0 ∧
      ∀ m : katoGPLocLimTarget (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x) 2,
        (ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv
          ((2 : PowerSeries ℤ_[2]) ^ N₀ * (R : PowerSeries ℤ_[2]))) • m = 0 :=
  katoLocLim_poly (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
    (isOpen_ker_familyChar Qb fam x) hND
    (katoLocHomInv_bounded ℓ hM81 hM2 hWP fam x (isOpen_ker_familyChar Qb fam x))

/-- The constant coefficient of a polynomial viewed as a power series (PROVED). -/
theorem constantCoeff_coe_polynomial (R : Polynomial ℤ_[2]) :
    PowerSeries.constantCoeff (R : PowerSeries ℤ_[2]) = R.coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]

/-- **The uniform bound for cone clause 2** (PROVED). -/
theorem ellCone_loc2_bound (ℓ : ℕ) [NeZero ℓ] (N : ℕ) (hND : NSWDualQ2) (hM81 : MilneEC2Prop81All)
    (hM2 : MilneADT_I_3_3 2)
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n) :
    ∃ F₂ : PowerSeries ℤ_[2], PowerSeries.constantCoeff F₂ ≠ 0 ∧
      ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal ↥lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
        (algebraMap _ (Localization.AtPrime 𝔭)) (ZInQ.Manuscript.RC.Even.Assembled.lamOf F₂) ≠ 0 ∧
        Module.length (Localization.AtPrime 𝔭) (katoELH2loc ℓ (NeZero.ne ℓ) fam x 𝔭) ≤
          Module.length (Localization.AtPrime 𝔭)
            (Localization.AtPrime 𝔭 ⧸ Ideal.span
              {(algebraMap _ (Localization.AtPrime 𝔭)) (ZInQ.Manuscript.RC.Even.Assembled.lamOf F₂)}) := by
  classical
  have _iFin : Finite (LocQuadType 2) := finite_locQuadType 2
  let _iFt : Fintype (LocQuadType 2) := Fintype.ofFinite _
  -- the member data
  have hpoly := fun p : (Σ fam : BinaryFamily N, Fin fam.b → ZMod 2) =>
    katoLocLim_poly_member ℓ hND hM81 hM2 hWP p.1 p.2
  choose Rp Np hRp using hpoly
  let cls : (Σ fam : BinaryFamily N, Fin fam.b → ZMod 2) → LocQuadType 2 :=
    fun p => locQuadType 2 (p.1.h p.2) (binaryFamily_h_ne_zero p.1 p.2)
  let Rc : LocQuadType 2 → Polynomial ℤ_[2] := fun c =>
    if h : ∃ p, cls p = c then Rp (Classical.choose h) else 1
  have hRc0 : ∀ c, (Rc c).coeff 0 ≠ 0 := by
    intro c
    by_cases h : ∃ p, cls p = c
    · simp only [Rc, dite_eq_left h]
      exact (hRp _).2.2.1
    · simp only [Rc, dite_eq_right h, Polynomial.coeff_one_zero]
      exact one_ne_zero
  let F₂ : PowerSeries ℤ_[2] := ∏ c, ((Rc c : Polynomial ℤ_[2]) : PowerSeries ℤ_[2]) ^ 2
  have hF₂0 : PowerSeries.constantCoeff F₂ ≠ 0 := by
    simp only [F₂, map_prod, map_pow, constantCoeff_coe_polynomial]
    exact Finset.prod_ne_zero_iff.mpr (fun c _ => pow_ne_zero 2 (hRc0 c))
  have hF₂ne : F₂ ≠ 0 := fun h => hF₂0 (by rw [h, map_zero])
  refine ⟨F₂, hF₂0, fun fam x 𝔭 _ _ => ⟨?_, ?_⟩⟩
  · exact ZInQ.Manuscript.RC.Even.ConeLam.algebraMap_atPrime_ne_zero 𝔭
      (ZInQ.Manuscript.RC.Even.ConeLam.lamOf_ne_zero hF₂ne)
  · let p : (Σ fam : BinaryFamily N, Fin fam.b → ZMod 2) := ⟨fam, x⟩
    have hex : ∃ q, cls q = cls p := ⟨p, rfl⟩
    let q := Classical.choose hex
    have hq : cls q = cls p := Classical.choose_spec hex
    have hRcp : Rc (cls p) = Rp q := dite_eq_left hex
    -- the annihilator of the realising member kills the local limit of `(fam, x)`
    have hkill := katoLocLim_kill_transfer_of_locQuadType ℓ fam x q.1 q.2
      (isOpen_ker_familyChar Qb fam x) (isOpen_ker_familyChar Qb q.1 q.2) hq.symm (Rp q) (Np q)
      (hRp q).2.2.2
    -- `R_q²` divides `F₂`
    have hdvd : ((Rp q : Polynomial ℤ_[2]) : PowerSeries ℤ_[2]) ^ 2 ∣ F₂ := by
      have := Finset.dvd_prod_of_mem (fun c => ((Rc c : Polynomial ℤ_[2]) : PowerSeries ℤ_[2]) ^ 2)
        (Finset.mem_univ (cls p))
      rw [hRcp] at this
      exact this
    obtain ⟨G, hG⟩ := hdvd
    have hdvd' : (algebraMap _ (Localization.AtPrime 𝔭))
          (ZInQ.Manuscript.RC.Even.Assembled.lamOf (((Rp q : Polynomial ℤ_[2]) : PowerSeries ℤ_[2]) ^ 2)) ∣
        (algebraMap _ (Localization.AtPrime 𝔭)) (ZInQ.Manuscript.RC.Even.Assembled.lamOf F₂) := by
      rw [hG, ZInQ.Manuscript.RC.Even.ConeLam.lamOf_mul, map_mul]
      exact dvd_mul_right _ _
    refine le_trans ?_ (ZInQ.Manuscript.RC.Even.ConeLam.length_quot_span_mono 𝔭 hdvd')
    exact length_le_of_twoGen_killed 𝔭 (katoLocLim_twoGen (ellFamilyM ℓ fam) (Ecurve ℓ)
      (familyChar Qb fam x) _ hND) (Rp q) (hRp q).1.ne_zero (Np q) (hkill)

end ConeLoc2

end ZInQ.Manuscript.RC.Even.LocDual

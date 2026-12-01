import ZInQKernel.Contrib.OneProof.Ms2Calibration.PackageT

/-!
# `PackagePresentations` for every package, by the tame-inertia argument

Manuscript `diophantine_zq.tex`, tex 3566–3586 and 3679–3681.

For the package over the bounded character, `PackagePresentations` is proved outright in
`PackageT` (the congruence `r_i ≡ 1 (mod 2^{2i})` is chosen by Chebotarev, tex 3686–3689). An
arbitrary package records only that its moving character is onto `ℤ/2^{2i}` on inertia at the
place over `r_i`. Getting from there to a presentation datum takes the tame-inertia argument: a
`2`-primary character of an abelian extension, at a place of odd residue cardinality `q`, maps
inertia onto a quotient of the tame quotient, which is a quotient of `𝔽_q^×`, so its image has
order dividing `q − 1`.

* `TameInertiaTwoPower` (definition, the isolated statement): for every number field `K`,
  support `S`, place `v` with odd residue cardinality `q`, and character
  `χ : G_{K,S} → ℤ/2^n` with open kernel that is onto on the inertia group at `v`, one has
  `2^n ∣ q − 1`. This is local class field theory (the reciprocity map sends the local units onto
  the inertia group of the maximal abelian extension, and the principal units are pro-`p`), or
  equivalently the structure of tame inertia (the tame quotient of inertia injects into the
  residue units in every finite Galois extension). Neither is in the tree or in Mathlib. Source:
  J.-P. Serre, *Local Fields*, GTM 67: Ch. IV §2 (the injection `θ₀ : G₀/G₁ → k^×`) and the
  local reciprocity chapters. UNREAD; the exact proposition numbers must be checked against a
  lawful copy before the statement is used as a print.
* `two_pow_dvd_of_tameInertia` (PROVED): from `TameInertiaTwoPower`, `2^{2i} ∣ r_i − 1` for
  every genuine moving character whose place over `r_i` has residue field `𝔽_{r_i}` (degree
  one, which holds because `r_i` splits in `K`; the package does not record the degree).
* `pres_of_tameInertia`, **`packagePresentations_of_tameInertia`** (PROVED): the presentation
  datum at every moving prime, through the inputs' `frob_kummer`, for every package, from
  `TameInertiaTwoPower` and the degree-one condition at the moving places.

Kinds: definition (the isolated statement) and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap)
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript ZInQ.Manuscript.RC
open ZInQ.Contrib.OneProof.GenuineSelmerW

/-- **The tame-inertia bound** (isolated statement; local class field theory / tame inertia,
Serre, *Local Fields*, UNREAD): a character of `G_{K,S}` with values in `ℤ/2^n` and open kernel
that is onto on the inertia group at a place `v` of odd residue cardinality `q` has
`2^n ∣ q − 1`. Kind: definition (the statement). -/
def TameInertiaTwoPower : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) (χ : GKS K S →* Multiplicative (ZMod (2 ^ n))),
    IsOpen (χ.ker : Set (GKS K S)) → Odd (Nat.card (𝓞 K ⧸ v.asIdeal)) →
    (∀ y : ZMod (2 ^ n), ∃ σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion K),
      χ (locMap K S v σ) = Multiplicative.ofAdd y) →
    2 ^ n ∣ Nat.card (𝓞 K ⧸ v.asIdeal) - 1

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {Q : Finset ℕ}

/-- **`2^{2i} ∣ r_i − 1` from the tame-inertia bound** (tex 3585–3586), for a moving character
whose place over `r_i` has residue cardinality `r_i`. PROVED. -/
theorem two_pow_dvd_of_tameInertia (hT : TameInertiaTwoPower)
    (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (i : ℕ)
    (hdeg : Nat.card (𝓞 K ⧸ (Ψ.C.placeR (Ψ.r i)).asIdeal) = Ψ.r i) :
    (2 : ℤ) ^ (2 * i) ∣ ((Ψ.r i : ℕ) : ℤ) - 1 := by
  have hr := Ψ.r_prime i
  have hr2 : Ψ.r i ≠ 2 := (Ψ.r_good i).2.1
  have hodd : Odd (Nat.card (𝓞 K ⧸ (Ψ.C.placeR (Ψ.r i)).asIdeal)) := by
    rw [hdeg]; exact hr.odd_of_ne_two hr2
  have h := hT K (Ψ.C.Sr (Ψ.r i)) (Ψ.C.placeR (Ψ.r i)) (2 * i)
    (genuinePsi Ψ.C (Ψ.r i) (2 * i) (Ψ.ξ₀ i)) (Ψ.ψ_open i) hodd (Ψ.inertia_onto i)
  rw [hdeg] at h
  have h1 : 1 ≤ Ψ.r i := hr.one_lt.le
  have : ((Ψ.r i - 1 : ℕ) : ℤ) = ((Ψ.r i : ℕ) : ℤ) - 1 := by push_cast [Nat.cast_sub h1]; ring
  rw [← this]
  exact_mod_cast h

/-- **A presentation datum at `r_i` from the tame-inertia bound** (tex 3566–3586): the
congruence of `two_pow_dvd_of_tameInertia` and the inputs' `frob_kummer` at a Frobenius element
fixing `√D`. PROVED. -/
theorem pres_of_tameInertia (hT : TameInertiaTwoPower)
    (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (i : ℕ)
    (hdeg : Nat.card (𝓞 K ⧸ (Ψ.C.placeR (Ψ.r i)).asIdeal) = Ψ.r i) :
    Nonempty ((Ψ.I i).Pl (Ψ.r i)) := by
  have hg := Ψ.r_good i
  obtain ⟨h, hh, hs⟩ := hg.2.2.2.2
  obtain ⟨v, -⟩ := (Ψ.I i).frob_kummer (Ψ.r i) h hg hh hs (two_pow_dvd_of_tameInertia hT Ψ i hdeg)
  exact ⟨v⟩

variable [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **`PackagePresentations` for every package, by the tame-inertia argument**
(tex 3566–3586): from `TameInertiaTwoPower` and the degree-one condition at the places over the
moving primes. PROVED. -/
theorem packagePresentations_of_tameInertia (hT : TameInertiaTwoPower)
    (pkg : GenuineSelmerPackageK W)
    (hdeg : ∀ (Co Ce : ℤ) (F : Family) (hF : W.toRCData.FinalFamilyAt Co Ce F) (i : ℕ),
      Nat.card (𝓞 pkg.C.K ⧸ ((pkg.fam Co Ce F hF).Ψ.C.placeR
        ((pkg.fam Co Ce F hF).Ψ.r i)).asIdeal) = (pkg.fam Co Ce F hF).Ψ.r i) :
    ZInQ.Contrib.OneProof.MsCalibration.PackagePresentations pkg :=
  fun Co Ce F hF i => pres_of_tameInertia hT _ i (hdeg Co Ce F hF i)

end ZInQ.Contrib.OneProof.Ms2Calibration

import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.ReductionSymplectic

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ Near IsPrimeOver IsFrob)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsRootSystem)
open TateModuleReductionWeilPairing

namespace FamilyWeilFrobenius

theorem special {ℓ : ℕ} [Fact ℓ.Prime] (hSch : AbelianSchemeFibreProperties) (hOn : LOn) (hVal : LVal) (hSpecial : LSpecial ℓ) {g d : ℕ} {U : Univ g d}
    {ζ : ℕ → Qbar} {ε : ℤ} (C : Choice ℓ U ζ ε) {p q : ℕ} {v : AbsoluteValue Qbar ℝ} (hv : IsPrimeOver p v) (hp : p ≠ ℓ)
    (φ : U.R →+* Qbar) (hx : ∀ i, v (U.co φ i) ≤ 1) {σ : GalQ} (hσ : IsFrob v q σ) (hfix : σ ∘ U.co φ = U.co φ)
    (M : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) (hM : C.IsGal σ φ M) (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (τ : k →+* k)
    (hτ : ∀ x, τ x = x ^ q) : ∃ (ψ : U.R →+* k) (F : Fibre (toAbelianScheme U.𝒜) ψ) (S : Coord ℓ (g + g) F.B.Pt), τ.comp ψ = ψ ∧
      ∀ a, F.pt (cpt S (M.map (↑) *ᵥ a)) = sp τ ≫ F.pt (cpt S a) := by
  obtain ⟨O, hO, -, hu, hfr, hk⟩ := hVal p v hv
  obtain ⟨h, hh⟩ := hk k
  obtain ⟨s, hs⟩ := hfr q σ hσ
  have hℓ : IsUnit (ℓ : O) := hu ℓ fun t => hp ((Nat.prime_dvd_prime_iff_eq hv.prime Fact.out).1 t)
  obtain ⟨α, hα⟩ := ((hOn g d U).2 Qbar).2 O φ fun i => (hO _).2 (hx i)
  have hσφ : (σ : Qbar →+* Qbar).comp φ = φ := (hOn g d U).1 _ hfix
  have e₁ : (algebraMap O Qbar).comp s = (σ : Qbar →+* Qbar).comp (algebraMap O Qbar) := RingHom.ext fun a => (hs a).1
  have e₂ : h.comp s = τ.comp h := RingHom.ext fun a => by
    have := (hs a).2
    rw [← hh, RingHom.mem_ker, map_sub, map_pow, sub_eq_zero] at this
    exact this.trans (hτ _).symm
  have e₃ : s.comp α = α := RingHom.ext fun r => Subtype.ext (by
    have t := RingHom.congr_fun hσφ r
    rw [← hα] at t
    exact (hs _).1.trans t)
  obtain ⟨hc, -, hF⟩ := hSch g U.N U.R U.𝒜
  obtain ⟨⟨F⟩, hF'⟩ := hF _ (h.comp α)
  obtain ⟨S, hS⟩ := hSpecial g U.R O Qbar _ (toAbelianScheme U.𝒜) α h φ _ (C.fq φ) F (C.tate φ) hc (hF' F).1 hℓ hα.symm rfl
  refine ⟨_, F, S, by rw [← RingHom.comp_assoc, ← e₂, RingHom.comp_assoc, e₃], fun a => ?_⟩
  obtain ⟨y, -, hy₁, hy₂⟩ := hS a
  obtain ⟨z, -, hz₁, hz₂⟩ := hS (M.map (↑) *ᵥ a)
  have t := hM a
  rw [hσφ] at t
  have t' : sp (algebraMap O Qbar) ≫ z = sp (σ : Qbar →+* Qbar) ≫ sp (algebraMap O Qbar) ≫ y := by
    rw [← hy₁, ← hz₁]; exact t
  have e : z = sp s ≫ y := ext_of_injective (toAbelianScheme U.𝒜) (algebraMap O Qbar) Subtype.val_injective _ _ (by
    rw [t', ← Category.assoc, ← Category.assoc, sp_comp, sp_comp, e₁])
  rw [hy₂, hz₂, e, ← Category.assoc, ← Category.assoc, sp_comp, sp_comp, e₂]

end FamilyWeilFrobenius
open FamilyWeilFrobenius

theorem weil (ℓ : ℕ) [Fact ℓ.Prime] (hSch : AbelianSchemeFibreProperties) (hOn : LOn) (hVal : LVal) (hLift : HomomorphismMatrix ℓ) (hSpecial : LSpecial ℓ)
    (hWeil : LWeilFinite ℓ) : WeilFrobeniusTheorems ℓ := by
  intro d W g p v x f σ hv hp hx hint hσ hfix
  haveI : Fact p.Prime := ⟨hv.prime⟩
  have hpℓ : p ≠ ℓ := by
    have : ℓ + d + 1 ≤ p := hp
    omega
  obtain ⟨φ, rfl⟩ := (((hOn g d (W.U g)).2 Qbar).1 x).1 hx
  have hM : (W.D g).toChoice.IsGal σ φ ((W.family g).gal σ ((W.U g).co φ)) := (W.D g).gal_spec σ φ
  generalize (W.family g).gal σ ((W.U g).co φ) = M at hM ⊢
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · obtain ⟨ψ, F, S, -, hS⟩ := special hSch hOn hVal hSpecial _ hv hpℓ φ hint hσ hfix M hM (AlgebraicClosure (ZMod p)) (RingHom.id _)
      (fun x => by simp)
    have h1 : (1 : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = 1 := Matrix.map_one _ rfl rfl
    obtain rfl : M = 1 := (hLift g _ S).2.2.2.2.1 g M 1 fun a j => pt_injective F (by
      rw [hS, h1, Matrix.one_mulVec]
      have : sp (RingHom.id (AlgebraicClosure (ZMod p))) = 𝟙 _ := Spec.map_id _
      rw [this, Category.id_comp])
    refine ⟨by rw [h1, toLin'_one]; exact Module.End.isSemisimple_id, (X - 1) ^ Fintype.card (HomologyBasisIndex g), ?_, fun z hz => ?_⟩
    · rw [Matrix.charpoly_one, Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one]
    · rw [map_pow, map_sub, aeval_X, map_one] at hz
      rw [sub_eq_zero.1 (pow_eq_zero_iff'.1 hz).1]
      simp
  · have hcard := GaloisField.card p f hf.ne'
    haveI : ExpChar (AlgebraicClosure (GaloisField p f)) p := ExpChar.prime hv.prime
    obtain ⟨ψ, F, S, hψ, hS⟩ := special hSch hOn hVal hSpecial _ hv hpℓ φ hint hσ hfix M hM (AlgebraicClosure (GaloisField p f))
      (iterateFrobenius _ p f) (fun x => iterateFrobenius_def ..)
    have hℓ : (ℓ : GaloisField p f) ≠ 0 := fun t =>
      hpℓ ((Nat.prime_dvd_prime_iff_eq hv.prime Fact.out).1 ((CharP.cast_eq_zero_iff _ p ℓ).1 t))
    have := hWeil g _ (GaloisField p f) _ ψ F S _ M hℓ (fun x => by rw [hcard]; exact iterateFrobenius_def ..) hψ hS
    rw [hcard, Nat.cast_pow] at this
    exact this

end AbelianMotives.ClassicalResults₂.VersalFamily

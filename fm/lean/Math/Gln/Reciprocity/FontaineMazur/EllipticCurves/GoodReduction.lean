import Gln.Reciprocity.FontaineMazur.EllipticCurves.LocalFactors
import Gln.Reciprocity.FontaineMazur.EllipticCurves.ValuationRing
import Gln.Reciprocity.FontaineMazur.EllipticCurves.TateModule
import Gln.AbelianVarieties.EllipticCurves.TameConductor

open WeierstrassCurve NumberField IsDedekindDomain IsLocalRing Matrix Polynomial Map
open scoped Classical

namespace FontaineMazurTheory.Elliptic

private theorem exists_reduction {Ω : Type} [Field Ω] [IsAlgClosed Ω] {A : ValuationSubring Ω} (V : WeierstrassCurve A) (unit : IsUnit V.Δ)
    {W : WeierstrassCurve Ω} {W' : WeierstrassCurve (ResidueField A)} (generic : V.baseChange Ω = W) (special : V.map (residue A) = W') :
    ∃ red : W.toAffine.Point →+ W'.toAffine.Point, ∀ m : ℕ, (m : ResidueField A) ≠ 0 → ∀ P, m • P = 0 → P ≠ 0 →
      red P ≠ 0 ∧ ∃ x y : A, (xc P = x ∧ yc P = y) ∧ xc (red P) = residue A x ∧ yc (red P) = residue A y := by
  subst generic
  have : HenselianLocalRing A := by rw [← A.valuationSubring_valuation]; infer_instance
  have : V.IsElliptic := ⟨unit⟩
  have : (V.baseChange Ω).IsElliptic := inferInstanceAs (V.map _).IsElliptic
  have : (V.baseChange Ω).IsIntegral A.valuation.integer := ⟨V.map (A.subtype.codRestrict A.valuation.integer A.valuation_le_one), rfl⟩
  have integers : A.valuation.Integers A :=
    ⟨Subtype.val_injective, A.valuation_le_one, fun x le => ⟨⟨x, A.mem_of_valuation_le_one x le⟩, rfl⟩⟩
  obtain ⟨red, -, kernel, coordinates⟩ := exists_red V integers (residue A) residue_surjective special
  have all (P) : P ∈ E₀ (V.baseChange Ω) A.valuation := by
    rw [E₀_eq_top _ (by rw [baseChange, map_Δ]; exact integers.one_of_isUnit unit)]; trivial
  refine ⟨red.comp ((AddMonoidHom.id _).codRestrict _ all), fun m hm P torsion ne => ?_⟩
  rw [← map_natCast (residue A), residue_ne_zero_iff_isUnit] at hm
  have out : P ∉ E₁ _ A.valuation := fun mem => ne (eq_zero_of_mem_E₁ _ (by simpa using integers.one_of_isUnit hm) mem torsion)
  have le := ((not_mem_E₁ _).1 out).2
  have affine := mt (kernel ⟨P, all P⟩).1 out
  exact ⟨affine, ⟨_, A.mem_of_valuation_le_one _ le⟩, ⟨_, A.mem_of_valuation_le_one _ (yCoord_mem_integer _ le)⟩, ⟨rfl, rfl⟩, coordinates _ _ _ affine rfl rfl⟩

section

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure K/K) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]}
  {R : Type} [CommRing R] [Algebra R K] [IsFractionRing R K] {A : ValuationSubring (AlgebraicClosure K)}

private theorem exists_isLocalHom (above : IsOver R A) :
    ∃ f : R →+* A, IsLocalHom f ∧ (algebraMap A _).comp f = (algebraMap K (AlgebraicClosure K)).comp (algebraMap R K) := by
  refine ⟨((algebraMap K _).comp (algebraMap R K)).codRestrict A fun r => (above _).2 ⟨r, rfl⟩, ⟨fun r unit => ?_⟩, rfl⟩
  obtain ⟨a, one⟩ := unit.exists_right_inv
  replace one : algebraMap K (AlgebraicClosure K) (algebraMap R K r) * a = 1 := congrArg Subtype.val one
  obtain ⟨s, eq⟩ := (above (algebraMap R K r)⁻¹).1 (by rw [map_inv₀, inv_eq_of_mul_eq_one_right one]; exact a.2)
  refine .of_mul_eq_one s (IsFractionRing.injective R K ?_)
  rw [_root_.map_mul, eq, _root_.map_one, mul_inv_cancel₀ fun zero => by simp [zero] at one]

theorem IsTateRep.of_isUnit [IsLocalRing R] [Finite (ResidueField R)] {V : WeierstrassCurve R} (h : IsTateRep (V.baseChange K) ρ)
    (unit : IsUnit V.Δ) (above : IsOver R A) (away : (ℓ : ResidueField R) ≠ 0) :
    (∀ σ, ActsAsPower A σ 1 → ρ σ = 1) ∧ ∀ σ, ActsAsPower A σ (Nat.card (ResidueField R)) →
      (ρ σ).trace = Nat.card (ResidueField R) + 1 - Nat.card (V.map (residue R)).toAffine.Point ∧ (ρ σ).det = Nat.card (ResidueField R) := by
  obtain ⟨b, basis, acts⟩ := h
  obtain ⟨f, _, comp⟩ := exists_isLocalHom above
  let _ := (ResidueField.map f).toAlgebra
  have : IsAlgClosed (ResidueField A) := by rw [← A.valuationSubring_valuation]; infer_instance
  have : V.IsElliptic := ⟨unit⟩
  obtain ⟨red, spec⟩ := exists_reduction (V.map f) (V.map f).isUnit_Δ (W := (V.baseChange K).baseChange (AlgebraicClosure K))
    (W' := (V.map (residue R)).baseChange (ResidueField A)) (congrArg V.map comp) rfl
  replace away : (ℓ : ResidueField A) ≠ 0 := by rwa [← map_natCast (ResidueField.map f), _root_.map_ne_zero]
  replace spec (n v) := spec (ℓ ^ n) (by simp [away]) _ (basis.torsion n v)
  have reduced : Inputs.IsTateBasis fun n => red.comp (b n) :=
    ⟨fun n v => (map_nsmul red ..).symm.trans (congrArg red (basis.succ n v)),
      fun n v => Iff.trans ⟨not_imp_not.1 fun ne => (spec n v ne).1, fun zero => by simp [zero]⟩ (basis.eq_zero n v)⟩
  have commutes {σ q} (power : ActsAsPower A σ q) (φ : ResidueField A →ₐ[ResidueField R] ResidueField A) (hφ : ∀ x, φ x = x ^ q) (n v) :
      ptMap _ φ (red (b n v)) = red (b n (ρ σ *ᵥ v)) := by
    by_cases zero : b n v = 0
    · simp only [← acts, zero, _root_.map_zero]
    have residues {x y : A} (eq : σ x = y) : φ (residue A x) = residue A y := by
      rw [hφ, eq_comm, ← sub_eq_zero, ← _root_.map_pow, ← _root_.map_sub, residue_eq_zero_iff, A.valuation_lt_one_iff]
      simpa [eq] using power x x.2
    obtain ⟨ne, x, y, ⟨hx, hy⟩, rx, ry⟩ := spec n v zero
    obtain ⟨ne', x', y', ⟨hx', hy'⟩, rx', ry'⟩ := spec n (ρ σ *ᵥ v) (by rwa [← acts, map_ne_zero_iff _ (ptMap_injective _)])
    refine pt_ext ((map_ne_zero_iff _ (ptMap_injective _)).2 ne) ne' ?_ ?_
    · rw [xCoord_ptMap, rx, rx', residues (y := x') (by rwa [← acts, xCoord_ptMap, hx] at hx')]
    · rw [yCoord_ptMap, ry, ry', residues (y := y') (by rwa [← acts, yCoord_ptMap, hy] at hy')]
  refine ⟨fun σ power => reduced.matrix_ext fun n v => (commutes power (.id ..) (by simp) n v).symm.trans ?_, fun σ power => ?_⟩
  · rw [one_mulVec, AddMonoidHom.comp_apply]
    cases red (b n v) <;> rfl
  have := Fintype.ofFinite (ResidueField R)
  have hφ (x) : FiniteField.frobeniusAlgHom (ResidueField R) (ResidueField A) x = x ^ Nat.card (ResidueField R) := by simp
  exact trace_det_frobenius _ hφ reduced (commutes power _ hφ)

end

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {W : WeierstrassCurve K} [W.IsElliptic]
  {ρ : Gal(AlgebraicClosure K/K) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} {𝔭 : HeightOneSpectrum (𝓞 K)}

theorem IsTateRep.of_isGood (h : IsTateRep W ρ) (good : IsGood W 𝔭) (away : (ℓ : 𝓞 K) ∉ 𝔭.asIdeal)
    (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) [𝔓.IsMaximal] [𝔓.LiesOver 𝔭.asIdeal] :
    (∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), ρ σ = 1) ∧
    ∀ σ : Gal(AlgebraicClosure K/K), (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
      (ρ σ).trace = traceAt W 𝔭 ∧ (ρ σ).det = Ideal.absNorm 𝔭.asIdeal := by
  obtain ⟨V, γ, model, -, eq, unit⟩ := exists_model W 𝔭
  obtain ⟨A, above, -, inertia, power⟩ := exists_place 𝔭 𝔓
  obtain ⟨unramified, frobenius⟩ := (h.of_smul_eq model).of_isUnit (unit.1 good) above (mt (natCast_residue_eq_zero 𝔭 ℓ).1 away)
  refine ⟨fun σ mem => unramified σ ((inertia σ).2 mem), fun σ hσ => ?_⟩
  rw [← card_residueField] at hσ ⊢
  refine (frobenius σ ((power σ _ Nat.card_pos.ne').2 hσ)).imp_left (·.trans ?_)
  rw [traceAt, eq, lpoly, if_neg (by rw [map_Δ]; exact ((unit.1 good).map _).ne_zero)]
  simp [coeff_one]

end FontaineMazurTheory.Elliptic

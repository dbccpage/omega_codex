import Gln.Reciprocity.FontaineMazur.Local.Parameters.PolynomialHypotheses
import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Examples

open Filter Topology Polynomial NumberField IsDedekindDomain FontaineMazurTheory.Character AlgebraicNumberTheory
open scoped Matrix

namespace FontaineMazurTheory.Local.Parameters

variable {ℓ r w m : ℕ} [Fact ℓ.Prime]

theorem isIrreducibleArithmetic_twist {Ω E : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field E] [NumberField E]
    {ρ ρ' : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)} (eq : ∀ g, (ρ' g).val = inverseCyclotomic Ω ℓ g ^ m • (ρ g).val)
    (cont : Continuous ρ) (pos : 0 < r)
    (irr : ∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (fin : {𝔭 : Ideal (𝓞 ℚ) | ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧ ∃ g ∈ 𝔓.inertia Gal(Ω/ℚ), ρ g ≠ 1}.Finite)
    (j : E →+* PadicAlgCl ℓ) (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (P : HeightOneSpectrum (𝓞 ℚ) → E[X])
    (poly : ∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → ∀ g : Gal(Ω/ℚ),
      (∀ x : 𝓞 Ω, g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) → ((Ideal.absNorm 𝔭.asIdeal : PadicAlgCl ℓ) ^ m • (ρ g⁻¹).val).charpoly = (P 𝔭).map j)
    (int : ∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n))
    (norm : ∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) :
    IsIrreducibleArithmetic ρ' w := by
  have tate := isTate_inverseCyclotomic Ω ℓ
  have c : Continuous fun g => (ρ' g).val := by
    simp only [eq]; exact (tate.isArithmetic.continuous.pow m).smul (Units.continuous_val.comp cont)
  refine ⟨Units.continuous_iff.2 ⟨c, by simp only [← map_inv]; exact c.comp continuous_inv⟩, pos,
    fun W k => irr W fun g v mem => ?_, E, _, ‹_›, j, ?_⟩
  · have := k g v mem
    rwa [eq, Matrix.smul_mulVec, W.smul_mem_iff (pow_ne_zero _ ((Group.isUnit g).map _).ne_zero)] at this
  have inj : Function.Injective place := Equiv.injective _
  filter_upwards [eventually_good {ℓ}, inj.tendsto_cofinite.eventually S.eventually_cofinite_notMem,
    (HeightOneSpectrum.asIdeal_injective.comp inj).tendsto_cofinite.eventually fin.eventually_cofinite_notMem] with p good out unr 𝔓 φ
  have lies := (liesOver_place 𝔓.isMaximal).2 𝔓.mem
  refine ⟨fun deg => Units.ext ?_, fun deg => ⟨P (place p), ?_, int _ out, ?_⟩⟩
  · have one : ρ φ = 1 := by_contra fun ne => unr ⟨_, 𝔓.isMaximal, lies, _, isFrobeniusPow_zero.1 deg, ne⟩
    have := tate.isArithmetic.unramified _ (deg.mem_inertiaOutside good) 1
    rw [one_mul, map_one] at this
    simp [eq, this, one]
  · rw [← poly _ out _ 𝔓.isMaximal lies φ.val⁻¹ fun x => by rw [absNorm_primesEquiv_symm]; simpa using deg x,
      eq, tate.apply (deg.isGoodFrobenius good), inv_inv, absNorm_primesEquiv_symm]
  · simpa only [place, absNorm_primesEquiv_symm, rpow_half] using norm _ out

theorem inverseCyclotomic_apply {Ω : Type} [Field Ω] [CharZero Ω] (g : Gal(Ω/ℚ)) :
    inverseCyclotomic Ω ℓ g = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter Ω ℓ g.toRingEquiv))⁻¹ :=
  map_units_inv (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) (cyclotomicCharacter Ω ℓ g.toRingEquiv)

open Checks.DeRhamExamples in
theorem exists_deRham_twist {F : Type} [Field F] [NumberField F] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
    (h : IsDeRham ρ) (m : ℕ) : ∃ ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ), IsDeRham ρ' ∧
      ∀ g, (ρ' g).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val :=
  ⟨twist ρ (-m), isDeRham_twist h _, fun g => by
    rw [twist_val, ← algebraMap_smul (PadicAlgCl ℓ), map_zpow₀, zpow_neg, zpow_natCast, ← inv_pow]; rfl⟩

theorem exists_arithmetic_twist (arithmetic : GeometricRepresentationsAreArithmetic)
    {ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)} (cont : Continuous ρ) (pos : 0 < r)
    (irr : ∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (fin : {𝔭 : Ideal (𝓞 ℚ) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure ℚ)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure ℚ/ℚ), ρ g ≠ 1}.Finite) (deRham : IsDeRham (F := ℚ) ρ) :
    ∃ (m w : ℕ) (ρ' : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)),
      (∀ g, (ρ' g).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val) ∧
      IsDeRham (F := ℚ) ρ' ∧ IsIrreducibleArithmetic ρ' w := by
  obtain ⟨E, _, _, j, m, w, S, P, poly, int, norm⟩ := arithmetic ℚ ℓ r ρ cont irr fin deRham
  obtain ⟨ρ', k, eq⟩ := exists_deRham_twist deRham m
  exact ⟨m, w, ρ', eq, k, isIrreducibleArithmetic_twist (ρ := ρ) (m := m) (fun g => by rw [inverseCyclotomic_apply]; exact eq g)
    cont pos irr fin j S P poly int norm⟩

end FontaineMazurTheory.Local.Parameters

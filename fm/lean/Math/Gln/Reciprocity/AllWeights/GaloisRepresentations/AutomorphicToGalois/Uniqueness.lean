import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.BrauerNesbitt
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Hypotheses
import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.Main

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.GaloisAwayFromEll

open FontaineMazurTheory FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Traces.Galois

section

variable {F : Type} (Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

theorem eventually_exists_frobenius : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ (g : Gal(Ω/F)) (𝔓 : Ideal (𝓞 Ω)), 𝔓.IsMaximal ∧
    𝔓.LiesOver v.asIdeal ∧ ∀ x : 𝓞 Ω, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : IsAlgClosure ℚ Ω := ⟨‹_›, .trans ℚ F Ω⟩
  refine (Automorphy.Completion.tendsto_residueChar.eventually (discr F).natAbs.divisors.eventually_cofinite_notMem).mono fun v good => ?_
  obtain ⟨φ, hφ⟩ := exists_isFrobeniusOver Ω v
  obtain ⟨g, -, h⟩ := hφ.exists_pow_eq fun dvd => good (Nat.mem_divisors.2 ⟨Int.natCast_dvd.1 dvd, Int.natAbs_ne_zero.2 (discr_ne_zero F)⟩)
  exact ⟨g, h⟩

variable {Ω} in
theorem eq_of_frobenius {X : Type} [TopologicalSpace X] [T2Space X] {f f' : Gal(Ω/F) → X} (cont : Continuous f) (cont' : Continuous f')
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g : Gal(Ω/F),
      (∀ x : 𝓞 Ω, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → f g⁻¹ = f' g⁻¹) : f = f' := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : IsAlgClosure ℚ Ω := ⟨‹_›, .trans ℚ F Ω⟩
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 (Automorphy.Completion.eventually_above h)).exists_finset
  refine cont.ext_on ((dense_goodFrobenius Ω (S ∪ (discr F).natAbs.divisors)).preimage (isOpenEmbedding_inclusion Ω F).isOpenMap) cont' ?_
  rintro s ⟨p, hp, good, frob⟩
  obtain ⟨v, rfl, above⟩ := exists_prime_below F hp frob
  obtain ⟨out, small⟩ := Finset.notMem_union.1 good
  have unramified : ¬(v.residueChar : ℤ) ∣ discr F := fun dvd =>
    small (Nat.mem_divisors.2 ⟨Int.natCast_dvd.1 dvd, Int.natAbs_ne_zero.2 (discr_ne_zero F)⟩)
  have one : Euler.residueDegree v = 1 := Nat.dvd_one.1 ((above.pow_mem_iff unramified 1).1 ⟨s, (pow_one _).symm⟩)
  obtain ⟨g, eq, 𝔓, max, lies, acts⟩ := above.exists_pow_eq unramified
  rw [one, pow_one] at eq
  obtain rfl : s = g⁻¹ := inclusion_injective eq
  exact not_not.1 (mt (hS _).2 out) v rfl 𝔓 max lies g acts

end

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ}
  {ρ ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P P₁ : AutomorphicRepresentationsGL.Cusp F (Fin r)}

theorem form_unique (pos : 0 < r) (h : Matches σ ρ P) (h₁ : Matches σ ρ P₁) : P = P₁ := by
  have same : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ t t' : Fin 1 → Fin r → ℂ, (∀ i, AutomorphicRepresentationsGL.HeckeM (P.loc v) (t i)) ∧
      (∀ j, AutomorphicRepresentationsGL.HeckeM (P₁.loc v) (t' j)) ∧ ∑ i, AutomorphicRepresentationsGL.ms (t i) = ∑ j, AutomorphicRepresentationsGL.ms (t' j) := by
    filter_upwards [h, h₁, eventually_exists_frobenius (F := F) (AlgebraicClosure F)] with v ⟨α, a, e⟩ ⟨β, b, e'⟩ ⟨g, 𝔓, max, lies, acts⟩
    exact ⟨fun _ => α, fun _ => β, fun _ => a, fun _ => b, Finset.sum_congr rfl fun _ _ => (e 𝔓 max lies g acts).symm.trans (e' 𝔓 max lies g acts)⟩
  obtain ⟨e, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one F 1 1 (fun _ => r) (fun _ => r) (fun _ => P) (fun _ => P₁) (fun _ => pos) (fun _ => pos) rfl same
  obtain ⟨_, iso⟩ := k 0
  exact LocalHarmonicAnalysis.multiplicityOne₄ F r P P₁ iso

theorem representation_unique (pos : 0 < r) (geometric : IsIrreducibleGeometric ρ) (cont : Continuous ρ₁) (h : Matches σ ρ P) :
    Matches σ ρ₁ P ↔ Isomorphic ρ ρ₁ := by
  refine ⟨fun h₁ => ?_, fun ⟨T, hT⟩ => Eventually.mono h fun v ⟨α, a, e⟩ => ⟨α, a, fun 𝔓 max lies g acts => ?_⟩⟩
  swap
  · rw [hT, charpoly_conj]
    exact e 𝔓 max lies g acts
  have : NeZero r := ⟨pos.ne'⟩
  have span := Linear.span_range_comp (Linear.IsSimple.span_eq_top (ρ := Linear.onColumns ((Units.coeHom _).comp ρ)) geometric.irreducible)
    Matrix.toLinAlgEquiv'.symm
  refine exists_conj_of_trace_eq (Eq.trans (congrArg (fun u => Submodule.span (PadicAlgCl ℓ) (Set.range u)) (funext fun g => ?_)) span)
    (congrFun (eq_of_frobenius (f := fun g => (ρ g).val.trace) (f' := fun g => (ρ₁ g).val.trace)
      (Units.continuous_val.comp geometric.continuous).matrix_trace (Units.continuous_val.comp cont).matrix_trace ?_))
  · exact (Matrix.toLinAlgEquiv'.symm_apply_apply _).symm
  filter_upwards [h, h₁] with v ⟨α, a, e⟩ ⟨β, b, e'⟩ 𝔓 max lies g acts
  exact trace_eq_of_roots_eq σ.toRingHom ((e 𝔓 max lies g acts).trans ((RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM a b).trans (e' 𝔓 max lies g acts).symm))

end ReciprocityAllWeights.GaloisAwayFromEll

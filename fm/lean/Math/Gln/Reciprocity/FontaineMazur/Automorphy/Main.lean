import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.Reduction
import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Bound
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.ConverseTheorem
import Gln.Reciprocity.FontaineMazur.Automorphy.AuxiliaryFields.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.Descent.Main

open NumberField Filter

namespace FontaineMazurTheory

namespace Automorphy.Completion

open Character Character.Euler Traces.Galois

variable [Borrowed] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω]

theorem IsRational.isCuspidal {ℓ w n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {a : ℕ → Fin n → ℂ}
    (h : IsRational σ.toRingHom w τ (ofFn a)) (irr : IsIrreducibleTrace ⊤ τ) (hn : 0 < n) (unit : ∀ p i, ‖a p i‖ = 1) :
    IsCuspidal fun v : Place ℚ => a v.residueChar := by
  refine isCuspidal_rat h irr hn unit fun N hN => ?_
  obtain ⟨B, regular⟩ := eventually_atTop.1 (Nat.cofinite_eq_atTop ▸ h.eventually_isRegular)
  obtain ⟨E, _, cm, _, M, p, abelian, bad, dvd, split, irr⟩ := exists_field h.1.choose_spec.1 irr (Nat.mul_pos hN B.factorial_pos)
  have unitary : IsUnitary fun (v : Place E) i => a v.residueChar i ^ residueDegree v := fun v i => by simp [unit]
  have base : baseChange E (ofFn a) = ofFn fun v i => a v.residueChar i ^ residueDegree v := funext fun v => Multiset.map_map ..
  obtain ⟨θ, hθ, small⟩ := smallSeries_of_twistBound bad unitary fun r => h.twistBound (by simp [ofFn]) unitary base irr bad
    fun q hq no => regular q (le_of_not_ge fun le => no (((hq.dvd_factorial.2 le).mul_left N).trans dvd)) hq
  exact ⟨E, ‹_›, cm, abelian, fun v k => split v (k.mul_right _),
    isCuspidal_of_smallSeries (hasAuxiliaryForms E) unitary (h.isIrreducible E irr hn unitary base) hθ small⟩

variable (Ω) in
include Ω in
theorem automorphic_rat : PureRepresentationsAreAutomorphic ℚ RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces := by
  refine automorphic_of_irreducible (Ω := Ω) ℚ fun ℓ _ σ bad w τ h irr => ?_
  have top : (inclusion Ω ℚ).range = ⊤ := (Subgroup.eq_top_iff' _).2 fun g => mem_range_inclusion g.commutes
  rw [top] at h irr
  obtain ⟨n, hn, rank, -⟩ := irr.exists_rank
  obtain ⟨a, unit, rational⟩ := exists_isRational σ.toRingHom h rank
  obtain ⟨φ, cusp, sat⟩ := rational.isCuspidal irr hn unit
  refine ⟨⟨n, hn, φ, cusp⟩, _, by simpa [top, res] using rational.matches ℚ, sat.mono fun v k => ?_⟩
  simpa only [baseChange, Descent.residueDegree_rat, pow_one, Multiset.map_id', ofFn] using k

end Automorphy.Completion

theorem pureRepresentationsAreAutomorphic [Automorphy.Borrowed] : PureRepresentationsAreAutomorphic ℚ RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces :=
  @Automorphy.Completion.automorphic_rat _ (AlgebraicClosure ℚ) _ _ (@IsAlgClosure.isGalois ℚ _ _ _ _ (AlgebraicClosure.instIsAlgClosure ℚ) _) _

theorem pureRepresentationsAreTempered [Automorphy.Borrowed] (onePlace : RamanujanSelberg.TemperednessOfUnitarySupport ℚ) : PureRepresentationsAreAutomorphic ℚ RamanujanSelberg.Form.Tempered :=
  fun E _ _ ℓ _ j ι w r ρ S P h₁ h₂ h₃ h₄ => (pureRepresentationsAreAutomorphic E ℓ j ι w r ρ S P h₁ h₂ h₃ h₄).imp fun _ h =>
    ⟨h.1, fun i => onePlace _ (.inl (Eventually.exists (h.2.1 i))), h.2.2⟩

end FontaineMazurTheory

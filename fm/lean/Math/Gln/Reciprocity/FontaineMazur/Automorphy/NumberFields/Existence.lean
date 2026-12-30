import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.AttachedRepresentations
import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Main

open NumberField Filter

namespace FontaineMazurTheory.Automorphy

open Character Traces.Galois Completion

variable [Borrowed] {ℓ w : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} (σ : PadicAlgCl ℓ ≃+* ℂ)

theorem EllipticTwists.exists_form_of_trace {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Algebra F Ω]
    {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (induction : RamanujanSelberg.C1 ℚ F) (change : RamanujanSelberg.BaseChangeExists ℚ F) (tensor : SolubleTowers.TensorProductWithTemperedFactor F) (modular : EllipticCurvesAreModular F)
    (h : IsArithmetic bad (inclusion Ω F).range w τ) (irr : IsIrreducibleTrace (inclusion Ω F).range τ) :
    ∃ (f : RamanujanSelberg.Form F) (Z : Completion.System F), Matches σ.toRingHom w τ Z ∧ ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (Z v) := by
  obtain ⟨Z, bad, hZ, one, induced, twists⟩ := exists_system σ h irr
  have bound : ∃ C, ∀ v, ‖traces Z v‖ ≤ C := exists_bound_of_eventually (C := ‖σ.toRingHom (τ 1)‖) <| hZ.eventually_unitary.mono fun v ⟨card, unit⟩ =>
    (norm_multiset_sum_le _).trans (by rw [card, Multiset.map_congr rfl unit]; simp)
  obtain ⟨f, sat⟩ := exists_form induction change tensor modular (bad := bad ∪ ramifiedPrimes F)
    (fun W ne => (twists W ne).mono (Finset.union_subset_union_left Finset.subset_union_left)) (induced.mono Finset.subset_union_left)
    Finset.subset_union_right bound one
  refine ⟨f, Z, hZ, ?_⟩
  filter_upwards [tendsto_residueChar.eventually (bad ∪ ramifiedPrimes F).eventually_cofinite_notMem,
    tendsto_residueChar.eventually (eventually_cofinite_ne 2), hZ.eventually_unitary] with v good odd unit
  exact sat v good odd fun k => by simpa using unit.2 0 k

open CMFields in
theorem EveryField.exists_isAttached {F : CharactersWithLocalConditions.Fld} [NumberField F] {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} (transfers : TransfersOverEveryField)
    (modular : EllipticCurvesAreModular F) (h : IsArithmetic bad (galois F) w τ) (irr : IsIrreducibleTrace (galois F) τ) :
    ∃ π : AutomorphicRepresentationsGL.UC F, IsAttached σ.toRingHom w τ π := by
  obtain ⟨f, Z, hZ, sat⟩ := EllipticTwists.exists_form_of_trace σ (transfers.induction F) (transfers.baseChange ℚ F) (transfers.tensor F) modular h irr
  obtain ⟨π, α, unitary, hα⟩ := Bridges.exists_cusp f.pos f.cusp
  exact ⟨⟨⟨f.n, π⟩, f.pos, unitary⟩, Z, hZ, sat.mono fun v k => ⟨α v, hα v _ k⟩⟩

end FontaineMazurTheory.Automorphy

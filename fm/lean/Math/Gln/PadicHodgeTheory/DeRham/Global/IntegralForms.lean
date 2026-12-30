import Gln.PadicHodgeTheory.DeRham.Global.InvariantSpan
import Gln.Reciprocity.FontaineMazur.Character.Constituents
import Gln.Reciprocity.FontaineMazur.Local.Periods.LatticeCoordinates
import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.Induced
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Purity

noncomputable section

open Matrix FontaineMazurTheory FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods FontaineMazurTheory.Local.Periods.Range FontaineMazurTheory.Character FontaineMazurTheory.Character.Linear Science.ChevalleyTensorSemisimple

namespace GlobalDeRham

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] {D : Type} [CommRing D] [Algebra ℚ_[ℓ] D]

def FormsHavePeriods (T : Gal(Ω/ℚ) → (D →ₐ[ℚ_[ℓ]] D) → Prop) : Prop :=
  ∀ (B : AdicBase ℓ) (bad : Finset ℕ) (w r m : ℕ) (R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic), r ≠ 0 →
    IsIntegralForm B bad w R → HasStep B m →
    ∀ (n : ℕ) (b : Module.Basis (Fin n) ℤ_[ℓ] (Matrix (Fin r) (Fin r) B.Adic)),
      HasPeriodMatrix T fun σ => Algebra.leftMulMatrix b (R σ)

variable [IsGalois ℚ Ω] [IsAlgClosed Ω] {T : Gal(Ω/ℚ) → (D →ₐ[ℚ_[ℓ]] D) → Prop} {w : ℕ}

theorem FormsHavePeriods.mem_of_isSimple (h : FormsHavePeriods T) {W : Type} [AddCommGroup W]
    [Module (PadicAlgCl ℓ) W] [Module ℚ_[ℓ] W] [IsScalarTower ℚ_[ℓ] (PadicAlgCl ℓ) W]
    [FiniteDimensional (PadicAlgCl ℓ) W] [Nontrivial W] {ρ : Representation (PadicAlgCl ℓ) Gal(Ω/ℚ) W}
    {bad : Finset ℕ} (simple : FontaineMazurTheory.Character.Linear.IsSimple ρ) (ar : IsArithmetic bad ⊤ w ρ.character) (x : W) :
    x ∈ admissibleVectors T fun σ => (ρ σ).restrictScalars ℚ_[ℓ] := by
  let v := Module.finBasis (PadicAlgCl ℓ) W
  let ρ' := (LinearMap.toMatrixAlgEquiv v).toMonoidHom.comp ρ
  have hρ (g : Gal(Ω/ℚ)) : ρ' g = LinearMap.toMatrix v v (ρ g) := rfl
  have span : Submodule.span (PadicAlgCl ℓ) (Set.range ρ') = ⊤ :=
    span_range_comp (ρ := ρ) simple.span_eq_top (LinearMap.toMatrixAlgEquiv v)
  have trace : (fun g => (ρ' g).trace) = ρ.character :=
    funext fun g => (LinearMap.trace_eq_matrix_trace (PadicAlgCl ℓ) v (ρ g)).symm
  have ar' : IsArithmetic bad ⊤ w fun g => (ρ' g).trace := by rw [trace]; exact ar
  obtain ⟨P, forms⟩ := exists_isIntegralForm ρ' (Monodromy.continuous_of_trace span ar'.continuous) span ar'
  obtain ⟨B, ⟨⟨m, step⟩, -⟩, R, form, conj⟩ :=
    ((frequently_hasStep (FontaineMazurTheory.Character.nonempty_complexEmbedding ℓ).some).and_eventually forms).exists
  simp only [hρ] at conj
  exact mem_admissibleVectors_of_basis ρ v B.toCl (FontaineMazurTheory.Local.Periods.toCl_algebraMap B) (Module.finBasis ℤ_[ℓ] _) conj
    (h B bad w _ m R Module.finrank_pos.ne' form step _ _) x

theorem FormsHavePeriods.mem_of_isArithmeticRep (h : FormsHavePeriods T) {A n : Type} [Group A] [Fintype n]
    [DecidableEq n] {i : A →* Gal(Ω/ℚ)} (inj : Function.Injective i) {ρ : A →* Matrix n n (PadicAlgCl ℓ)}
    (ss : (ofMatrix ρ).IsSemisimpleRepresentation) (ar : Monodromy.IsArithmeticRep i w ρ) (x : n → PadicAlgCl ℓ) :
    x ∈ admissibleVectors (fun a φ => T (i a) φ) fun a => (ρ a).mulVecLin.restrictScalars ℚ_[ℓ] := by
  obtain ⟨bad, τ, ar, trace⟩ := ar
  have := ar.finiteIndex
  obtain ⟨m, y, hy⟩ := exists_isTransversal (le_top (a := i.range))
  let j := MonoidHom.ofInjective inj
  let ρ' := ρ.comp j.symm.toMonoidHom
  have hρ a : ρ' (j a) = ρ a := by simp [ρ']
  have ar' : IsArithmetic bad ⊤ w (ofMatrix (Range.up ρ' hy)).character := by
    convert ar.induce
    ext g
    have eq g : (FontaineMazurTheory.Character.Linear.extend ρ' g).trace = τ g := by
      by_cases h : g ∈ i.range
      · obtain ⟨a, rfl⟩ := h
        rw [trace, ← hρ, ← extend_coe ρ']; rfl
      · rw [extend_of_notMem _ h, ar.isTrace.zero g h, trace_zero]
    simp [character_ofMatrix, hy.ind_eq ar.isTrace.conj, Range.up, trace_inducedMatrix, eq]
  refine semisimple_induction (ρ := ofMatrix ρ')
    (P := fun x => x ∈ admissibleVectors (fun a φ => T (i a) φ) fun a => (ρ a).mulVecLin.restrictScalars ℚ_[ℓ])
    (semisimple_of_equiv ss (.refl _ _) j.symm.surjective 1 (by simp [ρ']))
    (zero_mem _) (fun x y hx hy => add_mem hx hy) (fun U min x hx => ?_) x
  obtain ⟨Y, hY, le⟩ := min.exists_onto ρ' hy
  obtain ⟨F, hF, rfl⟩ := le hx
  have := Submodule.nontrivial_iff_ne_bot.2 hY.1.2
  have mem := h.mem_of_isSimple hY.isSimple (ar'.of_isSummand (isSummand_character _)) ⟨F, hF⟩
  refine map_mem_admissibleVectors (((Range.value ρ' y 1).mulVecLin ∘ₗ Y.subtype).restrictScalars ℚ_[ℓ])
    (fun a φ ha => ⟨i a, ha, fun Z => ?_⟩) mem
  change Range.value ρ' y 1 *ᵥ Range.up ρ' hy (j a) *ᵥ Z.1 = ρ a *ᵥ Range.value ρ' y 1 *ᵥ Z.1
  simp only [mulVec_mulVec, value_one_mul, hρ]

end GlobalDeRham

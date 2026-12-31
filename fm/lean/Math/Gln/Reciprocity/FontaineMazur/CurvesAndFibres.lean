import Gln.Reciprocity.FontaineMazur.Marks.Main
import Gln.Reciprocity.FontaineMazur.BaseCurve.Main
import Gln.Reciprocity.FontaineMazur.Cover.Main
import Gln.Reciprocity.FontaineMazur.Zeros.Conductor
import Gln.Reciprocity.FontaineMazur.Fibres.Main
import Gln.Reciprocity.FontaineMazur.Ground.Limit.CopiesInLimit

namespace FontaineMazurTheory

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} {V : Places Λ} {φ : DepthHom Λ Λ'}

section

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] (σ : F →+* AlgebraicClosure ℚ)

variable (V φ) in
theorem Places.toPlaces_field_map :
    ((V.map φ).field σ).galois.toPlaces = (V.field σ).galois.toPlaces.map φ := by
  rw [← PlaceDepths.toPlaces_map, ← FieldDepths.galois_map]; rfl

theorem Ground.ReceivesAll.hasMarks_of_backports (h : G.ReceivesAll V) (later : G.IsIteratedLimit G' φ) :
    G'.HasMarks ((V.map φ).field σ).galois.toPlaces Set.univ := by
  rw [V.toPlaces_field_map]; exact (h.hasMarks σ).hasMarks_of_iteratedLimit later

end

theorem Ground.ReceivesAll.exists_backports_hasCurve (h : G.ReceivesAll V) {κ : Type} [Countable κ]
    (F : κ → Type) [∀ k, Field (F k)] [∀ k, NumberField (F k)] [∀ k, IsGalois ℚ (F k)]
    (σ : ∀ k, F k →+* AlgebraicClosure ℚ) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧
      G'.HasBaseCurve (V.map φ).primes ∧ ∀ k, ∃ Q, G'.HasCurve ((V.map φ).field (σ k)).galois.toPlaces Q := by
  obtain ⟨Λ₁, G₁, φ, later, base⟩ := h.exists_baseCurve
  obtain ⟨Λ₂, G₂, ψ, sub_le_comap_act, curves⟩ := G₁.exists_common_ground_forall
    (fun k _ H ψ => ∃ Q, H.HasCurve (((V.map φ).field (σ k)).galois.toPlaces.map ψ) Q)
    (fun k _ H ψ l => by
      obtain ⟨_, H', χ, Q, l', curve⟩ := Cover.exists_curve (base.hasBaseCurve_of_isIteratedLimit l)
        (((h.hasMarks_of_backports (σ k) later).hasMarks_of_iteratedLimit l).subset (Set.subset_univ _))
      exact ⟨_, H', χ, l', Q, curve⟩)
    (fun k _ H ψ _ H' χ l ⟨Q, curve⟩ => ⟨Q, curve.hasCurve_of_isIteratedLimit l⟩)
  refine ⟨Λ₂, G₂, ψ.comp φ, later.trans sub_le_comap_act, base.hasBaseCurve_of_isIteratedLimit sub_le_comap_act, fun k => ?_⟩
  have := curves k
  rw [← Places.toPlaces_field_map] at this
  exact this

theorem exists_hasFibres_of_galois : ∃ C : ℕ, ∀ {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {V : PlaceDepths P (Primes.ramified F) (Primes.law F)}
    {Q} {γ : ℝ}, G.HasCurve V.toPlaces Q → 2 ≤ γ → (∀ p ∈ Primes.ramified F, (p : ℝ) ≤ γ) →
    NumberField.logRootDiscr F ≤ γ → Fibres.HasFibres V G.toBundle C γ := by
  obtain ⟨C, h⟩ := Fibres.hasFibres_of_hasCurve 3
  exact ⟨C, fun curve two bad le => h curve (by simp) (curve.hasConductor two le) two bad⟩

end FontaineMazurTheory

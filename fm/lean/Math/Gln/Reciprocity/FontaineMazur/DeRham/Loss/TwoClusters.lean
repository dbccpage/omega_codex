import Gln.Reciprocity.FontaineMazur.DeRham.Loss.CommonField
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.ClusterComparison
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Disc
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.Disc

noncomputable section

open Polynomial NumberField IsDedekindDomain FontaineMazurTheory.Transfer
open AlgEquiv (restrictNormalHom)
open scoped BigOperators

namespace FontaineMazurTheory.DeRham.Loss

variable {F F' F₁ β : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Field F'] [NumberField F'] [IsGalois ℚ F'] [Field F₁] [NumberField F₁]
  [IsGalois ℚ F₁] [Algebra F F₁] [Algebra F' F₁] [Fintype β] [Nonempty β] {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} [Registers G]
  {V₁ : FieldDepths P F₁} (Φ : Formats G V₁) {𝔏 : HeightOneSpectrum (𝓞 F₁)} {Y : ℕ → Submodule (𝓞 F₁) (β → (𝓞 F₁)[X])} {ℓ c Δ A : ℕ}

theorem pulls_of_coversDisc (system : Jet.IsSystem 𝔏.asIdeal c Δ Y) {Γ : Type} [Fintype Γ] [Nonempty Γ] [DecidableEq Γ] {z : Γ → 𝓞 F₁}
    {𝔡 : ℕ} {π : Γ → β → Γ} (hz : Jet.HasDifferent 𝔏.asIdeal z 𝔡) (covers : Kummer.CoversDisc 𝔏.asIdeal A Δ Y z 𝔡 π) :
    Pulls (4 * A) (extend (Jet.loss Φ 𝔏 𝔡 (Jet.disc 𝔏.asIdeal z 1))) (system.isEnergy Φ).extend π := by
  obtain ⟨b, r, mem, notMem, le, eq, covers⟩ := covers
  rw [← hz.extend_loss_eq Φ mem notMem]
  exact Pulls.extend (covers.isTame Φ (Kummer.Jets.isSystem_disc 𝔏 hz mem notMem le) system eq)

variable {V K' T : Type} [AddCommGroup V] [Finite V] [DistribMulAction Gal(F/ℚ) V] {N k : ℕ} [NeZero N] {χ : K' → ZMod N} {ψ : K' → T}
  {z : 𝓞 F} {z' : 𝓞 F'} {s : Gal(F'/ℚ) → K'}

theorem compares_clusterLoss (mem : 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁)) (hz : IsCoordinate ℓ z) (hz' : IsCoordinate ℓ z')
    (system : Jet.IsSystem 𝔏.asIdeal c Δ Y) {γ₀ : Gal(F/ℚ)} {γ₀' : Gal(F'/ℚ)} {σ : β → Gal(F/ℚ)} {κ : Fin k → β → ZMod N}
    (covers : ∃ π, Kummer.CoversDisc 𝔏.asIdeal A Δ Y (clusterPoints z 𝔏 γ₀) (differentAt F 𝔏) π ∧ ∀ γ b, (π γ b).1 = σ b * γ.1)
    (covers' : ∀ i, ∃ π, Kummer.CoversDisc 𝔏.asIdeal A Δ Y (clusterPoints z' 𝔏 γ₀') (differentAt F' 𝔏) π ∧
      ∀ γ b, χ (s (π γ b).1) = χ (s γ.1) * κ i b)
    (unit : ∀ γ, IsUnit (χ γ)) (same : ∀ γ ∈ cluster (𝔏.under (𝓞 F')) γ₀', ψ (s γ) = ψ (s γ₀'))
    (relations : ∀ n : β → ℤ, (∀ i, ∑ b, n b * κ i b = 0) → ∀ v : V, ∑ b, n b • (σ b)⁻¹ • v = 0) :
    Compares V χ ψ (max k 1) (A * (16 * k ^ 2)) (clusterLoss Φ z 𝔏 γ₀) fun y => clusterLoss Φ z' 𝔏 γ₀' fun γ => y (s γ) := by
  classical
  have different := hasDifferent_cluster (γ₀ := γ₀) fun γ _ => hz.ord _ (under_over F mem) γ
  have different' := hasDifferent_cluster (γ₀ := γ₀') fun γ _ => hz'.ord _ (under_over F' mem) γ
  obtain ⟨L, eq, -⟩ := exists_discEnergy Φ different
  obtain ⟨L', eq', -⟩ := exists_discEnergy Φ different'
  obtain ⟨π, covers, hπ⟩ := covers
  choose π' covers' hπ' using covers'
  have pulls := pulls_of_coversDisc Φ system different covers
  have pulls' (i) := pulls_of_coversDisc Φ system different' (covers' i)
  unfold clusterLoss
  rw [← eq] at pulls ⊢
  rw [← eq'] at pulls' ⊢
  obtain rfl | pos := k.eq_zero_or_pos
  · have zero (v : V) : v = 0 := by simpa [smul_eq_zero_iff_eq] using relations (fun b => if b = Classical.ofNonempty then 1 else 0) (·.elim0) v
    intro Z m _ _ _ e ξ α g μ _ _
    simp only [Pi.smul_apply, zero (_⁻¹ • _), L.fixed]
    simpa using L'.nonneg _
  rw [max_eq_left pos]
  rw [show (A : ℝ) * (16 * k ^ 2) = 4 * (4 * A) * k ^ 2 by ring]
  intro Z m _ _ _ e
  exact compares_of_pulls (s := Subtype.val) (s' := fun γ : cluster (𝔏.under (𝓞 F')) γ₀' => s γ.1) (c := σ) (κ := κ) pos pulls pulls'
    (fun γ => ⟨γ.1, hπ γ⟩) (fun i γ => ⟨(unit (s γ.1)).unit, hπ' i γ⟩) relations (fun γ => same γ.1 γ.2) e

theorem compares_meanLoss (prime : ℓ.Prime) {C : ℝ} (h : ∀ 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁), ∀ γ₀ γ₀',
    Compares V χ ψ k (𝔏.asIdeal.ramificationIdx ℤ * C) (clusterLoss Φ z 𝔏 γ₀) fun y => clusterLoss Φ z' 𝔏 γ₀' fun γ => y (s γ)) :
    Compares V χ ψ k C (meanLoss Φ ℓ z) fun y => meanLoss Φ ℓ z' fun γ => y (s γ) := by
  intro Z m _ _ _ e ξ α g μ on fin
  simp only [meanLoss]
  rw [div_add' _ _ _ prime.log_pos.ne', div_le_div_iff_of_pos_right prime.log_pos, ← P.size_eq prime, ← sum_localDepth V₁ prime, size_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun 𝔏 mem =>
    (mul_le_mul_of_nonneg_left (Compares.expect (h 𝔏 mem) e ξ α g μ on fin) (size_nonneg (V₁.nonneg 𝔏))).trans_eq ?_
  rw [localDepth, size_smul]; ring

end FontaineMazurTheory.DeRham.Loss

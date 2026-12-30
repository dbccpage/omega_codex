import Gln.Reciprocity.FontaineMazur.Heights.Absorption
import Gln.Reciprocity.FontaineMazur.Heights.PenalisedHeightCost

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open CenteredFamily

theorem map_pi_eq_pi_map (x : ι → CenteredFamily X Γ) {f : Γ → Δ} (hf : IsBalanced f) :
    (CenteredFamily.pi x).map (Pi.map fun _ => f) (.piMap fun _ => hf) = .pi fun i => (x i).map f hf := by
  have same {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β} (u : X) (h : Z.FactorsThrough Z')
      (h' : Z'.FactorsThrough Z) : condProj Z u = condProj Z' u :=
    ((dependsOnVar_condProj Z u).mono h).eq_condProj_of_dist_le
      (((dependsOnVar_condProj Z' u).mono h').dist_condProj_le u)
  obtain ⟨Z, hZ⟩ : ∃ Z : ι → SampleSpace → Γ, Uniform (tuple Z) :=
    ⟨fun i o => uniformVariable (ι → Γ) o i, uniform_uniformVariable _⟩
  refine eq_of_apply_eq (Pi.map (fun _ => f) ∘ tuple Z) ?_
  rw [CenteredFamily.map_apply _ _ _ hZ, pi_apply _ hZ, pi_apply _ (hZ.comp (.piMap fun _ => hf))]
  let P (t : Finset ι) (u u' : X) := condProj (tuple fun j : t => f ∘ Z j) u = u' ∧ IsCentered u ∧
    DependsOnVar u (tuple fun j : t => Z j)
  refine Eq.trans (same _ ?_ ?_) (coneSum_induction_on₂ (P := P) (u := fun i => x i (Z i))
    (w := fun i => (x i).map f hf (f ∘ Z i)) univ
    ⟨(DependsOnVar.zero _).condProj_eq_self, inferInstance, .zero _⟩ ?_).1
  · simp [Function.FactorsThrough, funext_iff, tuple]
  · simp [Function.FactorsThrough, funext_iff, tuple]
  rintro i - t hi u u' ⟨rfl, _, hu⟩
  have hx := (x i).dependsOnVar (hZ.apply i)
  refine ⟨?_, inferInstance, .coneAdd (hx.mono ?_) (hu.mono ?_)⟩
  rw [CenteredFamily.map_apply _ _ _ (hZ.apply i), ← (hZ.independent_of_notMem hi).condProj_pair_coneAdd hx hu]
  apply same
  all_goals simp +contextual [Function.FactorsThrough, funext_iff, tuple, pair]

variable {G : Type} [Finite G] [AddCommGroup G] {φ : G → κ → ℤ} {Λ δ : ℝ}

variable (X) in
def HasData (φ : G → κ → ℤ) (Λ δ : ℝ) (α : ι → κ → DigitProfile) (mass : ι → ℝ) (total : ℝ) : Prop :=
  ∃ x : ι → CenteredFamily X G,
    (∀ i, Absorbs (α i) φ (x i) ∧ LeAlong id (x i) 1 δ ∧ ⟪x i, 1⟫ ≤ mass i) ∧ cost Λ (.pi x) ≤ total

theorem HasData.mono {α β : ι → κ → DigitProfile} {m m' : ι → ℝ} {c c' : ℝ} (h : HasData X φ Λ δ α m c)
    (eq : ∀ i k, α i k = β i k) (hm : ∀ i, m i ≤ m' i) (hc : c ≤ c') : HasData X φ Λ δ β m' c' := by
  obtain rfl : α = β := funext₂ eq
  obtain ⟨x, hx, le⟩ := h
  exact ⟨x, fun i => ⟨(hx i).1, (hx i).2.1, (hx i).2.2.trans (hm i)⟩, le.trans hc⟩

theorem HasData.combination {α β : ι → κ → DigitProfile} {m m' : ι → ℝ} {c c' : ℝ} (hΛ : 0 ≤ Λ)
    (h : HasData X φ Λ δ α m c) (h' : HasData X φ Λ δ β m' c') {s t : ℝ≥0} (sum : s + t = 1) :
    HasData X φ Λ δ (fun i k => s • α i k + t • β i k) (fun i => s * m i + t * m' i) (s * c + t * c') := by
  obtain ⟨x, hx, le⟩ := h
  obtain ⟨y, hy, le'⟩ := h'
  refine ⟨fun i => s • x i ∔ t • y i, fun i => ⟨((hx i).1.smul s).coneAdd ((hy i).1.smul t), ?_, ?_⟩, ?_⟩
  · have := ((hx i).2.1.smul_mul s).coneAdd ((hy i).2.1.smul_mul t)
    rwa [smul_coneAdd_smul, ← add_mul, ← NNReal.coe_add, sum, one_smul, NNReal.coe_one, one_mul] at this
  · have := Fintype.ofFinite G
    rw [HeightUpperBound.inner_coneAdd_one, CatZeroCone.inner_smul_left, CatZeroCone.inner_smul_left]
    grw [(hx i).2.2, (hy i).2.2]
  · rw [pi_coneAdd, pi_smul, pi_smul]
    grw [cost_penalisedHeight_convex_combination_le hΛ sum, le, le']

theorem HasData.mean {α : ℕ → ι → κ → DigitProfile} {m : ℕ → ι → ℝ} {c : ℕ → ℝ} (hΛ : 0 ≤ Λ)
    (h : ∀ l, HasData X φ Λ δ (α l) (m l) (c l)) {K : ℕ} (hK : 0 < K) :
    HasData X φ Λ δ (fun i k => (K : ℝ≥0)⁻¹ • ∑ l ∈ range K, α l i k) (fun i => (∑ l ∈ range K, m l i) / K)
      ((∑ l ∈ range K, c l) / K) := by
  induction K, hK using Nat.le_induction with
  | base => simpa using h 0
  | succ K hK ih =>
    have pos : 0 < K := hK
    refine (ih.combination hΛ (h K) (s := K / (K + 1)) (t := (K + 1)⁻¹) (by field_simp)).mono
      (fun i k => ?_) (fun i => le_of_eq ?_) (le_of_eq ?_)
    · rw [sum_range_succ, smul_add, smul_smul, Nat.cast_succ]
      congr 2
      field_simp
    all_goals
      push_cast [sum_range_succ]
      field_simp

end FontaineMazurTheory.Heights

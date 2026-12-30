import Gln.GaussianModel.SteinbergRankThree.Lamination.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Cocycle

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter MeasureTheory Set
open scoped NNReal

variable [Datum] {σ : Scale} {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [X : IsLamination P Γ H]

variable (H) in
theorem Cocycle.exists_kept_metric (j : Cocycle σ P Γ) : ∃ ρ : σ → H → P → ℝ≥0, IsMetric ρ ∧ j.Keeps ρ := by
  classical
  have T := X.transversal
  have := X.leafAction; have := T.t2; have := T.locallyCompact; have := T.borel
  obtain ⟨Z, o, n, c⟩ := exists_isOpen_mem_isCompact_closure T.dense.choose
  obtain ⟨R, h⟩ := X.cocompact o ⟨_, n⟩
  let p (g : H) (z : P) (γ : Γ) := γ⁻¹ • g ∈ Z ∧ γ⁻¹ • z ∈ region P R
  have fin {C} (k : IsCompact C) (R') : ∃ F : Finset Γ, ∀ g ∈ C, ∀ z ∈ region P R', ∀ γ, p g z γ → γ ∈ F :=
    ⟨(X.proper (R ⊔ R') (k.union c)).inv.toFinset, fun g a z b γ m =>
      (Finite.mem_toFinset _).2 ⟨⟨g, .inl a, .inr (subset_closure m.1)⟩, z, region_mono le_sup_right b, region_mono le_sup_left m.2⟩⟩
  have le (F : Finset Γ) (R') : ∀ᶠ t in atTop, ∀ᶠ i : σ in σ.𝒰, ∀ γ ∈ F, ∀ z ∈ region P R', ‖j γ i z‖₊ ∈ Icc (size (-t) i) (size t i) := by
    simp only [eventually_all_finset]
    intro γ _
    obtain ⟨s, a⟩ := (j.isMetric (H := H) γ).ge R' T.dense.choose
    obtain ⟨u, b⟩ := (j.isMult γ).le R'
    filter_upwards [eventually_ge_atTop (-s), eventually_ge_atTop u] with t x y
    filter_upwards [a, b] with i a b z m
    exact ⟨(size_mono (by linarith)).trans (a z m), (b z m).trans (size_mono y)⟩
  have key (R' g) : ∃ t, ∀ᶠ i : σ in σ.𝒰, ∀ z ∈ region P R', (⨆ γ, if p g z γ then ‖j γ i z‖₊ else 0) ∈ Icc (size (-t) i) (size t i) := by
    obtain ⟨F, f⟩ := fin (isCompact_singleton (x := g)) R'
    obtain ⟨t, l⟩ := (le F R').exists
    refine ⟨t, l.mono fun i l z m => ?_⟩
    have l γ k := l γ (f g rfl z m γ k) z m
    have b γ : (if p g z γ then ‖j γ i z‖₊ else 0) ≤ size t i := by split_ifs with k; exacts [(l γ k).2, bot_le]
    obtain ⟨γ, k⟩ := h g z
    have k : p g z γ⁻¹ := by simpa [p]
    exact ⟨le_ciSup_of_le ⟨_, forall_mem_range.2 b⟩ γ⁻¹ (by simpa only [k, ↓reduceIte] using (l _ k).1), ciSup_le b⟩
  refine ⟨fun i g z => ⨆ γ, if p g z γ then ‖j γ i z‖₊ else 0, ⟨⟨fun R' => .of_locally (β := Set Γ) fun C k => ?_, fun R' g => ?_⟩, fun R' g => ?_⟩,
    fun δ => .of_forall fun i g z => ?_⟩
  · obtain ⟨F, f⟩ := fin k R'
    refine ⟨_, (IsStep.pi fun γ : F => (isStep_mem o.measurableSet).smul γ.1⁻¹).map fun q => {γ | ∃ m : γ ∈ F, q ⟨γ, m⟩}, fun g a g' b e => ?_⟩
    ext1 i; ext1 z
    refine iSup_congr fun γ => if_congr ?_ rfl rfl
    exact ⟨fun m => ⟨(e.subset ⟨f g a z z.2 γ m, m.1⟩).2, m.2⟩, fun m => ⟨(e.symm.subset ⟨f g' b z z.2 γ m, m.1⟩).2, m.2⟩⟩
  · exact (key R' g).imp fun t l => l.mono fun i l z m => (l z m).2
  · exact (key R' g).imp' (-·) fun t l => l.mono fun i l z m => (l z m).1
  · rw [NNReal.mul_iSup]
    exact (Equiv.mulLeft δ).iSup_congr fun γ => by simp [p, mul_smul, j.mul]

end SteinbergRankThree.Lam

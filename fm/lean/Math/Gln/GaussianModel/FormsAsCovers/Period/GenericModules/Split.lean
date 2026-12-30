import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {Z : Flow} {A : Type} {B : Box Ω Z A} {P'' P' P N' N W : Ω.Sub Unit}
  {φ χ f : Z → ℝ} {E E' : Set Z} {s : Finset A} {σ : Z} {δ ε : ℝ}

theorem profile_indicator (p : IsProfile φ) (m : MeasurableSet E) : IsProfile (E.indicator φ) :=
  ⟨Set.indicator_nonneg fun σ _ => p.1 σ, p.2.indicator m, p.3.mono (by simp)⟩

def weighted (φ : Z → ℝ) : Measure Z := volume.withDensity fun σ => .ofReal (φ σ)

theorem finite_weighted (p : IsProfile φ) : IsFiniteMeasure (weighted φ) := isFiniteMeasure_withDensity_ofReal p.2.2

theorem real_weighted (p : IsProfile φ) (m : MeasurableSet E) : (weighted φ).real E = mass (E.indicator φ) := by
  rw [mass, integral_indicator m, integral_eq_lintegral_of_nonneg_ae (.of_forall p.1) p.2.1.restrict, Measure.real, weighted, withDensity_apply _ m]

namespace Box
variable (B) in
theorem indicator_le (E : Set Z) : E.indicator B.ψ ≤ B.ψ := Set.indicator_le_self' fun σ _ => B.profile.1 σ

theorem isSub_part (m : MeasurableSet E) : B.IsSub (B.part E) := isSub_K (profile_indicator B.profile m.compl) (B.indicator_le _)

theorem part_inter (m : MeasurableSet E) (m' : MeasurableSet E') : B.part (E ∩ E') = B.part E ⊓ B.part E' := by
  rw [part, part, part, ← B.K_sup (profile_indicator B.profile m.compl) (profile_indicator B.profile m'.compl)]
  congr 1; ext σ; by_cases h : σ ∈ E <;> by_cases k : σ ∈ E' <;> simp [h, k, B.profile.1 σ]

theorem K_inf_part (p : IsProfile φ) (l : φ ≤ B.ψ) (m : MeasurableSet E) : B.K φ ⊓ B.part E = B.K (E.indicator φ + Eᶜ.indicator B.ψ) := by
  rw [part, ← B.K_sup p (profile_indicator B.profile m.compl)]
  congr 1; ext σ; by_cases h : σ ∈ E <;> simp [h, p.1 σ, l σ]

theorem rk_part (m : MeasurableSet E) : mass B.ψ * rk (B.part E) = (weighted B.ψ).real E := by
  rw [part, B.rk_K (profile_indicator B.profile m.compl) (B.indicator_le _), real_weighted B.profile m, sub_eq_iff_eq_add,
    ← Rules.mass_add (profile_indicator B.profile m) (profile_indicator B.profile m.compl), Set.indicator_self_add_compl]

theorem IsMod.le_of_over (h : B.IsMod P' P) (m : MeasurableSet E) (o : P ≤ P' ⊔ B.part E) (s : Finset A) (F : Ω.Sub Unit → ℝ)
    (step : ∀ z ∈ E, ∀ N' N, B.IsMod N' N → P' ≤ N' → N ≤ P → F N ≤ F N' + B.stray s z N' N) : F P ≤ F P' := by
  have := le_of_steps (profile_indicator B.profile m.compl) B.profile B.bounded (B.indicator_le _) (fun φ => F (B.cut P' P φ)) fun ε pos =>
    (B.stray_le s pos).imp fun δ k => ⟨k.1, fun z φ χ l => by
      grw [← k.2 l.toLayer, ← h.stray_cut]
      exact step z (by_contra fun n => by simpa [n] using l.lt) _ _ (h.layer l.toLayer) le_sup_left (sup_le h.le inf_le_left)⟩
  have e : B.cut P' P (Eᶜ.indicator B.ψ) = P := by rw [Box.cut, inf_comm, ← sup_inf_assoc_of_le _ h.le]; exact inf_eq_right.2 o
  rw [e] at this; simpa [Box.cut] using this

theorem IsMod.le_stray (h : B.IsMod P' P) (m : MeasurableSet E) (o : P ≤ P' ⊔ B.part E) {c : ℝ} (far : ∀ z ∈ E, c ≤ B.gap s σ z) :
    c * (rk P - rk P') ≤ B.stray s σ P' P := by
  have := h.le_of_over m o s (fun N => c * rk N - B.stray s σ P' N) fun z e N' N k l _ => by
    linarith [k.gap_le s σ z, stray_add_le (s := s) (σ := σ) l k, mul_le_mul_of_nonneg_right (far z e) (sub_nonneg.2 (rk_mono k.le))]
  linarith [show 0 ≤ B.stray s σ P' P' from stray_nonneg]

theorem IsSub.meet_le (h : B.IsSub P) (k : IsCompact E) (k' : IsCompact E') (d : Disjoint E E') : (P ⊔ B.part E) ⊓ (P ⊔ B.part E') = P := by
  obtain ⟨s, c, pos, far⟩ := B.exists_gap (k.prod k') fun _ m => d.ne_of_mem m.1 m.2
  have m : B.IsMod P ((P ⊔ B.part E) ⊓ (P ⊔ B.part E')) := ⟨h, (h.sup (isSub_part k.measurableSet)).inf (h.sup (isSub_part k'.measurableSet)), by simp⟩
  refine (eq_of_le_of_rk_le m.le (le_of_mul_le_mul_left (m.le_of_over k.measurableSet inf_le_left s (c * rk ·) fun z e N' N n l l' => ?_) pos)).symm
  linarith [n.le_stray (σ := z) k'.measurableSet (l'.trans (inf_le_right.trans (sup_le_sup_right l _))) fun x m => far (z, x) ⟨e, m⟩]

variable (B) in
theorem exists_compact (m : MeasurableSet E) (pos : 0 < ε) : ∃ E' ⊆ E, IsCompact E' ∧ exc (B.part E) (B.part E') ≤ ε := by
  have := finite_weighted B.profile
  have p := mul_pos B.pos pos
  obtain ⟨E', l, k, h⟩ := m.exists_isCompact_lt_add (measure_ne_top (weighted B.ψ) _) (ENNReal.ofReal_pos.2 p).ne'
  refine ⟨E', l, k, le_of_mul_le_mul_left ?_ B.pos⟩
  rw [excess_eq_rank_sub_rank_inf₂, ← part_inter m k.measurableSet, Set.inter_eq_right.2 l, mul_sub, rk_part m, rk_part k.measurableSet, sub_le_iff_le_add',
    ← ENNReal.toReal_ofReal p.le]
  exact ENNReal.toReal_le_add h.le (by finiteness) (by finiteness)

theorem IsSub.split (h : B.IsSub P) (m : MeasurableSet E) : rk (P ⊓ B.part E) + rk (P ⊓ B.part Eᶜ) = rk P := by
  have meet : exc ((P ⊔ B.part E) ⊓ (P ⊔ B.part Eᶜ)) P ≤ 0 := le_of_forall_pos_le_add fun ε pos => by
    obtain ⟨C, l, k, e⟩ := B.exists_compact m (half_pos pos)
    obtain ⟨C', l', k', e'⟩ := B.exists_compact m.compl (half_pos pos)
    nth_rw 3 [← h.meet_le k k' (disjoint_compl_right.mono l l')]
    grw [excess_inf_inf, excess_sup_sup, excess_sup_sup, e, e']; simp
  have one : rk (B.part E) + rk (B.part Eᶜ) = 1 := mul_left_cancel₀ B.pos.ne' <| by
    have := finite_weighted B.profile
    rw [mul_add, rk_part m, rk_part m.compl, measureReal_add_measureReal_compl m, real_weighted B.profile .univ]; simp
  have top : B.part E ⊔ B.part Eᶜ = ⊤ := eq_of_le_of_rk_le le_top <| by
    have := rk_sup_add_inf (B.part E) (B.part Eᶜ)
    rw [← part_inter m m.compl, Set.inter_compl_self, show B.part ∅ = ⊥ by simp [part], rk_bot] at this; simp; linarith
  have := rk_sup_add_inf (P ⊔ B.part E) (P ⊔ B.part Eᶜ)
  rw [← sup_sup_distrib_left, top, (excess_eq_zero₂.1 (meet.antisymm (exc_nonneg ..))).antisymm (by simp)] at this
  simp at this; linarith [rk_sup_add_inf P (B.part E), rk_sup_add_inf P (B.part Eᶜ)]

theorem IsSub.rk_sup_inf_part (h : B.IsSub P) (k : B.IsSub N) (m : MeasurableSet E) :
    rk ((P ⊔ N) ⊓ B.part E) + rk (P ⊓ N ⊓ B.part E) = rk (P ⊓ B.part E) + rk (N ⊓ B.part E) := by
  have le X : rk (P ⊓ X) + rk (N ⊓ X) ≤ rk ((P ⊔ N) ⊓ X) + rk (P ⊓ N ⊓ X) := by
    rw [← rk_sup_add_inf, ← inf_inf_distrib_right]
    exact add_le_add (rk_mono (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))) le_rfl
  linarith [le (B.part E), le (B.part Eᶜ), h.split m, k.split m, (h.sup k).split m, (h.inf k).split m, rk_sup_add_inf P N]

end Box
end FormsAsCovers.Period.Pieces

import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.SectionSplitting
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.NefGridWeight

noncomputable section
namespace SteinbergForms.Filling.Stokes
open Filter Topology Set SteinbergForms.Leaf
open scoped NNReal
variable [SteinbergRankThree.Datum] {m : ℕ} {A : Leaf.Annulus} {W : Walls m} {U V : Set (Pt (m + 1))} {D : Divisor (m + 1)} {φ ψ : Pt (m + 1) → ℝ}

theorem isTerm_subset {f} (h : IsTerm U f) (l : V ⊆ U) : IsTerm V f := by
  induction h with
  | const c => exact .const c
  | ratio a p => exact .ratio a (Above.subset p l)
  | mul _ _ a b => exact a.mul b

theorem isPeriod_subset {w} (h : IsPeriod U w) (l : V ⊆ U) : IsPeriod V w := by
  induction h with
  | const c => exact .const c
  | first a p => exact .first a (Above.subset p l)
  | second a p => exact .second a (Above.subset p l)
  | dist y => exact .dist y
  | inv p => exact .inv (Above.subset p l)
  | mul _ _ a b => exact a.mul b
  | sup _ _ a b => exact a.sup b
  | rpow _ p a => exact a.rpow p
  | congr _ e a => exact a.congr (e.mono l)
  | sum t b p => exact .sum (fun i m => isTerm_subset (t i m) l) (fun z m => b z (l m)) p

theorem Mild.map₂ (h : Mild A W φ) (k : Mild A W ψ) {f : ℝ × ℝ → ℝ} (c : Continuous f) : Mild A W fun z => f (φ z, ψ z) :=
  ⟨fun y => (h.slow y).map₂ (k.slow y) c, fun γ _ o => by rw [h.inv γ o, k.inv γ o]⟩

theorem low_border_le {z : Pt (m + 1)} (o : Roots.log z.base ≠ 0) : low z (border m) ≤ 0 := by
  simpa using low_anti (W := coords m) o (zero_mem _) border_mem border_nonneg

namespace Nef

protected theorem const (t : ℝ) : Nef (m := m) A fun _ => t := ⟨mild_const t, fun _ _ => .const _, fun _ => ⟨t, fun _ _ => le_rfl⟩,
  (eventually_ge_atTop |t|).mono fun _ l _ _ _ i => by
    rw [map_smul, smul_eq_mul]; nlinarith [low_border_le (log_ne_of_mem i.1 le_rfl), neg_abs_le t, abs_nonneg t]⟩

protected theorem low (d : D ∈ poles (coords m)) (n : 0 ≤ D.deg) : Nef A (low · D) := by
  refine ⟨by simpa using mild_low d 0, fun p q => ?_, fun {c} p => ⟨∑ l ∈ D.support, |D l| * |Potential.lg c|, fun z i => Finset.sum_le_sum fun l k => ?_⟩, ?_⟩
  · obtain ⟨B, g, h, -, e⟩ := Grids.period_bound (v := gauss m) (V := ∅) (A := A) (β := 0) (d := 0) (hasPoles d) (by simp) q (by simpa [sides, Pi.le_def] using n)
    exact isPeriod_subset (h.congr fun z i => by simpa [bound_eq (log_ne_of_mem i.1 le_rfl) (fun l k => q.trans_le (i.2 l k)) d] using (e z i).symm) (A.zone_mono p le_rfl)
  · have := low_anti (W := coords m) (log_ne_of_mem i.1 le_rfl) (zero_mem _) (Finsupp.single_mem_supported _ 1 (d k)) (by simp)
    exact (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (abs_le_abs_of_nonpos (by simpa [low] using this)
      (Potential.log_le_log₂ p (i.2 (l.side, l.form) (d k)))) (abs_nonneg _)))
  · filter_upwards [eventually_le_border d, eventually_ge_atTop 0] with B l p _ _ z i
    exact (sub_le_self _ p).trans (low_anti (log_ne_of_mem i.1 le_rfl) d (border_smul_mem _) l)

protected theorem add (h : Nef A φ) (k : Nef A ψ) : Nef A (φ + ψ) := by
  refine ⟨h.map₂ k.1 continuous_add, fun p q => ((h.period p q).mul (k.period p q)).congr fun _ _ => (pw_add ..).symm,
    fun p => ⟨_, fun z i => add_le_add ((h.above p).choose_spec z i) ((k.above p).choose_spec z i)⟩, ?_⟩
  filter_upwards [(tendsto_id.atTop_div_const two_pos).eventually (h.below.and k.below)] with B ⟨a, b⟩ c p z i
  have := add_le_add (a c p z i) (b c p z i); simp at this ⊢; linarith

protected theorem inf (h : Nef A φ) (k : Nef A ψ) : Nef A (φ ⊓ ψ) :=
  ⟨h.map₂ k.1 continuous_inf, fun p q => ((h.period p q).sup (k.period p q)).congr fun _ _ => pw_strictAnti.antitone.map_min.symm,
    fun p => (h.above p).imp fun _ l z i => inf_le_left.trans (l z i), (h.below.and k.below).mono fun _ h c p z i => le_inf (h.1 c p z i) (h.2 c p z i)⟩

protected theorem smul (h : Nef A φ) {t : ℝ} (n : 0 ≤ t) : Nef A (t • φ) := by
  obtain rfl | o := n.eq_or_lt
  · simpa using! .const 0
  refine ⟨h.map₂ h.1 (continuous_fst.const_mul t), fun p q => ((h.period p q).rpow o).congr fun _ _ => by simp [negPower_rpow, mul_comm],
    fun p => ⟨_, fun z i => mul_le_mul_of_nonneg_left ((h.above p).choose_spec z i) n⟩, ?_⟩
  filter_upwards [(tendsto_id.atTop_div_const o).eventually h.below] with B a c p z i
  exact (mul_le_mul_of_nonneg_left (a c p z i) n).trans_eq' (by simp; field_simp)

end Nef
end SteinbergForms.Filling.Stokes

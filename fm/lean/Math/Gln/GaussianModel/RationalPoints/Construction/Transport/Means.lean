import Gln.GaussianModel.RationalPoints.Construction.Transport.GeneralPoint

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport.Scene
open Filter Finset SlopeInstability Plane Topology
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N} {D a b : ℝ} (S : Scene k e D)

omit [CharZero k] in
theorem adding_le (V : GaussianMixingBounds.Sheaf k e) (sites x u) : (adding V sites x u).Fin ≤ On sites ⊓ V.vars.SubsheafClass :=
  inf_le_inf_left _ ((iInf_le _ 0).trans inf_le_left)

def General : Prop := ∀ n m, (S.seat n m).General

def Tends (f : ∀ n, S.M n → ℝ) (a : ℝ) : Prop := Tendsto (fun n => ∑ m, S.weight n m * f n m) (hyperfilter ℕ) (𝓝 a)

namespace Tends
variable {S} {f g : ∀ n, S.M n → ℝ} (h : S.Tends f a)
include h

theorem add (h' : S.Tends g b) : S.Tends (fun n m => f n m + g n m) (a + b) := by simpa only [Tends, mul_add, sum_add_distrib] using Tendsto.add h h'

theorem mul {u : ℕ → ℝ} (h' : Tendsto u (hyperfilter ℕ) (𝓝 b)) : S.Tends (fun n m => u n * f n m) (b * a) := by
  simpa only [Tends, mul_sum, mul_left_comm (u _)] using h'.mul h

theorem const (b : ℝ) : S.Tends (fun n m => b * f n m) (b * a) := h.mul tendsto_const_nhds

theorem of_eq (e : ∀ n m, f n m = g n m) (e' : a = b := by simp) : S.Tends g b := by simpa only [Tends, e, e'] using h

omit h in
theorem sum {β : Type} (s : Finset β) {f : β → ∀ n, S.M n → ℝ} (h : ∀ t ∈ s, S.Tends (f t) 0) : S.Tends (fun n m => ∑ t ∈ s, f t n m) 0 := by
  simpa only [Tends, mul_sum, sum_comm (t := s), sum_const_zero] using tendsto_finsetSum s h

end Tends

theorem tendsto_views {f : View k e → ℝ} (h : Tendsto (fun n => (∑ m, S.weight n m • Mixture.dirac (S.seat n m).toView).eval f) atTop (𝓝 a)) :
    Tendsto (fun n => ∑ m, S.weight n m * f (S.seat n m).toView) atTop (𝓝 a) := by simpa using h

theorem tends_views {f : View k e → ℝ} (h : Tendsto (fun n => (∑ m, S.weight n m • Mixture.dirac (S.seat n m).toView).eval f) atTop (𝓝 a)) :
    S.Tends (fun n m => f (S.seat n m).toView) a := (S.tendsto_views h).mono_left Nat.hyperfilter_le_atTop

theorem tends_size : S.Tends (fun n m => (S.seat n m).setting.size) 1 :=
  S.tends_views (f := fun p => rk (⊤ : p.ω.Sub)) (by simp only [S.flat.rank, tendsto_const_nhds])

theorem tendsto_inv : Tendsto (fun n => (S.unit n ^ 2 : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
  ((tendsto_pow_atTop two_ne_zero).comp S.layout.tendsto_unit).inv_tendsto_atTop

theorem exists_tiny : ∃ ε : ℕ → Tolerance, S.Tends (fun n _ => ε n / S.unit n ^ 2) 0 := by
  choose q pos l using fun n => exists_rat_btwn (show (0 : ℝ) < 1 / (∑ m, (S.weight n m : ℝ) + 1) by positivity)
  refine ⟨fun n => ⟨q n, pos n, _, rfl⟩, squeeze_zero (fun n => by have := pos n; positivity) (fun n => ?_) S.tendsto_inv⟩
  have := (lt_div_iff₀ (by positivity)).1 (l n)
  rw [← sum_mul, ← mul_div_assoc, ← one_div]; gcongr; linarith [pos n]

theorem exists_loss (T : Finset (Fin 2 → ℤ)) :
    ∃ θ : ℕ → Tolerance, ∀ t ∈ T, S.Tends (fun n m => (S.seat n m).setting.loss t (θ n * S.unit n ^ 2) / S.unit n ^ 2) 0 := by
  obtain ⟨θ, zero, small⟩ := exists_tolerance (by simpa only [abs_zero, sum_const_zero] using tendsto_finsetSum T fun t _ => (S.tendsto_views (S.flat.instability (.inr t))).abs)
  refine ⟨θ, fun t mem => ?_⟩
  have : S.Tends (fun n m => (θ n).1⁻¹ * (S.seat n m).instability (.inr t)) 0 := (squeeze_zero_norm (fun n => by
    simp only [inv_mul_eq_div, ← mul_div_assoc, ← Finset.sum_div, norm_div, Real.norm_of_nonneg (θ n).2.1.le]
    exact div_le_div_of_nonneg_right (single_le_sum (f := fun t => |∑ m, S.weight n m * (S.seat n m).instability (.inr t)|) (by simp) mem) (θ n).2.1.le) small).mono_left
      Nat.hyperfilter_le_atTop
  exact ((S.tends_size.mul (S.tendsto_inv.add (zero.mono_left Nat.hyperfilter_le_atTop))).add this).of_eq (by simp [PackedEnsembleMember.loss_eq])

theorem sum_pieces (n) (f : S.M n → ℕ → ℝ) : S.layout.sum n (fun j => f j.1 j.2) = ∑ m, S.weight n m * ∑ j ∈ range (S.seat n m).chain.n, f m j := by
  simp only [sum_range, mul_sum]; exact Fintype.sum_sigma _

variable {S} {δ : ∀ n, S.M n → ℕ → ℝ} {f : ∀ n, S.M n → ℝ} {t : Fin 2 → ℤ}

theorem sum_pieces_le (l : ∀ n m, ∑ j ∈ range (S.seat n m).chain.n, δ n m j ≤ f n m) (n) :
    S.layout.sum n (fun j => δ n j.1 j.2) / S.unit n ^ 2 ≤ ∑ m, S.weight n m * (f n m / S.unit n ^ 2) := by
  simp only [S.sum_pieces n (δ n), ← mul_div_assoc, ← Finset.sum_div]; grw [l]

theorem small_of_le (pos : ∀ n m, 0 ≤ δ n m) (l : ∀ n m, ∑ j ∈ range (S.seat n m).chain.n, δ n m j ≤ f n m) (h : S.Tends (fun n m => f n m / S.unit n ^ 2) 0) :
    S.layout.Small 2 fun n j => δ n j.1 j.2 :=
  squeeze_zero (fun n => div_nonneg (sum_nonneg fun j _ => mul_nonneg (S.layout.nonneg ..) (pos n j.1 j.2)) (by positivity)) (sum_pieces_le l) h

end GaussianFoundations.Points.Construction.Transport.Scene

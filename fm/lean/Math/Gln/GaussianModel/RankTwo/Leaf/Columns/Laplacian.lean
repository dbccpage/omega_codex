import Gln.GaussianModel.RankTwo.Leaf.Columns.Defs
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints

noncomputable section
namespace RankTwoForms.Leaf.Column
open Lattices Filter Topology MeasureTheory Finset Congruence Rows

variable {f h χ : G → ℝ} {p : RayPrime} {j : ℕ} {k : Spin} {B R : ℝ} {𝒰 : Ultrafilter ℝ}

theorem mul_lower_comm (g : G) (x y : Adele) : g * slide x * slide y = g * slide y * slide x := by
  simp only [mul_assoc, ← slide_add, add_comm]

theorem abs_avg_le (b : ∀ g, |f g| ≤ B) (k g) : |avg k f g| ≤ B := by
  rw [avg, abs_div, Nat.abs_cast]
  exact div_le_of_le_mul₀ k.card.cast_nonneg ((abs_nonneg _).trans (b 1))
    ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ => b _).trans (by simp [mul_comm])))

namespace Tame
attribute [fun_prop] measurable bdd

theorem map₂ {φ : ℝ × ℝ → ℝ} (c : Continuous φ) (a : Tame f) (b : Tame h) : Tame fun g => φ (f g, h g) :=
  ⟨c.measurable.comp (a.1.prodMk b.1), a.2.map₂ c b.2, by simp [a.3, b.3]⟩

@[fun_prop] theorem const (c : ℝ) : Tame fun _ => c := ⟨measurable_const, .const c, by simp⟩
@[fun_prop] theorem add (a : Tame f) (b : Tame h) : Tame fun g => f g + h g := a.map₂ continuous_add b
@[fun_prop] theorem sub (a : Tame f) (b : Tame h) : Tame fun g => f g - h g := a.map₂ continuous_sub b
@[fun_prop] theorem mul (a : Tame f) (b : Tame h) : Tame fun g => f g * h g := a.map₂ continuous_mul b
@[fun_prop] theorem max (a : Tame f) (b : Tame h) : Tame fun g => max (f g) (h g) := a.map₂ continuous_max b
@[fun_prop] theorem min (a : Tame f) (b : Tame h) : Tame fun g => min (f g) (h g) := a.map₂ continuous_min b
@[fun_prop] theorem neg (a : Tame f) : Tame fun g => -f g := by simpa using (const 0).sub a
@[fun_prop] theorem abs (a : Tame f) : Tame fun g => |f g| := a.max a.neg
@[fun_prop] theorem div_const (a : Tame f) (c : ℝ) : Tame fun g => f g / c := a.mul (const _)
@[fun_prop] theorem clip (a : Tame f) (H : ℝ) : Tame fun g => clip H (f g) := (const _).max ((const _).min a)

@[fun_prop] theorem sum {α : Type*} (s : Finset α) {f : α → G → ℝ} (a : ∀ i, Tame (f i)) : Tame fun g => ∑ i ∈ s, f i g :=
  ⟨measurable_fun_sum _ fun i _ => (a i).1, .sum _ fun i => (a i).2, by simp [(a _).3]⟩

@[fun_prop] theorem iSup {α : Type} [Finite α] [Nonempty α] {f : α → G → ℝ} (a : ∀ i, Tame (f i)) : Tame fun g => ⨆ i, f i g := by
  have := Fintype.ofFinite α
  simp only [← sup'_univ_eq_ciSup, ← Finset.sup'_apply]
  exact sup'_induction _ _ (fun _ a _ b => a.max b) fun i _ => a i

theorem shift (a : Tame f) (x : Adele) : Tame fun g => f (g * slide x) :=
  ⟨a.1.comp (continuous_mul_const _).measurable, a.2.comp _, fun g _ => by rw [mul_lower_comm, a.3]⟩

@[fun_prop] theorem avg (a : Tame f) (k) : Tame fun g => avg k f g := (sum _ fun _ => a.shift _).div_const _

theorem mean_shift (a : Tame f) (x : Adele) : (mean 𝒰 fun g => f (g * slide x)) = mean 𝒰 f := mean_mul_lower a.3 x a.1 a.2

end Tame

theorem invariant_nat {x : Adele} (e : ∀ g, f (g * slide x) = f g) (n : ℕ) (g) : f (g * slide (n * x)) = f g := by
  have : Function.Periodic (fun y : Adele => f (g * slide y)) x := fun y => by simp only [slide_add, ← mul_assoc, e]
  simpa using this.nat_mul_eq n

theorem Tame.lattice {φ : Lattices.Lat → ℝ} (a : Measurable φ) (b : Bdd φ) : Tame fun g => φ g :=
  ⟨by fun_prop, b.comp _, fun _ n => congrArg φ (QuotientGroup.mk_mul_of_mem _ (slide_mem_iff.2 ⟨n, rfl⟩))⟩

theorem Tame.neighbour {φ : Lattices.Lat → ℝ} (p) (a : Measurable φ) (b : Bdd φ) : Tame fun g => φ (neighbour p g) :=
  ⟨(lattice a b).1.comp (continuous_mul_const _).measurable, b.comp _, fun g n => congrArg φ <| .symm <| QuotientGroup.eq.2 <| by
    simpa [mul_assoc] using (conj_mem_iff p (γ := .slide n)).2 (by simp [mem_keeps])⟩

theorem Tame.closed (a : Tame f) (k : Spin) (g) : f (g * slide (k.card * k.step)) = f g := have ⟨_, e⟩ := k.closed; e ▸ a.3 ..

@[simp] theorem avg_add (k g) : avg k (fun g => f g + h g) g = avg k f g + avg k h g := by simp [avg, sum_add_distrib, add_div]
@[simp] theorem avg_sub (k g) : avg k (fun g => f g - h g) g = avg k f g - avg k h g := by simp [avg, sub_div]
@[simp] theorem avg_neg (k g) : avg k (fun g => -f g) g = -avg k f g := by simp [avg, neg_div]
@[simp] theorem avg_mul (k c g) : avg k (fun g => c * f g) g = c * avg k f g := by simp [avg, ← mul_sum, mul_div]
@[simp] theorem avg_div (k c g) : avg k (fun g => f g / c) g = avg k f g / c := by simp [div_eq_inv_mul]
@[simp] theorem avg_const (c g) : avg k (fun _ => c) g = c := by simp [avg]

theorem avg_mono (l : ∀ g, f g ≤ h g) (k g) : avg k f g ≤ avg k h g := by unfold avg; gcongr; apply l

theorem avg_mul_invariant (e : ∀ g, h (g * slide k.step) = h g) (g) : avg k (fun g => h g * f g) g = h g * avg k f g := by
  simp only [avg, div_eq_mul_inv, invariant_nat e, ← mul_sum, mul_assoc]

theorem avg_invariant (e : ∀ g, h (g * slide k.step) = h g) (g) : avg k h g = h g := by
  simpa using avg_mul_invariant (f := fun _ => 1) e g

theorem avg_shift (a : Tame f) (g) : avg k f (g * slide k.step) = avg k f g := by
  have := sum_range_succ' (fun b => f (g * slide (b * k.step))) k.card
  simp only [sum_range_succ, a.closed] at this
  simp only [avg, mul_assoc, ← slide_add]
  congr 1; simpa [add_mul, add_comm] using this.symm

@[simp] theorem Spin.pow_card : (k ^ j).card = k.card ^ j := by induction j <;> simp [pow_succ, *]
@[simp] theorem Spin.pow_step : (k ^ j).step = k.step ^ j := by induction j <;> simp [pow_succ, *]

theorem avg_avg (a : Tame f) (i g) : avg (p ^ (i + j)) (avg (p ^ j) f) g = avg (p ^ (i + j)) f g := by
  obtain ⟨n, -, e⟩ := (p.ideal_pow_smul_eq_zero (k := i + j) (z := (p.inv ^ j : Adele))).1 fun _ m =>
    (Angle.coe_mul ..).symm.trans (Angle.coe_eq_zero_iff.2 (p.mul_inv_pow_int.2 (Ideal.pow_le_pow_right le_add_self m)))
  obtain ⟨c, e⟩ := Angle.coe_eq_coe_iff.1 e
  have : (p ^ j : Spin).step = n * (p ^ (i + j) : Spin).step + c := by simp [e]
  rw [← avg_invariant (k := p ^ j) (h := avg (p ^ (i + j)) f) fun g => by
    rw [this, slide_add, ← mul_assoc, (a.avg _).3, invariant_nat (avg_shift a)]]
  simp only [avg, ← sum_div]
  rw [sum_comm, div_right_comm]; simp only [mul_lower_comm]

theorem mean_avg (f : G → ℝ) (a : Tame f := by fun_prop) : (mean 𝒰 fun g => avg k f g) = mean 𝒰 f := by
  simp [avg, a.mean_shift]

theorem mean_abs_avg_le (k) (f : G → ℝ) (a : Tame f := by fun_prop) : (mean 𝒰 fun g => |avg k f g|) ≤ mean 𝒰 fun g => |f g| := by
  rw [← mean_avg (k := k) _ a.abs]
  refine Weight.mono _ (fun g => abs_le'.2 ⟨avg_mono (fun _ => le_abs_self _) .., ?_⟩) (a.avg k).abs.2 (a.abs.avg k).2
  rw [← avg_neg]; exact avg_mono (fun _ => neg_le_abs _) ..

theorem mean_mul_avg (a : Tame f) (b : Tame h) : (mean 𝒰 fun g => h g * avg k f g) = mean 𝒰 fun g => avg k h g * f g := by
  have e {f h} (a : Tame f) (b : Tame h) : (mean 𝒰 fun g => avg k h g * f g) = mean 𝒰 fun g => avg k h g * avg k f g := by
    rw [← mean_avg (k := k) _ ((b.avg k).mul a)]; simp only [avg_mul_invariant (avg_shift b)]
  simpa only [mul_comm] using (e b a).trans (by simpa only [mul_comm] using (e a b).symm)

def step (R : ℝ) (i : ℕ) : ℝ := ((R + i) * (R + i + 1))⁻¹

theorem step_nonneg (r : 0 < R) (i) : 0 ≤ step R i := by unfold step; positivity

theorem hasSum_step (r : 0 < R) : HasSum (step R) R⁻¹ := by
  have e (i : ℕ) : step R i = (R + i)⁻¹ - (R + (i + 1 : ℕ))⁻¹ := by unfold step; push_cast; field_simp; ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (step_nonneg r)]
  simp only [e, sum_range_sub' fun i : ℕ => (R + i)⁻¹]
  simpa using (tendsto_atTop_add_const_left _ R tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_sub R⁻¹

theorem norm_step_le (r : 0 < R) {x : ℝ} (b : |x| ≤ B) (i) : ‖step R i * x‖ ≤ step R i * B := by
  have := step_nonneg r i
  rw [norm_mul, Real.norm_of_nonneg this]; gcongr; exact b

theorem abs_steps_le (r : 0 < R) {u : ℕ → ℝ} (b : ∀ i, |u i| ≤ B) : |∑' i, step R i * u i| ≤ R⁻¹ * B :=
  tsum_of_norm_bounded ((hasSum_step r).mul_right B) fun i => norm_step_le r (b i) i

theorem summable_steps (r : 0 < R) {u : ℕ → ℝ} (b : ∀ i, |u i| ≤ B) : Summable fun i => step R i * u i :=
  .of_norm_bounded ((hasSum_step r).mul_right B).summable fun i => norm_step_le r (b i) i

theorem mean_steps (r : 0 < R) {u : ℕ → G → ℝ} (b : ∀ i g, |u i g| ≤ B) : (mean 𝒰 fun g => ∑' i, step R i * u i g) = ∑' i, step R i * mean 𝒰 (u i) := by
  have := tendstoUniformly_tsum ((hasSum_step r).mul_right B).summable fun i g => norm_step_le r (b i g) i
  refine (HasSum.tsum_eq (Metric.tendsto_nhds.2 fun ε e => ?_)).symm
  filter_upwards [Metric.tendstoUniformly_iff.1 this _ (half_pos e)] with s h
  rw [dist_comm]
  simpa [Real.dist_eq] using ((mean 𝒰).abs_sub_le_const fun g => (h g).le).trans_lt (half_lt_self e)

def lap (p : RayPrime) (j : ℕ) (R : ℝ) (f : G → ℝ) (g : G) : ℝ := ∑' i, step R i * (f g - avg (p ^ (i + j + 1)) f g)

@[simp] theorem lap_const (j R c g) : lap p j R (fun _ => c) g = 0 := by simp [lap]

theorem abs_sub_avg_le (b : ∀ g, |f g| ≤ B) (k g) : |f g - avg k f g| ≤ B + B := (abs_sub _ _).trans (add_le_add (b g) (abs_avg_le b k g))

theorem hasSum_lap (r : 0 < R) (b : Bdd f) (p : RayPrime) (j g) : HasSum (fun i => step R i * (f g - avg (p ^ (i + j + 1)) f g)) (lap p j R f g) :=
  (summable_steps r fun _ => abs_sub_avg_le b.choose_spec ..).hasSum

theorem Tame.lap (a : Tame f) (r : 0 < R) (p j) : Tame (lap p j R f) :=
  ⟨measurable_of_tendsto_metrizable (fun n => (Tame.sum (range n) fun _ => by fun_prop).1) (tendsto_pi_nhds.2 fun g => (hasSum_lap r a.2 p j g).tendsto_sum_nat),
    ⟨_, fun g => abs_steps_le r fun _ => abs_sub_avg_le a.2.choose_spec ..⟩, fun g _ => by simp only [Column.lap, a.3, (a.avg _).3 g]⟩

theorem lap_linear (r : 0 < R) (a : Bdd f) (b : Bdd h) (x y : ℝ) (p j g) :
    lap p j R (fun g => x * f g + y * h g) g = x * lap p j R f g + y * lap p j R h g := by
  rw [← (((hasSum_lap r a p j g).mul_left x).add ((hasSum_lap r b p j g).mul_left y)).tsum_eq]
  exact tsum_congr fun i => by simp only [avg_add, avg_mul]; ring

theorem lap_le (r : 0 < R) (a : Bdd f) (b : Bdd h) {c : ℝ} (l : ∀ g, h g ≤ f g + c) (j g) :
    lap p j R f g ≤ lap p j R h g + R⁻¹ * (f g + c - h g) := by
  refine hasSum_le (fun i => ?_) (hasSum_lap r a p j g) ((hasSum_lap r b p j g).add ((hasSum_step r).mul_right _))
  have := avg_mono l (p ^ (i + j + 1)) g
  simp only [avg_add, avg_const] at this
  nlinarith [step_nonneg r i]

theorem mean_mul_lap (r : 0 < R) (a : Tame f) (c : Tame h) (j) :
    (mean 𝒰 fun g => h g * lap p j R f g) = mean 𝒰 fun g => f g * lap p j R h g := by
  have e {f h} (a : Tame f) (c : Tame h) : (mean 𝒰 fun g => h g * lap p j R f g) =
      ∑' i, step R i * mean 𝒰 fun g => h g * (f g - avg (p ^ (i + j + 1)) f g) := by
    obtain ⟨⟨B, b⟩, C, c⟩ := And.intro a.2 c.2
    simp only [lap, ← tsum_mul_left, mul_left_comm (h _)]
    exact mean_steps r fun i g => (abs_mul _ _).trans_le (mul_le_mul (c g) (abs_sub_avg_le b ..) (abs_nonneg _) ((abs_nonneg _).trans (c g)))
  simp only [e a c, e c a, mul_sub, Weight.map_sub, mean_mul_avg a c]; simp only [mul_comm]

theorem mean_lap (r : 0 < R) (a : Tame f) (j) : (mean 𝒰 fun g => lap p j R f g) = 0 := by
  simpa [lap] using mean_mul_lap (𝒰 := 𝒰) (p := p) r a (.const 1) j

theorem mean_lap_sub (r : 0 < R) (a : Tame f) (j u) :
    (mean 𝒰 fun g => |lap p j R f g - R⁻¹ * (f g - u)|) ≤ R⁻¹ * mean 𝒰 fun g => |avg (p ^ (j + 1)) f g - u| := by
  have t := a.sub (.const u)
  obtain ⟨B, b⟩ := t.2
  have k (i g) : |(|avg (p ^ (i + j + 1)) (f · - u) g|)| ≤ B := (abs_abs _).trans_le (abs_avg_le b ..)
  refine (Weight.mono _ (fun g => ?_) ((a.lap r p j).sub ((Tame.const _).mul t)).abs.2 ⟨_, fun g => abs_steps_le r (k · g)⟩).trans ?_
  · refine ((hasSum_lap r a.2 p j g).sub ((hasSum_step r).mul_right _)).norm_le_of_bounded (summable_steps r (k · g)).hasSum fun i => ?_
    rw [← mul_sub]; exact norm_step_le r (by simp [abs_sub_comm]) i
  · rw [mean_steps r k]
    refine (le_abs_self _).trans (abs_steps_le r fun i => ?_)
    have l := mean_abs_avg_le (𝒰 := 𝒰) (p ^ (i + (j + 1))) _ (t.avg (p ^ (j + 1)))
    simp only [avg_avg t] at l
    exact (Weight.abs_le _ (t.avg _).abs.2).trans (by simpa [← add_assoc] using l)

end RankTwoForms.Leaf.Column

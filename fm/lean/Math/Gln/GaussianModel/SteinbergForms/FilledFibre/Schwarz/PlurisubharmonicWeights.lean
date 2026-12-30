import Gln.GaussianModel.SteinbergForms.FilledFibre.Schwarz.GenericStep

noncomputable section
namespace SteinbergForms.Filling
open SteinbergRankThree.Datum (ℓ)
open Filter Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential
open scoped NNReal
variable [SteinbergRankThree.Datum] {m : ℕ} {B U : Set (Pt (m + 1))} {φ ψ : Pt (m + 1) → ℝ}

namespace Schwarz

def Touched (U : Set (Pt (m + 1))) (φ : Pt (m + 1) → ℝ) : Prop := ∀ x ∈ U, ∀ ε > 0, ∀ᶠ k : ℝ in atTop, ∃ g, Analytic U g ∧
  pw (-((φ x - ε) * k)) ≤ ‖g x‖₊ ∧ ∀ z ∈ U, ‖g z‖₊ ≤ pw (-((φ z + ε) * k))

namespace Touched

theorem of_harmonic (h : Harmonic U φ) : Touched U φ := fun x i _ p => (h.eventually p).mono fun _ ⟨g, a, l⟩ => ⟨g, a, (l x i).1, fun z i => (l z i).2⟩

theorem congr (h : Touched U φ) (e : ∀ z ∈ U, ψ z = φ z) : Touched U ψ := fun x i ε p =>
  (h x i ε p).mono fun _ ⟨g, a, l, u⟩ => ⟨g, a, e x i ▸ l, fun z i => e z i ▸ u z i⟩

theorem add (h : Touched U φ) (k : Touched U ψ) : Touched U (φ + ψ) := fun x i ε p => by
  filter_upwards [h x i _ (half_pos p), k x i _ (half_pos p)] with k ⟨f, a, l, u⟩ ⟨g, b, l', u'⟩
  exact ⟨_, analytic_mul₂ a b, by grw [nnnorm_mul, ← l, ← l', ← pw_add, negPower_le_negPower, Pi.add_apply]; linarith,
    fun z i => by grw [nnnorm_mul, u z i, u' z i, ← pw_add, negPower_le_negPower, Pi.add_apply]; linarith⟩

theorem sum {ι : Type} {s : Finset ι} {φ : ι → _} (h : ∀ i ∈ s, Touched U (φ i)) : Touched U (∑ i ∈ s, φ i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (of_harmonic (.const 0)) h

theorem smul (h : Touched U φ) {c : ℝ} (o : 0 ≤ c) : Touched U (c • φ) := by
  obtain rfl | o := o.eq_or_lt; · exact (of_harmonic (.const 0)).congr (by simp)
  refine fun x i => (mul_left_surjective₀ o.ne').forall.2 fun ε p => ?_
  filter_upwards [(tendsto_id.const_mul_atTop o).eventually (h x i ε (pos_of_mul_pos_right p o.le))] with k ⟨g, a, l, u⟩
  exact ⟨g, a, (negPower_anti (by dsimp; linarith)).trans l, fun z i => (u z i).trans (negPower_anti (by dsimp; linarith))⟩

theorem of_leading {ρ} (p : Above U ρ) (h : ∀ x ∈ U, ∃ f, Leading U f ∧ ρ x ≤ ‖f x‖₊ ∧ ∀ z ∈ U, ‖f z‖₊ ≤ ρ z) : Touched U fun z => lg (ρ z) := fun x i ε e => by
  obtain ⟨⟨c, p, low⟩, f, ⟨q, o, h⟩, l, u⟩ := And.intro p (h x i)
  obtain ⟨g, a, h⟩ := h c p
  replace h (z) (i : z ∈ U) : max c ‖f z‖₊ = max c ‖g z‖₊ ∧ (c ≤ ‖f z‖₊ ↔ c ≤ ‖g z‖₊) := by
    simpa only [nnnorm_toC] using And.intro (Akin.of_le p o (h z i)).max_eq (Akin.of_le p o (h z i)).ge_iff
  filter_upwards [eventually_ge_atTop 0, (tendsto_id.const_mul_atTop e).eventually_ge_atTop (|lg c| + |lg (ρ x)|)] with k pos (big : _ ≤ ε * k)
  have lo := Nat.floor_le pos; have hi := Nat.lt_floor_add_one k
  have ne (z i) := pow_ne_zero ⌊k⌋₊ (p.trans_le (low z i)).ne'
  refine ⟨_, analytic_pow a ⌊k⌋₊, ?_, fun z j => ?_⟩
  · have k := (low x i).trans l
    grw [nnnorm_pow, ← max_eq_right ((h x i).2.1 k), ← (h x i).1, ← le_max_right, ← l, ← le_log_iff (ne x i), log_pow₂]
    nlinarith [abs_nonneg (lg c), abs_nonneg (lg (ρ x)), le_abs_self (lg (ρ x))]
  · grw [nnnorm_pow, le_max_right c ‖g z‖₊, ← (h z j).1, max_le (low z j) (u z j), ← log_le_iff_le_powNeg (ne z j), log_pow₂]
    nlinarith [abs_nonneg (lg c), abs_nonneg (lg (ρ x)), neg_abs_le (lg c), log_le_log₂ p (low z j)]

theorem rough (h : Touched U φ) {E} (p : 0 < E) : Rough U φ E := fun x i _ _ _ _ k =>
  let ⟨t, ⟨g, a, l, u⟩, o⟩ := ((h x i E p).and (eventually_gt_atTop 0)).exists
  ⟨g, a, t, o, l, fun j z i => (u z ((k j).2.1 i)).trans (negPower_anti (by grw [(k j).2.2 z i]))⟩

end Touched
end Schwarz

open Schwarz in
theorem rough_bound (v : Leaf.Vertex m) (b : Leaf.Bounded B) {W} {D : Divisor (m + 1)} (poles : HasPoles W D) (nef : 0 ≤ Divisor.deg D) :
    ∀ᶠ U in Potential.fine B, ∀ {A₀ V₀ μ A V β c}, Suits A₀ V₀ μ A V β → 0 < c → U ⊆ A.zone 0 W c → ∀ E > 0, Rough U (fun z => lg (v.bound D β z)) E := by
  filter_upwards [fine_bounded b, fine_ratio b] with U b ratio A₀ V₀ μ A V β c S p zone E e
  choose w mem using poles.sides
  have pos {k l} (i : (k, l) ∈ W) {z} (j : z ∈ U) := p.trans_le ((zone j).2 _ i)
  have lead {k l} (i : (k, l) ∈ W) (a) := ratio k a (algebraMap ℚ_[ℓ] _ ∘ l) ⟨c, p, fun z j => ((zone j).2 _ i).trans_eq (z.wall_eq (b.log_ne j) ..)⟩
  have above {k l ρ} (i : (k, l) ∈ W) : Above U ρ → Above U fun z => ρ z / z.wall k l := fun ⟨a, o, h⟩ =>
    let ⟨R, k⟩ := (form_bdd b k (algebraMap ℚ_[ℓ] _ ∘ l)).exists
    ⟨_, div_pos o (negPower_pos (-R)), fun z j => div_le_div₀ zero_le (h z j) (pos i j) ((z.wall_eq (b.log_ne j) ..).trans_le (k z j))⟩
  have green (k) : Touched U (v.green (k, w k)) := .of_leading (above (mem k) ((Grids.above_metric v (Grids.zone_steady ..) k).subset zone)) fun x j => by
    obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty fun i => ‖x.form k (v.row k i)‖₊
    refine ⟨_, lead (mem k) (v.row k i), by simp [Grids.metric_eq v (b.log_ne j), h, x.wall_eq (b.log_ne j)], fun z j => ?_⟩
    grw [nnnorm_div, z.wall_eq (b.log_ne j), ← Grids.row_le v (b.log_ne j) k i, Grids.nnnorm_form]
  have wall (l) (i : l ∈ D.support) : Touched U fun z => D l * lg (z.wall l.side (w l.side) / z.wall l.side l.form) :=
    .of_harmonic <| (Modulus.harmonic ⟨_, lead (poles.mem l i) (algebraMap ℚ_[ℓ] _ ∘ w l.side), fun z j => by simp [z.wall_eq (b.log_ne j)]⟩
      (above (poles.mem l i) ⟨c, p, fun z j => (zone j).2 _ (mem _)⟩)).const_mul _
  have base (r) (i : r ∈ β.support) : Touched U (β r • fun z => lg (r.size z.base)) := by
    obtain k | k | k := S.flat r i
    · refine .smul (.of_leading ⟨_, negPower_pos r.depth, fun _ _ => le_sup_right⟩ fun x _ => ?_) (S.holds r k).2
      obtain l | l := le_total ‖x.base - r.centre‖₊ (pw r.depth)
      exacts [⟨_, .const (toC (scalar r.depth)), by simp [Rim.size, l]⟩, ⟨_, b.leading_tilt r.centre, by simp [Rim.size, l]⟩]
    · exact .of_harmonic (((Harmonic.dist b ⟨_, negPower_pos _, fun z j => k _ (zone j).1⟩).congr fun z j => congrArg lg (max_eq_left (k _ (zone j).1)).symm).const_mul _)
    · exact .of_harmonic (((Harmonic.const _).congr fun z j => congrArg lg (max_eq_right (k _ (zone j).1)).symm).const_mul _)
  refine ((((Touched.sum (s := .univ) fun k _ => (green k).smul (nef k)).add (.sum wall)).add (.sum base)).congr fun z j => ?_).rough e
  rw [Grids.bound_eq v (b.log_ne j) fun l i => pos (poles.mem l i) j, log_negPower, neg_neg]
  simp only [Grids.level, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_left_inj]
  rw [← Grids.sum_deg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l i => ?_
  have o := (Grids.metric_pos v (b.log_ne j) l.side).ne'; have x := (pos (poles.mem l i) j).ne'; have y := (pos (mem l.side) j).ne'
  rw [Vertex.green, Vertex.green, log_div₂ o x, log_div₂ o y, log_div₂ y x]; ring

end SteinbergForms.Filling

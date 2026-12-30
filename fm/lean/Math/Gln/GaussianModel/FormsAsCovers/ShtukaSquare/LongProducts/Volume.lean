import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.BogomolovInequality

noncomputable section

namespace FormsAsCovers.Blur.Long
open Filter Topology HullFunction
open Maass.Varieties.Volume (Under exists_root exists_chord)

variable {S α : Type} [CommMonoid S] {d : ℕ} {J : Finset α} {c L : α → ℝ} {t r θ Λ : ℝ}

theorem under_scale (u : Under d J c L) (p : 0 < t) : Under d J (fun j => t * (c j / t ^ d)) fun j => L j * t ^ d :=
  ⟨fun j m => by have ⟨_, _⟩ := u.1 j m; constructor <;> positivity, fun r q => by
    refine le_of_eq_of_le ?_ ((le_div_iff₀' p).1 (u.2 (r / t) (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, div_mul_eq_mul_div, mul_div_assoc, ← min_div_div_right (by positivity), div_pow, mul_div_cancel_right₀ _ (by positivity)]⟩

theorem HullFunction.eq_min {g : HullFunction S} {X} (z : 0 < d) (p : 0 ≤ r) (lo : r ^ d ≤ g X (r ^ d))
    (hi : ∀ c L : Fin 2 → ℝ, Under d .univ c L → ∑ j, c j * g X (L j) ≤ r) (l : 0 ≤ Λ) : g X Λ = min (r ^ d) Λ := by
  obtain o | o := le_or_gt Λ (r ^ d)
  · rw [min_eq_right o]; linarith [g.le X l, g.le_add X l o]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero z.ne'
  obtain ⟨b, b0, rfl⟩ := exists_root d (o.trans_le' (by positivity))
  obtain ⟨x, y, x0, y0, u, e, -⟩ := exists_chord d p (lt_of_pow_lt_pow_left₀ _ b0.le o)
  have := hi _ _ u
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [min_eq_left o.le]
  exact le_antisymm (le_of_mul_le_mul_left (by linear_combination this + x * lo - e) y0) (lo.trans (g.mono X (by positivity) o.le))

namespace Ruled
variable {R : Ruled S d} {ξ η : R.TameFormalSums} {X Y : ℕ → S} {Z : S}

structure Ample (ξ : R.TameFormalSums) : Prop where
  nef : Nef ξ
  big : ∃ t > (0 : ℝ), Below d (t • R.rulings) ξ

theorem Nef.ample (x : Nef ξ) (p : 0 < t) : Ample (ξ + t • R.rulings) := ⟨nef_ample x p.le, t, p, .of_le (le_add_of_nonneg_left x.1)⟩
theorem Ample.smul (x : Ample ξ) (p : 0 < t) : Ample (t • ξ) := let ⟨s, q, b⟩ := x.2; ⟨x.1.smul p.le, t * s, by positivity, mul_smul t s R.rulings ▸ b.smul p.le⟩

variable (R) in
structure Big (Z : S) : Prop where
  tame : R.Tame Z
  le : ∃ j > 0, R.h.HullLe₂ R.W (Z ^ (j : ℕ))

theorem Big.ample (z : R.Big Z) : Ample (R.cls Z) :=
  have ⟨j, p, l⟩ := z.le
  have q : 0 < (j : ℝ)⁻¹ := by positivity
  ⟨.cls _, _, q, by simpa [p.ne'] using ((Below.of_covers (z.1.pow j) l).trans (.pow_le (e := d) z.1 j)).smul q.le⟩

theorem Tame.big (z : R.Tame Z) : R.Big (Z * R.W) := ⟨z.mul .W, 1, one_pos, .of_dvd (by simp)⟩
theorem Tame.ample (z : R.Tame Z) : Ample (R.cls (Z * R.W)) := z.big.ample

def Within (X : ℕ → S) (ξ : R.TameFormalSums) : Prop := ∀ θ > (1 : ℝ), ∀ᶠ m : ℕ in atTop, R.Tame (X m) ∧ Below d (R.cls (X m)) ((θ * m) • ξ)

theorem Within.mul (x : Within X ξ) (y : Within Y η) : Within (X * Y) (ξ + η) := fun θ o => by
  filter_upwards [x θ o, y θ o] with m x y using ⟨x.1.mul y.1, (Below.mul_le x.1 y.1).trans ((x.2.add y.2).congr (by module))⟩

theorem Tame.within (z : R.Tame Z) (p : 0 < t) : Within (ray Z t) (t • R.cls Z) := fun θ o => by
  filter_upwards [(tendsto_ceil p.le).eventually_le_const (lt_mul_left p o), eventually_gt_atTop 0] with m l q
  rw [div_le_iff₀ (by positivity)] at l
  exact ⟨z.pow _, (Below.pow_le z _).trans (.of_le (smul_smul _ t (R.cls Z) ▸ smul_le_smul_of_nonneg_right (by linarith) (Nef.cls Z).1))⟩

theorem Nef.within (x : Nef ξ) : Within (line ξ) ξ := by
  have (s : Finset {X // R.Tame X}) (o : s ⊆ ξ.support) : Within (∏ X ∈ s, ray X.1 (ξ X)) (∑ X ∈ s, .single X (ξ X)) := by
    induction s using Finset.cons_induction with
    | empty => exact fun _ _ => .of_forall fun _ => ⟨.one, by simpa using .one⟩
    | cons X s _ e =>
      rw [Finset.cons_subset, Finsupp.mem_support_iff] at o
      simpa [Ruled.cls, X.2] using (X.2.within ((x.1 X).lt_of_ne' o.1)).mul (e o.2)
  convert this _ le_rfl
  exacts [rfl, ξ.sum_single.symm]

theorem Big.fine_le (z : R.Big Z) (p : 0 ≤ t) (o : t < 1) (X) (l : 0 ≤ Λ) : R.long d (ray Z t * X) Λ ≤ R.coarse (ray Z 1 * X) Λ := by
  obtain ⟨j, -, le⟩ := z.le
  obtain ⟨s, q, lt⟩ := exists_pos_mul_lt (sub_pos.2 o) j
  grw [long_top, R.fine_le _ l q, mul_right_comm]
  refine coarse_le_of (R.late ?_) X l
  filter_upwards [((tendsto_ceil p).add ((tendsto_ceil q.le).const_mul _)).eventually_le_const (lt_sub_iff_add_lt'.1 lt), eventually_gt_atTop 0] with m h m0
  rw [← mul_div_assoc, ← add_div, div_le_one (by positivity)] at h
  exact ((le.pow _).mul_left _).trans (.of_dvd (by rw [ray_one, ray, ← pow_mul, ← pow_add]; exact pow_dvd_pow _ (mod_cast h)))

variable [R.Cuts]

theorem Within.sum_le (x : Within X ξ) (a : Ample ξ) (u : Under d J c L) (o : 1 < θ) :
    ∀ᶠ m : ℕ in atTop, ∑ j ∈ J, c j * (R.h (X m) (L j * m ^ d) / m ^ d) ≤ root d ξ * θ := by
  obtain ⟨t, p, b⟩ := a.2
  obtain ⟨s, lo, hi⟩ := exists_between o
  filter_upwards [x s lo, eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 hi)).eventually_ge_atTop 1] with m x q large
  have z : 0 ≤ θ * m := by positivity
  have := (sum_le_root le_rfl R.pos.ne' p (under_scale (t := m) u (by positivity)) x.1).trans <| root_mono le_rfl (a.1.smul z) <|
    ((x.2.add b).add (.of_le (a.1.smul (sub_nonneg.2 large)).1)).congr (by module)
  rw [root_smul le_rfl R.pos.ne' a.1 z] at this
  refine le_of_mul_le_mul_left (a := (m : ℝ)) ((Finset.mul_sum ..).trans_le ?_) (by positivity)
  convert this using 1
  exacts [Finset.sum_congr rfl fun _ _ => by rw [hull_top]; ring, by ring]

theorem Within.le_root {l : Filter ℕ} [l.NeBot] {g : ℝ → ℝ} (x : Within X ξ) (a : Ample ξ) (u : Under d J c L) (o : l ≤ atTop)
    (t : ∀ Λ, 0 ≤ Λ → Tendsto (fun m : ℕ => R.h (X m) (Λ * m ^ d) / m ^ d) l (𝓝 (g Λ))) : ∑ j ∈ J, c j * g (L j) ≤ root d ξ :=
  (le_iff_forall_one_lt_le_mul₀ (root_nonneg ..)).2 fun _ p => le_of_tendsto (tendsto_finsetSum _ fun j m => (t _ (u.1 j m).2).const_mul _) (o (x.sum_le a u p))

theorem Ample.fine (a : Ample ξ) (l : 0 ≤ Λ) : R.fine (line ξ) Λ = min (w d ξ) Λ := by
  rw [← root_pow R.pos.ne']
  refine eq_min R.pos (root_nonneg ..) (by simpa [root_pow R.pos.ne'] using full_w le_rfl a.1) (fun c L u => ?_) l
  refine (le_iff_forall_one_lt_le_mul₀ (root_nonneg ..)).2 fun θ o => ?_
  obtain ⟨t, p, b⟩ := a.2
  have q := mul_pos (sub_pos.2 o) p
  rw [mul_comm, ← root_smul le_rfl R.pos.ne' a.1 (by positivity)]
  exact (Finset.sum_le_sum fun j m => mul_le_mul_of_nonneg_left (R.fine_le _ (u.1 j m).2 q) (u.1 j m).1).trans <|
    ((a.1.within.mul (Tame.W.within q)).le_root (a.1.ample q) u R.late fun _ => R.tendsto_coarse _).trans <|
      root_mono le_rfl (a.1.smul (by positivity)) ((b.smul (sub_pos.2 o).le).congr (by module))

theorem Big.coarse (z : R.Big Z) (l : 0 ≤ Λ) : R.coarse (ray Z 1) Λ = min (w d (R.cls Z)) Λ := by
  have e {t : ℝ} (p : 0 < t) := (z.ample.smul p).fine l
  simp +contextual only [line_cls z.1, w_smul_pos] at e
  refine le_antisymm (by simpa using (R.coarse_le _ l).trans (e one_pos).le) <| le_of_tendsto (x := 𝓝[<] 1) (f := fun t : ℝ => min (t ^ d * w d (R.cls Z)) Λ)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with t ⟨p, o⟩
  simpa only [mul_one, long_top, e p] using z.fine_le p.le o 1 l

end Ruled
end FormsAsCovers.Blur.Long

import Gln.GaussianModel.RankTwo.Descent.Classes.Order
import Gln.GaussianModel.RankTwo.Descent.Classes.Volume

namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf
variable {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Complete E] [Complete k] [Complete k'] {S : Surf E} {T : Surf k} {T' : Surf k'}
  {f : SitedFieldEmbedding E k} {f' : SitedFieldEmbedding E k'} {x : Point k k'} {X Z : Sys (Fun k)} {α β c ε : ℝ}

theorem precedes_box {W Y} (x : T.Fixed X) (z : T.Fixed Z) (w : T.V.family.Box W fun _ => ε) (y : T.V.family.Box Y fun _ => β)
    (le : T.cls X + T.cls Z + (fun _ => ε - β, 0) ≼ 0) : T.V.family.Precedes (W * (fun _ => X) * fun _ => Z) Y := by
  have v := w.even.rational
  refine precedes_of_le (ε := ε - β) (x.mul z) .one (by rwa [cls_mul x z, cls_one]) ((v.mul x).mul z) y.even.rational ?_
  rw [← Pi.one_def, ← Pi.mul_def, Varieties.cls_one, Varieties.cls_mul x z, Varieties.cls_mul (v.mul x) z, Varieties.cls_mul v x, Roofs.cls_box w, Roofs.cls_box y]
  module

variable (h : S.IsChange T f) (h' : S.IsChange T' f') (e : x.comp f.toPoint = f'.toPoint)
include h h' e

theorem opposite_fixed {Z'} (p : T.Fixed X) (r : (Fun.sys x X).rank = X.rank) (e0 : 0 < ε) (le : T.cls X + T.cls Z + (fun _ => ε - β, 0) ≼ 0)
    (le' : T'.cls (Fun.sys x X) + T'.cls Z' + (fun _ => ε - β, 0) ≼ 0) (v : 2 * c < dot (T.cls Z) (T.cls Z)) (v' : dot (T'.cls Z') (T'.cls Z') = 2 * α ^ 2)
    (c0 : 0 < c) (a0 : 0 < α) (b0 : 0 < β) : letI ν := T'.cls (Fun.sys x X)
    2 * (β * α ^ 2 + α * c) ≤ (α + β) * (β * (2 * β - (ν.1 0 + ν.1 1)) - dot ν (T'.cls Z')) := by
  have pt := isPoint_of_comp h h' e
  obtain ⟨B, ne, t, t0, b, eq, eq'⟩ := exists_full pt p r
  obtain ⟨U, z, cls⟩ := exists_cls_smul (S := T) Z t0.le
  obtain ⟨U', z', cls'⟩ := exists_cls_smul (S := T') Z' t0.le
  obtain ⟨W, w⟩ := Varieties.exists_box T.V.family (a := fun _ => t * ε) fun _ => by positivity
  obtain ⟨W', w'⟩ := Varieties.exists_box T'.V.family (a := fun _ => t * ε) fun _ => by positivity
  obtain ⟨Y, y⟩ := Varieties.exists_box S.V.family (a := fun _ => t * β) fun _ => by positivity
  obtain ⟨g, q⟩ := h.exists_funSys
  obtain ⟨g', q'⟩ := h'.exists_funSys
  have b' := pt.fixed b (rank_sysAt _ (by simp))
  have y' := g'.family.box y
  have d := divides_of_precedes (c := t ^ 2 * c) g g' (Fun.point x) (fun _ => const_funPoint T' x) (fun Y => by rw [q, q']; exact funSys_funSys e Y)
    (precedes_box b z w (g.family.box y) (by simpa [eq, cls, Pi.smul_def, mul_sub] using le.smul t0.le)) w (by positivity) b ne b'.over y.even.rational z
    (by rw [Varieties.vol_eq_dot, Varieties.dot_apply, ← dot_cls, cls, dot_smul_left, dot_smul_right]; linarith [mul_lt_mul_of_pos_left v (pow_pos t0 2)])
    (by rw [vol_box y']; positivity) le_rfl
  rw [vol_box y', ← funSys_eq] at d
  have := d.le_vol (α := t * α) (precedes_box b' z' w' y' (by simpa [eq', cls', Pi.smul_def, mul_sub] using le'.smul t0.le)) w' (by positivity) b' y' z'
    (by rw [Varieties.vol_eq_dot, Varieties.dot_apply, ← dot_cls, cls', dot_smul_left, dot_smul_right, v']; ring) (by positivity) (by positivity) (by positivity)
  rw [Varieties.dot_rulings, ← proj_fst, ← proj_fst, Varieties.dot_apply, ← dot_cls, proj_cls, eq', cls'] at this
  simp only [dot_smul_left, dot_smul_right, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at this
  exact le_of_mul_le_mul_left (by linarith) (pow_pos t0 3)

theorem opposite_le {X : ℕ → Sys (Fun k)} {η ζ ν ζ'} (p : ∀ n, T.Fixed (X n)) (l : ∀ n, (X n).kernel ≤ (X n).source) (s : Tendsto (fun n => T.cls (X n)) atTop (𝓝 η))
    (t : Tendsto (fun n => T'.cls (Fun.sys x (X n))) atTop (𝓝 ν)) (z : Nef ζ) (z' : Nef ζ') (sum : η + ζ = (fun _ => β, 0)) (sum' : ν + ζ' = (fun _ => β, 0))
    (b0 : 0 ≤ β) (pos : 0 < dot ζ' ζ') : dot ζ ζ ≤ dot ζ' ζ' := by
  by_contra! lt
  obtain ⟨c, lo, hi⟩ := exists_between lt
  let a (ζ : T'.SystemClass₂) := √(dot ζ ζ / 2)
  have sq {ζ} (p : 0 < dot ζ ζ) : dot ζ ζ = 2 * a ζ ^ 2 := by rw [Real.sq_sqrt (half_pos p).le]; ring
  let F (β) (p : T'.SystemClass₂ × T'.SystemClass₂) := (a p.2 + β) * (β * (2 * β - (p.1.1 0 + p.1.1 1)) - dot p.1 p.2) - 2 * (β * a p.2 ^ 2 + a p.2 * (c / 2))
  obtain ⟨ε, e0, bad⟩ := Degree.exists_small (fun ε => F (β + 5 * ε) (ν, ζ')) (b := 0) (by
    have : β * (2 * β - (ν.1 0 + ν.1 1)) - dot ν ζ' = dot ζ' ζ' := by rw [eq_sub_of_add_eq sum']; simp; ring
    simp only [F, mul_zero, add_zero, this, sq pos] at lo ⊢
    linarith [mul_lt_mul_of_pos_left lo (show 0 < a ζ' by positivity)])
  obtain ⟨Z, -, u⟩ := z.exists_tendsto
  obtain ⟨Z', -, v⟩ := z'.exists_tendsto
  refine (eventually_const (f := (atTop : Filter ℕ))).1 ?_
  filter_upwards [(((show Continuous (F (β + 5 * ε)) by fun_prop).tendsto _).comp (t.prodMk_nhds v)).eventually_lt_const bad, (u.dot u).eventually_const_lt hi,
    (v.dot v).eventually_const_lt pos, Metric.tendsto_nhds.1 (sum ▸ s.add u) ε e0, Metric.tendsto_nhds.1 (sum' ▸ t.add v) ε e0] with n bad hi q near near'
  refine (sub_neg.1 bad).not_ge (opposite_fixed h h' e (Z := Z n) (p n) (rank_sysAt _ (l n)) e0 (le_of_dot_le fun γ n => ?_) (le_of_dot_le fun γ n => ?_)
    (by linarith) (sq q) (by linarith) (by positivity) (by positivity))
  · have := dot_le_of_near n near.le; simp at this ⊢; linarith
  · have := dot_le_of_near n near'.le; simp at this ⊢; linarith

theorem length_le_of_tendsto {X : ℕ → Sys (Fun k)} {η ν a} (p : ∀ n, T.Fixed (X n)) (l : ∀ n, (X n).kernel ≤ (X n).source)
    (s : Tendsto (fun n => T.cls (X n)) atTop (𝓝 η)) (t : Tendsto (fun n => T'.cls (Fun.sys x (X n))) atTop (𝓝 ν)) (z : Nef ((a, 0) - η)) (z' : Nef ((a, 0) - ν))
    (d : η.1 = ν.1) : ‖ν.2‖ ≤ ‖η.2‖ := by
  obtain ⟨β, b0, b⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_gt_atTop (a i))).exists
  replace b i := sub_pos.2 (b i)
  have n := T'.nef_rulings fun i => (b i).le
  have := opposite_le h h' e p l s t (z.add (T.nef_rulings fun i => (b i).le)) (z'.add n) (by ext <;> simp) (by ext <;> simp) b0 (by
    simp only [dot_add_left, dot_add_right]
    exact add_pos_of_nonneg_of_pos (add_nonneg (z'.dot_nonneg z') (n.dot_nonneg z')) (add_pos_of_nonneg_of_pos (z'.dot_nonneg n) (by
      simpa using add_pos (mul_pos (b 0) (b 1)) (mul_pos (b 1) (b 0)))))
  simp only [dot_self, Prod.fst_add, Prod.fst_sub, d, Prod.snd_add, Prod.snd_sub, add_zero, zero_sub, norm_neg] at this
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

end RankTwoForms.Descent

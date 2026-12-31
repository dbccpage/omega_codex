import Gln.GaussianModel.RankTwo.TameSystems.RiemannRoch.Basic

namespace Maass.Varieties.Rate
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {N N' : ∀ n, Sys (Ω n)} {ξ η : 𝓕.Cl} {a p : ℝ} {l : ℕ}
open Cycles

theorem lt_points (x : Nef ξ) (y : Nef η) (h : p < 𝓕.dot ξ η) : ∀ᶠ k in 𝓕.slow, p < points k .univ (ξ ::ₘ {η}) := by
  let P (k) (α β : 𝓕.Cl) := points k .univ (α ::ₘ {β})
  have symm (k α β) : P k α β = P k β α := congrArg (points k .univ) (Multiset.cons_swap α β 0)
  have add {α β γ} (a : Nef α) (b : Nef β) (c : Nef γ) : ∀ᶠ k in 𝓕.slow, P k (α + β) γ = P k α γ + P k β γ := points_add a b (by simpa) rfl
  have sq {α β} (a : Nef α) (b : Nef β) : ∀ᶠ k in 𝓕.slow, P k (α + β) (α + β) = P k α α + 2 * P k α β + P k β β := by
    filter_upwards [add a b (a.add b), add a b a, add a b b] with k e f g
    linarith [symm k α (α + β), symm k β (α + β), symm k α β]
  have le {α} (a : Nef α) : ∀ᶠ k in 𝓕.slow, P k α α ≤ 𝓕.dot α α := (points_le_volume a).mono fun k (h : P k α α / (2 : ℕ) ≤ _) => by
    rw [volume_eq_vol a, vol_eq_dot] at h; push_cast at h; linarith
  have o := 𝓕.nef_rulings
  have z := x.add y
  obtain ⟨m, m0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 h)).eventually_gt_atTop
    (𝓕.dot (𝓕.rulings + (ξ + η)) (𝓕.rulings + (ξ + η)) / 2))).exists
  have t0 : 0 < (m : ℝ)⁻¹ := by positivity
  have t := o.smul t0.le
  have mul (j : ℕ) : ∀ᶠ k in 𝓕.slow, P k ((j : ℝ) • (m : ℝ)⁻¹ • 𝓕.rulings) (ξ + η) ≥ j * P k ((m : ℝ)⁻¹ • 𝓕.rulings) (ξ + η) := by
    induction j with
    | zero => exact .of_forall fun _ => by simp [P, points_nonneg]
    | succ j h => filter_upwards [h, add (t.smul j.cast_nonneg) t z] with k h e; rw [Nat.cast_succ, add_smul, one_smul, e]; linarith
  filter_upwards [mul m, sq x y, sq z t, sq o z, le x, le y, le t, le (o.add z), volume_le_points z t0] with k e s₁ s₂ s₃ l₁ l₂ l₃ l₄
    (v : _ ≤ P k (ξ + η + _) (ξ + η + _) / (2 : ℕ))
  rw [smul_inv_smul₀ (by positivity), symm k (_ • _)] at e
  rw [volume_eq_vol (z.add t), vol_eq_dot] at v
  have key : 𝓕.dot ξ η - P k ξ η ≤ P k (ξ + η) ((m : ℝ)⁻¹ • 𝓕.rulings) := by
    simp only [map_add, LinearMap.add_apply, dot_comm η ξ, Nat.cast_ofNat] at v
    linarith [x.dot_nonneg t, y.dot_nonneg t, t.dot_nonneg x, t.dot_nonneg y]
  have n (α) : 0 ≤ P k α α := points_nonneg ..
  exact lt_of_mul_lt_mul_left (c := P k ξ η) (by linarith [mul_le_mul_of_nonneg_left key m.cast_nonneg, n 𝓕.rulings, n (ξ + η)]) (Nat.cast_nonneg m)

theorem residues_le {P B : ℕ → ∀ n, Sys (Ω n)} {θ : I → ℝ} (b : 𝓕.Bounded N) (zero : B 0 = 1) (g : ∀ l, Fractions.Gens 𝓕 (P l) (B l))
    (small : Tendsto θ 𝓕.𝒰 (𝓝 0)) (next : ∀ l, ∀ᶠ n in 𝓕.𝒰, Fractions.IsNext (𝓕.const n) (θ n) (N n) (P l n) (B l n) (B (l + 1) n)) (l) :
    𝓕.Bounded (B l) ∧ ∀ s X, 𝓕.Bounded X → l * 𝓕.residues s N X ≤ 𝓕.dimOver s (X * B l) := by
  induction l with
  | zero => exact ⟨zero ▸ .one, fun s X x => by simpa [zero] using dimOver_nonneg x.over⟩
  | succ l h =>
    have r := Fractions.Gens.bounded ((next l).mono fun _ h => h.gen) (h.1.mul b)
    have p := (g l).bounded h.1
    refine ⟨r, fun s X x => ?_⟩
    have : 𝓕.residues s N X ≤ 𝓕.dimOver s (X * B (l + 1)) - (1 - 0) * 𝓕.dimOver s (X * B l) := by
      refine ge_of_tendsto (((tendsto_inv_atTop_nhds_zero_nat.const_sub 1).mul_const _).const_sub _) ((eventually_gt_atTop 0).mono fun L L0 => ?_)
      refine le_of_forall_pos_le_add fun ε e => ?_
      obtain ⟨T, Y, lo, hi, -, le⟩ := (Fractions.le_dimOver_sub_mul_dimOver_add s (next l) small b p h.1 r x L0 e).exists
      exact (Fractions.residues_le b x (hi.bounded (T.bounded.mul (x.mul h.1)))
        ((incl_mul x.over (T.over.mul p.over)).comp (mul_left_comm T.sys X (P l) ▸ lo.incl))).trans le
    push_cast
    linarith [h.2 s X x]

omit [∀ n, Complete (Ω n)] in
theorem slow_two_pow : Tendsto (fun (k : I → ℕ) n => 2 ^ k n) 𝓕.slow 𝓕.slow :=
  tendsto_comp_slow (φ := (2 ^ ·)) (fun _ _ => by positivity) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem slow_fracs {P B : ℕ → ℕ → ∀ n, Sys (Ω n)} {b : ℕ → ℝ} (x : 𝓕.Rational N) (f : ∀ j, Fracs 𝓕 (N ^ 2 ^ j) (b j) (P j) (B j)) (l0 : 0 < l) :
    ∀ᶠ k in 𝓕.slow, letI 𝓖 := 𝓕.scale fun n => 2 ^ k n
      𝓖.Bounded (fun n => B (k n) l n) ∧ ∀ s X, leastGrowth ((count 𝓖).dim s) (ray _ (𝓕.cls N) 1) X ≤ (l : ℝ)⁻¹ * (count 𝓖).dim s (X + dims 𝓖 fun n => B (k n) l n) := by
  filter_upwards [slow_two_pow.eventually x.slow, slow_two_pow.eventually (ray_cls x), slow_tendsto,
    eventually_countable_forall.2 fun l => slow_of_eventually (.of_forall fun j => (f j).gens l),
    eventually_countable_forall.2 fun l => slow_of_eventually (.of_forall fun j => (f j).next l (1 / (j + 1)) (by positivity))] with k even e top g next
  have ⟨r, h⟩ := residues_le (P := fun l n => P (k n) l n) (B := fun l n => B (k n) l n) even.bounded (funext fun n => congrFun (f _).zero n) g
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp top) next l
  refine ⟨r, fun s => forall_dims.2 fun X b => ?_⟩
  rw [e, show power N (fun n => 2 ^ k n) 1 = fun n => N n ^ 2 ^ k n from funext fun n => by simp only [Cycles.power, NNRat.cast_one, one_mul, Nat.ceil_natCast],
    count_dim, leastGrowth_dims even.bounded b, dims_mul b r, dim_dims (b.mul r), le_inv_mul_iff₀ (by positivity)]
  exact h s X b

theorem slow_dim_le {X : ℕ → ∀ n, Sys (Ω n)} (x : ∀ j, Mild 𝓕 (X j)) (a0 : 0 < a)
    (h : ∀ j, ∃ V, 𝓕.Box V (fun _ => 2 ^ j * a) ∧ 𝓕.dim (V * X j) ≤ p * (2 ^ j) ^ 2) :
    ∀ᶠ k in 𝓕.slow, (𝓕.scale fun n => 2 ^ k n).dim (fun n => X (k n) n) ≤ p := by
  suffices ∀ Λ : ℕ, ∀ᶠ k in 𝓕.slow, ∀ ε > 0, (𝓕.scale fun n => 2 ^ k n).hull (fun n => X (k n) n) Λ ≤ p + ε * (Λ + 1) from
    (eventually_countable_forall.2 this).mono fun k h => ciSup_le fun Λ => Degree.le_of_small _ (h Λ)
  refine fun Λ => slow_forall_pos (fun ε e => ?_) fun ε δ k _ l h => h.trans (by gcongr)
  obtain ⟨δ, d, le⟩ := hullAt_le_hull_mul 𝓕 e
  have lt (j) : 𝓕.hullAt (X j) (fun _ => δ * (2 ^ j * a)) (Λ * (2 ^ j) ^ 2) < (p + ε * (Λ + 1)) * (2 ^ j) ^ 2 := by
    obtain ⟨V, v, h⟩ := h j
    grw [le (x j).over v (fun _ => ⟨by positivity, le_rfl⟩) (by positivity), ((x j).mul v.mild).hull_le (by positivity), mul_comm (X j), h]
    linarith [show 0 < ε * (2 ^ j) ^ 2 by positivity]
  filter_upwards [slow_of_eventually (.of_forall fun j => (x j).over), slow_of_eventually (.of_forall fun j =>
    (Volume.tendsto_term_hull (x j).over (fun _ => by positivity) (by positivity)).eventually_le_const (lt j))] with k
    (o : (𝓕.scale fun n => 2 ^ k n).Over fun n => X (k n) n) h
  refine (hull_le_hullAt o (fun _ => mul_pos d a0) Λ.cast_nonneg).trans (le_of_tendsto (Volume.tendsto_term_hull o (fun _ => mul_pos d a0) Λ.cast_nonneg) ?_)
  filter_upwards [h] with n h
  rw [unit_scale _ fun _ => by positivity, Fintype.card_fin, mul_pow, ← div_div, div_le_iff₀ (by positivity)]
  push_cast
  refine le_of_eq_of_le ?_ h
  congr 1
  exact congrArg₂ _ (funext fun _ => by ring) (by push_cast [Fintype.card_fin]; ring)

theorem dot_le_of_powers {P Z Q B : ℕ → ℕ → ∀ n, Sys (Ω n)} {b : ℕ → ℝ} (f : ∀ j, Fracs 𝓕 (N ^ 2 ^ j) (b j) (P j) (Z j))
    (g : ∀ j, Fracs 𝓕 (N' ^ 2 ^ j) (b j) (Q j) (B j)) (l0 : 0 < l) (a0 : 0 < a)
    (h : ∀ j, ∃ V, 𝓕.Box V (fun _ => 2 ^ j * a) ∧ 𝓕.dim (V * (B j l * Z j l)) ≤ p * l ^ 2 * (2 ^ j) ^ 2) : 𝓕.dot (𝓕.cls N) (𝓕.cls N') ≤ p := by
  by_contra! lt
  obtain ⟨k, ⟨z, hz⟩, ⟨b, hb⟩, le, lt⟩ := ((slow_fracs (by simpa using (f 0).norm.rational) f l0).and ((slow_fracs (by simpa using (g 0).norm.rational) g l0).and
    ((slow_dim_le (fun j => ((g j).mild l).mul ((f j).mild l)) a0 h).and (slow_two_pow.eventually (lt_points (.cls N) (.cls N') lt))))).exists
  have cut (φ : (count (𝓕.scale fun n => 2 ^ k n)).Cycle) (R s X) : φ.cut R s X ≤ φ.res (R 1) s X := by simpa using φ.cut_le R s X 1
  have one (s X) := (cut (count _).whole _ s X).trans ((Count.Cycle.res_le_least (c := 1) (Y := 0) _ (by simp) _ s X).trans (by simpa only [one_mul, add_zero] using hb s X))
  refine lt.not_ge ((cut _ _ _ _).trans ((Count.Cycle.res_le_least _ one _ _ _).trans ?_))
  grw [hz, zero_add, dims_mul b z, count_dim, dim_dims (b.mul z), dimOver_univ (b.mul z).over]
  calc _ ≤ (l : ℝ)⁻¹ * ((l : ℝ)⁻¹ * (p * l ^ 2)) := by gcongr; exact le
    _ = p := by field_simp

end
end Maass.Varieties.Rate

import Gln.GaussianModel.RankTwo.TameSystems.Heights.GradedPieceSections

namespace Maass.Varieties.TwoHeights
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y Z Z' Z'' : ∀ n, (Ω n).Sub Unit} {V K : ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ} {i : Fin 2} {c d d' p w β M Φ δ ε : ℝ}

open Growth (Small HasRoots)

variable (𝓕) in
def slant (i : Fin 2) (p : ℝ) : 𝓕.Cl := 𝓕.ruling (i + 1) + p • 𝓕.ruling i

omit [∀ n, Complete (Ω n)] in
theorem dot_slant (i p) (ξ : 𝓕.Cl) : 𝓕.dot (slant 𝓕 i p) ξ = 𝓕.degree i ξ + p * 𝓕.degree (i + 1) ξ := by
  simp [slant, dot_ruling, show i + 1 + 1 = i by revert i; decide]

omit [∀ n, Complete (Ω n)] in
theorem nef_slant (i) (h : 0 ≤ p) : Nef (slant 𝓕 i p) := .add (by simp) (.smul h (by simp))

theorem lower_degree (y : 𝓕.Subsheaf Y) (i) (e : 0 < δ) :
    ∃ R ≥ 0, ∀ X, 𝓕.Subsheaf X → 𝓕.degree i (𝓕.chern Y) ≤ 𝓕.degree i (𝓕.chern X) + δ + R * 𝓕.gap X Y := by
  obtain ⟨R, p, l⟩ := ((eventually_ge_atTop 0).and ((y.tendsto_tilt i).eventually_const_le (sub_lt_self _ e))).exists
  exact ⟨R, p, fun X x => by linarith [tilt_quot_le x.field y.field i p, x.tilt_le i p]⟩

theorem lower_slant (y : 𝓕.Subsheaf Y) (i) (h : 0 ≤ p) (e : 0 < δ) :
    ∃ R ≥ 0, ∀ X, 𝓕.Subsheaf X → 𝓕.dot (slant 𝓕 i p) (𝓕.chern Y) ≤ 𝓕.dot (slant 𝓕 i p) (𝓕.chern X) + δ + R * 𝓕.gap X Y := by
  obtain ⟨ε, e, l⟩ := exists_pos_mul_lt e (1 + p)
  obtain ⟨R, r, a⟩ := lower_degree y i e
  obtain ⟨S, s, b⟩ := lower_degree y (i + 1) e
  exact ⟨R + p * S, by positivity, fun X x => by simp only [dot_slant]; linear_combination a X x + p * b X x + l.le⟩

theorem chord_le (x : 𝓕.Rational K) (i) (w0 : 0 < w) (b : 0 < β) (l : β ≤ M) :
    2 * w * (M * 𝓕.hull K (β ^ 2) + β * 𝓕.hull K (M ^ 2)) ≤ β * (M + β) * 𝓕.dot (slant 𝓕 i (w ^ 2)) (𝓕.cls K) := by
  have m := b.trans_le l
  have p : 0 < β * (M + β) := by positivity
  have h := bogomolov (s := .univ) (c := ![M / (β * (M + β)), β / (β * (M + β))]) (Λ := ![β ^ 2, M ^ 2]) x
    (fun j _ => by fin_cases j <;> constructor <;> dsimp <;> positivity) fun r r0 => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, div_mul_eq_mul_div, ← add_div, div_le_iff₀ p, Fintype.card_fin]
      obtain u | u := le_total r β
      · linear_combination M * min_le_left (r ^ 2) (β ^ 2) + β * min_le_left (r ^ 2) (M ^ 2) + r * (M + β) * u
      obtain v | v := le_total r M
      · linear_combination M * min_le_right (r ^ 2) (β ^ 2) + β * (min_le_left (r ^ 2) (M ^ 2) + mul_nonneg (sub_nonneg.2 u) (sub_nonneg.2 v))
      · linear_combination M * min_le_right (r ^ 2) (β ^ 2) + β * min_le_right (r ^ 2) (M ^ 2) + β * (M + β) * v
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, div_mul_eq_mul_div, ← add_div, volume_eq_vol (.cls K), vol_eq_dot, Fintype.card_fin] at h
  have v : 𝓕.dot (𝓕.cls K) (𝓕.cls K) ≤ 2 * (𝓕.degree i (𝓕.cls K) * 𝓕.degree (i + 1) (𝓕.cls K)) :=
    (dot_self_le_degrees _).trans (by fin_cases i <;> simp [mul_comm])
  rw [← div_le_iff₀' p, mul_div_assoc]
  refine (abs_le_of_sq_le_sq' ?_ ((nef_slant i (sq_nonneg w)).dot_nonneg (.cls K))).2
  rw [dot_slant]
  linear_combination 4 * w ^ 2 * (h + v / 2) + sq_nonneg (𝓕.degree i (𝓕.cls K) - w ^ 2 * 𝓕.degree (i + 1) (𝓕.cls K))

variable (𝓕) in
def Bound (V : ∀ n, Sys (Ω n)) (Z Z' : ∀ n, (Ω n).Sub Unit) (β Φ : ℝ) : Prop := ∃ i, ∃ w > 0, ∀ X, 𝓕.Subsheaf X → Z ≤ X → X ≤ Z' →
  𝓕.dot (slant 𝓕 i (w ^ 2)) (𝓕.chern Z - 𝓕.chern X + (𝓕.corank Z - 𝓕.corank X) • 𝓕.cls V) ≤ 2 * w * ((𝓕.corank Z - 𝓕.corank X) * β + Φ)

variable (𝓕) in
def Adds (V : ∀ n, Sys (Ω n)) (Z Z' : ∀ n, (Ω n).Sub Unit) (d : ℝ) : Prop :=
  ∀ c, (∀ Λ ≥ 0, 𝓕.corank Z' * 𝓕.hull (V * quot Z') Λ ≤ c) → ∀ Λ ≥ 0, 𝓕.corank Z * 𝓕.hull (V * quot Z) Λ ≤ c + d

omit [∀ n, Complete (Ω n)] in
theorem Adds.trans (h : Adds 𝓕 V Z Z' d) (k : Adds 𝓕 V Z' Z'' d') (l : d + d' ≤ c) : Adds 𝓕 V Z Z'' c := fun _ b Λ p => by linarith [h _ (k _ b) Λ p]

theorem eventually_small (f : ℝ → ℝ) (h : f 0 < c) (k : Continuous f := by fun_prop) : ∀ᶠ e in 𝓝[>] 0, 0 < e ∧ f e < c :=
  eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((k.tendsto 0).eventually_lt_const h))

variable (v : HasRoots 𝓕 V a) (r : 𝓕.Rational V) (z : 𝓕.Subsheaf Z) (z' : 𝓕.Subsheaf Z') (le : Z ≤ Z')
include v z z' le

theorem Bound.part (h : Bound 𝓕 V Z Z' β Φ) (b : 0 < β) (l : β ≤ M) (ε0 : 0 < ε) : ∀ᶠ e in 𝓝[>] 0, ∀ ⦃T K σ⦄, Small 𝓕 e T → Part 𝓕 Z Z' (T * V) K σ e →
    σ * (𝓕.hull K (M ^ 2) - 𝓕.hull K (β ^ 2)) ≤ (M + β) * Φ + ε := by
  obtain ⟨i, w, w0, h⟩ := h
  have m := b.trans_le l
  have nef := nef_slant (𝓕 := 𝓕) i (sq_nonneg w)
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt (show 0 < 2 * w * β * ε by positivity) (β * (M + β))
  obtain ⟨R, R0, low⟩ := lower_slant z' i (sq_nonneg w) δ0
  have chord {K} (x : 𝓕.Rational K) := chord_le x i w0 b l
  generalize slant 𝓕 i (w ^ 2) = ξ at *
  filter_upwards [eventually_small (fun e => β * (M + β) * (δ + e * (R + 𝓕.dot ξ (𝓕.cls V) + 2 * 𝓕.dot ξ 𝓕.rulings)) + 2 * w * (M + β) * e)
    (by simpa using lt)] with e ⟨e0, small⟩ T K σ t f
  obtain ⟨T', K', s, t', g, full, main⟩ := f.trim (sq_nonneg β) (sq_nonneg M) e0
  rw [← mul_assoc] at g
  obtain ⟨X, x, lo, rank, out, cls⟩ := z.exists_span le v (t'.mul t).rational g.valued g.share
  have bog : s * (2 * w * (M * 𝓕.hull K' (β ^ 2) + β * 𝓕.hull K' (M ^ 2))) ≤ s * (β * (M + β) * 𝓕.dot ξ (𝓕.cls K')) := by
    obtain rfl | p := g.nonneg.eq_or_lt
    exacts [by simp, mul_le_mul_of_nonneg_left (chord (g.rational p)) p.le]
  have deg : s * 𝓕.dot ξ (𝓕.cls K') ≤ 2 * w * (s * β + Φ) + δ + e * (R + 𝓕.dot ξ (𝓕.cls V) + 2 * 𝓕.dot ξ 𝓕.rulings) := by
    have c := nef.dot_mono (add_le_add (add_le_add cls (x.submodular z')) (t'.mul t).le)
    have h := h _ (x.inf z') (le_inf lo le) inf_le_right
    have low := low _ (x.sup z')
    have := nef.dot_nonneg (.cls V)
    have mod := corank_modular (𝓕 := 𝓕) X Z'
    rw [gap_of_ge le_sup_right] at low
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at c h
    linear_combination c + h + low + R * out + 𝓕.dot ξ (𝓕.cls V) * (out + mod + rank) + 2 * w * β * (corank_anti (𝓕 := 𝓕) (le_sup_right (a := X) (b := Z')) - mod - rank)
  refine le_of_mul_le_mul_left ?_ (show 0 < 2 * w * β by positivity)
  linear_combination 2 * w * β * main + bog + β * (M + β) * deg + 2 * w * M * full + small.le

include r in
theorem Bound.adds (h : Bound 𝓕 V Z Z' β Φ) (top : Bound 𝓕 V Z Z' M 0) (b : 0 < β) (l : β ≤ M) :
    Adds 𝓕 V Z Z' ((𝓕.corank Z - 𝓕.corank Z') * β ^ 2 + (M + β) * Φ) := fun c bound Λ p => by
  have m := b.trans_le l
  obtain w | w := (corank_nonneg (𝓕 := 𝓕) Z).eq_or_lt
  · obtain ⟨i, u, u0, h⟩ := h
    have w' : 𝓕.corank Z' = 0 := le_antisymm (w ▸ corank_anti le) (corank_nonneg _)
    have : 0 ≤ Φ := by simpa [u0] using h Z z le_rfl le
    have : 0 ≤ c := by simpa [w'] using bound 0 le_rfl
    simp only [← w, w', sub_self, zero_mul]
    positivity
  refine Degree.le_of_small (fun ε => c + ((𝓕.corank Z - 𝓕.corank Z') * β ^ 2 + (M + β) * Φ) + 4 * ε) fun ε ε0 => ?_
  have c0 : 0 ≤ c := le_trans (by
    obtain w | w := (corank_nonneg (𝓕 := 𝓕) Z').eq_or_lt
    exacts [by simp [← w], mul_nonneg w.le (hull_nonneg (r.mul (z'.rational w)).over le_rfl)]) (bound 0 le_rfl)
  obtain ⟨R, lo, hi⟩ := ((eventually_ge_atTop M).and ((tendsto_pow_atTop two_ne_zero).eventually_ge_atTop Λ)).exists
  obtain ⟨e, ⟨e0, small⟩, mid, high⟩ := ((eventually_small (· * β ^ 2) (c := ε) (by simpa)).and <|
    (h.part v z z' le b l ε0).and (top.part v z z' le m lo ε0)).exists
  obtain ⟨T, K, σ, t, f, main⟩ := exists_part (Λ := (c + ε) / e) r z z' w (by positivity) p e0 (lt_add_of_le_of_pos (bound _ (by positivity)) ε0)
  rw [div_div_cancel₀ (by positivity)] at f
  obtain ⟨X, -, -, rank, out, -⟩ := z.exists_span le v t.rational f.valued f.share
  have ends : σ * (𝓕.hull K Λ + 𝓕.hull K (β ^ 2)) ≤ σ * (𝓕.hull K (R ^ 2) + β ^ 2) := by
    obtain rfl | s := f.nonneg.eq_or_lt
    exacts [by simp, mul_le_mul_of_nonneg_left (add_le_add (hull_mono (f.rational s).over p hi) (price_hull_le_parameter₂ (f.rational s).over (sq_nonneg β))) s.le]
  linear_combination main + mid t f + high t f + ends + small.le + β ^ 2 * (rank + out + corank_anti (𝓕 := 𝓕) (le_sup_left (a := X) (b := Z')))

end
end Maass.Varieties.TwoHeights

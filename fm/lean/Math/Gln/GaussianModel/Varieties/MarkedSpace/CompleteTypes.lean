import Gln.GaussianModel.Varieties.MarkedSpace.HallGenericOperator
import Gln.GaussianModel.Varieties.MarkedSpace.SumOfCopies

noncomputable section
namespace GaussianVarieties.Marked
open GaussianCohomology Submodule Filter Topology GaussianFoundations.Laurent MulOpposite
open RamanujanBound (IsHard)
variable {Λ F J V : Type} [Ring Λ] [Norm Λ] [Neumann Λ] [AddCommGroup V] [Module Λ V] [OpField F] {s t : Finset J} {ε δ : ℝ} {f g w : Option J → F} {u : Fˣ}

theorem solve_extend [DecidableEq J] {C : Type} [Ring C] (x : Marked Λ C J V) (l : t ⊆ s) (w) : x.solve s (fun j => if j ∈ t.insertNone then w j else 0) = x.solve t w := by
  ext; simp only [mem_solve]
  exact and_congr_right' (forall_congr' fun j => by split_ifs with h; exacts [by simp only [h, Finset.insertNone.monotone l h], by simp [h, -Finset.mem_insertNone]])

theorem Carries.excess_solve_le_of_carries {ψ} (h : Carries s δ f g ψ) (x : Marked Λ F J V) [FinDim Λ x.top] :
    exc ((x.solve s f).map (x.act (op ψ))) (x.solve s g) ≤ (s.card + 1) * δ * rdim Λ x.top := by
  refine excess_inf_le₃.trans ?_
  rw [excess_eq_zero_of_le₂ (B := x.top) (by rintro _ ⟨v, m, rfl⟩; exact x.act_top _ m.1), zero_add]
  refine (excess_iInf_le₂ ..).trans ((Finset.sum_le_card_nsmul _ _ (rdim Λ x.top * δ) fun j m => ?_).trans (by simp; linarith))
  obtain ⟨c, d, l⟩ := h j m
  grw [← l, ← rdim_map_act_eq_mul_norm, ← exc_ker_eq_rdim_map, excess_map_eq_excess_comap, ← excess_mono₄ (inf_le_left : x.solve s f ≤ _) le_rfl]
  · unfold exc
    refine sub_le_sub_left (realModuleDim_mono (le_inf inf_le_left fun v k => ?_)) _
    have a := (x.mem_solve.1 k.1).2
    have e := k.2
    simp [show x.act (op (f none)) v = 0 from a none (by simp), sub_eq_zero] at e
    simpa [e] using x.act_cond (op d) (a j m)
  all_goals exact realModuleDim_nonneg

theorem Carries.solve_le (h : Carries s δ f g u) (x : Marked Λ F J V) [FinDim Λ x.top] :
    rdim Λ (x.solve s f) ≤ rdim Λ (x.solve s g) + (s.card + 1) * δ * rdim Λ x.top := by
  have mul (a b : F) (v) : x.act (op b) (x.act (op a) v) = x.act (op (a * b)) v := by simp
  grw [← realDim_map_eq₂ (g := x.act (op u)) fun v _ z => by simpa [z] using (mul u ↑u⁻¹ v).symm, ← h.excess_solve_le_of_carries]; exact rdim_le_add_excess₂ _

theorem Carries.pair_le (h : Carries s δ f g u) (w) : pair s w f ≤ pair s w g + (s.card + 1) * δ := by
  have : 0 ≤ δ := (norm_nonneg _).trans (norm_proj_le.2 (h none (by simp)))
  rw [pair_comm, pair_comm (f := g)]
  exact (h.solve_le _).trans (add_le_add_right (mul_le_of_le_one_right (by positivity) (rdim_leftIdeal_le_one _)) _)

theorem norm_proj [DecidableEq J] {j} (m : j ∈ s.insertNone) : ‖proj (f none) (f j)‖ = pair s (fun k => if k = j ∧ k ≠ none then 1 else 0) f := by
  rw [← Neumann.norm_map evens, ← realDim_span_singleton]
  refine congrArg (fun A : Submodule F F => rdim F A) (Submodule.ext fun v => mem_span_singleton.trans (.trans (b := v * evens (proj (f none) (f j)) = v)
    ⟨by rintro ⟨v, rfl⟩; simp [mul_assoc, ← map_mul], fun e => ⟨v, e⟩⟩ ?_))
  rw [mul_proj, mem_solve_kernels]
  cases j with
  | none => simp
  | some j => simp +contextual [apply_ite (odds (R := F)), forall_comm (α := _ ∈ s), show j ∈ s by simpa using m]

theorem pair_zero : pair s 0 f = 1 - ‖f none‖ := by
  rw [pair, show (ofTuple f).solve s 0 = (LinearMap.toSpanSingleton F F (evens (f none))).ker by ext; simp [mem_solve_kernels], eq_sub_iff_add_eq,
    ← Neumann.norm_map evens, ← realDim_span_singleton, LinearMap.span_singleton_eq_range]
  exact (realDim_ker_add_lrank _).trans realDim_self

theorem exists_unit (a ψ : F) : ∃ u : Fˣ, ‖proj a a * (u - ψ)‖ ≤ ‖proj a ψ‖ := by
  generalize hp : proj a a = p
  have pp : p * p = p := hp ▸ proj_idem
  have pa : p * a = 0 := hp ▸ proj_left
  obtain ⟨x, y, hx, e, yp⟩ : ∃ x y, p * ψ = x ∧ x * y * x = x ∧ y * p = y :=
    let ⟨y, e⟩ := OpField.regular (p * ψ); ⟨_, y * p, rfl, by linear_combination (norm := noncomm_ring) e + p * ψ * y * pp * ψ, by rw [mul_assoc, pp]⟩
  have i : x * y * (x * y) = x * y := by rw [← mul_assoc, e]
  have px : p * x = x := by rw [← hx, ← mul_assoc, pp]
  obtain ⟨b, c, k⟩ := Neumann.exists_factor (x := 1 - x * y) (y := 1 - y * x) <| by
    rw [rank_one_sub i, rank_one_sub (by rw [mul_assoc, ← mul_assoc x, e])]
    exact sub_le_sub_left ((rank_mul_le_right ..).trans (by simpa [e] using rank_mul_le_left (x * y) x)) _
  have one : (x + (1 - x * y) * b * (1 - y * x)) * (y * x * y + (1 - y * x) * c) = 1 := by
    linear_combination (norm := noncomm_ring) (1 - x * y) * k + e * (2 * y - c) + (1 - x * y) * b * y * e * (c - y)
  obtain ⟨u, hu⟩ := isUnit_iff_rank.2 ((GaussianFoundations.Laurent.rank_le_one _).antisymm (le_of_eq_of_le (by rw [one, norm_one]) (rank_mul_le_left (x + (1 - x * y) * b * (1 - y * x)) _)))
  refine ⟨u, le_of_eq_of_le (congrArg _ ?_) (rank_mul_le_mid (p - x * y) _ (b * (1 - y * x)))⟩
  rw [hu, show (p - x * y) * proj a ψ = p - x * y from (mul_proj (.id F)).2 ⟨by rw [← yp]; simp [sub_mul, mul_assoc, pa],
    by rw [← yp]; simp [sub_mul, mul_assoc, hx]; simp [← mul_assoc, e]⟩]
  linear_combination (norm := noncomm_ring) px * (1 - y * b * (1 - y * x)) - hx 

theorem norm_sub_mul {p q : F} (a : p * p = p) (b : q * q = q) : ‖q - q * p‖ = ‖p - p * q‖ + ‖q‖ - ‖p‖ := by
  have key {p : F} (q : F) (a : p * p = p) : ‖q - q * p‖ = exc (F ∙ q) (F ∙ p) := by
    rw [show F ∙ p = (LinearMap.mulRight F (1 - p)).ker from le_antisymm (by simp [mul_sub, a]) fun v m => mem_span_singleton.2 ⟨v, .symm (by simpa [mul_sub, sub_eq_zero] using m)⟩,
      exc_ker_eq_rdim_map, map_span, Set.image_singleton]; simp [mul_sub]
  rw [key q a, key p b, exc, exc, inf_comm]; simp; ring

variable [Countable J]

theorem exists_multiple (f : Option J → F) {r : ℝ} (pos : 0 ≤ r) (h : r * (1 - ‖f none‖) ≤ 1) : ∃ g, ∀ {Λ V : Type} [Ring Λ] [Norm Λ] [Neumann Λ] [AddCommGroup V]
    [Module Λ V] (x : Marked Λ F J V) [FinDim Λ x.top] s, rdim Λ (x.solve s g) = r * rdim Λ (x.solve s f) := by
  obtain ⟨k, l⟩ := exists_nat_gt r
  have kp := pos.trans_lt l
  have : NeZero k := ⟨by rintro rfl; simp at kp⟩
  obtain ⟨e, i, n⟩ := exists_idempotent F (div_nonneg pos kp.le) ((div_le_one kp).2 l.le)
  obtain ⟨ρ, a⟩ := exists_spectators (F := F) (f, (1 : Option J → F))
  have key {Λ V : Type} [Ring Λ] [Norm Λ] [Neumann Λ] [AddCommGroup V] [Module Λ V] (x : Marked Λ F J V) [FinDim Λ x.top] (s) :
      k * rdim Λ (x.solve s fun j => mix (ρ e) (f j) 1) = r * rdim Λ (x.solve s f) := by
    erw [solve_mix x a i]; rw [n, (Submodule.eq_bot_iff (x.solve s 1)).2 fun v m => by simpa using (x.mem_solve.1 m).2 none]; simp; field_simp
  obtain ⟨g, P, Q, d⟩ := exists_folds (ι := Unit) (fun j => .diagonal fun _ : Fin k => mix (ρ e) (f j) 1) <| by
    have : k * pair ∅ _ 0 = r * pair ∅ f 0 := key _ _
    simp only [pair_comm (f := 0), pair_zero] at this; simp; linarith
  refine ⟨g, fun x _ s => ?_⟩
  have := d.realDim_eq_of_folds (s := s) x (A := .pi .univ fun _ => x.solve s fun j => mix (ρ e) (f j) 1) fun r => by
    simp only [Submodule.mem_pi, mem_solve, mat_diagonal]; exact ⟨fun h => ⟨fun i => (h i trivial).1, fun j m i => (h i trivial).2 j m⟩, fun h i _ => ⟨h.1 i, (h.2 · · i)⟩⟩
  simpa [rdim_submodule_pi_eq_sum, key] using this.symm

variable [IsHard (lin F)]

variable (F s) in
theorem exists_modulus (pos : 0 < ε) : ∃ δ > 0, ∀ f g : Option J → F, (∀ w, |pair s w f - pair s w g| ≤ δ) → ∃ u : Fˣ, Carries s ε f g u := by
  by_contra! no
  choose f g near no using fun n : ℕ => no (1 / (n + 1)) (by positivity)
  let U := hyperfilter ℕ
  have sur := (isFieldProd_ultraPower (F := F) U).surjective
  have same (w) : pair s w (fun j => UltraPower.mk U (f · j)) = pair s w fun j => UltraPower.mk U (g · j) := by
    obtain ⟨w, rfl⟩ := sur.comp_left w
    exact sub_eq_zero.1 (tendsto_nhds_unique ((tendsto_pair U s (fun i j => w j i) f).sub (tendsto_pair U s (fun i j => w j i) g))
      (squeeze_zero_norm (fun n => near n _) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)))
  obtain ⟨ψ, c, h⟩ := hall s (fun j => UltraPower.mk U (f · j)) (fun j => UltraPower.mk U (g · j)) (half_pos (half_pos pos))
  obtain ⟨ψ, rfl⟩ := sur ψ
  specialize h 0 0 fun α _ P o u => by
    have u := u.union (Conds.uses_ofTuple 0 o)
    obtain ⟨w, a⟩ := u.exists_tuple; obtain ⟨w', b⟩ := (u.insert o).exists_tuple
    simp only [gain_eq, a, b, ← pair.eq_1, same, sub_self, le_rfl]
  rw [pair_zero, kernel, Option.elim, rank_one_sub proj_idem, sub_sub_cancel, zero_add, ← mul_one (proj ..), norm_proj_le, ← map_one (UltraPower.mk U)] at h
  have lt := half_lt_self (half_pos pos)
  obtain ⟨i, c, h⟩ := ((c.eventually U lt).and (eventually_kills U h lt)).exists
  obtain ⟨u, l⟩ := exists_unit (f i none) (ψ i)
  refine no i u fun j m => norm_proj_le.1 ?_
  rw [show proj (f i none) (f i j) * (u * g i j) = proj (f i none) (f i j) * (ψ i * g i j) + proj (f i none) (f i j) * (proj (f i none) (f i none) * (u - ψ i)) * g i j by
    rw [← mul_assoc _ (proj ..), show proj (f i none) (f i j) * proj (f i none) (f i none) = _ from (mul_proj (.id F)).2 ⟨proj_left, proj_left⟩]; noncomm_ring]
  grw [norm_add_le, norm_proj_le.2 (c j m), rank_mul_le_mid, l]
  have := norm_proj_le.2 h; simp at this; linarith

variable (F s) in
theorem exists_wild_modulus (pos : 0 < ε) : ∃ δ > 0, ∀ f g : Option J → F, (∀ w, |pair s w f - pair s w g| ≤ δ) → ∀ {Λ V : Type} [Ring Λ] [Norm Λ] [Neumann Λ]
    [AddCommGroup V] [Module Λ V] (x : Marked Λ F J V) [FinDim Λ x.top], |rdim Λ (x.solve s f) - rdim Λ (x.solve s g)| ≤ ε * rdim Λ x.top := by
  obtain ⟨δ, p, h⟩ := exists_modulus F s (ε := ε / (s.card + 1)) (by positivity)
  refine ⟨δ, p, fun f g n Λ V _ _ _ _ _ x _ => ?_⟩
  have a := (h f g n).choose_spec.solve_le x
  have b := (h g f fun w => (abs_sub_comm ..).trans_le (n w)).choose_spec.solve_le x
  rw [mul_div_cancel₀ _ (by positivity)] at a b
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem exists_type {θ : Finset J → (Option J → F) → ℝ} (h : ∀ s, ∀ ε > 0, ∃ f, ∀ t ⊆ s, ∀ w, |pair t w f - θ t w| ≤ ε) : ∃ f, ∀ s w, pair s w f = θ s w := by
  classical
  obtain ⟨s, mono, all⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset J)
  choose δ pos mod using fun k => exists_modulus F (s k) (ε := 2⁻¹ ^ k) (by positivity)
  let Good (k) (p : Option J → F) := (∀ j, p j * p j = p j ∧ p j * p none = p j) ∧ ∀ t ⊆ s k, ∀ w, |pair t w (1 - p ·) - θ t w| ≤ min (δ k / 2) (2⁻¹ ^ k)
  have top (a b : F) : proj a b * proj a a = proj a b := (mul_proj (.id F)).2 ⟨proj_left, proj_left⟩
  have good {k f} (n : ∀ t ⊆ s k, ∀ w, |pair t w f - θ t w| ≤ min (δ k / 2) (2⁻¹ ^ k)) (u : Fˣ) {q : Option J → F}
      (a : ∀ j, q j * (u * proj (f none) (f j) * ↑u⁻¹) = q j) (b : ∀ j, u * proj (f none) (f j) * ↑u⁻¹ * q j = u * proj (f none) (f j) * ↑u⁻¹) : Good k q := by
    replace b (j) : proj (f none) (f j) * (↑u⁻¹ * q j) = proj (f none) (f j) * ↑u⁻¹ := by simpa [mul_assoc] using b j
    refine ⟨fun j => ⟨by nth_rw 1 3 [← a]; simp only [mul_assoc, b], by rw [← a j, ← top]; simp only [mul_assoc, b]⟩, fun t l w => le_of_eq_of_le ?_ (n t l w)⟩
    have x := Carries.pair_le (s := t) (δ := 0) (f := (1 - q ·)) (g := f) (u := u) (fun j _ => ⟨0, u * f j, by dsimp only; rw [← a j]; simp [sub_mul, mul_assoc]⟩) w
    have y := Carries.pair_le (s := t) (δ := 0) (g := (1 - q ·)) (f := f) (u := u⁻¹) (fun j _ => norm_proj_le.1 (by simp [mul_sub, b])) w
    congr 2; linarith
  have step (k) (p : {p // Good k p}) : ∃ q : {p // Good (k + 1) p}, ∀ j ∈ (s k).insertNone, ‖q.1 j - p.1 j‖ ≤ 6 * 2⁻¹ ^ k := by
    obtain ⟨p, i, near⟩ := p
    obtain ⟨f, n⟩ := h (s (k + 1)) (min (min (δ k / 2) (2⁻¹ ^ k)) (min (δ (k + 1) / 2) (2⁻¹ ^ (k + 1)))) (by have := pos k; have := pos (k + 1); positivity)
    have close (w) : |pair (s k) w (1 - p ·) - pair (s k) w f| ≤ 2 * min (δ k / 2) (2⁻¹ ^ k) := by
      grw [abs_sub_le _ (θ (s k) w), near _ le_rfl, abs_sub_comm, n _ (mono k.le_succ), min_le_left (min ..), two_mul]
    obtain ⟨u, c⟩ := mod k _ _ fun w => (close w).trans (by grw [min_le_left]; linarith)
    let r (j) := u * proj (f none) (f j) * ↑u⁻¹
    have rr (j) : r j * r j = r j := by simp [r, mul_assoc, ← mul_assoc (proj ..) (proj ..)]
    refine ⟨⟨fun j => (r j + p j - r j * p j) * r j, good (fun t l w => (n t l w).trans (min_le_right ..)) u (fun j => (mul_assoc ..).trans (congrArg _ (rr j)))
      fun j => show r j * _ = r j by simp [← mul_assoc, mul_sub, mul_add, rr]⟩, fun j m => ?_⟩
    have small (l) (m : l ∈ (s k).insertNone) (e : p j * p l = p j) : ‖p j * u * f l‖ ≤ 2⁻¹ ^ k :=
      let ⟨_, _, h⟩ := c l m; by simpa [mul_sub, ← mul_assoc, e, i] using (rank_mul_le_right (p j) _).trans h
    have one : ‖p j - p j * r j‖ ≤ 2 * 2⁻¹ ^ k := by
      obtain ⟨c, d, e⟩ := proj_eq (f none) (f j)
      grw [show p j - p j * r j = p j * u * f none * (c * ↑u⁻¹) + p j * u * f j * (d * ↑u⁻¹) by simp [r, e, mul_sub, sub_mul, mul_assoc]; abel,
        norm_add_le, rank_mul_le_left _ (c * _), rank_mul_le_left _ (d * _), small j m (i j).1, small none (by simp) (i j).2, two_mul]
    have two := (close fun k => if k = j ∧ k ≠ none then 1 else 0).trans (mul_le_mul_of_nonneg_left (min_le_right ..) zero_le_two)
    rw [← norm_proj m, ← norm_proj m] at two
    have three : ‖proj (1 - p none) (1 - p j)‖ ≤ ‖p j‖ := by
      rw [sub_eq_zero.1 ((mul_one_sub ..).symm.trans (proj_right (a := 1 - p none) (b := 1 - p j)))]; exact rank_mul_le_right ..
    grw [show (r j + p j - r j * p j) * r j - p j = (r j - r j * p j) * r j - (p j - p j * r j) by noncomm_ring, norm_sub_le, rank_mul_le_left, norm_sub_mul (i j).1 (rr j)]
    linarith [(abs_le.1 two).1, show ‖r j‖ ≤ _ from rank_mul_le_mid ..]
  choose next near using step
  obtain ⟨f, n⟩ := h (s 0) (min (δ 0 / 2) (2⁻¹ ^ 0)) (by have := pos 0; positivity)
  let p : ∀ k, {p // Good k p} := Nat.rec ⟨fun j => proj (f none) (f j), good n 1 (by simp) (by simp)⟩ next
  have large (j : Option J) : ∀ᶠ k in atTop, j ∈ (s k).insertNone := (all.eventually_ge_atTop j.toFinset).mono fun k l => Finset.mem_insertNone.2 fun a m => l (by simpa)
  choose q lim using fun j => cauchySeq_tendsto_of_complete <| cauchySeq_of_summable_dist (f := fun k => (p k).1 j) <|
    ((summable_geometric_of_lt_one (by norm_num) two_inv_lt_one).mul_left 6).of_norm_bounded_eventually_nat
      ((large j).mono fun k m => by rw [dist_eq_norm', norm_norm]; exact near k _ j m)
  refine ⟨(1 - q ·), fun t w => tendsto_nhds_unique (f := fun k => pair t w (1 - (p k).1 ·)) (l := atTop) (Metric.tendsto_nhds.2 fun ε pos => ?_) <| tendsto_sub_nhds_zero_iff.1 <|
    squeeze_zero_norm' ((all.eventually_ge_atTop t).mono fun k l => ((p k).2.2 t l w).trans (min_le_right ..)) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) two_inv_lt_one)⟩
  obtain ⟨η, e, lt⟩ := exists_pos_mul_lt pos (t.card + 1)
  filter_upwards [(eventually_all_finset t.insertNone).2 fun j _ => (tendsto_iff_norm_sub_tendsto_zero.1 (lim j)).eventually_le_const e] with k h
  have x := Carries.pair_le (s := t) (δ := η) (f := (1 - q ·)) (g := (1 - (p k).1 ·)) (u := 1) (fun j m => ⟨0, 1, by simpa [norm_sub_rev] using h j m⟩) w
  have y := Carries.pair_le (s := t) (δ := η) (g := (1 - q ·)) (f := (1 - (p k).1 ·)) (u := 1) (fun j m => ⟨0, 1, by simpa using h j m⟩) w
  exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

end GaussianVarieties.Marked

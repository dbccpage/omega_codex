import Gln.GaussianModel.TensorProducts.HodgeSign.ToricClassesCost
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.ToricDivisorLimits

noncomputable section
namespace GaussianTensorProducts.Sign
open Grand Grand.Sign Finset Toric Filter Topology Pointwise
open FormsAsCovers.Graph.Measure (seq)
open Chow (of)

variable {E P : Type} [AddCommGroup E] [Limit.Divisors P] {k d : ℕ} {Y : Numbers E (2 * k + 1 + 1)} {Ω : Val E → ℝ} (M : FormsAsCovers.Graph.Measure.Model P Y d Ω)
  {H K T : ℕ → Val E → ℝ} {L : Fin (k + 1) → ℕ → Val E → ℝ} {u : P → ℝ} {y : ℕ → Chow E}

def large : Filter (ℕ → Val E → ℝ) where
  sets := {S | ∃ K, M.Bounded K ∧ ∀ K', M.Bounded K' → K + K' ∈ S}
  univ_sets := ⟨_, M.bounded_const .zero, by simp⟩
  sets_of_superset := fun ⟨K, b, h⟩ s => ⟨K, b, fun _ b' => s (h _ b')⟩
  inter_sets := fun ⟨K, b, h⟩ ⟨K', b', h'⟩ => ⟨_, b.add b', fun T t => ⟨add_assoc K .. ▸ h _ (b'.add t), add_comm K' K ▸ add_assoc K' .. ▸ h' _ (b.add t)⟩⟩

instance : (large M).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, b, h⟩ => ⟨_, h _ b⟩

def linear : Submodule ℝ (ℕ → Chow E) := .span ℝ (seq '' {T | M.Bounded T})

def small (H : ℕ → Val E → ℝ) : Submodule ℝ (ℕ → Chow E) where
  carrier := {y | ∀ᶠ K in large M, ∀ q : ℚ, 0 < q → q ≤ 1 → HasLimitToricErrorBound Y (H + (q : ℝ) • K) 0 y}
  zero_mem' := by rw [Set.mem_ofPred]; exact .of_forall fun _ _ _ _ => .zero
  add_mem' a b := by rw [Set.mem_ofPred] at *; exact (a.and b).mono fun _ h q z l => by simpa using (h.1 q z l).add (h.2 q z l)
  smul_mem' c _ a := by rw [Set.mem_ofPred] at *; exact a.mono fun _ h q z l => by simpa using (h q z l).smul c

variable {M}

theorem eventually_summand (b : M.Bounded T) : ∀ᶠ K in large M, M.Bounded K ∧ ∀ n, IsPolytope (K n - T n) := ⟨T, b, fun _ h => ⟨b.add h, by simpa using h.1⟩⟩

theorem eventually_dominates (h : M.Near u T) : ∀ᶠ K in large M, ∀ n, Dominates (K n) (T n) := let ⟨_, a, b⟩ := h.bounded
  ⟨_, b.add a, fun _ h n => by simpa using ((Dominates.self (b.1 n)).sub (.self (a.1 n))).add_right (h.1 n)⟩

theorem mem_linear (h : M.Near u T) : seq T ∈ linear M := by
  obtain ⟨A, a, b⟩ := h.bounded
  rw [show seq T = seq (T + A) - seq A from funext fun n => eq_sub_of_add_eq (Chow.of_add (h.toric n) (a.1 n).toric).symm]
  exact sub_mem (Submodule.subset_span ⟨_, b, rfl⟩) (Submodule.subset_span ⟨_, a, rfl⟩)

variable [Module ℚ E]

theorem price_exists_toricErrorBoundSq_add_smul_le (h : M.Bounded H) (b : M.Bounded K) (l : ∀ i, M.Bounded (L i)) : ∃ B, ∀ {q : ℚ}, 0 < q → q ≤ 1 → ∀ n {D ε}, 0 < ε → IsToric D →
    (∀ p, D (M.val p) ≤ ε * M.weak p) → price Y (H n + (q : ℝ) • K n) D (L · n) ≤ ε * B ∧
      price Y (H n + (q : ℝ) • K n) D (L · n) ≤ price Y (H n) D (L · n) + q * (k * (ε * B)) := by
  have late {T} : M.Bounded T → ∀ᶠ C in atTop, ∀ n p, T n (M.val p) ≤ C * M.weak p := fun ⟨_, C, _, l⟩ =>
    (eventually_ge_atTop C).mono fun _ c n p => (l n p).trans (mul_le_mul_of_nonneg_right c (M.pos p).le)
  obtain ⟨C, pos, cH, cK, cS, cL⟩ := ((eventually_gt_atTop 0).and ((late h).and ((late b).and ((late (h.add b)).and (eventually_all.2 fun i => late (l i)))))).exists
  obtain ⟨B, le⟩ := M.exists_le pos
  refine ⟨max B 0, fun {q} z one n D ε e t a => ?_⟩
  have z' : (0 : ℝ) < q := mod_cast z
  have one : (q : ℝ) ≤ 1 := mod_cast one
  let S := Submonoid.closure (of '' {Δ | IsPolytope Δ ∧ ∀ p, Δ (M.val p) ≤ C * M.weak p})
  have mem {Δ} (p : IsPolytope Δ) (l : ∀ p, Δ (M.val p) ≤ C * M.weak p) : of Δ ∈ S := Submonoid.subset_closure ⟨_, ⟨p, l⟩, rfl⟩
  replace le {x} (m : x ∈ S) : Y.num (of D * x) ≤ ε * max B 0 := by
    obtain ⟨j, Δ, p, rfl⟩ := FormsAsCovers.Graph.exists_prod_of_mem_closure m
    obtain ne | rfl := ne_or_eq j d
    · rw [FormsAsCovers.Graph.num_eq_zero_of_ne Y _ _ (by have := M.dim; omega)]; positivity
    · exact (le e t a (p · |>.1) (p · |>.2)).trans (by gcongr; simp)
  have new := mem ((h.1 n).add ((b.1 n).ratCast_smul z.le)) fun p => by have := cS n p; have := cH n p; dsimp at *; nlinarith
  have prod := prod_mem (t := univ) fun i _ => mem ((l i).1 n) (cL i n)
  simp only [price, mul_assoc]
  refine ⟨le (mul_mem prod (pow_mem new k)), ?_⟩
  suffices ∀ j : ℕ, ∀ x ∈ S, Y.num (of D * (x * of (H n + (q : ℝ) • K n) ^ j)) ≤ Y.num (of D * (x * of (H n) ^ j)) + q * (j * (ε * max B 0)) from this k _ prod
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro x m
    have a := ih _ (mul_mem m (mem (h.1 n) (cH n)))
    have c := mul_le_mul_of_nonneg_left (le (mul_mem (mul_mem m (mem (b.1 n) (cK n))) (pow_mem new j))) z'.le
    rw [pow_succ', pow_succ']
    nth_rw 1 [Chow.of_add (h.1 n).toric ((b.1 n).toric.ratCast_smul q), Chow.of_ratCast_smul (b.1 n).toric]
    simp only [mul_assoc, add_mul, mul_add, map_add, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, Nat.cast_succ] at a c ⊢
    linarith

theorem eventually_hasToricErrorBoundCost_mul (b : M.Bounded H) (h : M.Near u T) (m : y ∈ linear M ^ (k + 1)) : ∀ᶠ K in large M, ∀ q : ℚ, 0 < q → q ≤ 1 → ∃ C, ∀ n, ∀ ε > 0,
    (∀ p, |T n (M.val p)| ≤ ε * M.weak p) → HasToricErrorBoundCost Y (H n + (q : ℝ) • K n) (√ε * C) (of (T n) * y n) := by
  rw [linear, Submodule.span_pow] at m
  induction m using Submodule.span_induction with
  | zero => exact .of_forall fun _ _ _ _ => ⟨0, fun _ _ _ _ => by simpa using HasToricErrorBoundCost.zero⟩
  | add _ _ _ _ x y =>
    filter_upwards [x, y] with K x y q z l
    obtain ⟨C, x⟩ := x q z l
    obtain ⟨C', y⟩ := y q z l
    exact ⟨C + C', fun n ε e a => by simpa [mul_add] using (x n ε e a).add (y n ε e a)⟩
  | smul c _ _ x => exact x.mono fun K x q z l => let ⟨C, x⟩ := x q z l; ⟨|c| * C, fun n ε e a => by simpa [mul_left_comm] using (x n ε e a).smul c⟩
  | mem y m =>
    obtain ⟨v, mem, rfl⟩ := Set.mem_pow_iff_prod.1 m
    choose L l e using fun i => (Set.mem_image ..).1 (mem i)
    have plus := h.sup (M.near_const .zero)
    have minus := h.neg.sup (M.near_const .zero)
    filter_upwards [eventually_dominates plus, eventually_dominates minus, eventually_all.2 fun i => eventually_summand (l i)] with K x y s q z one
    obtain ⟨B, le⟩ := price_exists_toricErrorBoundSq_add_smul_le b (s 0).1 l
    refine ⟨2 * √B * (√(q ^ (k + 2)) / q ^ (k + 2)), fun n ε pos a => ?_⟩
    have part {D} (o : 0 ≤ D) (d : Dominates (K n) D) (a : ∀ p, D (M.val p) ≤ ε * M.weak p) :=
      HasToricErrorBoundCost.scaled (b.1 n) z o d (fun i => (l i).1 n) (fun i => (s i).2 n) (le z one n pos d.toric a).1
    convert (part le_sup_right (x n) fun p => (max_le (le_abs_self _) (abs_nonneg _)).trans (a p)).add
      ((part le_sup_right (y n) fun p => (max_le (neg_le_abs _) (abs_nonneg _)).trans (a p)).smul (-1)) using 1
    · simp only [Real.sqrt_mul pos.le, abs_neg, abs_one]; ring
    · rw [neg_one_smul, ← sub_eq_add_neg, ← sub_mul, ← Chow.of_sub ((h.toric n).sup .zero) ((h.neg.toric n).sup .zero)]
      exact congrArg₂ _ (congrArg of (funext fun _ => (max_zero_sub_max_neg_zero_eq_self _).symm)) (by simp [← e, FormsAsCovers.Graph.Measure.seq])

theorem mul_mem_small (b : M.Bounded H) (h : M.Near 0 T) (m : y ∈ linear M ^ (k + 1)) : seq T * y ∈ small M H :=
  (eventually_hasToricErrorBoundCost_mul b h m).mono fun K x q z l ε e => by
    obtain ⟨C, x⟩ := x q z l
    obtain ⟨δ, pos, l⟩ := exists_pos_mul_lt e C
    exact (h.abs_le (C := 0) (by simp) (pow_pos pos 2)).mono fun n a => (x n _ (by positivity) a).mono (by rw [zero_add, Real.sqrt_sq pos.le]; linarith)

theorem smul_mem_small (b : M.Bounded H) (h : M.Near u T) (m : y ∈ linear M ^ (k + 1)) {c : ℕ → ℝ} (t : Tendsto c atTop (𝓝 0)) : c • (seq T * y) ∈ small M H :=
  (eventually_hasToricErrorBoundCost_mul b h m).mono fun K x q z l => by
    obtain ⟨C, x⟩ := x q z l
    obtain ⟨B, pos, l⟩ := M.abs_le h.1
    exact .of_tendsto (by simpa using (t.abs.mul_const _).mono_left Nat.hyperfilter_le_atTop) ((h.abs_le l one_pos).mono fun n a => (x n _ (by positivity) a).smul (c n))

theorem sign_limit [Module ℝ E] (powers : HasPowers Y) (steady : IsSteady Y) {A B : Type} [Fintype A] [Fintype B] {α δ : A → ℝ} {β : B → ℝ} {s : ℝ}
    {L : B → Fin (k + 1) → ℕ → Val E → ℝ} {u : A → P → ℝ} {D : A → ℕ → Val E → ℝ} {Q : A → Fin (k + 1) → ℕ → Val E → ℝ} (h : M.Bounded H)
    (l : ∀ b i, M.Bounded (L b i)) (rest : ∀ b i n, IsPolytope (H n - L b i n)) (near : ∀ a, M.Near (u a) (D a)) (bQ : ∀ a i, M.Bounded (Q a i))
    (fits : ∀ a n, Fits (H n) (D a n) (Q a · n)) (eq : seq H * ∑ b, β b • ∏ i, seq (L b i) - ∑ a, α a • (seq (D a) * ∏ i, seq (Q a i)) ∈ small M H)
    (lim : ∀ a, Tendsto (fun n => price Y (H n) (D a n) (Q a · n)) (hyperfilter ℕ) (𝓝 (δ a)))
    (sq : Tendsto (fun n => Y.num ((∑ b, β b • ∏ i, of (L b i n)) ^ 2)) (hyperfilter ℕ) (𝓝 s)) :
    -(cost (k + 1) * (k + 1)) * (∑ a, |α a| * √(δ a)) ^ 2 ≤ (-1) ^ (k + 1) * s := by
  obtain ⟨K, eq, ⟨b, -⟩, big⟩ := (Eventually.and (f := large M) (p := fun K => ∀ q : ℚ, _) (Set.mem_ofPred.1 eq) ((eventually_summand h).and (eventually_all.2 fun a => eventually_all.2 fun i => eventually_summand (bQ a i)))).exists
  have old (a) : ∃ C, ∀ q : ℚ, 0 < q → q ≤ 1 → HasLimitToricErrorBound Y (H + (q : ℝ) • K) √(δ a + q * C) (seq (D a) * ∏ i, seq (Q a i)) := by
    obtain ⟨B, le⟩ := price_exists_toricErrorBoundSq_add_smul_le h b (bQ a)
    obtain ⟨C, pos, c⟩ := M.abs_le (near a).1
    refine ⟨k * ((C + 1) * B), fun q z one => .of_tendsto ((lim a).add_const _).sqrt (((near a).abs_le c one_pos).mono fun n c => ?_)⟩
    rw [Pi.mul_apply, Finset.prod_apply]
    refine ((fits a n).mono (by simpa using (b.1 n).ratCast_smul z.le)).hasToricErrorBoundCost_sqrt (fun i => ?_) (le z one n (by positivity) ((near a).toric n) fun p => le_of_abs_le (c p)).2
    have := mem_ample (((bQ a i).1 n).ratCast_smul z.le) (isPolytope_rest (h.1 n) z ((big a i).2 n))
    rwa [Chow.of_ratCast_smul ((bQ a i).1 n).toric, Submodule.smul_mem_iff _ (mod_cast z.ne')] at this
  have new (j) : ∃ C, ∀ q : ℚ, 0 < q → q ≤ 1 → HasLimitToricErrorBound Y (H + (q : ℝ) • K) √(q * C) ((q : ℝ) • seq K * ∏ i, seq (L j i)) := by
    obtain ⟨B, le⟩ := price_exists_toricErrorBoundSq_add_smul_le h b (l j)
    obtain ⟨C, pos, c⟩ := b.le
    refine ⟨C * B, fun q z one => .of_tendsto tendsto_const_nhds (.of_forall fun n => ?_)⟩
    have p := (b.1 n).ratCast_smul z.le
    obtain ⟨φ, -, v⟩ := p.exists_vertex 0
    have e := (Chow.of_sub_unit p.toric φ).trans (Chow.of_ratCast_smul (b.1 n).toric q)
    rw [Pi.mul_apply, Finset.prod_apply, Pi.smul_apply, FormsAsCovers.Graph.Measure.seq, ← e]
    refine .of_polytopes (fun G => sub_nonneg.2 (v G)) (((Dominates.self p).sub (.unit (h.1 n) φ)).mono (by simp [add_comm])) (fun i => (l j i).1 n)
      (fun i => add_sub_right_comm (H n) .. ▸ (rest j i n).add p) ?_
    rw [price, e, smul_mul_assoc, smul_mul_assoc, map_smul]
    exact mul_le_mul_of_nonneg_left (le z one n pos (b.1 n).toric (c n)).1 (mod_cast z.le)
  choose C old using old
  choose C' new using new
  have cont : Continuous fun q => -(cost (k + 1) * (k + 1)) * (0 + ∑ a, |α a| * √(δ a + q * C a) + ∑ b, |β b| * √(q * C' b)) ^ 2 := by fun_prop
  refine le_of_tendsto' ((cont.tendsto' 0 _ (by simp)).comp tendsto_one_div_add_atTop_nhds_zero_nat) fun m => ?_
  obtain ⟨q, z, one, e⟩ : ∃ q : ℚ, 0 < q ∧ q ≤ 1 ∧ (1 / (m + 1) : ℝ) = q := ⟨1 / (m + 1), by positivity, div_le_self zero_le_one (by simp), by simp⟩
  rw [Function.comp_apply, e]
  have p (n) := (b.1 n).ratCast_smul z.le
  refine HasLimitToricErrorBound.sign (H := H + (q : ℝ) • K) powers steady (fun n => (h.1 n).add (p n)) (fun n => sum_mem fun j _ => Submodule.smul_mem _ _ <|
    prod_mem_submodule fun i => mem_ample ((l j i).1 n) (add_sub_right_comm (H n) .. ▸ (rest j i n).add (p n))) ?_ sq
  convert ((eq q z one).add (.sum univ fun a => (old a q z one).smul (α a))).add (.sum univ fun b => (new b q z one).smul (β b)) using 2 with n
  simp [Chow.of_add (h.1 n).toric (p n).toric, Chow.of_ratCast_smul (b.1 n).toric, FormsAsCovers.Graph.Measure.seq, add_mul, mul_sum, sum_add_distrib]

end GaussianTensorProducts.Sign

import Gln.GaussianModel.RankTwo.GenericSurface.Bases.AbsorbingProducts

noncomputable section
namespace RankTwoForms.Bases
open GaussianFoundations GaussianFoundations.Galois Maass Real Filter Topology Member Finset

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Fin 2 → Height k F} {C : ℕ} {X N T B : Sys Ω} {κ δ δ' ε ε' θ b d m Λ : ℝ} {t t' : Set (Sys Ω)}
  {a c : Fin 2 → ℝ}

namespace Near
variable (n : Near k X κ ε)
include n

theorem mono (l : ε ≤ δ) : Near k X κ δ := fun Λ z => (n Λ z).trans (by gcongr)
theorem le (l : 0 ≤ Λ) : X.hull k Λ ≤ κ + ε * Λ := by linarith [(abs_le.1 (n Λ l)).2, min_le_left κ Λ]

theorem ge (l : 0 ≤ κ) (le : κ ≤ Λ) : (1 - ε) * κ ≤ X.hull k Λ := by
  grw [← Sys.hull_mono l le]; linarith [(abs_le.1 (n κ l)).1, min_self κ]

end Near

namespace Spanning
variable (A : Spanning h C)

structure Pad (T : Sys Ω) (κ : ℝ) (a : Fin 2 → ℝ) (δ ε : ℝ) (t : Set (Sys Ω)) : Prop extends A.Absorbs T a (log κ + ε) t where
  pos (i) : 0 < a i
  one_le : 1 ≤ κ * (a 0 * a 1)
  full : log (κ * (a 0 * a 1)) ≤ cap k T (κ * (a 0 * a 1)) + δ

structure Suits (B : Sys Ω) (c : Fin 2 → ℝ) (b θ δ : ℝ) : Prop where
  alg : A.Alg B
  θ0 : 0 < θ
  θ1 : θ ≤ 1
  δ0 : 0 < δ
  fine : ∃ ρ ε, Fine h B c b ρ ε ∧ 0 ≤ ρ ∧ 6 * ρ * δ + 17 * ε ≤ θ ^ 2
  deg_le (i) : deg h B i ≤ c i + b

theorem exists_fine (p : ∀ i, 0 < c i) (b0 : 0 < b) (e0 : 0 < ε) (e1 : ε ≤ 1 / 2) (m0 : 0 < m) : ∃ V : Fin 2 → Sys Ω, ∃ ρ > 0, Height.IsBox h V c m m ∧
    A.Alg (V 0 * V 1) ∧ Fine h (V 0 * V 1) c b ρ ε ∧ ∀ i, deg h (V 0 * V 1) i ≤ c i + b := by
  obtain ⟨ρ, r0, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => (tendsto_id.atTop_mul_const b0).eventually_ge_atTop (c i))).exists
  obtain ⟨v, x, d, -⟩ := A.exists_box (t := min b (min m (ε ^ 3 / (9 * ρ) * b))) (η := min m (ε ^ 3 / (9 * ρ))) p (by positivity) (by positivity)
  refine ⟨_, ρ, r0, x.mono (by simp) (by simp), (A.alg _).mul (A.alg _), ⟨⟨_, x.mono (by simp) (by simp), rfl⟩, b0, e0, e1, l⟩, fun i => ?_⟩
  grw [← prod_add, A.deg_prod, d, min_le_left]; linarith

theorem exists_suits (p : ∀ i, 0 < c i) (b0 : 0 < b) (t0 : 0 < θ) (t1 : θ ≤ 1) (m0 : 0 < m) :
    ∃ V δ, Height.IsBox h V c m m ∧ A.Suits (V 0 * V 1) c b θ δ := by
  obtain ⟨V, ρ, r0, v, a, f, d⟩ := A.exists_fine (ε := θ ^ 2 / 34) p b0 (by positivity) (by nlinarith) m0
  exact ⟨V, θ ^ 2 / (12 * ρ), v, a, t0, t1, by positivity, ⟨_, _, f, r0.le, le_of_eq (by field)⟩, d⟩

variable {A}

namespace Pad
variable (p : A.Pad T κ a δ ε t)
include p

theorem unit_pos : 0 < κ := (pos_iff_pos_of_mul_pos (one_pos.trans_le p.one_le)).2 (mul_pos (p.pos 0) (p.pos 1))

theorem mono (l : δ ≤ δ') (l' : ε ≤ ε') (s : t' ⊆ t) : A.Pad T κ a δ' ε' t' :=
  ⟨⟨p.alg, p.deg_le, fun N m n e d => by grw [p.ent_le N (s m) n e d, l']⟩, p.pos, p.one_le, by grw [p.full, l]⟩

variable [Complete Ω] (s : A.Suits B c b θ δ') (l : δ ≤ δ') (l' : ε ≤ θ ^ 2) (lo : ∀ i, b ≤ a i)
include s l l' lo

theorem spread_le (n : A.Alg N) (m : B * N ∈ t) (hi : ∀ i, 2 * a i + deg h N i ≤ θ ^ 2 * c i) :
    1 ≤ κ * (c 0 * c 1) ∧ spread k (T * B * N) (κ * (c 0 * c 1)) ≤ 15 * θ := by
  obtain ⟨ab, t0, t1, -, ⟨ρ, η, f, r0, small⟩, d⟩ := s
  have k0 := p.unit_pos
  have c0 (i) : 0 < c i := (pos_iff_pos_of_mul_pos (a := θ ^ 2) (by linarith [hi i, p.pos i, deg_nonneg h N i])).1 (by positivity)
  have ac (i) : a i ≤ c i := by linarith [hi i, p.pos i, deg_nonneg h N i, mul_le_of_le_one_left (c0 i).le (pow_le_one₀ (n := 2) t0.le t1)]
  have := p.pos 0; have := p.pos 1; have := c0 0; have := c0 1
  have o : 1 ≤ κ * (c 0 * c 1) := p.one_le.trans (by gcongr <;> apply ac)
  have y := f.yomdin (μ := κ * (c 0 * c 1)) A.rich p.alg.rat lo ac p.one_le (by field) t0.le t1
  have x := (p.alg.mul ab).1.1
  have e := p.ent_le _ m (ab.mul n) (fun i => (1 + θ ^ 2) * c i) fun i => by linarith [ab.rat.deg_mul n.rat i, hi i, lo i, d i]
  grw [log_grow (sq_nonneg θ) (c0 0), log_grow (sq_nonneg θ) (c0 1), ← mul_assoc] at e
  grw [ent_le_mul A.rich x n.1, cap_le_mul A.rich x n.1 (by positivity), (div_le_one (p.pos 0)).2 (p.deg_le 0), (div_le_one (p.pos 1)).2 (p.deg_le 1)] at y
  replace e : ent k (T * B * N) ≤ log (κ * (c 0 * c 1)) + 3 * θ ^ 2 := by simp (disch := positivity) only [log_mul]; linarith
  refine ⟨o, le_of_mul_le_mul_left ?_ t0⟩
  unfold spread
  linear_combination 2 * (y + small + 6 * ρ * (p.full + l)) + (2 + θ) * e + 3 * θ ^ 2 * t1

theorem near (n : A.Alg N) (m : B * N ∈ t) (hi : ∀ i, 2 * a i + deg h N i ≤ θ ^ 2 * c i) : Near k (T * B * N) (κ * (c 0 * c 1)) (15 * θ) :=
  (p.spread_le s l l' lo n m hi).elim (near_of_spread ((p.alg.mul s.alg).mul n).1.1)

omit p s l l' lo [Complete Ω] in
@[simp] theorem _root_.RankTwoForms.Bases.deg_one (i) : deg h 1 i = 0 := by simp [deg, Height.tilt_one]

theorem near_one (m : B ∈ t) (hi : ∀ i, 2 * a i ≤ θ ^ 2 * c i) : Near k (T * B) (κ * (c 0 * c 1)) (15 * θ) := by
  simpa using p.near s l l' lo .one (by simpa) fun i => by simpa using hi i

theorem mul (m : B ∈ t) (m' : ∀ N ∈ t', B * N ∈ t) (hi : ∀ i, 2 * a i ≤ θ ^ 2 * c i) : A.Pad (T * B) κ (fun i => (1 + θ ^ 2) * c i) (17 * θ) ε t' := by
  obtain ⟨o, sp⟩ := p.spread_le s l l' lo .one (by simpa) fun i => by simpa using hi i
  have t0 := s.θ0; have k0 := p.unit_pos
  have c0 (i) : 0 < c i := (pos_iff_pos_of_mul_pos (a := θ ^ 2) (by linarith [hi i, p.pos i])).1 (by positivity)
  have := c0 0; have := c0 1
  have x := p.alg.mul s.alg
  have le : κ * (c 0 * c 1) ≤ κ * ((1 + θ ^ 2) * c 0 * ((1 + θ ^ 2) * c 1)) := by grw [← sq_nonneg θ, ← sq_nonneg θ]; simp
  refine ⟨⟨x, fun i => ?_, fun N m n e d => ?_⟩, fun i => mul_pos (by positivity) (c0 i), o.trans le, ?_⟩
  · linarith [p.alg.rat.deg_mul s.alg.rat i, p.deg_le i, s.deg_le i, lo i, hi i]
  · rw [mul_assoc]; exact p.ent_le _ (m' N m) (s.alg.mul n) e fun i => by linarith [s.alg.rat.deg_mul n.rat i, s.deg_le i, lo i, hi i, d i]
  have g : log (κ * ((1 + θ ^ 2) * c 0 * ((1 + θ ^ 2) * c 1))) ≤ log (κ * (c 0 * c 1)) + 2 * θ ^ 2 := by
    simp (disch := positivity) only [log_mul]; linarith [log_le_sub_one_of_pos (x := 1 + θ ^ 2) (by positivity)]
  rw [mul_one, spread] at sp
  linear_combination sp + g + cap_le_ent x.1.1 o + cap_mono x.1.1 (zero_le_one.trans o) le + 2 * θ * s.θ1

end Pad

variable [Complete Ω] (A)

theorem _root_.RankTwoForms.Bases.Chain.markov {q : ℝ} (L : Chain k F X q) {f : ℕ → ℝ} (z : ∀ l ∈ L.all, 0 < L.w l → 0 ≤ f l) (p : 0 < b)
    (le : ∑ l ∈ L.all, L.w l * f l ≤ ε * b) : 1 - ε ≤ ∑ l ∈ L.all with 0 < L.w l ∧ f l ≤ b, L.w l := by
  grw [← L.mean_le (f := fun l => b - if 0 < L.w l ∧ f l ≤ b then b else 0) fun l m p => by have := z l m p; grind] at le
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, ← sum_filter, ← sum_mul, L.sum_all] at le
  exact le_of_mul_le_mul_right (by linarith) p

theorem exists_layers (e0 : 0 < ε) (e1 : ε ≤ 1) (d0 : 0 < d) (f : t.Finite) : ∃ s, weight s ≤ (300 / ε) ^ 3 * d ∧
    ent k (A.prod s ^ 2) ≤ ent k (A.prod s) + (C + 4) ∧ A.Absorbs (A.prod s) (fun _ => d) (ent k (A.prod s) - 2 * log d + ε) t ∧
    ∀ q, log q ≤ (ε / 16) ^ 3 → ∀ L : Layers k F (A.prod s) q, ∃ good ⊆ L.all, 1 - ε ≤ ∑ l ∈ good, L.w l ∧
      ∀ l ∈ good, A.Pad (L.piece l) (q ^ l / d ^ 2) (fun _ => d) 0 ε t := by
  obtain ⟨θ, rfl⟩ : ∃ θ, ε = 10 * θ := ⟨ε / 10, by ring⟩
  have t0 : 0 < θ := by linarith
  have t1 : θ ≤ 1 := by linarith
  have t3 := pow_le_of_le_one t0.le t1 three_ne_zero
  obtain ⟨u, u0, du⟩ : ∃ u > 0, (1 + 3 * θ) * u = d := ⟨d / (1 + 3 * θ), by positivity, by field⟩
  have ud : u ≤ d := by nlinarith
  have ld := du ▸ log_grow (ε := 3 * θ) (by positivity) u0
  obtain ⟨W, aw, mult⟩ := A.exists_multiple f
  obtain ⟨T, dT, wT, nT⟩ : ∃ T, d ≤ T ∧ (∀ i, 2 * u + deg h W i ≤ θ ^ 3 / 16 * T) ∧ ∀ N ∈ t, ∀ i, d + deg h N i ≤ T := ((eventually_ge_atTop d).and
    ((eventually_all.2 fun _ => (tendsto_id.const_mul_atTop (by positivity)).eventually_ge_atTop _).and
      (f.eventually_all.2 fun _ _ => eventually_all.2 fun _ => eventually_ge_atTop _))).exists
  have T0 := d0.trans_le dT
  obtain ⟨V, ρ, -, -, av, fine, dv⟩ := A.exists_fine (ε := θ ^ 3 / 136) (fun _ => T0) (half_pos u0) (by positivity) (by linarith) one_pos
  generalize V 0 * V 1 = V at *
  obtain ⟨s, w, pow, ab⟩ := A.exists_absorbs (η := θ ^ 3 / 4) (by positivity) (by linarith) u0 (f.insert (V * W))
  refine ⟨s, ?_, ?_, ⟨ab.1, fun i => (ab.2 i).trans ud, fun N m n e l => ?_⟩, fun q lq L => ?_⟩
  · grw [w, ud]; field_simp; norm_num
  · grw [pow 2 one_le_two, Nat.cast_ofNat, log_le_sub_one_of_pos two_pos]; linarith
  · linarith [ab.3 N (.inr m) n e fun i => by linarith [l i]]
  have o (l : ℕ) := one_le_pow₀ (n := l) L.ratio.le
  let E (l) := ent k (L.piece l * (V * W)) - log (q ^ l) + (2 * log u - 2 * log T + θ ^ 3 / 8)
  let x (l i) := deg h (L.piece l) i / u
  have y {l} (m : l ∈ L.all) (p : 0 < L.w l) (v : Fin 2 → ℝ) (b : ∀ i, 1 / 2 ≤ v i ∧ v i ≤ 1 + θ) :
      2 ≤ E l + (log (v 0) + log (v 1)) + (x l 0 / v 0 + x l 1 / v 1) := by
    have := one_half_pos.trans_le (b 0).1; have := one_half_pos.trans_le (b 1).1; have := L.pos
    have a := ab.1.piece L.toChain p
    have y := fine.yomdin (u := fun i => u * v i) A.rich a.rat (fun i => by linear_combination u * (b i).1)
      (fun i => by linear_combination u * (b i).2 + dT + du + 2 * u * t0.le) (o l) rfl le_rfl zero_le_one
    simp (disch := positivity) only [cap_eq a.1.1 (o l) (L.full m p), log_mul, log_div] at y
    simp only [E, x, ← mul_assoc]
    linear_combination y + ent_le_mul A.rich (a.mul av).1.1 aw.1
  refine ⟨_, filter_subset _ _, le_trans (by linarith) (L.markov (f := fun l => E l + (x l 0 + x l 1) - 2) (ε := θ) (fun l m p => ?_) (pow_pos t0 2) ?_), fun l m => ?_⟩
  · simpa using y m p (fun _ => 1) fun _ => ⟨by norm_num, by linarith⟩
  · have e := ab.3 _ (.inl rfl) (av.mul aw) (fun _ => (1 + θ ^ 3 / 16) * T) fun i => by linarith [av.rat.deg_mul aw.rat i, dv i, wT i]
    have b (i) : ∑ l ∈ L.all, L.w l * x l i ≤ 1 := by
      simpa [x, ← mul_div_assoc, ← sum_div, div_le_one u0] using (ab.1.rat.sum_deg L.toChain i).trans (ab.2 i)
    simp only [E, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, L.sum_all]
    linarith [b 0, b 1, L.sum_ent (av.mul aw).1, L.entropy, log_grow (ε := θ ^ 3 / 16) (by positivity) T0, pow_pos t0 3]
  obtain ⟨m, p, Q⟩ := mem_filter.1 m
  have a := ab.1.piece L.toChain p
  have p1 : 0 < 1 + θ := by positivity
  have dp (i) : deg h (L.piece l) i ≤ d := by
    have : x l i - x l i / (1 + θ) ≤ θ + θ ^ 2 := by
      have := y m p (fun j => if j = i then 1 + θ else 1) fun j => by split_ifs <;> constructor <;> linarith
      fin_cases i <;> simp at this ⊢ <;> linarith [log_le_sub_one_of_pos p1]
    rw [← du, ← div_le_iff₀ u0]
    refine le_of_mul_le_mul_left (?_ : θ * x l i ≤ _) t0
    linear_combination (1 + θ) * this + mul_div_cancel₀ (x l i) p1.ne' + θ ^ 2 * t1
  have ep : E l ≤ 4 * θ := by
    have := y m p (fun _ => (1 + θ)⁻¹) fun _ => ⟨by grw [t1]; norm_num, by grw [← t0]; simp⟩
    have b : (1 + θ)⁻¹ ≤ 1 - θ + θ ^ 2 := by rw [inv_le_iff_one_le_mul₀ p1]; linarith [pow_pos t0 3]
    simp only [div_inv_eq_mul] at this
    refine le_of_mul_le_mul_left ?_ t0
    linear_combination this + (1 + θ) * Q + 2 * (log_le_sub_one_of_pos (inv_pos.2 p1) + b) + θ ^ 2 * t1
  have e : q ^ l / d ^ 2 * (d * d) = q ^ l := by field
  refine ⟨⟨a, dp, fun N m n e le => ?_⟩, fun _ => d0, e.symm ▸ o l, by rw [e, cap_eq a.1.1 (o l) (L.full m p), add_zero]⟩
  have back := fine.ent_add_le A.rich (a.mul n).rat (fun i => by linarith [deg_nonneg h N i]) (nT N m) fun i => by grw [a.rat.deg_mul n.rat, dp]
  have el (i) := log_le_log (add_pos_of_pos_of_nonneg d0 (deg_nonneg h N i)) (le i)
  grw [mul_right_comm, mult N m n _ (a.mul av).1, mul_assoc] at back
  simp only [Fin.sum_univ_two, E] at back ep
  rw [log_div (pow_pos L.pos l).ne' (by positivity), log_pow d, Nat.cast_ofNat]
  linarith [el 0, el 1]

theorem exists_full (e0 : 0 < ε) (d0 : 0 < d) (f : t.Finite) : ∃ O κ, A.Pad O κ (fun _ => d) 0 ε t := by
  have p := lt_min e0 one_half_pos
  obtain ⟨Z, -, -, -, H⟩ := A.exists_layers p (by norm_num) d0 f
  obtain ⟨L⟩ := nonempty_layers (A.alg Z).1 (h 0).le (one_lt_exp_iff.2 (show 0 < (min ε (1 / 2) / 16) ^ 3 by positivity))
  obtain ⟨good, -, w, H⟩ := H _ (log_exp _).le L
  obtain ⟨l, m⟩ := nonempty_of_sum_ne_zero (w.trans_lt' (by norm_num)).ne'
  exact ⟨_, _, (H l m).mono le_rfl (by simp) le_rfl⟩

theorem exists_large (x : X.Over k F) (t0 : 0 < θ) (t1 : θ ≤ 1) (b0 : 0 < b) (m0 : 0 < m) (E : ℝ) : ∃ V W, ∃ D > 0, ∃ δ > 0, Height.IsBox h V (fun _ => D) m m ∧
    ∀ T κ a, A.Pad T κ a δ (θ ^ 2) {W} → (∀ i, b ≤ a i ∧ a i ≤ E) → Near k (T * X * ∏ i, V i) (κ * D ^ 2) (16 * θ) := by
  obtain ⟨Y, y, near⟩ := A.exists_alg x t0
  obtain ⟨D, D0, l⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.2 fun i => (tendsto_id.const_mul_atTop (pow_pos t0 2)).eventually_ge_atTop (2 * E + deg h Y i))).exists
  obtain ⟨V, δ, v, s⟩ := A.exists_suits (fun _ => D0) b0 t0 t1 m0
  refine ⟨V, V 0 * V 1 * Y, D, D0, δ, s.δ0, v, fun T κ a p d Λ z => ?_⟩
  have := p.near s le_rfl le_rfl (fun i => (d i).1) y rfl (fun i => le_trans (by grw [(d i).2]) (l i)) Λ z
  grw [Fin.prod_univ_two, mul_right_comm, sq, abs_sub_le _ ((T * (V 0 * V 1) * Y).hull k Λ), this, near _ (p.alg.mul s.alg).1 Λ z]
  linarith

theorem exists_pad (p : ∀ i, 0 < a i) (e0 : 0 < ε) (f : t.Finite) : ∃ V κ c, Height.IsBox h V a ε ε ∧ A.Pad (∏ i, V i) κ c ε ε t ∧
    (∀ i, a i ≤ c i ∧ c i ≤ 2 * a i ∧ c i ≤ (1 + ε) * a i) ∧ Near k (∏ i, V i) (κ * ∏ i, a i) ε := by
  obtain ⟨θ, t0, t1, te⟩ : ∃ θ > 0, θ ≤ 1 ∧ θ ≤ ε / 17 := ⟨min 1 (ε / 17), by positivity, by simp⟩
  have t2 := pow_le_of_le_one t0.le t1 two_ne_zero
  obtain ⟨d, d0, dt, da⟩ := ((eventually_le_nhds (pow_pos t0 2)).and (eventually_all.2 fun i => eventually_le_nhds (half_pos (mul_pos (pow_pos t0 2) (p i))))).exists_gt
  obtain ⟨V, δ, v, s⟩ := A.exists_suits p d0 t0 t1 t0
  obtain ⟨O, κ, P⟩ := A.exists_full (pow_pos t0 2) d0 ((f.image (V 0 * V 1 * ·)).insert (V 0 * V 1))
  have ev (i) : (h i).Even O 0 θ θ :=
    (Height.block_of_tilt P.alg.1 t0 (((P.alg.rat.tilt_le i t0.le).trans (P.deg_le i)).trans dt) (sq θ).le).even t2 le_rfl le_rfl
  have mul {i D} (e : (h i).Even (V 0) D θ θ) : (h i).Even (O * V 0) D ε ε := by
    simpa using ((ev i).mul e P.alg.1 (v.over 0) t1).mono (t' := ε) (η' := ε) (by linarith) (by linarith)
  have v' := v.mono (t' := ε) (η' := ε) (by linarith) (by linarith)
  have hi (i) : 2 * d ≤ θ ^ 2 * a i := by linarith [da i]
  refine ⟨![O * V 0, V 1], _, _, ⟨?_, ?_, fun {i} => ?_⟩, by simpa only [Fin.prod_univ_two, Matrix.cons_val, mul_assoc] using
    (P.mul s s.δ0.le le_rfl (fun _ => le_rfl) (.inl rfl) (fun N m => .inr ⟨N, m, rfl⟩) hi).mono (δ' := ε) (ε' := ε) (by linarith) (by linarith) le_rfl, fun i => ?_, ?_⟩
  · exact Fin.forall_fin_two.2 ⟨P.alg.1.mul (v.over 0), v.over 1⟩
  · exact Fin.forall_fin_two.2 ⟨mul (v.same 0), v'.same 1⟩
  · fin_cases i; exacts [fun n => mul (v.other n), v'.other (i := 1)]
  · refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [p i, t1, t2, te, t0, sq_nonneg θ]
  · simpa [mul_assoc] using (P.near_one s s.δ0.le le_rfl (fun _ => le_rfl) (.inl rfl) hi).mono (δ := ε) (by linarith)

end Spanning
end RankTwoForms.Bases

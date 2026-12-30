import Gln.GaussianModel.SteinbergForms.Legs.Congruences.SectionComparison

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Filter Topology
open scoped NNReal

variable {V W ι α : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [DecidableEq ι] {P : QPlace} {q : ι → ℕ+} {ε : ι → ℝ≥0}
  {σ : Qbar →+* Qbar} {C : ℕ} {x : Problem V ι α} {y : Problem W ι α} {Y : Chart P y} {X : Chart P x} {s t u₀ κ κ' w N τ δ Δ : ℝ}

structure Related (P : QPlace) (q : ι → ℕ+) (t : ℝ) (y : Problem W ι α) (x : Problem V ι α) (u : ℝ := 1) : Prop where
  pos : 0 < t
  order : y.order = x.order
  weight (i : ι) : y.weight i * q i = t * x.weight i
  vol : t ^ Fintype.card ι * y.A.vol y.Λ y.H = u * (Fintype.card (Box q) * x.A.vol x.Λ x.H)
  target (a : α) : x.Λ.mkQ (x.site a) ∈ tame x.Λ P.p
  source (a : α) : y.Λ.mkQ (y.site a) ∈ tame y.Λ P.p

structure DepthConstantConditions (x : Problem V ι α) (C : ℕ) (s κ w N τ δ : ℝ) : Prop where
  κ0 : 0 < κ
  w0 : 0 < w
  N0 : 0 < N
  τ1 : 1 < τ
  δ1 : δ ≤ 1
  weight (i : ι) : x.weight i ≤ w
  order (a : α) : x.order a ≤ N
  small : κ * w * C < 1
  poles : s * (1 + C * (κ * N)) < τ
  big : τ ^ (Fintype.card ι + 1) < 1 + δ

omit [DecidableEq ι] in
theorem DepthConstantConditions.share (S : DepthConstantConditions x C s κ w N τ δ) : τ ^ Fintype.card ι < 1 + δ := (pow_le_pow_right₀ S.τ1.le le_self_add).trans_lt S.big

omit [DecidableEq ι] in
theorem DepthConstantConditions.lt (S : DepthConstantConditions x C s κ w N τ δ) : τ < 1 + δ := (le_self_pow₀ S.τ1.le (by simp)).trans_lt S.big

theorem eventually_linear {a b : ℝ} (h : a < b) (c : ℝ) : ∀ᶠ n : ℕ in atTop, a * n + c ≤ b * n :=
  ((tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 h)).eventually_ge_atTop c).mono fun _ _ => by linarith

theorem rpow_le {a b : ℝ} (h : a ≤ b) : P.v P.p ^ b ≤ P.v P.p ^ a := NNReal.rpow_le_rpow_of_exponent_ge P.v_p_pos P.v_lt.le h
theorem rpow_gt {a : ℝ} (h : a < 1) : P.v P.p < P.v P.p ^ a := by simpa using NNReal.rpow_lt_rpow_of_exponent_gt P.v_p_pos P.v_lt h
theorem ceil_le {a b : ℝ} (h : a ≤ b) : P.v P.p ^ ⌈b⌉₊ ≤ P.v P.p ^ a := by simpa using rpow_le (P := P) (h.trans (Nat.le_ceil b))

omit [DecidableEq ι] in
theorem dim_nonneg (x : Problem V ι α) (n) : 0 ≤ x.dim n := mul_nonneg (by positivity) (Torus.vol_pos x.ample.posDef).le

theorem Related.disc_pow (r : Related P q t y x u₀) (i) : disc (P.v P.p) (κ / t) y.weight i ^ (q i : ℕ) = disc (P.v P.p) κ x.weight i := by
  rw [disc, disc, ← NNReal.rpow_mul_natCast, mul_assoc, r.weight, ← mul_assoc, div_mul_cancel₀ _ r.pos.ne']

theorem Related.dim (r : Related P q t y x u₀) {n : ℕ} (p : 0 < n) (m) : y.dim m = u₀ * (m / (t * n)) ^ Fintype.card ι * (Fintype.card (Box q) * x.dim n) := by
  have := r.pos
  rw [Problem.dim, Problem.dim, eq_inv_mul_iff_mul_eq₀ (by positivity) |>.2 r.vol, div_pow, mul_pow]; field_simp

variable [Finite α] (h : Lifts Y X σ q ε (t * s) C) (hσ : ∀ z, P.v (σ z) = P.v z) (r : Related P q t y x u₀) (S : DepthConstantConditions x C s κ w N τ δ)
  (hε : ∀ i, ε i < disc (P.v P.p) κ x.weight i)
include h hσ r S hε

theorem Lifts.pairs : ∃ (K : Finset Qbar) (M : ℕ), ∀ᶠ n : ℕ in atTop, ∀ n' : ℕ, τ * (t * n) ≤ n' →
      ∃ (J : Type) (_ : Fintype J) (u : Box q → J → V → MvPowerSeries ι Qbar) (G : J → W → MvPowerSeries ι Qbar),
        Fintype.card J = Fintype.card (Box q) * x.dim n ∧ (∀ β j, u β j ∈ good P x K n) ∧ (∀ j, G j ∈ good P y K n') ∧
        (∀ l : J → Qbar, (∀ β, Val P x 1 (∑ j, l j • u β j)) → ∀ j, P.v (l j) ≤ 1) ∧ ∀ l : J → Qbar, (∀ j, P.v (l j) ≤ 1) → ∀ a,
          Matches P q (disc (P.v P.p) (κ / t) y.weight) (((P.v P.p ^ (κ * w)) ^ C) ^ ⌈κ * N * n⌉₊ * P.v P.p ^ M) (P.v P.p ^ ⌈κ * N * n⌉₊)
            (Y.jet n' a (∑ j, σ (l j) • G j)) fun β => X.jet n a (∑ j, l j • u β j) := by
  have ⟨κ0, w0, N0, _, _, _, _, _, _, _⟩ := S
  obtain ⟨K, c, M, H⟩ := h.link (ρ := disc (P.v P.p) (κ / t) y.weight) (r := P.v P.p ^ (κ * w)) hσ r.target r.source
    ⟨fun i => NNReal.rpow_lt_one P.v_lt (mul_pos (div_pos κ0 r.pos) (y.weight_pos i)), fun i => r.disc_pow i ▸ hε i⟩
    (fun i => r.disc_pow i ▸ rpow_le (by grw [S.weight])) (NNReal.rpow_lt_one P.v_lt (by positivity)) (by rw [← NNReal.rpow_mul_natCast]; exact rpow_gt S.small)
  refine ⟨K, M, ?_⟩
  filter_upwards [H, eventually_linear (mul_lt_mul_of_pos_right S.poles r.pos) (c + |t * s * C|)] with n H l n' b
  refine H _ n' ?_
  nlinarith [Nat.le_ceil (κ * N * n), Nat.ceil_lt_add_one (a := κ * N * n) (by positivity), le_abs_self (t * s * C), abs_nonneg (t * s * C)]

theorem Lifts.up (sw : Schwarz P.v (P.v P.p) y.weight (κ / t) (κ' / t) Y.log) (ad : Adapted x.weight X.log) (k0 : 0 ≤ κ') (k1 : κ' ≤ κ)
    (hΔ : ∀ a, 0 < x.order a → Δ + κ * w * C * (κ * N) < (κ' - κ * (1 - δ)) * x.order a) (u1 : 1 ≤ u₀) (sh : u₀ * τ ^ Fintype.card ι < 1 + δ) :
    y.Specialises P σ x Δ δ t := by
  have ⟨κ0, w0, N0, τ1, _, _, _, _, _, _⟩ := S
  have t0 := r.pos
  obtain ⟨K, M, H⟩ := h.pairs hσ r S hε
  refine specialises_of (I := Box q) (I' := Unit) hσ X.X K (κ * N) S.δ1 r.target ?_
  filter_upwards [H, eventually_gt_atTop 0, eventually_all.2 fun a => eventually_all.2 fun p => eventually_linear (hΔ a p) (1 + M + κ * w * C),
    ((((tendsto_nat_ceil_mul_div_atTop (a := τ) (by positivity)).comp (tendsto_natCast_atTop_atTop.const_mul_atTop t0)).pow _).const_mul _).eventually_lt_const sh,
    eventually_linear (mul_lt_mul_of_pos_right S.lt t0) 1] with n H p lin d sc
  have big := Nat.le_ceil (τ * (t * n))
  have hi := Nat.ceil_lt_add_one (a := τ * (t * n)) (by positivity)
  simp only [Function.comp_apply] at d
  generalize ⌈τ * (t * n)⌉₊ = n' at *
  have le : t * n ≤ n' := (le_mul_of_one_le_left (by positivity) τ1.le).trans big
  obtain ⟨J, _, u, G, card, mu, mG, o, H⟩ := H n' big
  have d1 := one_le_mul_of_one_le_of_one_le u1 (one_le_pow₀ ((one_le_div (by positivity)).2 le) (n := Fintype.card ι))
  have d0 := mul_nonneg (Fintype.card (Box q)).cast_nonneg (dim_nonneg x n)
  refine ⟨n', by rw [abs_le]; constructor <;> linarith, ?_, J, ‹_›, u, fun _ => G, by nlinarith, mu, fun _ => mG, o, fun l i a z van β => ?_⟩
  · rw [r.dim p, Fintype.card_unit, Nat.cast_one, abs_le]; constructor <;> nlinarith
  have e : κ' * x.order a * n ≤ κ * N * n := by gcongr; exact S.order a
  have := (H l i a).up (ceil_le e) (Y.small sw (by positivity) (Nat.cast_pos.1 (le.trans_lt' (by positivity))) (r.source a)
    (sum_smul_mem_integralSections (fun j => (mG j).1) fun j => (hσ _).trans_le (i j)) (van ()) (by grw [r.order, ← le]; apply le_of_eq; field_simp) e (by positivity)) β
  simp only [r.disc_pow] at this
  rw [← NNReal.rpow_mul_natCast, ← NNReal.rpow_mul_natCast, ← NNReal.rpow_natCast _ M, ← NNReal.rpow_add P.v_p_pos.ne', ← NNReal.rpow_sub P.v_p_pos.ne'] at this
  refine X.vanishesMod ad κ0.le this ?_
  linarith [lin a z, mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (a := κ * N * n) (by positivity)).le (a := κ * w * C) (by positivity)]

theorem Lifts.down [Nonempty α] (u1 : u₀ = 1) {σ' : Qbar →+* Qbar} (inv : ∀ z, σ (σ' z) = z) (ay : Adapted y.weight Y.log) (ad : Adapted x.weight X.log)
    (hΔ : ∀ a, 0 < x.order a → Δ < κ * (τ⁻¹ - (1 - δ)) * x.order a) : x.Specialises P σ' y (Δ / t) δ t⁻¹ := by
  have ⟨κ0, w0, N0, τ1, _, _, _, _, _, _⟩ := S
  have sh := S.share
  have lt : 1 - δ < τ⁻¹ := by rw [← one_div, lt_div_iff₀ (by positivity)]; nlinarith [S.lt]
  have t0 := r.pos
  have hσ' (z) : P.v (σ' z) = P.v z := by rw [← hσ, inv]
  obtain ⟨K, M, H⟩ := h.pairs hσ r S hε
  refine specialises_of (I' := Box q) (I := Unit) hσ' Y.X K (κ * N * t⁻¹) S.δ1 r.source ?_
  have T := tendsto_natCast_atTop_atTop.atTop_div_const t0
  have sh : 1 - δ < τ⁻¹ ^ Fintype.card ι := by
    have := one_le_pow₀ τ1.le (n := Fintype.card ι)
    rw [inv_pow, ← one_div, lt_div_iff₀ (by positivity)]; nlinarith
  filter_upwards [(tendsto_nat_floor_atTop.comp (T.const_mul_atTop (r := τ⁻¹) (by positivity))).eventually (H.and (eventually_gt_atTop 0)), eventually_gt_atTop 0,
    eventually_all.2 fun a => eventually_all.2 fun p => eventually_linear (div_lt_div_of_pos_right (hΔ a p) t0) (1 + κ * x.order a),
    (((tendsto_nat_floor_mul_div_atTop (a := τ⁻¹) (by positivity)).comp T).pow _).eventually_const_lt sh,
    eventually_linear (div_lt_div_of_pos_right lt t0) 1] with n' ⟨H, p⟩ p' lin d sc
  have lo := Nat.floor_le (a := τ⁻¹ * (n' / t)) (by positivity)
  have hi := Nat.lt_floor_add_one (τ⁻¹ * (n' / t))
  simp only [Function.comp_apply] at d H p
  generalize ⌊τ⁻¹ * (n' / t)⌋₊ = n at *
  have big : τ * (t * n) ≤ n' := by grw [lo]; apply le_of_eq; field_simp
  obtain ⟨J, _, u, G, card, mu, mG, o, H⟩ := H n' big
  have d1 : (n / (n' / t)) ^ Fintype.card ι ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (lo.trans (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ τ1.le))))
  have d0 := dim_nonneg y n'
  have e : Fintype.card (Box q) * x.dim n = (n / (n' / t)) ^ Fintype.card ι * y.dim n' := by
    rw [r.dim p, u1, one_mul, ← mul_assoc, ← mul_pow, show n / (n' / t) * (n' / (t * n)) = 1 by field_simp, one_pow, one_mul]
  rw [Fintype.card_unit, Nat.cast_one, one_mul]
  have le : n ≤ t⁻¹ * n' := (lo.trans (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ τ1.le))).trans_eq (div_eq_inv_mul ..)
  refine ⟨n, by rw [abs_of_nonpos (sub_nonpos.2 le)]; linear_combination sc + hi.le,
    by rw [e, abs_le]; constructor <;> nlinarith, J, ‹_›, fun _ => G, u, by rw [card, e]; gcongr, fun _ => mG, mu, fun l v j => ?_, fun l i a z van _ => ?_⟩
  · have : Nonempty J := ⟨j⟩
    obtain ⟨i, m⟩ := Finite.exists_max fun j => P.v (l j)
    refine (m j).trans (le_of_not_gt fun lt => ?_)
    obtain ⟨a⟩ := ‹Nonempty α›
    have l0 := one_pos.trans lt
    obtain ⟨c, c1, cp, cl⟩ : ∃ c, P.v c < 1 ∧ P.v P.p ≤ P.v c ∧ P.v (l i)⁻¹ ≤ P.v c :=
      (le_total _ _).elim (⟨_, by simpa using inv_lt_one_of_one_lt₀ lt, ·, le_rfl⟩) (⟨_, P.v_lt, le_rfl, ·⟩)
    have c0 := P.v_p_pos.trans_le cp
    have I (j) : P.v (σ' ((l i)⁻¹ * l j)) ≤ 1 := by simpa only [hσ', P.v.map_mul, map_inv₀, inv_mul_le_one₀ l0] using m j
    have := (H _ I a).iso ((pow_le_of_le_one bot_le P.v_lt.le (by positivity)).trans cp) (by
      simp only [inv, mul_smul, ← Finset.smul_sum, map_smul]
      simpa only [mul_one] using (Y.le_jet p' (sum_mem fun j _ => Submodule.smul_mem _ _ (mG j).1.1) (v ()) (r.source a)).smul cl)
    have := o (fun j => c⁻¹ * σ' ((l i)⁻¹ * l j)) (fun β b t => by
      simp only [mul_smul, ← Finset.smul_sum]
      rw [Pi.smul_apply, constantCoeff_smul, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_one₀ c0]
      exact val_of_le X.X p (sum_smul_mem_integralSections (fun j => (mu β j).1) I).1 (r.target a) (X.aut.le_iff.1 (this β)) b t) i
    rw [inv_mul_cancel₀ (P.v.pos_iff.1 l0), map_one, mul_one, map_inv₀, inv_le_one₀ c0] at this
    exact this.not_gt c1
  rw [r.order] at z ⊢
  have e : κ * (x.order a * n) ≤ κ * N * n := by grw [← mul_assoc, S.order a]
  have I (j) := (hσ' _).trans_le (i j)
  have := (H _ I a).down (ceil_le e) fun β => by
    simp only [r.disc_pow]
    exact X.small (ad.schwarz x.weight_pos P.v_p_pos P.v_lt.le κ0.le) κ0.le p (r.target a) (sum_smul_mem_integralSections (fun j => (mu β j).1) I) (van β) le_rfl
      (e.trans (by grw [le, ← mul_assoc])) (by positivity)
  simp only [inv] at this
  refine Y.vanishesMod ay (by positivity) this ?_
  linear_combination lin a z + (κ * x.order a) * hi.le

omit h hσ r S hε [DecidableEq ι]

theorem near_lt {f : ℝ → ℝ} {a b} (h : f a < b) (c : ContinuousAt f a := by fun_prop) : ∀ᶠ z in 𝓝[>] a, f z < b :=
  (c.continuousWithinAt (s := Set.Ioi a)).eventually_lt_const h

theorem exists_bound {β : Type} [Finite β] (f : β → ℝ) : ∃ N > 0, ∀ a, f a ≤ N :=
  ((eventually_gt_atTop 0).and (eventually_all.2 fun a => eventually_ge_atTop (f a))).exists

theorem exists_slack (x : Problem V ι α) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (κ0 : 0 < κ) (w0 : 0 < w) (l : ∀ i, x.weight i ≤ w) : ∃ N τ, DepthConstantConditions x 0 1 κ w N τ δ := by
  obtain ⟨N, N0, o⟩ := exists_bound x.order
  obtain ⟨τ, a, b⟩ := ((near_lt (f := (· ^ (Fintype.card ι + 1))) (a := 1) (b := 1 + δ) (by simpa)).and self_mem_nhdsWithin).exists
  exact ⟨N, τ, κ0, w0, N0, b, δ1, l, o, by simp, by simpa using b, a⟩

variable (V ι α) in
theorem exists_depth (δ0 : 0 < δ) (δ1 : δ ≤ 1) : ∃ s > 1, ∀ (x : Problem V ι α) C, ∃ κ w N τ, ∃ Δ > 0, DepthConstantConditions x C s κ w N τ δ ∧ κ * w < 1 ∧
    ∀ a, 0 < x.order a → Δ + κ * w * C * (κ * N) < (κ - κ * (1 - δ)) * x.order a ∧ Δ < κ * (τ⁻¹ - (1 - δ)) * x.order a := by
  obtain ⟨τ, a, c, (b : 1 < τ)⟩ := ((near_lt (f := (· ^ (Fintype.card ι + 1))) (a := 1) (b := 1 + δ) (by simpa)).and
    ((near_lt (f := (1 - ·⁻¹)) (a := 1) (b := δ) (by simpa) (by fun_prop (disch := simp))).and self_mem_nhdsWithin)).exists
  obtain ⟨s, s1, sτ⟩ := exists_between b
  refine ⟨s, s1, fun x C => ?_⟩
  obtain ⟨N, N0, o⟩ := exists_bound x.order
  obtain ⟨w, w0, l⟩ := exists_bound x.weight
  obtain ⟨κ, d, e, f, g, (κ0 : 0 < κ)⟩ := ((near_lt (f := (· * w * C)) (a := 0) (b := 1) (by simp)).and ((near_lt (f := (· * w)) (a := 0) (b := 1) (by simp)).and
    ((near_lt (f := fun κ => s * (1 + C * (κ * N))) (a := 0) (b := τ) (by simpa)).and ((eventually_all.2 fun a => eventually_all.2 fun p : 0 < x.order a =>
    near_lt (f := (· * w * C * N)) (a := 0) (b := δ * x.order a) (by simpa using mul_pos δ0 p)).and self_mem_nhdsWithin)))).exists
  obtain ⟨Δ, h, p⟩ := ((eventually_all.2 fun a => eventually_all.2 fun p : 0 < x.order a =>
    (near_lt (f := (· + κ * w * C * (κ * N))) (a := 0) (b := (κ - κ * (1 - δ)) * x.order a) (by linear_combination κ * g a p)).and
    (near_lt (f := id) (a := 0) (mul_pos (mul_pos κ0 (show 0 < τ⁻¹ - (1 - δ) by linarith)) p))).and self_mem_nhdsWithin).exists
  exact ⟨κ, w, N, τ, Δ, p, ⟨κ0, w0, N0, b, δ1, l, o, d, f, a⟩, e, h⟩

end SteinbergForms.Legs.Congr

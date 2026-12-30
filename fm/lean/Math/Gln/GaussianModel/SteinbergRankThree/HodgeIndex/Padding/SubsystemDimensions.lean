import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.SerreHodge

noncomputable section

namespace SteinbergRankThree.Hodge.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {X Y K M N O T : ℕ → Sys Ω} {σ τ c e u Λ κ : ℝ}

variable (𝓕) in
def Within (K X : ℕ → Sys Ω) (σ : ℝ) : Prop := ∃ O, 𝓕.Null O ∧ 𝓕.HasShare K (O * X) σ

theorem within (h : 𝓕.HasShare K X σ) : Within 𝓕 K X σ := ⟨1, .one, by simpa⟩
theorem within_null (o : 𝓕.Null O) (x : 𝓕.Over X) : Within 𝓕 (O * X) X 1 := ⟨O, o, .refl (o.over.mul x)⟩

theorem slow_share (h : 𝓕.HasShare K X 1) (x : 𝓕.Over X) : ∀ᶠ k in 𝓕.slow, 𝓕.HasShare (fun n => K n ^ k n) (fun n => X n ^ k n) 1 := by
  have (j : ℕ) := Metric.tendsto_nhds.1 (h.pow x j).share (1 / (j + 1)) (by positivity)
  filter_upwards [slow_of_eventually (.of_forall this), slow_tendsto] with k s t
  exact ⟨(h.sub.and x).mono fun n h => h.1.pow h.2.source _, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (s.mono fun n s => by simpa using s.le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp t))⟩

namespace Within
variable (h : Within 𝓕 K X σ)
include h

theorem sourced : 𝓕.Sourced K := h.choose_spec.2.sourced
theorem nonneg : 0 ≤ σ := h.choose_spec.2.nonneg
theorem le_one : σ ≤ 1 := h.choose_spec.2.le_one
theorem «over» (x : 𝓕.Over X) (p : 0 < σ) : 𝓕.Over K := let ⟨_, o, h⟩ := h; h.over (o.over.mul x) p

theorem trans (h' : Within 𝓕 X Y τ) : Within 𝓕 K Y (σ * τ) := by
  obtain ⟨⟨O, o, h⟩, P, p, h'⟩ := And.intro h h'
  exact ⟨O * P, o.mul p, (mul_assoc O P Y).symm ▸ h.trans (h'.mul_left o.over)⟩

theorem mul (h' : Within 𝓕 T Y τ) (x : 𝓕.Over X) : Within 𝓕 (K * T) (X * Y) (σ * τ) := by
  obtain ⟨⟨O, o, h⟩, P, p, h'⟩ := And.intro h h'
  exact ⟨O * P, o.mul p, mul_mul_mul_comm O X P Y ▸ h.mul h' (o.over.mul x)⟩

theorem mul_right (y : 𝓕.Over Y) : Within 𝓕 (K * Y) (X * Y) σ := Exists.imp (fun O h => ⟨h.1, mul_assoc O X Y ▸ h.2.mul_right y⟩) h
theorem mul_left (y : 𝓕.Over Y) : Within 𝓕 (Y * K) (Y * X) σ := by simpa only [mul_comm] using h.mul_right y

theorem pow (x : 𝓕.Over X) (m : ℕ) : Within 𝓕 (K ^ m) (X ^ m) (σ ^ m) :=
  let ⟨O, o, h⟩ := h
  ⟨O ^ m, o.pow m, mul_pow O X m ▸ h.pow (o.over.mul x) m⟩

theorem scale (k) : Within (𝓕.scale k) K X σ := Exists.imp (fun _ h => ⟨h.1.scale k, hasShare_scale.2 h.2⟩) h

omit h in
theorem slow (h : Within 𝓕 K X 1) (x : 𝓕.Over X) : ∀ᶠ k in 𝓕.slow, Within 𝓕 (fun n => K n ^ k n) (fun n => X n ^ k n) 1 := by
  obtain ⟨O, o, h⟩ := h
  filter_upwards [o.slow, slow_share h (o.over.mul x)] with k n s using ⟨_, n, by simpa only [Pi.mul_def, mul_pow] using s⟩

variable [Complete Ω]

theorem rational (x : 𝓕.Rational X) (p : 0 < σ) : 𝓕.Rational K := let ⟨_, o, h⟩ := h; h.rational (o.rational.mul x) p

theorem hull_le (x : 𝓕.Over X) (l : 0 ≤ Λ) : σ * 𝓕.hull K Λ ≤ 𝓕.hull X Λ := 
  let ⟨_, o, h⟩ := h; (h.hull_le (o.over.mul x) l).trans_eq (o.mul_hull x l)

theorem boundedBy (x : 𝓕.Over X) (p : 0 < σ) (l : 0 ≤ Λ) (b : 𝓕.BoundedBy X Λ) : 𝓕.BoundedBy K Λ :=
  let ⟨_, o, h⟩ := h
  h.boundedBy (o.over.mul x) p l fun u z => by simpa only [o.mul_hull x l, o.mul_hull x z] using b u z

theorem chain' (x : 𝓕.Rational X) : ∃ Q, (σ < 1 → 𝓕.Rational Q ∧ ∀ u ≥ 0, (1 - σ) * (u - 𝓕.hull Q u) ≤ u - 𝓕.hull X u) ∧
    ∀ M, 𝓕.Rational M → σ * 𝓕.inter M K + (1 - σ) * 𝓕.inter M Q ≤ 𝓕.inter M X := by
  obtain ⟨O, o, h⟩ := h
  obtain ⟨N, A, C, z, c, e, s⟩ : ∃ N A C : ℕ → Ω.Sub Unit, (fun n => sys (N n) (A n)) = O * X ∧ (∀ᶠ n in 𝓕.𝒰, V.const (C n) ∧ C n ≤ N n) ∧
      (∀ᶠ n in 𝓕.𝒰, sys (C n) (A n) = K n) ∧ Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ) :=
    let ⟨C, h⟩ := h.exists_source; ⟨fun n => ((O * X) n).source, fun n => ((O * X) n).kernel, C, funext fun _ => Sys.sys_source _, h⟩
  have y : 𝓕.Rational fun n => sys (N n) (A n) := z ▸ o.rational.mul x
  have r := y.pieces c s
  refine ⟨_, fun l => ⟨r.2 l, fun u p => ?_⟩, fun M m => ?_⟩
  · have := hull_quotient (σ := 1 - σ) (A' := fun n => A n ⊔ C n) y.over (.of_forall fun _ => le_sup_left) ((s.const_sub 1).congr' (by
      filter_upwards [c, y.over] with n c y
      rw [Hulls.exc_sup_eq_sub_of_le c.2, sub_div, div_self (Sys.over_sys.1 y).2.2.ne'])) p
    rwa [z, o.mul_hull x.over p] at this
  have := (positivePartCovers_pieces y.over c s).filter.inter_nonneg (M := M) (fun a z => by
    replace z := (Finset.mem_filter.1 z).2
    fin_cases a
    exacts [y, r.1 (h.nonneg.lt_of_ne' (neg_ne_zero.1 z)), r.2 (h.le_one.lt_of_ne (sub_ne_zero.1 z))]) m
  rw [Finset.sum_filter_of_ne fun _ _ => left_ne_zero_of_mul, Fin.sum_univ_three] at this
  simp only [Matrix.cons_val] at this
  rw [z, inter_mul m o.rational x, o.inter_eq m] at this
  obtain rfl | p := h.nonneg.eq_or_lt
  · linarith
  grw [(covers_of_eq e).inter_le m (r.1 p) (h.over (o.over.mul x.over) p)]
  linarith

theorem chain (x : 𝓕.Rational X) : ∃ Q, (σ < 1 → 𝓕.Rational Q ∧ ∀ u ≥ 0, u ≤ 𝓕.hull X u → u ≤ 𝓕.vol Q) ∧
    ∀ M, 𝓕.Rational M → σ * 𝓕.inter M K + (1 - σ) * 𝓕.inter M Q ≤ 𝓕.inter M X :=
  (h.chain' x).imp fun _ q => ⟨fun l => ⟨(q.1 l).1, fun u z f => le_vol (q.1 l).1 (by nlinarith [(q.1 l).2 u z])⟩, q.2⟩

omit h in
theorem inter_le (h : Within 𝓕 K X 1) (x : 𝓕.Rational X) (m : 𝓕.Rational M) : 𝓕.inter M K ≤ 𝓕.inter M X := by
  simpa using (h.chain x).choose_spec.2 M m

end Within

variable [Complete Ω]

theorem le_inter (n : 𝓕.Rational N) (v : 𝓕.vol N = 1) (x : 𝓕.Rational X) (h : c ^ 2 ≤ 𝓕.vol X) : c ≤ 𝓕.inter N X :=
  (Real.le_sqrt_of_sq_le h).trans (by simpa [v] using sqrt_le_inter n x)

theorem Within.stable (h : Within 𝓕 K X σ) (n : 𝓕.Rational N) (v : 𝓕.vol N = 1) (x : 𝓕.Rational X) (f : c ^ 2 ≤ 𝓕.hull X (c ^ 2)) :
    σ * (𝓕.inter N K - c) ≤ 𝓕.inter N X - c := by
  obtain ⟨Q, q, i⟩ := h.chain x
  obtain rfl | l := h.le_one.eq_or_lt
  · linarith [i N n]
  · nlinarith [i N n, le_inter n v (q l).1 ((q l).2 _ (sq_nonneg c) f)]

theorem exists_layer (x : 𝓕.Over X) (z : 0 ≤ u) (l : 0 ≤ Λ) :
    ∃ K σ, Within 𝓕 K X σ ∧ (0 < σ → u ≤ 𝓕.hull K u) ∧ 𝓕.hull X Λ ≤ σ * 𝓕.hull K Λ + (1 - σ) * u := by
  obtain ⟨p, b, late⟩ := exists_base fun _ : Unit => x
  obtain ⟨K, σ, k⟩ := exists_minimises (b.over.mul x) b.pos z
  exact ⟨K, σ, ⟨_, b.null, k.toHasShare⟩, fun s => (k.hull_eq b (late ()) x z s).ge,
    by linarith [k.hull_le (b.over.mul x) b.pos z (late ()).hull_le_sub l, price_hull_le_parameter₄ x z, (late ()).hull_eq z]⟩

theorem exists_hasShare_hullIn_le {κ : ℕ → ℝ} (x : 𝓕.Rational X) (z : ∀ᶠ n in 𝓕.𝒰, 0 < κ n)
    (own : ∀ Y, ∀ σ > 0, 𝓕.HasShare Y X σ → ∀ Λ ≥ 0, 𝓕.hullIn Y κ Λ ≤ √(Λ * 𝓕.vol Y)) (u0 : 0 < u) (l : 0 ≤ Λ) :
    ∃ K σ, 𝓕.HasShare K X σ ∧ (0 < σ → u ≤ 𝓕.vol K) ∧ 𝓕.hullIn X κ Λ ≤ u + σ * Λ := by
  obtain ⟨K, k⟩ := skolem.1 ((x.over.and z).mono fun n h => Sys.exists_minimiser h.1.source (mul_pos (mul_pos h.2 (𝓕.sq_unit_pos n)) u0).le)
  obtain ⟨σ, s⟩ := exists_hasShare (k.mono fun _ h => h.1)
  refine ⟨K, σ, s, fun pos => ?_, le_of_tendsto_of_tendsto (tendsto_hullIn x.over z l) ((s.share.mul_const Λ).const_add u) ?_⟩
  · have y := s.over x.over pos
    have big := le_trans (a := u) (ge_of_tendsto (tendsto_hullIn y z u0.le) (by
      filter_upwards [k, y, z] with n k y z
      have := 𝓕.unit_pos n
      rw [Sys.hull_eq_div, k.2.2.1 _ (by positivity) le_rfl, mul_div_cancel_right₀ _ y.pos.ne', mul_div_cancel_left₀ _ (by positivity)])) (own K σ pos s _ u0.le)
    rwa [Real.le_sqrt' u0, sq, mul_le_mul_iff_right₀ u0] at big
  filter_upwards [k, x.over, z] with n ⟨sub, e, _⟩ x z
  have := 𝓕.unit_pos n
  rw [div_le_iff₀ (by positivity), Sys.hull_eq_div, div_le_iff₀ x.pos]
  linear_combination sub.cost_raw_le_size_sub_add_mul_rank (Λ := κ n * 𝓕.unit n ^ 2 * Λ) (by positivity) + e.ge.trans (Sys.raw_le_mul_rank x.source (by positivity)) +
    κ n * 𝓕.unit n ^ 2 * (u * (K n).rank_nonneg - Λ * div_mul_cancel₀ (K n).rank x.pos.ne')

theorem inter_mul_vol_le (n : 𝓕.Rational N) (k : 𝓕.Rational K) (x : 𝓕.Rational X) : 𝓕.inter N K * 𝓕.vol X ≤ 2 * 𝓕.inter N X * 𝓕.inter K X := by
  have v := vol_nonneg x
  have z := mul_nonneg (inter_nonneg n k) v
  have nat (i j : ℕ) : 2 * i * j * (𝓕.inter N K * 𝓕.vol X) ≤ (i * 𝓕.inter N X + j * 𝓕.inter K X) ^ 2 := by
    have := vol_mul_vol_le ((n.pow i).mul (k.pow j)) x
    rw [vol_mul (n.pow i) (k.pow j), mul_inter (n.pow i) (k.pow j) x, inter_pow_left n x, inter_pow_left k x, inter_pow_left n (k.pow j), inter_pow n k] at this
    linarith [mul_nonneg (vol_nonneg (n.pow i)) v, mul_nonneg (vol_nonneg (k.pow j)) v]
  have real (t : ℝ) : 2 * t * (𝓕.inter N K * 𝓕.vol X) ≤ (t * 𝓕.inter N X + 𝓕.inter K X) ^ 2 := by
    refine Rat.denseRange_cast.induction_on t (isClosed_le (by fun_prop) (by fun_prop)) fun q => ?_
    obtain l | l := le_total q 0
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith [Rat.cast_nonpos (K := ℝ) |>.2 l]) z).trans (sq_nonneg _)
    lift q to ℚ≥0 using l
    have := q.den_pos
    rw [Rat.cast_nnratCast, NNRat.cast_def]
    field_simp
    linarith [nat q.num q.den]
  have := discrim_le_zero (a := 𝓕.inter N X ^ 2) (b := 2 * 𝓕.inter N X * 𝓕.inter K X - 2 * (𝓕.inter N K * 𝓕.vol X)) (c := 𝓕.inter K X ^ 2)
    fun t => by linarith [real t]
  rw [discrim] at this
  by_contra! h
  linarith [mul_pos (sub_pos.2 h) (h.trans_le' (mul_nonneg (mul_nonneg zero_le_two (inter_nonneg n x)) (inter_nonneg k x)))]

theorem hull_le_inter (n : 𝓕.Rational N) (k : 𝓕.Rational K) (x : 𝓕.Rational X) (κ0 : 0 < κ) (κ1 : κ ≤ 𝓕.inter N K) (c0 : 0 < c) (l : 0 ≤ Λ) (e0 : 0 ≤ e)
    (h : ∀ T σ, Within 𝓕 T X σ → 0 < σ → σ * (𝓕.inter N T - c) ≤ e) : κ * c * 𝓕.hull X Λ ≤ 2 * c ^ 2 * 𝓕.inter K X + κ * Λ * e := by
  have mean {Q : ℕ → Sys Ω} {u : ℝ} (q : 𝓕.Rational Q) (z : 0 ≤ u) (v : u ≤ 𝓕.vol Q) : 2 * κ * c * u ≤ 2 * c ^ 2 * 𝓕.inter K Q + κ * u * 𝓕.inter N Q := by
    have a := (mul_le_mul κ1 v z (inter_nonneg n k)).trans (inter_mul_vol_le n k q)
    have := inter_nonneg n q
    have := inter_nonneg k q
    have b := sq_nonneg (2 * c ^ 2 * 𝓕.inter K Q - κ * u * 𝓕.inter N Q)
    exact le_of_sq_le_sq (by linear_combination 4 * c ^ 2 * κ * u * a + b) (by positivity)
  have key {δ : ℝ} (d : 0 ≤ δ) (j : ℕ) : ∀ T σ, Within 𝓕 T X σ → 0 < σ → ∀ u ≥ 0, Λ ≤ u + j * δ → u ≤ 𝓕.hull T u →
      σ * (κ * c * (𝓕.hull T Λ - δ)) ≤ σ * (2 * c ^ 2 * 𝓕.inter K T + κ * u * (𝓕.inter N T - c)) + κ * (j * δ) * e := by
    induction j with (intro T σ w p u z le f; have t := w.rational x p; push_cast at le ⊢)
    | zero => linear_combination σ * (mean t z (le_vol t f) + κ * c * (price_hull_le_parameter₄ t.over l + le + d))
    | succ j ih =>
      obtain ⟨S, τ, s, full, a⟩ := exists_layer (u := u + δ) t.over (by positivity) l
      obtain ⟨Q, q, i⟩ := s.chain t
      have b : τ * σ * (κ * c * (𝓕.hull S Λ - δ)) ≤ τ * σ * (2 * c ^ 2 * 𝓕.inter K S + κ * u * (𝓕.inter N S - c)) + κ * ((j + 1) * δ) * e := by
        obtain rfl | p' := s.nonneg.eq_or_lt
        · simp only [zero_mul]; positivity
        linear_combination ih S _ (s.trans w) (mul_pos p' p) _ (by positivity) (by linarith) (full p') + κ * δ * h S _ (s.trans w) (mul_pos p' p)
      have b' : (1 - τ) * (2 * κ * c * u) ≤ (1 - τ) * (2 * c ^ 2 * 𝓕.inter K Q + κ * u * 𝓕.inter N Q) := by
        obtain rfl | p' := s.le_one.eq_or_lt
        · simp
        exact mul_le_mul_of_nonneg_left (mean (q p').1 z ((q p').2 u z f)) (by linarith)
      linear_combination b + σ * (κ * c * a + b' + 2 * c ^ 2 * i K k + κ * u * i N n)
  refine le_trans (by simp) (le_of_tendsto (((tendsto_const_div_atTop_nhds_zero_nat Λ).const_sub (𝓕.hull X Λ)).const_mul (κ * c)) ?_)
  filter_upwards [eventually_gt_atTop 0] with j p
  have e : j * (Λ / j) = Λ := by field_simp
  simpa [e] using key (δ := Λ / j) (by positivity) j X 1 (within (.refl x.over)) one_pos 0 le_rfl (by simp [e]) (hull_nonneg x.over le_rfl)

end SteinbergRankThree.Hodge.Pads

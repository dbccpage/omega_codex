import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.RationalSubmodules

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology
variable {F : Lin} [Tensor F] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

namespace Valuations
variable {P : Kernels F} {v w : Val F} {a b a' b' p q p' q' ε : ℝ}

theorem exists_threshold (z : 0 ≤ p) (l : p < q) (u : q ≤ 1) (e : 0 < ε) : ∃ n m : ℕ, 1 - (1 - p ^ n) ^ m ≤ ε ∧ (1 - q ^ n) ^ m ≤ ε := by
  have pos := z.trans_lt l
  obtain ⟨n, h⟩ := ((((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg z pos.le) ((div_lt_one pos).2 l)).div_const ε).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one z (l.trans_le u))).eventually_le_const (by simpa using e)).exists
  have x := pow_le_one₀ (n := n) z (l.le.trans u)
  have y := pow_le_one₀ (n := n) pos.le u
  refine ⟨n, ⌈1 / (ε * q ^ n)⌉₊, le_trans ?_ h, ?_⟩
  · have := one_add_mul_le_pow (a := -p ^ n) (by linarith) ⌈1 / (ε * q ^ n)⌉₊
    have k := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (a := 1 / (ε * q ^ n)) (by positivity)).le (pow_nonneg z n)
    rw [div_pow]; linear_combination this + k
  · have k := mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / (ε * q ^ n))) (pow_pos pos n).le
    rw [show 1 / (ε * q ^ n) * q ^ n = ε⁻¹ by field_simp] at k
    grw [pow_le_pow_left₀ (sub_nonneg.2 y) (Real.one_sub_le_exp_neg _), ← Real.exp_nat_mul, mul_neg, ← k, Real.exp_neg]
    exact inv_le_of_inv_le₀ e (by linarith [Real.add_one_le_exp ε⁻¹])

variable (P v w) in
def Takes (a b p q : ℝ) : Prop := ∃ I : ∀ v : Val F, v.Ω.Mod Unit, Rational P I ∧ rk (lead a (I v)) = p ∧ rk (lead b (I w)) = q

theorem Takes.mul : Takes P v w a b p q → Takes P v w a b p' q' →
    Takes P v w a b (p * p') (q * q') ∧ Takes P v w a b (1 - (1 - p) * (1 - p')) (1 - (1 - q) * (1 - q'))
  | ⟨I, i, x, y⟩, ⟨J, j, x', y'⟩ => by
    obtain ⟨g, h, -⟩ := i.exists_mul j
    have e u t : rk (lead t (I u) ⊓ lead t (move g (J u))) = rk (lead t (I u)) * rk (lead t (J u)) := by
      have := h u; rw [Indep.rk_inf (by sites)]; simp
    have k u t : rk (lead t (I u ⊔ move g (J u))) = 1 - (1 - rk (lead t (I u))) * (1 - rk (lead t (J u))) := by
      rw [(h u).lead_sup, eq_sub_of_add_eq (rk_sup_add_inf ..), e]; simp; ring
    exact ⟨⟨_, i.inf (j.move g), by simp only [(h _).lead_inf, e, x, y, x', y', and_self]⟩, _, i.sup (j.move g), by simp only [k, x, y, x', y', and_self]⟩

variable (P v w) in
def Gap (a b : ℝ) : Prop := 0 < a ∧ 0 < b ∧ ∃ p q, p < q ∧ Takes P v w a b p q

namespace Gap
theorem sharp (e : 0 < ε) : Gap P v w a b → ∃ p q, p ≤ ε ∧ 1 - ε ≤ q ∧ Takes P v w a b p q
  | ⟨x, y, p, q, l, h⟩ => by
    obtain ⟨n, m, s, t⟩ := exists_threshold (h.elim fun _ k => k.2.1 ▸ rk_nonneg _) l (h.elim fun _ k => k.2.2 ▸ rk_le_one _) e
    refine ⟨_, 1 - (1 - q ^ n) ^ m, s, by linarith, ?_⟩
    clear s t
    have : Takes P v w a b (p ^ n) (q ^ n) := by
      induction n with
      | zero => exact ⟨_, .ball, by simp [x.le, y.le]⟩
      | succ n i => exact (i.mul h).1
    induction m with
    | zero => exact ⟨_, .lat P.bot, by simp⟩
    | succ m i => simpa [pow_succ] using (i.mul this).2

theorem add (h : Gap P v w a b) (k : Gap P v w a' b') : Gap P v w (a + a') (b + b') := by
  obtain ⟨_, _, x, y, I, i, rfl, rfl⟩ := h.sharp (ε := 1 / 5) (by simp)
  obtain ⟨_, _, x', y', J, j, rfl, rfl⟩ := k.sharp (ε := 1 / 5) (by simp)
  obtain ⟨g, d, r⟩ := i.exists_mul j
  refine ⟨add_pos h.1 k.1, add_pos h.2.1 k.2.1, _, _, ?_, _, r, rfl, rfl⟩
  have s := (rk_mono (lead_mul_le a a' (d v))).trans (rk_sup_le ..)
  have t := rk_mono (inf_le_lead_mul b b' (d w))
  have := d w
  rw [Indep.rk_inf (by sites)] at t
  simp only [lead_move, Emb.rk_eq] at s t
  nlinarith

theorem nsmul (h : Gap P v w a b) {n : ℕ} (p : 0 < n) : Gap P v w (n * a) (n * b) := by
  induction n, p using Nat.le_induction with
  | base => simpa using h
  | succ n _ i => simpa [add_mul] using i.add h

theorem le (s : Same P v w) (h : Gap P v w a b) (k : Gap P w v b' a') : a / b ≤ a' / b' := by
  obtain ⟨⟨_, _, -⟩, _, _, -⟩ := And.intro h k
  by_contra! l
  replace l : 0 < b' / b - a' / a := by rw [sub_pos]; rw [div_lt_div_iff₀ ‹_› ‹_›] at l ⊢; linarith
  obtain ⟨n, big⟩ := exists_nat_gt (1 / (b' / b - a' / a))
  have pos : (0 : ℝ) < n := lt_trans (by positivity) big
  obtain ⟨m, z, c, d⟩ : ∃ m : ℕ, 0 < m ∧ n * a' ≤ m * a ∧ m * b ≤ n * b' := ⟨⌈n * a' / a⌉₊, by positivity, (div_le_iff₀ ‹_›).1 (Nat.le_ceil _),
    (le_div_iff₀ ‹_›).1 (by linear_combination Nat.ceil_lt_add_one (a := n * a' / a) (by positivity) + (div_lt_iff₀ l).1 big)⟩
  obtain ⟨_, _, x, y, I, i, rfl, rfl⟩ := (h.nsmul z).sharp (ε := 1 / 5) (by simp)
  obtain ⟨_, _, x', y', J, j, rfl, rfl⟩ := (k.nsmul (Nat.cast_pos.1 pos)).sharp (ε := 1 / 5) (by simp)
  have := j.le_ball v; have := j.le_ball w
  have up := gens_triangle (J w) (ball (m * b)) (I w)
  grw [gens_ball_le this, gens_ball, s.gens_eq j i, ← excess_lead_le_gens (m * a) (J v) (I v)] at up
  simp only [Nat.card_unique, Nat.cast_one] at up
  linarith [monotone_rk_lead (J v) c, monotone_rk_lead (J w) d, rk_le_rk_add_excess (lead (m * a) (J v)) (lead (m * a) (I v))]

theorem symm (s : Same P v w) : Gap P v w a b → ∃ a' b', Gap P w v b' a' := by
  rintro ⟨x, -, _, _, l, I, i, rfl, rfl⟩
  obtain ⟨r, c, d⟩ := exists_between l
  obtain ⟨b', y, z⟩ := (((tendsto_lead_zero (I w)).eventually_lt_const
    (c.trans_le' (by simpa [s.rk_fib i] using monotone_rk_lead (I v) x.le))).and self_mem_nhdsWithin).exists
  obtain ⟨a', y', z'⟩ := (((tendsto_lead_atTop (I v)).eventually_const_lt (d.trans_le (i.rk_span v w ▸ rk_lead_le ..))).and (eventually_gt_atTop 0)).exists
  exact ⟨a', b', z, z', _, _, y.trans y', I, i, rfl, rfl⟩
end Gap

namespace Same
variable (s : Same P v w) (k : Packed P v) {M : ∀ v : Val F, v.Ω.Mod ι}
include s k

theorem gap (m : Rational P M) (x : 0 < a) (y : 0 < b) (l : rk (lead a (M v)) < rk (lead b (M w))) : Gap P v w a b := by
  have pos : (0 : ℝ) < Nat.card ι := ((rk_nonneg _).trans_lt l).trans_le (rk_le_card _)
  have := (Nat.card_pos_iff.1 (Nat.cast_pos.1 pos)).1
  obtain ⟨I, i, e⟩ := s.exists_unit k m
  exact ⟨x, y, _, _, div_lt_div_of_pos_right l pos, I, i, e _ (.inl rfl) _, e _ (.inr rfl) _⟩

theorem rk_lead_le {c : ℝ} (p : 0 < c) (h : ∀ a b, Gap P v w a b → a / b ≤ c) (m : Rational P M) (y : 0 < b) : rk (lead b (M w)) ≤ rk (lead (b * c) (M v)) :=
  ge_of_tendsto (tendsto_rk_lead ..) <| eventually_nhdsWithin_of_forall fun a (l : _ < a) => not_lt.1 fun n =>
    l.not_ge ((div_le_iff₀' y).1 (h _ _ (s.gap k m ((mul_pos y p).trans l) y n)))

theorem exists_factor : ∃ c > 0, ∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X⦄, P.Mem X →
    test θ f (w.emb X) = test (θ * c) f (v.emb X) := by
  obtain ⟨c, p, x, y⟩ : ∃ c > 0, (∀ a b, Gap P v w a b → a / b ≤ c) ∧ ∀ a b, Gap P w v b a → c ≤ a / b := by
    by_cases! h : ∀ a b, ¬Gap P v w a b
    · exact ⟨1, one_pos, fun _ _ g => (h _ _ g).elim, fun _ _ g => (g.symm s.symm).elim fun _ ⟨_, g⟩ => (h _ _ g).elim⟩
    obtain ⟨a, b, g⟩ := h
    obtain ⟨a', b', g'⟩ := g.symm s
    obtain ⟨c, x, y⟩ := exists_between_of_forall_le (s := {r | ∃ a b, Gap P v w a b ∧ a / b = r}) (t := {r | ∃ a b, Gap P w v b a ∧ a / b = r})
      ⟨_, _, _, g, rfl⟩ ⟨_, _, _, g', rfl⟩ (by rintro _ ⟨_, _, g, rfl⟩ _ ⟨_, _, g', rfl⟩; exact g.le s g')
    exact ⟨c, (div_pos g.1 g.2.1).trans_le (x ⟨_, _, g, rfl⟩), fun _ _ g => x ⟨_, _, g, rfl⟩, fun _ _ g => y ⟨_, _, g, rfl⟩⟩
  refine ⟨c, p, fun θ z ι κ _ _ f X h => ?_⟩
  rw [test_eq_integral .., test_eq_integral ..]
  refine intervalIntegral.integral_congr_ae (.of_forall fun t m => ?_)
  have : 0 < t := by simpa using m.1
  have m := (Rational.lat h).map f
  rw [← mul_assoc]
  refine (s.rk_lead_le k p x m (by positivity)).antisymm ?_
  simpa [p.ne'] using s.symm.rk_lead_le (s.packed k) (b := t * θ * c) (inv_pos.2 p) (fun _ _ g => by simpa using inv_anti₀ p (y _ _ g)) m (by positivity)

theorem rk_image_le {Z : F.Sub μ} (z : P.Mem Z) (f : Mat μ ι) (g : Mat ι κ) :
    rk ((red (v.emb (Z.map f))).map g) ≤ rk ((red (w.emb (Z.map f))).map g) := by
  have m := (Rational.lat z).map f
  have top := tendsto_lead_atTop ((lat (v.emb Z)).map f)
  rw [Hom.map_map, span_lat, ← Hom.map_map, Emb.rk_eq] at top
  obtain l | l := le_or_gt (rk (Z.map f)) (rk ((red (v.emb Z)).map f))
  · rw [Hom.map_map, ← eq_of_le_of_rk_le (red.map_le (v.emb Z) f) (by rwa [red.rk_eq, ← Hom.map_map, Emb.rk_eq]), Lin.Sub.map_map, ← s _ z,
      ← Lin.Sub.map_map, Hom.map_map]
    exact rk_mono (map_mono _ (red.map_le ..))
  obtain ⟨a, l, x⟩ := (((tendsto_lead_zero ((lat (v.emb Z)).map f)).eventually_lt_const (by simpa using l)).and self_mem_nhdsWithin).exists
  obtain ⟨b, l, y⟩ := ((top.eventually_const_lt l).and (eventually_gt_atTop 0)).exists
  have gap := gap (w := v) (fun _ _ _ _ _ _ _ => rfl) k m x y l
  refine le_of_forall_pos_le_add fun δ p => ?_
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt p (δ + Nat.card ι + 1)
  obtain ⟨n, deep, pos⟩ := (((top.comp (tendsto_natCast_atTop_atTop.atTop_mul_const x)).eventually_const_lt (sub_lt_self _ e)).and (eventually_gt_atTop 0)).exists
  obtain ⟨J, j, low, big, d⟩ : ∃ J, Rational P J ∧ rk (lead (n * a) (J v)) ≤ ε ∧ 1 - ε ≤ rk (span (J v)) ∧
      ∀ u : Val F, Apart (ι := Unit) (J u) (sub (u.emb (Z.map f))) := by
    obtain ⟨_, _, low, big, J, j, rfl, rfl⟩ := (gap.nsmul pos).sharp e
    obtain ⟨σ, d⟩ := j.exists_apart (Z.map f)
    exact ⟨_, j.move σ, by simpa using low, by simpa using big.trans (ValuedField.rk_lead_le ..), fun u => (d u).symm⟩
  have le (u : Val F) : (lat (u.emb Z)).map f ≤ sub (u.emb (Z.map f)) := by simpa using map_mono f (lat_le_sub (u.emb Z))
  generalize Z.map f = B at d le deep ⊢
  simp only [Function.comp] at deep
  generalize n * a = t at low deep
  have val (u : Val F) : gens ((J u).pow κ) ((sub (u.emb B) ⊓ (J u).pow ι).map g) = rk (span (J v)) * (Nat.card κ - rk ((red (u.emb B)).map g)) := by
    have := d u; have := j.le_ball u
    rw [← smul_lat .., ← smul_map g, ← j.rk_span v u, ← freeRk_eq (J u)]
    simpa using gens_smul (J := J u) (Y := ball 0) (Z := (lat (u.emb B)).map g) (by sites) (by sites)
  have := (j.pow κ).le_ball w; have := (j.pow κ).le_ball v; have int := (j.pow ι).le_ball v
  have h₁ := gens_anti ((J w).pow κ) (map_mono g (inf_le_inf_right ((J w).pow ι) (le w)))
  rw [s.gens_eq (j.pow κ) ((m.inf (j.pow ι)).map g)] at h₁
  replace le := le v
  generalize (lat (v.emb Z)).map f = M at h₁ le deep
  have h₂ := h₁.trans (gens_triangle _ ((sub (v.emb B) ⊓ (J v).pow ι).map g) _)
  have h₃ : gens ((sub (v.emb B) ⊓ (J v).pow ι).map g) ((M ⊓ (J v).pow ι).map g) ≤ Nat.card ι * ε + ε := calc
    _ ≤ gens (sub (v.emb B) ⊓ (J v).pow ι) M := by
      rw [gens_map, ← gens_inf _ M]; exact gens_anti _ (le_trans (by clear * -; order) ((gc g).le_u_l _))
    _ ≤ _ := gens_triangle _ (twist t (lat (v.emb B))) _
    _ ≤ _ := by
      refine add_le_add ((gens_anti _ (Z := sub (v.emb B) ⊓ (J v).pow ι ⊓ ball t) (by rw [twist_lat]; clear * -; order)).trans ?_) ?_
      · grw [gens_inf, gens_ball_le (inf_le_of_right_le int), lead_mono le_rfl inf_le_right, lead_pow, rk_pow, low]
      · rw [← gens_twist (-t), twist_twist, neg_add_cancel, twist_zero, gens_lat, inf_of_le_left (twist_le_sub.2 le), ← lead, Emb.rk_eq]; linarith
  rw [val, val] at h₂
  by_contra! n
  have : (0 : ℝ) ≤ Nat.card ι := by simp
  nlinarith [mul_le_mul_of_nonneg_left n.le (rk_nonneg (span (J v))), mul_le_mul_of_nonneg_right big p.le]
end Same

instance : Top (Kernels F) := ⟨fun _ => True, trivial, fun _ => id, fun _ _ => id, fun _ _ => id⟩
end Valuations

variable {Ω Ω' : Lin} [Tensor Ω] [ValuedField Ω] [Tensor Ω'] [ValuedField Ω']

theorem proportional {C N : SubField F} (p : C.HasPackings) (l : C ≤ N) (x : PartialFieldEmb N Ω) (x' : PartialFieldEmb N Ω')
    (flat : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X⦄, C X → rk (X.map f) ≤ rk ((red (x X)).map f))
    (same : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X⦄, N X → rk ((red (x' X)).map f) = rk ((red (x X)).map f)) :
    ∃ c > 0, ∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X⦄, N X → test θ f (x' X) = test (θ * c) f (x X) := by
  refine (Valuations.Same.exists_factor (P := ⊤) (v := ⟨Ω, x.after N.incl fun _ _ => N.incl_mem⟩) (w := ⟨Ω', x'.after N.incl fun _ _ => N.incl_mem⟩)
    (fun _ _ _ _ f X _ => same f (N.incl_mem X)) fun ι _ _ => ?_).imp fun c h => ⟨h.1, fun θ z _ _ _ _ f X m => ?_⟩
  · obtain ⟨Φ, p, m⟩ := p ι
    obtain ⟨Φ, rfl⟩ := N.exists_incl (l m)
    refine ⟨Φ, ?_, trivial, fun _ _ f => le_trans (b := rk ((N.incl Φ).map f)) (by rw [← Hom.map_map, Emb.rk_eq]) (flat f m)⟩
    exact ⟨⟨packBase Φ, N.incl.eq_iff.1 (by simpa using p.packs.map_fst)⟩, N.incl.eq_iff.1 (by simpa using p.2), N.incl.eq_iff.1 (by simpa using p.3),
      N.incl.eq_iff.1 (by simpa using p.4)⟩
  · obtain ⟨X, rfl⟩ := N.exists_incl m
    exact h.2 z f trivial

end SteinbergForms.Sheets

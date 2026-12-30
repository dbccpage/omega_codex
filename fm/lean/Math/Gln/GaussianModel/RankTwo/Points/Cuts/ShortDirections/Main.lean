import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.OneBasis
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Main

noncomputable section
namespace RankTwoForms.Points.Knives.Short
open GaussianFoundations Maass Lattices Planes Filter Topology Finset Real MeasureTheory
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Q : Width τ} [Q.Linear] {Φ : Frame W Q} {p : RayPrime} {v : L.Place}
  {k : ℕ} {θ θ' r M e δ d γ : ℝ}

theorem Onto.near {A A'} (H : Onto p v θ Φ A r M e) (l : θ ≤ θ') (a : ∀ z, On Φ.sitesᶜ (A z)) (a' : ∀ z, On Φ.sitesᶜ (A' z)) (h : ∀ z, dist (A z) (A' z) ≤ δ)
    (o : 0 ≤ r) (s : 1 ≤ Q.scale) {e'} (small : e + r * (M * δ) ≤ e') : Onto p v θ' Φ A' r M e' := fun α _ c spread ε pos short fit => by
  have H := H α c spread ε pos short fit
  have := dist_nonneg.trans (h 0)
  have d (z) : dist (Φ.kernel Unit 1 z ε ⊔ A z) (Φ.kernel Unit 1 z ε ⊔ A' z) ≤ ε * δ := by
    have e := dist_sup_pow (Q := Φ.kernel Unit 1 z ε) (On.indep_compl Φ.on_kernel (a z)).symm (On.indep_compl Φ.on_kernel (a' z)).symm
    rw [Lin.Sub.pow_unit, Φ.rk_kernel (.adm z) pos.le (by nlinarith) (by simp), sub_sub_cancel] at e
    grw [sup_comm, sup_comm _ (A' z), e, h, mul_comm]
  grw [jointRank_le_add _ v l _ fun j => Φ.kernel Unit 1 (c j) ε ⊔ A' (c j), testAt_dist_le, dist_pi, sum_le_card_nsmul _ _ _ fun j _ => d (c j),
    card_univ, nsmul_eq_mul, ← mul_assoc _ ε] at H
  linarith [mul_le_mul_of_nonneg_left fit (mul_nonneg o this)]

theorem Onto.fills {Y : Rules W} {g : Fin k → _} {B δ r} (H : Onto p v θ Φ (block Y g B (δ * p.leg) r) (2 ^ k) M 1) (G : Placed Y g Φ.sites)
    (o : 0 < Q.scale) (s : Q.scale ∈ Set.Icc (γ * (p.1 * d) / 4) (γ * (p.1 * d))) (m : p.1 * d ≤ M * Q.scale) : Fills Y p v (.ofLegs δ r) k d γ θ B := fun S cS => by
  have cΦ : Φ.sites.Countable := Finset.countable_toSet _
  obtain ⟨ρ, off⟩ := Site.exists_disjoint cΦ cS
  refine ⟨Q, ‹_›, Φ.move ρ, by simpa using off.symm, s, fun g' apart sub α _ c spread ε pos short fit => ?_⟩
  obtain ⟨σ, h⟩ := Site.exists_glue (fun a => Y.countable.image (g a)) (fun a => g' a * (g a)⁻¹) G.apart (by simpa [Set.image_image] using apart)
  have h (a s) (m : s ∈ Y.sites) : σ (g a s) = g' a s := by simpa using h a _ ⟨s, m, rfl⟩
  obtain ⟨f, u, u'⟩ := Site.exists_glue₂ cΦ (Set.countable_iUnion fun a => Y.countable.image (g a)) ρ σ (Set.disjoint_iUnion_left.2 G.off).symm <| off.symm.mono_right <|
    Set.image_subset_iff.2 <| Set.iUnion_subset fun a => Set.image_subset_iff.2 fun s m => sub a ⟨s, m, (h a s m).symm⟩
  have e (z) : perm f (Φ.kernel Unit 1 z ε ⊔ block Y g B (δ * p.leg) r z) = (Φ.move ρ).kernel Unit 1 z ε ⊔ Line.product Y g' (fun _ => .ofLegs δ r) (Line.direction B (p.leg, 1) z) := by
    have k (a P) : perm f (perm (g a) (Y.val P)) = perm (g' a) (Y.val P) :=
      (perm_mul ..).symm.trans (On.congr (Y.on P) fun s m => (u' _ (Set.mem_iUnion.2 ⟨a, s, m, rfl⟩)).trans (h a s m))
    rw [show (Φ.move ρ).kernel Unit 1 z ε = perm ρ _ from Φ.map_kernel _, ← On.congr Φ.on_kernel u]
    simp [block, Line.product, Rules.member, Member.problem, ← k, Function.comp_def]
  have H := H α c spread ε pos short (le_of_mul_le_mul_right (fit.trans m) o)
  rw [← jointRank_perm _ _ f] at H; simp only [e] at H
  linarith [mul_le_mul_of_nonneg_left H o.le, s.2]

def Uniform (Y : Rules W) (k : ℕ) (γ : ℝ) (U : Set ((G × Leg) × LegTurn)) : Prop := ∃ C, ∀ᶠ η in 𝓝[>] 0, ∀ t, Usually W t (C * η) fun p v =>
  ∀ x, (x, p.leg.log.2) ∈ U → ∀ r θ, 1 ≤ η ^ 4 * r → r ^ 2 ≤ p.1 → r / p.1 ≤ θ → Fills Y p v (.ofLegs x.2 (.real r)) k (k * x.2) γ θ x.1

theorem exists_leg {w : ℝ} (hw : 0 < w) (y) : ∃ l : Leg, l = w ∧ ∀ {p : RayPrime} {r h : ℝ}, 0 < r → w ≤ r / p.1 → r / p.1 / w ≤ exp h →
    dist p.leg.log.2 y ≤ h → ‖.real r / (p.leg * l)‖ ≤ h := by
  refine ⟨.exp (log w, -y), exp_log hw, fun {p r h} hr a b c => ?_⟩
  have hp := prime_pos p
  have o := (one_le_div hw).2 a
  have k : |log (r / p.1 / w)| ≤ h := by rwa [abs_of_nonneg (log_nonneg o), log_le_iff_le_exp (one_pos.trans_le o)]
  rw [log_div (by positivity) hw.ne', log_div hr.ne' hp.ne', sub_sub] at k
  exact max_le k (show ‖0 - (p.leg.log.2 + -y)‖ ≤ h by rwa [zero_sub, norm_neg, ← sub_eq_add_neg, ← dist_eq_norm])

variable {Y : Coordinate W} (u : Line.UnitDegree Y.toRules)
include u

theorem uniform_nhds (hγ : 0 < γ) : ∀ᶠ k in atTop, ∀ x, ∃ U ∈ 𝓝 x, Uniform Y.toRules k γ U := by
  filter_upwards [usually_onto u (div_pos two_pos hγ), eventually_gt_atTop 0] with k H hk ⟨⟨B, s⟩, y⟩
  have hs := s.pos
  obtain ⟨Λ, -⟩ := Levels.exists_fresh W Set.countable_empty
  obtain ⟨g, c, off⟩ := exists_copies (Fin k) Set.countable_empty Y.countable Λ.finite.countable (by simp)
  have G : Placed Y.toRules g Λ.sites := ⟨c.pairwise, fun a => (off a).symm⟩
  have hσ : 0 < γ * (k * s) / 2 := by positivity
  obtain ⟨C, b, hb, H⟩ := H Λ B (s := s) G hσ (by field_simp)
  obtain ⟨h, hh, small⟩ := (ContinuousAt.eventually_lt (f := fun h => 1 / 2 + 2 ^ k * ((2 / γ + 1) * (k * √(Y.C * h)))) (g := 1) (x₀ := 0)
    (by fun_prop) continuousAt_const (by norm_num)).exists_gt
  obtain ⟨q, hq, eq⟩ : ∃ q > 1, q ^ 4 = exp h := ⟨exp (h / 4), by simpa, by rw [← exp_nat_mul]; congr 1; push_cast; ring⟩
  have q0 := one_pos.trans hq
  have nB : ∀ᶠ B' in 𝓝 B, move (B' * B⁻¹) < h := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  have cs : Tendsto Leg.toReal (𝓝 s) (𝓝 s) := Continuous.tendsto (by unfold Leg.toReal; fun_prop) s
  refine ⟨_, (nB.prod_nhds ((eventually_mem_set.2 (Metric.ball_mem_nhds s hh)).and (cs.eventually ((lt_mem_nhds (half_lt_self hs)).and
    ((gt_mem_nhds (lt_two_mul_self hs)).and (gt_mem_nhds (show s < s + γ * s / 2 by nlinarith))))))).prod_nhds (Metric.ball_mem_nhds y hh),
    |C| * 2 * (1 - q⁻¹)⁻¹, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (half_pos hb), Ioc_mem_nhdsGT hσ, Ioc_mem_nhdsGT one_pos] with η ⟨hη, ηb⟩ ⟨_, ησ⟩ ⟨_, one⟩ t
  let w (n : ℕ) := (q ^ 4) ^ n / (16 * η ^ 4 * exp t)
  have hw (n) : 0 < w n := by positivity
  choose l el close using fun n => exists_leg (hw n) y
  refine (Usually.all (P := fun n p v => w n ≤ b → _) (fun n => (em (w n ≤ b)).elim
    (fun le => (H (η := 2 * η / q ^ n) (w := l n) (t := t) (by positivity) ((div_le_self (by positivity) (one_le_pow₀ hq.le)).trans (by linarith)) ((el n).trans_le le)
      (le_of_eq (by rw [el]; simp only [w]; field_simp; ring))).mono (c' := |C| * (2 * η) * q⁻¹ ^ n) (by grw [← le_abs_self C, inv_pow, mul_assoc, div_eq_mul_inv]) fun _ _ _ _ h _ => h)
    fun l => .of_forall fun _ _ h => (l h).elim) (fun _ => by positivity) ((hasSum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)).mul_left _) :
      Usually W t _ fun p v => ∀ n, w n ≤ b → Onto p v (l n) (Λ.frame (p.1 * (γ * (k * s) / 2))) (block Y.toRules g B (p.leg * s) (p.leg * l n)) (2 ^ k) (2 / γ + 1) (1 / 2)).mono
    (by linarith) ?_
  rintro p m v - H ⟨B', δ⟩ ⟨⟨nB, ns, lo, hi, hi'⟩, (ny : dist p.leg.log.2 y < h)⟩ r θ large le deep
  dsimp only at *
  have hp : (0 : ℝ) < p.1 := prime_pos p
  have hr : 0 < r := pos_of_mul_pos_right (one_pos.trans_le large) (by positivity)
  have large' : 1 ≤ η * r := by grw [large, pow_le_of_le_one hη.le one four_ne_zero]
  have rp : r ≤ η * p.1 := by nlinarith
  have top : p.1 ≤ exp t * 16 := by
    grw [(log_lt_iff_lt_exp hp).1 (mem_primesIn.1 m).2, exp_add, exp_one_lt_three]; gcongr; norm_num
  obtain ⟨n, a, a'⟩ := exists_nat_pow_near (x := r / p.1 * (16 * η ^ 4 * exp t)) (by field_simp; nlinarith [exp_pos t]) (one_lt_pow₀ hq four_ne_zero)
  have a : w n ≤ r / p.1 := (div_le_iff₀ (by positivity)).2 a
  have a' : r / p.1 / w n ≤ exp h := by rw [← eq, div_div_eq_mul_div, div_le_iff₀' (by positivity)]; exact a'.le
  have sc := Λ.scale_width (mul_pos hp hσ)
  have G : Placed Y.toRules g (Λ.frame (p.1 * (γ * (k * s) / 2))).sites := Λ.sites_frame _ ▸ G
  have pk : (0 : ℝ) < p.1 * k := by positivity
  refine ((H n (by linarith [(div_le_iff₀ hp).2 rp])).near ((el n).trans_le (a.trans deep)) (G.on _ _ _) (G.on B' (δ * p.leg) (.real r)) (fun z => ?_) (by positivity)
    (by grw [sc, ← ησ]; nlinarith) small.le).fills G (by rw [sc]; positivity) (by rw [sc]; constructor <;> nlinarith [mul_pos hγ pk]) (by rw [sc]; field_simp; linarith)
  refine (dist_block ..).trans (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (Y.dist_near ?_)) k.cast_nonneg)
  simpa only [Problem.scale_mk, Problem.translate_mk, inv_mul_cancel_right, mul_comm p.leg s, ← mul_assoc (δ / s), div_mul_cancel] using
    Near.close (P := ⟨B, p.leg * s, p.leg * l n, z⟩) ((dist_eq_norm_div δ s).ge.trans (Metric.mem_ball.1 ns).le) (close n hr a a' ny.le) nB.le

theorem uniform (hγ : 0 < γ) : ∀ᶠ k in atTop, ∀ 𝒦, IsCompact 𝒦 → Uniform Y.toRules k γ 𝒦 := by
  filter_upwards [uniform_nhds u hγ] with k H 𝒦 c
  refine c.induction_on (p := Uniform _ k γ) ⟨0, .of_forall fun _ _ => .of_forall (by simp)⟩
    (fun _ _ l => .imp fun _ h => h.mono fun _ h t => (h t).mono le_rfl fun _ _ _ _ h x m => h x (l m)) (fun _ _ ⟨C, h⟩ ⟨C', h'⟩ => ⟨|C| + |C'|, ?_⟩)
    fun x _ => (H x).imp fun _ => .imp_left mem_nhdsWithin_of_mem_nhds
  filter_upwards [h, h', self_mem_nhdsWithin] with η h h' (o : 0 < η) t
  exact ((h t).and (h' t)).mono (by simp [abs_of_pos o, add_mul]) fun _ _ _ _ h x m => m.elim (h.1 x) (h.2 x)

theorem primeLaw_fills (hγ : 0 < γ) : ∀ᶠ k in atTop, ∀ 𝒦 : Set (G × Leg), IsCompact 𝒦 → ∀ ε > 0, ∃ r₀ : ℝ, ∀ᶠ t in atTop, primeLaw W t
    {x | ¬∀ r ≥ r₀, ∀ θ, r ^ 2 ≤ x.1.1 → r / x.1.1 ≤ θ → ∀ y ∈ 𝒦, Fills Y.toRules x.1 x.2 (.ofLegs y.2 (.real r)) k (k * y.2) γ θ y.1} ≤ ε := by
  filter_upwards [uniform u hγ] with k H 𝒦 c ε e
  obtain ⟨C, H⟩ := H _ (c.prod (isCompact_closedBall 0 Leg.maxTurn))
  have l : ∀ᶠ η in 𝓝 0, ENNReal.ofReal (C * η / (1 / 2)) < ε := ContinuousAt.eventually_lt (ENNReal.continuous_ofReal.comp (by fun_prop)).continuousAt continuousAt_const (by simpa)
  obtain ⟨η, (hη : 0 < η), H, l⟩ := (eventually_mem_nhdsWithin.and (H.and (l.filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨1 / η ^ 4, ?_⟩
  filter_upwards [eventually_ge_atTop firstWindow, (Motives.PrimeWeights.tendsto_sum zero_le_one).eventually_const_le one_half_lt_one] with t o w
  grw [primeLaw_eq o, Measure.smul_apply, Motives.PrimeWeights.window_univ, smul_eq_mul, ← w, ← l, ENNReal.ofReal_div_of_pos one_half_pos, ENNReal.div_eq_inv_mul, ← show _ ≤ _ from H t]
  refine mul_le_mul_right (measure_mono fun x => mt fun h r l θ a b y m => ?_) _
  exact h y ⟨m, mem_closedBall_zero_iff.2 x.1.norm_turn_le⟩ r θ ((div_le_iff₀' (by positivity)).1 l) a b

theorem blocksFill : BlocksFill Y.toRules where
  out {γ} hγ := by
    filter_upwards [primeLaw_fills u hγ] with k H
    let K := CompactExhaustion.choice (G × Leg)
    have h (n : ℕ) : ∀ᶠ F in typicalFar W, ∀ᶠ r in atTop, ∀ θ > 0, ∀ᶠ i in F.𝒰, ∀ y ∈ K n,
        Fills Y.toRules (F.p i) (F.v i) (.ofLegs y.2 (.real r)) k (k * y.2) γ θ y.1 := eventually_typicalFar.2 fun ε e => by
      obtain ⟨r₀, H⟩ := H _ (K.isCompact n) ε e
      refine ⟨_, H, fun F h => (eventually_ge_atTop r₀).mono fun r l θ o => ?_⟩
      have p := F.tendsto_real
      filter_upwards [h, p.eventually_ge_atTop (r ^ 2), (p.const_div_atTop r).eventually_le_const o] with i h using not_not.1 h r l θ
    filter_upwards [eventually_countable_forall.2 h] with F h 𝒦 c R o
    obtain ⟨n, s⟩ := K.exists_superset_of_isCompact (c.prod (((isCompact_Icc (a := log R⁻¹) (b := log R)).prod Member.isCompact_lowTurns).image Leg.continuous_exp))
    refine (h n).mono fun r h δ m t θ p => (h θ p).mono fun i h B b => ?_
    have d := (inv_pos.2 o).trans_le m.1
    obtain ⟨t', l, near⟩ := Member.exists_turn_le t
    have h := h (B, .exp (log δ, t')) (s ⟨b, _, ⟨⟨log_le_log (inv_pos.2 o) m.1, log_le_log d m.2⟩, l⟩, rfl⟩)
    have e : (Member.of δ r).turn t' = .ofLegs (.exp (log δ, t')) (.real r) := Member.ext (by simp) (funext (by simp [Leg.ext_iff]))
    simpa only [Knives.Fills, Line.product, Rules.member, Y.val_eq (near _ _), e, Leg.coe_exp, exp_log d] using h

end RankTwoForms.Points.Knives.Short

import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Diagonal
import Gln.GaussianModel.RankTwo.TameSystems.Limit.ClassConvergence

noncomputable section
namespace SteinbergRankThree.Descent.Pieces
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties RankTwoForms Filter Topology

section
variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {P : Sys (Fun k)} {X Y : ℕ → Sys (Fun k)} {u : ℕ → ℕ} {α β : S.SystemClass₂} {v Λ : ℝ}

theorem eventually_le_hull_pow {L : ℝ} (x : S.Fixed P) (z : 0 < L) (l : 0 ≤ Λ) (h : v < Surf.dot (L⁻¹ • S.cls P) (L⁻¹ • S.cls P) / 2) (lt : v < Λ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ m : ℕ in atTop, v * (L * m) ^ 2 ≤ S.V.hull (P ^ m) (fun _ => a * m) (Λ * (L * m) ^ 2) := by
  replace h : v * L ^ 2 < Surf.dot (S.cls P) (S.cls P) / 2 :=
    (lt_div_iff₀ (by positivity)).1 (h.trans_eq (by rw [Surf.dot_smul_left, Surf.dot_smul_right]; ring))
  rw [Surf.dot_cls, ← dot_apply, ← vol_eq_dot, ← volume_eq_vol (.cls _)] at h
  filter_upwards [hasVolume x (Λ * L ^ 2) (by positivity) _ (sub_pos.2 (lt_min h (mul_lt_mul_of_pos_right lt (pow_pos z 2))))] with a h
  filter_upwards [h, eventually_gt_atTop 0] with m h p
  rw [Fintype.card_fin, show (fun _ : ℕ => P) ^ m = fun _ => P ^ m from rfl, S.V.hullAt_family] at h
  simp only [mul_pow, ← mul_assoc]
  exact (le_div_iff₀ (by positivity)).1 (by linarith [(abs_le.1 h).1])

variable (S u) in
structure Shows (X : ℕ → Sys (Fun k)) (α : S.SystemClass₂) : Prop where
  converges : (S.V.family.scale u).Converges X
  tendsto : Tendsto (fun m => (u m : ℝ)⁻¹ • S.cls (X m)) (hyperfilter ℕ) (𝓝 α)

theorem Shows.dot_eq (x : Shows S u X α) (y : Shows S u Y β) (p : ∀ m, 0 < u m) :
    letI 𝓕 := S.V.family.scale u; 𝓕.dot (𝓕.cls X) (𝓕.cls Y) = Surf.dot α β :=
  tendsto_nhds_unique (x.1.tendsto_dot y.1) ((x.2.dot y.2).congr fun m => by
    rw [Surf.dot_smul_left, Surf.dot_smul_right, Surf.dot_cls, ← dot_apply, unit_scale p, ← mul_assoc, ← mul_inv, ← sq, inv_mul_eq_div]; rfl)

theorem Shows.deg_eq (x : Shows S u X α) (p : ∀ m, 0 < u m) (i) : (S.V.family.scale u).deg X i = α.1 i :=
  tendsto_nhds_unique (x.1.tendsto i) ((tendsto_pi_nhds.1 x.2.fst_nhds i).congr' (x.1.term.mono fun m (f : S.Fixed _) => by
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, f.cls_fst, unit_scale p, inv_mul_eq_div]; rfl))

theorem shows_of_even (x : ∀ m, S.Fixed (X m)) (p : ∀ m, 0 < u m) (t : Tendsto (fun m => (u m : ℝ)⁻¹ • S.cls (X m)) (hyperfilter ℕ) (𝓝 α))
    (h : (S.V.family.scale u).Even X α.1) : Shows S u X α := by
  refine ⟨⟨h.rational, .of_forall x, fun i => h.deg_eq ▸ (tendsto_pi_nhds.1 t.fst_nhds i).congr fun m => ?_⟩, t⟩
  simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, (x m).cls_fst, unit_scale p, inv_mul_eq_div]; rfl

theorem shows_pow (x : S.Fixed P) (p : ∀ m, 0 < u m) (top : Tendsto u (hyperfilter ℕ) atTop) : Shows S u (fun m => P ^ u m) (S.cls P) :=
  shows_of_even (fun _ => x.pow _) p (by simp [Surf.cls_pow x, (p _).ne']) <| by
    simpa only [one_smul, funext x.cls_fst] using (Rational.converges_pow (k := u) (t := 1) x top (by simp [(p _).ne'])).1

variable (S) in
structure Ripe (P : Sys (Fun k)) (α : S.SystemClass₂) (θ : ℝ) (n : ℕ) : Prop where
  fixed : S.Fixed P
  near : dist ((n : ℝ)⁻¹ • S.cls P) α ≤ θ
  even (i) : (S.V.height i).Even P ((S.cls P).1 i) (θ * n) θ

theorem eventually_nearlyEvenOfClass_pow {θ : ℝ} {L : ℕ} (x : S.Fixed P) (z : 0 < L) (h : dist ((L : ℝ)⁻¹ • S.cls P) α < θ) : ∀ᶠ m in atTop, Ripe S (P ^ m) α θ (L * m) := by
  have p := dist_nonneg.trans_lt h
  filter_upwards [eventually_all.2 fun i => Rational.eventually_even x i one_pos p, eventually_gt_atTop 0] with m ev m0
  refine ⟨x.pow m, h.le.trans_eq' (by rw [Surf.cls_pow x, smul_smul]; congr 2; push_cast; field_simp), fun i => ?_⟩
  obtain ⟨_, k⟩ := (ev i).exists
  replace k := k m (one_mul _).ge
  rw [Variety.family_unit, one_mul, mul_one, ← x.cls_fst] at k
  rw [Surf.cls_pow x]
  exact k.mono (by gcongr; exact Nat.le_mul_of_pos_left m z) le_rfl

theorem shows_of_ripe_of_tendsto_zero {θ : ℕ → ℝ} (x : ∀ m, Ripe S (X m) α (θ m) (u m)) (p : ∀ m, 0 < u m) (z : Tendsto θ (hyperfilter ℕ) (𝓝 0)) : Shows S u X α := by
  have t := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => (x m).near) z)
  refine shows_of_even (fun m => (x m).1) p t (Over.even_of_tendsto (𝓕 := S.V.family.scale u) (.of_forall fun m => (x m).1.isOver)
    (tendsto_pi_nhds.1 t.fst_nhds) fun i ε e => (z.eventually_le_const e).mono fun m small => ?_)
  rw [unit_scale p, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, div_mul_cancel₀ _ (Nat.cast_pos.2 (p m)).ne']
  exact ((x m).even i).mono (by gcongr) small

end

variable {K F : RankTwoForms.Ground} (e : K.Hom F) {X Y : Sys (Fun F.k)} {μ ν c θ : ℝ}

def Inside (X : Sys (Fun F.k)) (μ : ℝ) : Prop := ∃ N A, F.S.V.const N ∧ Gentle K.S A μ ∧ wild e N A = X

def Walled (α : F.S.SystemClass₂) : Prop :=
  ∀ δ > 0, ∀ᶠ L : ℕ in atTop, ∃ X, Inside e X ((Surf.dot (1, 0) α + δ) * L) ∧ 0 < X.rank ∧ dist ((L : ℝ)⁻¹ • F.S.cls X) α < δ

variable {e}

namespace Inside

theorem sloped (x : Inside e X μ) : Sloped F.S X μ := let ⟨_, _, n, a, h⟩ := x; h ▸ sloped_sys.2 ⟨n, a.map e⟩
theorem mono (x : Inside e X μ) (l : μ ≤ ν) : Inside e X ν := let ⟨_, _, n, a, h⟩ := x; ⟨_, _, n, a.mono l, h⟩

theorem mul (x : Inside e X μ) (y : Inside e Y ν) : Inside e (X * Y) (μ + ν) := by
  obtain ⟨N, A, n, a, rfl⟩ := x
  obtain ⟨P, B, p, b, rfl⟩ := y
  obtain ⟨S, s, oN, oA⟩ := Site.exists_large ((eventually_on N).and (eventually_on A))
  obtain ⟨T, t, oP, oB⟩ := Site.exists_large ((eventually_on P).and (eventually_on B))
  obtain ⟨g, d⟩ := Site.exists_disjoint t s
  replace oP := On.compl (On.image oP g) d
  replace oB := On.compl (On.image oB g) d
  replace b := (gentle_perm g).2 b
  refine ⟨_, _, F.S.V.const.inf n (F.S.V.const.perm_mem g p), ⟨Class.sup _ a.1 b.1, a.2.sup b.2 a.1 b.1 oA oB⟩, ?_⟩
  rw [wild, Hom.map_sup, ← sys_mul oN ((Fun.map e.emb).on oA) oP ((Fun.map e.emb).on oB), (Fun.map e.emb).map_perm, sys_perm]

theorem pow (x : Inside e X μ) {m : ℕ} (p : 0 < m) : Inside e (X ^ m) (μ * m) := by
  induction m, p using Nat.le_induction with
  | base => simpa
  | succ m _ h => simpa [pow_succ, mul_add] using h.mul x

end Inside

theorem walled_of_scale {α : F.S.SystemClass₂}
    (h : ∀ δ > 0, ∃ k > (0 : ℝ), ∃ X, Inside e X (k * (Surf.dot (1, 0) α + δ)) ∧ 0 < X.rank ∧ ‖F.S.cls X - k • α‖ ≤ k * δ) : Walled e α := fun δ d => by
  obtain ⟨k, k0, X, x, x0, near⟩ := h _ (half_pos d)
  have t := (tendsto_nat_ceil_mul_div_atTop (inv_pos.2 k0).le).comp tendsto_natCast_atTop_atTop
  replace near : dist (k⁻¹ • F.S.cls X) α ≤ δ / 2 := by
    rwa [← inv_smul_smul₀ k0.ne' α, dist_smul₀, dist_eq_norm, Real.norm_of_nonneg (inv_pos.2 k0).le, inv_mul_le_iff₀ k0]
  filter_upwards [((t.smul_const (F.S.cls X)).dist (tendsto_const_nhds (x := α))).eventually_lt_const (near.trans_lt (half_lt_self d)),
    (t.mul_const (k * (Surf.dot (1, 0) α + δ / 2))).eventually_le_const (u := Surf.dot (1, 0) α + δ) (by rw [inv_mul_cancel_left₀ k0.ne']; linarith),
    eventually_gt_atTop 0] with L h₁ h₂ L0
  refine ⟨X ^ ⌈k⁻¹ * L⌉₊, (x.pow (by positivity)).mono ?_, by rw [Sys.rank_pow]; positivity, ?_⟩
  · exact (div_le_iff₀ (by positivity)).1 (h₂.trans_eq' (by dsimp only [Function.comp]; ring))
  · rwa [Surf.cls_pow (x.sloped.fixed x0), smul_smul, inv_mul_eq_div]

theorem exists_stage {D : F.S.Prim} (a : Walled e (fun _ => c, D)) (b : Walled e (fun _ => c, -D)) (big : ‖D‖ < c) (p : 0 < θ) (u₀ : ℕ) :
    ∃ u > u₀, ∃ X Y, Ripe F.S X (fun _ => c, D) θ u ∧ Ripe F.S Y (fun _ => c, -D) θ u ∧
      Nonempty (Stage e Y ((2 * c + θ) * u) ((c ^ 2 - ‖D‖ ^ 2 - θ) * u ^ 2) (((2 * c) ^ 2 - θ) * u ^ 2) ((2 * c) ^ 2 * u ^ 2) θ) := by
  have c0 := (norm_nonneg D).trans_lt big
  have v0 : 0 < c ^ 2 - ‖D‖ ^ 2 := sub_pos.2 (by gcongr)
  obtain ⟨ε, e0, small⟩ := Degree.exists_small (fun ε => 13 * ε * (2 * c) ^ 2 + 5 * ε) (b := min θ (c ^ 2 - ‖D‖ ^ 2)) (by simpa using lt_min p v0)
  obtain ⟨t, t0, both⟩ := Degree.exists_small (b := 0) (fun t => letI Λ := (2 * c + 5 * t) ^ 2
    max (13 * ε * Λ + 5 * ε + (Λ - (2 * c) ^ 2) + 6 * t - min θ (c ^ 2 - ‖D‖ ^ 2)) (Λ - Λ * ε ^ 2 - (2 * c) ^ 2))
    (max_lt (by simpa using small) (by linarith [show 0 < c ^ 2 * ε ^ 2 by positivity]))
  obtain ⟨small, close⟩ := (max_lt_iff.1 both).imp sub_neg.1 sub_neg.1
  obtain ⟨Λ, eq⟩ : ∃ Λ, (2 * c + 5 * t) ^ 2 = Λ := ⟨_, rfl⟩
  have l0 : 0 < Λ := by rw [← eq]; positivity
  have l1 : (2 * c) ^ 2 ≤ Λ := by rw [← eq]; gcongr; linarith
  obtain ⟨s₁, s₂⟩ := lt_min_iff.1 (eq ▸ small)
  have z : 0 < Λ * ε ^ 2 := by positivity
  have z' := mul_pos e0 l0
  let f (q : F.S.SystemClass₂ × F.S.SystemClass₂) := (Surf.dot (1, 0) q.1, Surf.dot q.1 q.1 / 2, Surf.dot (q.1 + q.2) (q.1 + q.2) / 2)
  have lim : Tendsto f (𝓝 ((fun _ => c, D), (fun _ => c, -D))) (𝓝 (2 * c, c ^ 2 - ‖D‖ ^ 2, (2 * c) ^ 2)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp [f, Surf.dot]; refine ⟨?_, ?_, ?_⟩ <;> ring)
  obtain ⟨r, r0, near⟩ := Metric.eventually_nhds_iff.1 ((lim.fst_nhds.eventually_const_lt (sub_lt_self _ (show 0 < t * ε ^ 3 / 4 by positivity))).and
    ((lim.snd_nhds.fst_nhds.eventually_const_lt (sub_lt_self _ z)).and (lim.snd_nhds.snd_nhds.eventually_const_lt (u := Λ - Λ * ε ^ 2) (eq ▸ close))))
  obtain ⟨δ, d0, d₁, d₂, d₃⟩ : ∃ δ > 0, δ ≤ r ∧ δ ≤ t ∧ δ ≤ t * ε ^ 3 / 4 := ⟨min r (min t (t * ε ^ 3 / 4)), by positivity, by simp⟩
  obtain ⟨L, ⟨X, x, x0, dx⟩, ⟨Y, y, y0, dy⟩, L0⟩ := ((a δ d0).and ((b δ d0).and (eventually_gt_atTop 0))).exists
  simp only [Surf.dot_rulings_left, Pi.one_apply, one_mul, ← two_mul] at x y
  have fx := x.sloped.fixed x0
  have fy := y.sloped.fixed y0
  have L1 : (0 : ℝ) < L := Nat.cast_pos.2 L0
  obtain ⟨h₁, h₂, h₃⟩ := near (y := ((L : ℝ)⁻¹ • F.S.cls X, (L : ℝ)⁻¹ • F.S.cls Y)) ((max_lt dx dy).trans_le d₁)
  dsimp only [f] at h₁ h₂ h₃
  rw [Surf.dot_smul_right, lt_inv_mul_iff₀ L1] at h₁
  rw [← smul_add, ← Surf.cls_mul fx fy] at h₃
  have le : c ^ 2 - ‖D‖ ^ 2 ≤ Λ := by linarith [sq_nonneg c, sq_nonneg ‖D‖]
  obtain ⟨a, hv, hw, a0, a1⟩ := ((eventually_le_hull_pow fx L1 l0.le h₂ (by linarith)).and
    ((eventually_le_hull_pow (fx.mul fy) L1 l0.le h₃ (sub_lt_self _ z)).and (Ioo_mem_nhdsGT (mul_pos t0 L1)))).exists
  obtain ⟨m, hv, hw, rx, ry, gt⟩ := (hv.and <| hw.and <| (eventually_nearlyEvenOfClass_pow (θ := θ) fx L0 (dx.trans_le (by linarith))).and <|
    (eventually_nearlyEvenOfClass_pow (θ := θ) fy L0 (dy.trans_le (by linarith))).and (eventually_gt_atTop u₀)).exists
  refine ⟨L * m, gt.trans_le (Nat.le_mul_of_pos_left m L0), _, _, rx, ry, ?_⟩
  obtain ⟨N, A, n, g, w⟩ := x.pow gt.pos
  have q : (0 : ℝ) < m := Nat.cast_pos.2 gt.pos
  obtain ⟨s⟩ := nonempty_stage e (a := a * m) (η := t * (L * m)) (Λ := Λ * (L * m) ^ 2) (v := (c ^ 2 - ‖D‖ ^ 2) * (L * m) ^ 2) n g
    (w ▸ (fx.pow m).isOver.pos) (y.pow gt.pos).sloped (fy.pow m).isOver.pos (by positivity) (by positivity) (by positivity) e0
    (by rw [← eq, ← mul_pow]; gcongr ?_ ^ 2; linear_combination (m : ℝ) * (2 * a1 + (L : ℝ) * (d₂ + t0)))
    (by linear_combination (L * m : ℝ) ^ 2 * (s₂ + l1 + 5 * e0 + 6 * t0)) (by gcongr)
    (by rw [w, Surf.cls_pow fx, Surf.dot_smul_right]; linear_combination (m : ℝ) * (h₁ + (L : ℝ) * d₃))
    (by rw [w]; linear_combination hv) (by rw [w, ← mul_pow]; linear_combination hw)
  rw [Nat.cast_mul]
  exact ⟨s.mono (by linear_combination (m : ℝ) * (4 * a1 + (L : ℝ) * (d₂ + s₁ + l1 + 5 * e0 + 13 * z'))) (by positivity) (by gcongr)
    (by linear_combination (L * m : ℝ) ^ 2 * (s₁ + 5 * e0 + 6 * t0)) (by linear_combination (L * m : ℝ) ^ 2 * (s₁ + l1 + 5 * e0 + 6 * t0))
    (by linear_combination s₁ + l1 + 6 * t0 + 13 * z')⟩

end SteinbergRankThree.Descent.Pieces

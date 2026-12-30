import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundleJets
import Gln.GaussianModel.RankTwo.Multipliers.Jets.FatPointExistence
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Block.FrobeniusTwist
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Gauss.Main
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.FlagClass
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.TiltedHeights
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.HeightConvergence

namespace RankTwoForms.Tails.Block
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Lin.Sub Filter Topology Gauss

section Term
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {N A C D Y G : Ω.Sub Unit} {S : Set Site} {Λ μ ε T ρ : ℝ}

theorem tilt_le (h : Height k F) (r : k.Rich) (s : k.Swaps F) (x : (sys N A).Over k F) (y : (sys ⊤ D).Over k F) (n : On S N) (a : On S A) (d : On Sᶜ D) (c : k C)
    (le : C ≤ N) (l : 0 ≤ Λ) : exc N A * tiltHt Λ (h.emb D) ≤ tiltHt Λ (h.emb (N ⊓ A)) + Λ * (2 * exc C (A ⊔ D) + exc N A * rk D - exc C A) := by
  have ⟨kn, fa, _⟩ := Sys.over_sys.1 x
  have ⟨_, fd, _⟩ := Sys.over_sys.1 y
  have e : sys ⊤ D * sys N A = sys N (A ⊔ D) := by simp [mul_comm (sys ⊤ D), sys_mul n a (Class.top _) d]
  have rank := congrArg Sys.rank e
  have big := h.tilt_incl r (Sys.incl_mul r s _ x) y (y.mul x) l
  have move := h.tilt_move kn (Class.sup _ fa fd) (Class.sup _ fa (h.le c)) l
  have piece := h.tilt_pieces kn fa c le l
  have top := h.excess_mul_tilt_eq_tiltHt k.top fd l
  simp only [Sys.rank_mul, Sys.rank_sys, PHom.map_top, top_inf_eq] at rank top
  rw [h.excess_mul_tilt_eq_tiltHt kn fa l, ← h.emb.map_inf (h.le kn) fa] at piece
  rw [e] at big
  have near : dist (N ⊓ (A ⊔ D)) (N ⊓ (A ⊔ C)) ≤ 2 * exc C (A ⊔ D) + exc N A * rk D - exc C A := by
    have : exc (N ⊓ (A ⊔ C)) (N ⊓ (A ⊔ D)) ≤ exc C (A ⊔ D) := by
      rw [Hulls.excess_inf_right_of_le₂ inf_le_left]; exact sub_le_sub_right (rk_mono (by order)) _
    have sum := Cut.excess_sup_of_le₄ (A := A) le
    rw [excess_of_ge₂ le_top] at rank
    simp only [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂ (N ⊓ _), excess_eq_rank_sub_rank_inf₂ N (A ⊔ _), inf_comm (N ⊓ (A ⊔ D)), rk_top, Nat.card_unique, Nat.cast_one] at this sum rank ⊢
    linarith
  rw [← rank] at move
  rw [← top]
  linear_combination mul_le_mul_of_nonneg_left big (mul_nonneg (exc_nonneg ⊤ D) (exc_nonneg N A)) + move + piece + Λ * near +
    mul_nonneg (exc_nonneg C A) (h.tilt_nonneg (sys C A) l)

theorem exists_sections (x : (sys N A).Over k F) (y : (sys ⊤ D).Over k F) (r : k.Rich) (n : On S N) (a : On S A) (d : On Sᶜ D) (p : 0 < μ) (e : 0 ≤ ε)
    (lo : (1 - ε) * μ ≤ (sys N A).hull k μ) (hi : (sys N A * sys ⊤ D).hull k (2 * μ) ≤ (1 + ε) * μ) : letI C := minimiser k (2 * μ) N (A ⊔ D)
    exc C (A ⊔ D) ≤ 2 * ε * exc N A ∧ (rk D - 2 * ε) * exc N A ≤ exc C A := by
  have ⟨kn, _, x0⟩ := Sys.over_sys.1 x
  have m := isMinimiser (Λ := 2 * μ) kn (by positivity) (A ⊔ D)
  generalize minimiser k (2 * μ) N (A ⊔ D) = C at m
  have lo' := lo.trans (Sys.hull_le_mul r x.source y p.le)
  have pos := (x.mul y).pos
  rw [sys_mul n a (Class.top _) d, inf_top_eq] at hi lo' pos
  rw [Sys.rank_sys] at pos
  rw [Sys.hull_sys, div_le_iff₀ pos, m.eq] at hi
  rw [Sys.hull_sys, le_div_iff₀ (by assumption)] at lo lo'
  grw [rawHull_le p.le m.mem] at lo lo'
  rw [Cut.excess_sup_of_indep₃ (On.indep_compl n d) (On.indep_compl a d)] at hi lo'
  have := mul_nonneg (mul_nonneg (mul_nonneg e p.le) x0.le) (rk_nonneg D)
  have := mul_nonneg p.le (exc_nonneg C (A ⊔ D))
  constructor <;> refine le_of_mul_le_mul_left ?_ p <;> linarith

theorem tilt_gauss (h : Height k F) (p : k.HasPackings) (y : F Y) {m : ℕ} (g : IsGauss k (.ind Y) (m ^ 2) ρ G) (m0 : 0 < m) (t : 0 < T) (r : 1 ≤ ρ) (l : 0 < Λ)
    (f : 1 / 8 + (2 * ρ * T ^ 2 / Λ + 384 * Real.pi * T / ρ) ≤ firm T (h.emb Y)) : m ≤ 16 * ρ * tiltHt (Λ * m) (h.emb G) := by
  obtain ⟨x, c, s⟩ := g
  have mem (t) : F (GaussianFoundations.Flag.ind Y t) := by rw [GaussianFoundations.Flag.ind_apply]; split_ifs; exacts [Class.top _, y, Class.bot _]
  have := (copySum_image h c mem).firm_le_tiltHt_add_near_mean (by simpa only [GaussianFoundations.Flag.LawSupportedIn, law_image] using! lawSupportedIn_ind₂ Y) (by positivity) t r l
  have half : 0 ≤ T / 2 := by positivity
  simp only [firm] at this f
  rw [intervalIntegral.integral_sub ((intervalIntegrable_tilt _ half ..).const_mul _) ((intervalIntegrable_tilt _ t.le ..).const_mul _)] at this
  simp only [intervalIntegral.integral_const_mul, image_apply, mean_image, ← (isStack_ind p Y).tilt_eq h mem half, ← (isStack_ind p Y).tilt_eq h mem t.le] at this
  rw [← s.tilt_eq h (c.mem mem) (by positivity), Nat.cast_pow, Real.sqrt_sq m.cast_nonneg] at this
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < m by positivity)
  linear_combination 8 * (this + (m : ℝ) ^ 2 * f)

end Term

theorem exists_wide {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {P} (p : 𝓕.Rational P) {σ x : ℝ}
    (s : σ ∈ Set.Ioo 0 1) (x0 : 0 < x) (deg : ∀ i, 𝓕.deg P i ≤ σ ^ 2 * x) : ∃ X, (𝓕.Box X fun _ => x) ∧ ∀ᶠ n in 𝓕.𝒰, ∃ μ > 0,
    (1 - 4 * σ) * μ ≤ (X n).hull (𝓕.const n) μ ∧ (X n * P n).hull (𝓕.const n) (2 * μ) ≤ (1 + 4 * σ) * μ := by
  obtain ⟨T, w, ab⟩ := exists_pad (fun _ : Unit => p.over) fun _ => x0
  have ⟨s0, s1⟩ := s
  have o := T.over.mul p.over
  have x2 := pow_pos x0 2
  have hi : 𝓕.hullIn (T.sys * P) T.κ (2 * x ^ 2) < (1 + 4 * σ) * x ^ 2 := by
    grw [hullIn_mono o T.κ_pos (by positivity) (show 2 * x ^ 2 ≤ (x + σ * x) ^ 2 + x ^ 2 by nlinarith [mul_pos s0 x0]),
      (ab ()).even_mul T.κ_pos T.even p s0 (Λ := (x + σ * x) ^ 2) ?_ (by linarith), hullIn_le o T.κ_pos (by positivity)]
    · linear_combination σ * x ^ 2 * s1
    · have le (i) : T.width i + 𝓕.deg P i / σ ≤ x + σ * x := by grw [w, deg]; field_simp; rfl
      rw [Fin.prod_univ_two, pow_two]
      exact mul_le_mul (le 0) (le 1) (add_nonneg (T.width_pos 1).le (div_nonneg (deg_nonneg ..) s0.le)) (by positivity)
  have lo : (1 - 4 * σ) * x ^ 2 < 𝓕.hullIn T.sys T.κ (x ^ 2) := by
    rw [T.isPad.hullIn_eq x2.le, w, Fin.prod_const, min_self]; nlinarith
  refine ⟨_, w ▸ T.box, ?_⟩
  filter_upwards [(tendsto_hullIn o T.κ_pos (by positivity)).eventually_le_const hi, (tendsto_hullIn T.over T.κ_pos x2.le).eventually_const_le lo] with n a b
  rw [div_le_iff₀ (T.κ_pos n), mul_assoc, mul_assoc] at a
  rw [le_div_iff₀ (T.κ_pos n), mul_assoc] at b
  exact ⟨_, mul_pos x2 (T.κ_pos n), b, a⟩

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {X : ℕ → Sys (Fun K.k)} {Y : (Fun K.k).Sub Unit} {G : ℕ → (Fun K.k).Sub Unit} {T ε ρ Λ : ℝ}

theorem rational_gauss (y : K.S.V.Subsheaf Y) (r : 128 ≤ ρ) (g : ∀ᶠ n in hyperfilter ℕ, 0 < u n ∧ IsGauss K.S.V.const (.ind Y) (u n ^ 2) ρ (G n)) :
    (K.scaled u).Rational (quot G) ∧ ∀ i, (K.scaled u).deg (quot G) i ≤ ht ((K.S.V.height i).emb Y) := by
  have s := isStack_ind K.S.V.packings Y
  have h : ∀ᶠ n in hyperfilter ℕ, 0 < u n ∧ K.S.V.Subsheaf (G n) ∧ rk (G n) ≤ 3 / 4 ∧ ∀ i, 4 * ht ((K.S.V.height i).emb (G n)) ≤ u n * ht ((K.S.V.height i).emb Y) := by
    filter_upwards [g] with n ⟨p, g⟩
    obtain ⟨f, c⟩ := s.chern_gauss_le (lawSupportedIn_ind₂ Y) y (by positivity) (by positivity) g
    refine ⟨p, f, by linarith [abs_le.1 (g.abs_rk_sub_le (ε := 1 / 8) (lawSupportedIn_ind₂ Y) (by positivity) (by positivity) (by norm_num) (by linarith))], fun i => ?_⟩
    have := c (K.S.V.family.nef_ruling (i + 1))
    rw [dot_ruling, dot_ruling, show i + 1 + 1 = i by fin_cases i <;> rfl, map_smul, (subsheaf_family_iff.2 f).degree_family, (subsheaf_family_iff.2 y).degree_family,
      Nat.cast_pow, Real.sqrt_sq (by positivity), smul_eq_mul, div_mul_eq_mul_div, div_le_iff₀' (by positivity)] at this
    nlinarith [(tiltHt_nonneg le_rfl _).trans (tiltHt_le_ht le_rfl (f.2 i))]
  have o : (K.scaled u).Over (quot G) := h.mono fun n ⟨_, f, l, _⟩ => Sys.over_sys.2 ⟨Class.top _, f.1, by simp [exc]; linarith⟩
  refine o.rational fun i Λ => o.tilt_le Λ.cast_nonneg (h.mono fun n ⟨p, f, l, b⟩ => ?_)
  change (K.S.V.height i).tilt _ (Λ * (1 * max (u n : ℝ) 1)) ≤ _ * (1 * max (u n : ℝ) 1)
  have c : 1 / 4 ≤ exc ⊤ (G n) := by simp [exc]; linarith
  rw [max_eq_left (by exact_mod_cast p), Height.tilt_sys _ (Class.top _) f.1, PHom.map_top, top_inf_eq, div_le_iff₀ (by positivity)]
  grw [tiltHt_le_ht (by positivity) (f.2 i)]
  nlinarith [b i, (tiltHt_nonneg le_rfl _).trans (tiltHt_le_ht le_rfl (f.2 i))]

theorem exists_taylor {T : MovingFatPoint₂ O B u} (x : T.Line X) (big : T.vol X < Λ) (l0 : 0 < Λ) (p : (K.scaled u).Rational (quot G)) (e : ε ∈ Set.Ioc 0 (1 / 2))
    (v : O.variation B u (quot G) < ε) (wide : ∀ᶠ n in hyperfilter ℕ, ∃ μ > 0,
      (1 - ε) * μ ≤ (X n).hull K.S.V.const μ ∧ (X n * sys ⊤ (G n)).hull K.S.V.const (2 * μ) ≤ (1 + ε) * μ) :
    ∃ J : Taylor (O.prod B.members) u (T.frame.sys * X), (∀ n, J.price n = Λ * T.frame.κ n) ∧ ∀ᶠ n in hyperfilter ℕ, ∀ (h : Height K.S.V.const K.S.V.field) P, 0 ≤ P →
      O.weight B / Λ * J.unit n * (tiltHt P (h.emb (G n)) / 2 - 15 * ε * P) ≤ tiltHt P (h.emb (J.ker B.radius n)) := by
  choose N A S s disj on oa eq using fun n => (X n).exists_off (T.probe n).countable
  have w := T.small.weight_pos
  have e0 := e.1
  obtain ⟨J, same, unit, near⟩ := x.exists_taylor big (.of_forall fun n => ⟨eq n, On.compl (on n) (disj n), On.compl (oa n) (disj n)⟩)
  refine ⟨J, fun n => (same n).2.2, ?_⟩
  filter_upwards [unit, near (ε * (O.weight B / Λ)) (by positivity), wide, x.eventually_excess_value e0, x.excess_value_mul p v, x.rational.over, p.over, x.over_jets, J.isTaylor,
    J.isMinimiser] with n unit near ⟨μ, m0, lo, hi⟩ keep mixed ox og oj tay rel h P l
  specialize s n; specialize disj n; specialize on n; specialize oa n; specialize eq n
  obtain ⟨_, _, U, -, disj', -, od, copy⟩ := (sys ⊤ (G n)).exists_off ((T.probe n).countable.union s)
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 copy.symm
  rw [show perm g (⊤ : (Fun K.k).Sub Unit) = ⊤ by simp] at copy
  rw [← tiltHt_perm g P (h.emb (G n)), ← h.emb.map_perm g (Sys.over_sys.1 og).2.1]
  generalize perm g (G n) = D at *
  replace og : (sys ⊤ D).Over K.S.V.const K.S.V.field := copy ▸ og
  replace ox : (sys (N n) (A n)).Over K.S.V.const K.S.V.field := eq ▸ ox
  have ⟨kn, _, x0⟩ := Sys.over_sys.1 ox
  obtain ⟨small, many⟩ := exists_sections ox og K.S.V.rich on oa (by sites) m0 e0.le (eq ▸ lo) (eq ▸ copy ▸ hi)
  have m := isMinimiser (Λ := 2 * μ) kn (by positivity) (A n ⊔ D)
  have oc : On (T.probe n).sitesᶜ (minimiser K.S.V.const (2 * μ) (N n) (A n ⊔ D)) := on_minimiser (by positivity) (by sites) (by sites)
  generalize minimiser K.S.V.const (2 * μ) (N n) (A n ⊔ D) = C at *
  rw [MovingFatPoint₂.jets, ← eq, Probe.jets_sys _ kn (by sites) (by sites)] at oj
  have key := tilt_le (S := (T.probe n).sites ∪ S n) h K.S.V.rich K.S.V.swaps oj og (by sites [(T.probe n).on_part]) (Probe.on_value _ on oa) (by sites)
    (K.S.V.const.inf (T.probe n).part_mem m.mem) (inf_le_inf_left _ m.le) l
  have fk : K.S.V.field (J.ker B.radius n) := Class.sup _ (tay.mem (prod_over O _).kernel (K.S.V.le rel.source) _) (K.S.V.le rel.mem)
  have move := tiltHt_le_add l (h.emb ((T.probe n).value (N n) (A n))) (h.emb (J.ker B.radius n))
  replace unit : O.weight B / Λ * J.unit n = T.mass n * exc (N n) (A n) := by rw [unit, ← eq, Sys.rank_sys]; field_simp
  rw [h.emb.dist_eq (Probe.value_mem _ kn _) fk] at move
  rw [inf_eq_right.2 (Probe.value_le _ kn _)] at key
  rw [mul_assoc, unit] at near
  have all := abs_le.1 (keep _ _ _ eq (by sites) (by sites) (by sites) kn le_rfl)
  have part := (abs_le.1 (keep _ _ _ eq (by sites) (by sites) oc m.mem m.le)).1
  replace mixed := (abs_le.1 (mixed _ _ _ _ _ _ eq copy disj on oa (Class.top _) (by sites) oc m.mem (by simpa using m.le))).2
  have mass := T.mass_pos n
  have t0 := tiltHt_nonneg l (h.emb D)
  have r0 := rk_nonneg D
  rw [unit]
  linear_combination key + move + tiltHt P (h.emb D) * (all.1 + T.mass n * exc (N n) (A n) * e.2) + P * (near + 2 * mixed + 2 * T.mass n * small + part +
    T.mass n * many + rk D * all.2 + ε * T.mass n * exc (N n) (A n) * (rk_le_one D + 6 * (excess_le_rk₂ ⊤ D).trans (rk_le_one _)))

theorem exists_weight_bound₂ (O : Origin K) (y : K.S.V.Subsheaf Y) (t : 0 < T) : ∃ B : Ball, ∀ᶠ C : ℝ in atTop, ∀ u, Tendsto u (hyperfilter ℕ) atTop →
    ∃ (X : _) (J : Taylor (O.prod B.members) u X), HasLipschitzQuotientRank J B.radius C ∧ ∀ᶠ n in hyperfilter ℕ, ∀ h : Height K.S.V.const K.S.V.field,
      1 / 4 ≤ firm T (h.emb Y) → u n * J.unit n ≤ C * tiltHt (C * u n) (h.emb (J.ker B.radius n)) := by
  have tiny (c : ℝ) : ∀ᶠ r : ℝ in atTop, 128 ≤ r ∧ c / r ≤ 1 / 16 :=
    (eventually_ge_atTop _).and ((tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const (by positivity))
  obtain ⟨ρ, r1, r⟩ := (tiny (384 * Real.pi * T)).exists
  obtain ⟨P, p1, p⟩ := (tiny (2 * ρ * T ^ 2)).exists
  obtain ⟨σ, s0, s⟩ := Degree.exists_small (fun σ => max (8 * σ) (3840 * ρ * P * σ)) (b := 1) (by simp)
  obtain ⟨x, large⟩ := exists_gt (max 0 (max (ht ((K.S.V.height 0).emb Y) / σ ^ 2) (ht ((K.S.V.height 1).emb Y) / σ ^ 2)))
  simp only [max_lt_iff, div_lt_iff₀' (pow_pos s0 2)] at s large
  obtain ⟨B₁, ball⟩ := eventually_atTop.1 (O.eventually_small.and (O.eventually_variation_gauss y.1 s0))
  obtain ⟨B, members, radius⟩ : ∃ B : Ball, B₁.members = B.members ∧ B₁.radius = 2 * B.radius := ⟨⟨_, _, half_pos B₁.pos⟩, rfl, by ring⟩
  have b0 := B.pos
  have ⟨small, var⟩ := ball B ⟨members.le, by linarith⟩
  have w := small.weight_pos
  obtain ⟨Λ, l0, big⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop (∏ i, (1 + (K.S.cls (O.prod B.members)).1 i + x)))).exists
  obtain ⟨L, L0, lip⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (Surf.dot (K.S.cls (O.prod B.members)) (K.S.cls (O.prod B.members))))).exists
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * Λ / O.weight B), eventually_ge_atTop (L / B.radius / Λ + 2), eventually_ge_atTop P,
    eventually_ge_atTop (64 * ρ * Λ / O.weight B)] with C c₁ c₂ c₃ c₄ u top
  choose G g using fun n => exists_isGauss K.S.V.packings (.ind Y) (u n ^ 2) (ρ := ρ) (by positivity)
  obtain ⟨rat, deg⟩ := rational_gauss y r1 ((top.eventually_gt_atTop 0).mono fun n p => ⟨p, g n⟩)
  obtain ⟨X, box, wide⟩ := exists_wide rat (σ := σ) ⟨s0, by linarith [s.1]⟩ large.1 (Fin.forall_fin_two.2 ⟨(deg 0).trans large.2.1.le, (deg 1).trans large.2.2.le⟩)
  obtain ⟨F, f⟩ := small.exists_movingFatPoint top (fun _ : Unit => box.line) (fun _ => .one) fun _ => ⟨1, by simp⟩
  replace f := (f ()).1
  have vol : F.vol X < Λ := f.vol_le.trans_lt (by rwa [box.even.deg_eq])
  obtain ⟨J, price, tilt⟩ := exists_taylor f vol l0 rat (ε := 4 * σ) ⟨by positivity, by linarith [s.1]⟩
    ((var u _ G ρ (by linarith) top (.of_forall fun n => ⟨le_rfl, g n⟩)).trans_lt (by linarith)) wide
  have pos : ∀ᶠ n in hyperfilter ℕ, 0 < J.unit n := by
    filter_upwards [J.isTaylor, J.over] with n t o
    exact mul_pos (price n ▸ mul_pos l0 (F.frame.isPad.unit_pos n)) (by rw [← Sys.rank_sys, t.sys_eq]; exact (((prod_over O _).pow _).mul o).pos)
  have smaller (δ) (d : δ ∈ Set.Icc 0 B.radius) : O.Small ⟨B.members, B.radius + δ, by linarith [d.1]⟩ := by
    refine (ball _ ?_).1; exact ⟨members.le, by dsimp only; linarith [d.2]⟩
  have mass (δ) (d : δ ∈ Set.Icc 0 B.radius) {η} (e : 0 < η) : ∀ᶠ n in hyperfilter ℕ,
      |exc (J.source n) (J.ker (B.radius + δ) n) - O.weight ⟨B.members, B.radius + δ, by linarith [d.1]⟩ / Λ * J.unit n| ≤ η * J.unit n := by
    have w := (smaller δ d).weight_pos
    filter_upwards [(smaller δ d).mass top F.frame box.line (by simpa using f.counts 1) vol (div_pos (mul_pos e l0) w), J.isTaylor, J.isMinimiser] with n h t m
    convert (h _ _ _ _ (IsTaylor.subsystem_eq (B := ⟨_, _, _⟩) t) (price n ▸ m)).2.2 using 1
    · rw [Taylor.unit, price, Taylor.ker]; field_simp
    · rw [Taylor.unit, price]; field_simp
  have own {η} := @mass 0 ⟨le_rfl, b0.le⟩ η
  simp only [add_zero] at own
  refine ⟨_, J, ⟨?_, fun δ ⟨d0, d⟩ => ?_⟩, ?_⟩
  · filter_upwards [pos, own (half_pos (div_pos w l0))] with n p h
    refine ⟨p, le_trans (le_of_eq (by field_simp)) (mul_le_mul c₁ (show O.weight B / Λ / 2 * J.unit n ≤ _ by linarith [abs_le.1 h]) (by positivity) (by linarith))⟩
  · filter_upwards [pos, own d0, mass δ ⟨d0.le, d⟩ d0] with n p a b
    have := ((smaller δ ⟨d0.le, d⟩).weight_sub_mem (B' := B) K.centre rfl (le_add_of_nonneg_right d0.le)).2
    rw [one_sub_div (by positivity), add_sub_cancel_left] at this
    grw [lip] at this
    replace this := this.trans (show δ / (B.radius + δ) * L ≤ δ / B.radius * L by gcongr; linarith)
    linear_combination (abs_le.1 a).1 + (abs_le.1 b).2 + J.unit n * (this / Λ + δ * c₂)
  · filter_upwards [tilt, pos, top.eventually_gt_atTop 0] with n tilt pos u0 h firm
    have gauss := tilt_gauss (Λ := P) h K.S.V.packings y.1 (g n) u0 t (by linarith) (by positivity) (by linarith)
    have c0 : 0 ≤ C := by linarith
    grw [← tiltHt_mono (Λ := P * u n) (by positivity) (by gcongr), ← tilt h _ (by positivity)]
    calc _ = 64 * ρ * Λ / O.weight B * (O.weight B / Λ * J.unit n * (u n / (64 * ρ))) := by field_simp
      _ ≤ _ := by gcongr; rw [div_le_iff₀ (by positivity)]; linear_combination 2 * gauss + (u n : ℝ) * s.2.le

end RankTwoForms.Tails.Block

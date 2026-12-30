import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Wall
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.PositiveWidthHull
import Gln.GaussianModel.RankTwo.Descent.Classes.Order

noncomputable section
namespace SteinbergRankThree.Descent.Walls.Twist
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Descent Pieces Filter Topology

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {μ ν ε : ℝ}

theorem gentle_map {A} (h : Gentle K.S A μ) : Gentle F.S (Fun.map e.emb A) μ :=
  ⟨e.change.subsheaf h.1, by simpa using safe_one e h.1 (Class.top _) le_top h.2⟩

theorem gentle_const {N} (n : K.S.V.const N) (p : 0 ≤ μ) : Gentle K.S N μ := ⟨subsheaf_const n, fun Y _ l _ => by
  rw [Chern.const n, dot_zero_right]
  linarith [(K.S.nef_rulings zero_le_one).dot_nonneg (nef_chern Y), mul_nonneg p (sub_nonneg.2 (rk_mono l))]⟩

section
variable {X Y : Sys (Fun F.k)}

theorem wall_sloped (h : Wall e μ X) : Sloped F.S X μ ∧ F.S.Fixed X := by
  obtain ⟨N, A, n, a, b, p, rfl⟩ := h
  have s := sloped_sys.2 ⟨n, gentle_map (e := e) ⟨a, b⟩⟩
  exact ⟨s, s.fixed (by simpa)⟩

theorem wall_mono (h : Wall e μ X) (l : μ ≤ ν) : Wall e ν X :=
  have ⟨N, A, n, a, b, p⟩ := h; ⟨N, A, n, a, (Gentle.mono ⟨a, b⟩ l).2, p⟩

theorem wall_one : Wall e 0 1 := ⟨⊤, ⊥, Class.top _, Class.bot _, (gentle_const (Class.bot _) le_rfl).2, by simp [exc], by simp; rfl⟩

theorem wall_mul (x : Wall e μ X) (y : Wall e ν Y) : Wall e (μ + ν) (X * Y) := by
  obtain ⟨N, A, n, a, b, p, rfl⟩ := x
  obtain ⟨M, B, m, c, d, q, rfl⟩ := y
  obtain ⟨S, cs, oN, oA⟩ := Site.exists_large ((eventually_on N).and (eventually_on A))
  obtain ⟨T, ct, oM, oB⟩ := Site.exists_large ((eventually_on M).and (eventually_on B))
  obtain ⟨g, o, o'⟩ : ∃ g, On Sᶜ (perm g M) ∧ On Sᶜ (perm g B) :=
    (Site.exists_disjoint ct cs).imp fun g d => ⟨On.compl (On.image oM g) d, On.compl (On.image oB g) d⟩
  have h := (gentle_perm g).2 ⟨c, d⟩
  have eq := sys_mul oN ((Fun.map e.emb).on oA) o ((Fun.map e.emb).on o')
  rw [← Hom.map_sup, (Fun.map e.emb).map_perm, sys_perm] at eq
  exact ⟨_, _, F.S.V.const.inf n (by simpa), Class.sup _ a h.1, b.sup h.2 a h.1 oA o',
    by rw [← Sys.rank_sys, ← eq, Sys.rank_mul]; simpa only [Sys.rank_sys] using mul_pos p q, eq.symm⟩

end

variable (e) in
def Bounds (β : F.S.SystemClass₂) : Prop := ∀ ⦃μ X⦄, Wall e μ X → dot β (F.S.cls X) ≤ μ

theorem bounds_one : Bounds e (1, 0) := by
  rintro μ _ ⟨N, A, n, a, b, p, rfl⟩
  have g := gentle_map (e := e) ⟨a, b⟩
  exact g.2.cls_le (F.S.nef_rulings zero_le_one) g.1 le_top n le_top p

variable (e) in
def Near (μ η : ℝ) (X : Sys (Fun F.k)) : Prop := ∃ N A B, Gentle K.S B μ ∧ dist (N ⊓ Fun.map e.emb B) (N ⊓ A) ≤ η ∧ sys N A = X

variable {X : ℕ → Sys (Fun F.k)} {f : ℕ → ℝ}

theorem rational_of_walls (t : Tendsto f (hyperfilter ℕ) (𝓝 μ)) (w : ∀ᶠ n in hyperfilter ℕ, Wall e (f n) (X n)) :
    F.S.V.family.Rational X ∧ ∀ β, Nef β → Bounds e β → dot β (F.S.proj (F.S.V.family.cls X)) ≤ μ := by
  have u : Tendsto (fun n (_ : Fin 2) => f n) (hyperfilter ℕ) (𝓝 fun _ => μ) := tendsto_pi_nhds.2 fun _ => t
  have h : ∀ᶠ n in hyperfilter ℕ, F.S.Fixed (X n) ∧ (F.S.cls (X n)).1 ≤ fun _ => f n := w.mono fun n w => ⟨(wall_sloped w).2, by
    have b := bounds_one w
    have p := (nef_cls (S := F.S) (X n)).fst_nonneg
    simp only [dot_rulings_left, Pi.one_apply, one_mul] at b
    exact Fin.forall_fin_two.2 ⟨by linarith [p 1], by linarith [p 0]⟩⟩
  refine ⟨(rational_of_fixed u h).1, fun β n b => le_of_forall_gt_imp_ge_of_dense fun v l => ?_⟩
  suffices ∀ γ, Nef γ → dot γ (F.S.proj (F.S.V.family.cls X)) ≤ v + 4 * dist γ β * (v + v) by simpa using this β n
  refine fun γ n => n.induction (isClosed_le (by fun_prop) (by fun_prop)) fun Z z => dot_proj_le_of_fixed u h z ?_
  filter_upwards [w, t.eventually_le_const l, h] with i w l h
  grw [dot_comm, dot_le_of_near (β := β) (nef_cls _) le_rfl, dot_comm, b w, (h.2 0).trans l, (h.2 1).trans l, l]

theorem exists_walls (o : F.S.V.family.Over X) (h : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, Near e (μ + ε) (ε * (X n).rank) (X n)) :
    ∃ (Y : _) (f : _), Tendsto f (hyperfilter ℕ) (𝓝 μ) ∧ (∀ᶠ n in hyperfilter ℕ, Wall e (f n) (Y n)) ∧ F.S.V.family.Covers Y X ∧
      F.S.V.family.cls X = F.S.V.family.cls Y := by
  obtain ⟨k, w, top⟩ := ((slow_of_eventually (l := F.S.V.family.𝒰.toFilter) (.of_forall fun m : ℕ => h (1 / (m + 1)) Nat.one_div_pos_of_nat)).and slow_tendsto).exists
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp top
  obtain ⟨N, w⟩ := w.choice
  obtain ⟨A, w⟩ := w.choice
  obtain ⟨B, w⟩ := w.choice
  let Y n := sys (N n) (Fun.map e.emb (B n))
  have key (ε) (p : 0 < ε) : ∀ᶠ n in F.S.V.family.𝒰, Wall e (μ + 1 / (k n + 1)) (Y n) ∧ Sys.Incl F.S.V.const ε (X n) (Y n) ∧ Sys.Incl F.S.V.const ε (Y n) (X n) := by
    filter_upwards [w, o, t.eventually_le_const (half_pos p), t.eventually_le_const one_half_pos] with n ⟨g, d, eq⟩ o l l'
    rw [← eq] at o d ⊢
    rw [Sys.rank_sys] at d
    obtain ⟨c, -, r⟩ := Sys.over_sys.1 o
    have d₁ := d.trans (mul_le_mul_of_nonneg_right l r.le)
    have d₂ := d.trans (mul_le_mul_of_nonneg_right l' r.le)
    have s : exc (N n) (A n) ≤ 2 * exc (N n) (Fun.map e.emb (B n)) := by
      simp only [excess_eq_rank_sub_rank_inf₂] at d₂ ⊢; linarith [(abs_le.1 ((abs_rk_sub_le ..).trans d₂)).2]
    have i {U V} (h : dist (N n ⊓ U) (N n ⊓ V) ≤ ε * exc (N n) V) : Sys.Incl F.S.V.const ε (sys (N n) U) (sys (N n) V) :=
      ⟨⊤, _, _, _, _, Class.top _, fun h => by simpa using congrArg rk h, (mul_one _).symm, rfl, le_rfl,
        by rw [Sys.rank_sys, excess_eq_zero₂.2 le_sup_left]; exact ⟨h, dist_nonneg.trans h⟩⟩
    exact ⟨⟨_, _, c, g.1, g.2, by linarith, rfl⟩, i (by rw [dist_comm]; nlinarith), i (by nlinarith)⟩
  have u := (t.const_add μ).trans_eq (congrArg _ (add_zero μ))
  have wall := (key 1 one_pos).mono fun _ h => h.1
  have y := (rational_of_walls u wall).1
  have i : F.S.V.family.Incl X Y := fun ε p => (key ε p).mono fun _ h => h.2.1
  have j : F.S.V.family.Incl Y X := fun ε p => (key ε p).mono fun _ h => h.2.2
  exact ⟨Y, _, u, wall, i.covers o y.over, (i.cls_le o y).antisymm (j.cls_le y.over (i.rational o y))⟩

theorem dot_one_proj (x : F.S.V.family.Rational X) : dot (1, 0) (F.S.proj (F.S.V.family.cls X)) = ∑ i, F.S.V.family.deg X i := by
  simp [Varieties.degree_cls x, add_comm]

theorem bounds_of_near (o : F.S.V.family.Over X) (h : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, Near e (μ + ε) (ε * (X n).rank) (X n)) (p : 0 < μ) :
    letI γ := F.S.proj (F.S.V.family.cls X)
    (∀ β, Nef β → Bounds e β → dot β γ ≤ μ) ∧ ∀ Λ ≥ 0, F.S.V.family.hull X Λ ≤ μ * dot (1, 0) γ / 4 := by
  obtain ⟨Y, f, t, w, c, eq⟩ := exists_walls o h
  obtain ⟨y, b⟩ := rational_of_walls t w
  rw [eq, dot_one_proj y]
  have d0 : 0 ≤ ∑ i, F.S.V.family.deg Y i := Finset.sum_nonneg fun _ _ => Varieties.deg_nonneg ..
  generalize deg : ∑ i, F.S.V.family.deg Y i = d at *
  refine ⟨b, fun Λ l => (c.hull_le y.over o l).trans (Degree.le_of_small (fun ε => (μ + 4 * ε) * d / 4) fun ε z => ?_)⟩
  have q : 0 < (μ / 2 + 2 * ε) ^ 2 := by positivity
  obtain ⟨j, big⟩ := pow_unbounded_of_one_lt (Λ / (μ / 2 + 2 * ε) ^ 2) one_lt_two
  have a : Tendsto (fun (a : ℝ) (_ : Fin 2) => a) (𝓝[>] 0) (𝓝[{a | ∀ i, 0 < a i}] 0) :=
    (continuous_pi fun _ => continuous_id).continuousWithinAt.tendsto_nhdsWithin fun _ h _ => h
  have low : F.S.V.family.hull Y Λ ≤ F.S.V.family.hull Y ((μ / 2 + 2 * ε) ^ 2) := by
    refine ge_of_tendsto ((Varieties.tendsto_hullAt y.over q.le).comp a) ?_
    filter_upwards [Ioo_mem_nhdsGT z] with a ⟨a0, a1⟩
    refine (Varieties.hull_mono y.over l ((div_le_iff₀ q).1 big.le)).trans
      ((Varieties.hull_le_hullAt y.over (fun _ => a0) (by positivity)).trans_eq (Varieties.lim_congr _ ?_))
    filter_upwards [w, t.eventually_le_const (lt_add_of_pos_right μ z)] with n w le
    have ⟨s, x⟩ := wall_sloped (wall_mono w le)
    suffices ∀ j : ℕ, wide F.S (Y n) a (2 ^ j * (μ / 2 + 2 * ε) ^ 2) = wide F.S (Y n) a ((μ / 2 + 2 * ε) ^ 2) by
      simpa using mul_left_cancel₀ x.isOver.pos.ne' (this j)
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rwa [pow_succ' 2, mul_assoc, s.wide_two_mul (by positivity) a0]
      exact lt_of_lt_of_le (by gcongr 1; linarith) (le_mul_of_one_le_left q.le (one_le_pow₀ one_le_two))
  have few := Varieties.hull_pow_le y q.le
  rw [Varieties.volume_eq_vol (.cls _), Fintype.card_fin, pow_one] at few
  grw [y.vol_le_sq (μ := d / 2) (by linarith)] at few
  exact low.trans (le_of_sq_le_sq (by linarith) (by positivity))

variable (e) in
theorem exists_box {M : ℝ} (m : 0 < M) (p : 0 < ε) : ∃ X, Wall e (2 * M + ε) X ∧ dist (F.S.cls X) (M • (1, 0)) ≤ ε := by
  obtain ⟨T, b⟩ := K.S.V.family.exists_box (a := fun _ => M) fun _ => m.le
  obtain ⟨N, A, rfl⟩ : ∃ N A : ℕ → _, T = fun n => sys (N n) (A n) := ⟨_, _, funext fun n => (T n).sys_source.symm⟩
  have b' := e.change.toChange.family.box b
  obtain ⟨Y, f, t, w, -, eq⟩ := exists_walls (e := e) (μ := 2 * M) b'.even.over fun ε p =>
    (eventually_gentle b.even m (lt_add_of_pos_right _ p) p).mono fun n ⟨B, g, d⟩ => ⟨_, _, B, g, by
      rwa [show e.change.toChange.family.sys (fun n => sys (N n) (A n)) n = _ from sys_map e (N n) (A n),
        Sys.rank_sys, ← Hom.map_inf, ← Hom.map_inf, Emb.dist_eq, Emb.excess_hom_eq],
      (sys_map e (N n) (A n)).symm⟩
  have y := (rational_of_walls t w).1
  have cls : F.S.proj (F.S.V.family.cls Y) = M • (1, 0) := by
    simp [← eq, b'.cls_eq, funext_iff]
  have c : F.S.V.family.Converges Y := y.converges_of_le (f := f) (by rw [← dot_one_proj y, cls]; simpa [two_mul] using t) <|
    w.mono fun n w => ⟨(wall_sloped w).2, by simpa [(wall_sloped w).2.cls_fst, add_comm] using bounds_one w⟩
  have fst := tendsto_fst_proj c
  rw [cls] at fst
  have snd : Tendsto (fun n => ‖(F.S.cls (Y n)).2‖ ^ 2) (hyperfilter ℕ) (𝓝 0) := by
    convert ((tendsto_pi_nhds.1 fst 0).mul (tendsto_pi_nhds.1 fst 1)).sub c.tendsto_vol using 2 with n
    · have h := dot_self (F.S.cls (Y n))
      rw [dot_cls, ← Varieties.dot_apply] at h
      change _ = _ - F.S.V.family.vol (F.S.V.family.cls fun _ => Y n) / _
      simp [Varieties.vol_eq_dot, h]
    · simp [← eq, b'.cls_cube.2, sq]
  have lim : Tendsto (fun n => F.S.cls (Y n)) (hyperfilter ℕ) (𝓝 (M • (1, 0))) :=
    fst.prodMk_nhds (by simpa [← tendsto_zero_iff_norm_tendsto_zero] using! snd.sqrt)
  obtain ⟨n, w, l, d⟩ := (w.and ((t.eventually_le_const (lt_add_of_pos_right _ p)).and (Metric.tendsto_nhds.1 lim ε p))).exists
  exact ⟨_, wall_mono w l, d.le⟩

end SteinbergRankThree.Descent.Walls.Twist

import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Semicontinuity
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.ProductRelations

noncomputable section

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω]

theorem Maass.Sys.Twist.mul {Z X Q Z' X' Q' : Sys Ω} {δ : ℝ} (h : Z.Twist X Q δ) (h' : Z'.Twist X' Q' δ) :
    (Z * Z').Twist (X * X') (Q * Q') (δ * (2 + δ)) := by
  obtain ⟨R, M, K, N, A, B, n, a, m, k, rfl, rfl, rfl, l, d⟩ := h
  obtain ⟨U, c, u⟩ := exists_on_family ![M, K, N, A, B]
  obtain ⟨R', M', K', N', A', B', ⟨m₁, k₁, n₁, a₁, b₁⟩, n', a', m', k', rfl, rfl, rfl, l', d'⟩ : ∃ (R : Set Site) (M K N A B : Ω.Sub Unit),
      (On Uᶜ M ∧ On Uᶜ K ∧ On Uᶜ N ∧ On Uᶜ A ∧ On Uᶜ B) ∧ On R N ∧ On R A ∧ On Rᶜ M ∧ On Rᶜ K ∧ sys M K = Z' ∧ sys N A = X' ∧ sys (M ⊓ N) B = Q' ∧
      M ⊓ N ⊓ K ≤ B ∧ dist (M ⊓ N ⊓ B) (M ⊓ N ⊓ (K ⊔ A)) ≤ δ * (Z'.rank * X'.rank) := by
    obtain ⟨R, M, K, N, A, B, n, a, m, k, rfl, rfl, rfl, l, d⟩ := h'
    obtain ⟨V, e, o⟩ := exists_on_family ![M, K, N, A, B]
    obtain ⟨g, j⟩ := Site.exists_disjoint e c
    have o (i) := On.compl (On.image (o i) g) j
    refine ⟨g '' R, perm g M, perm g K, perm g N, perm g A, perm g B, ⟨o 0, o 1, o 2, o 3, o 4⟩, ?_⟩
    simp only [← g.image_compl, on_image_perm, ← Hom.map_inf, ← Hom.map_sup, sys_perm, true_and]
    exact ⟨n, a, m, k, by simpa [-Hom.map_inf] using l, by simpa [-Hom.map_inf, -Hom.map_sup] using d⟩
  obtain ⟨m₀, k₀, n₀, a₀, b₀⟩ : On U M ∧ On U K ∧ On U N ∧ On U A ∧ On U B := ⟨u 0, u 1, u 2, u 3, u 4⟩
  clear u
  have e₀ := Class.inf _ m₀ n₀
  have e₁ := Class.inf _ m₁ n₁
  refine ⟨R ∩ U ∪ R' ∩ Uᶜ, M ⊓ M', K ⊔ K', N ⊓ N', A ⊔ A', B ⊔ B', by sites, by sites, by sites, by sites, (sys_mul m₀ k₀ m₁ k₁).symm,
    (sys_mul n₀ a₀ n₁ a₁).symm, ?_⟩
  rw [inf_inf_inf_comm M M', sup_sup_sup_comm K K']
  refine ⟨(sys_mul e₀ b₀ e₁ b₁).symm, (kernel_inf_sup e₀ k₀ e₁ k₁).trans_le (sup_le_sup (inf_le_left.trans l) (inf_le_right.trans l')),
    (dist_triangle _ (M ⊓ N ⊓ (M' ⊓ N') ⊓ (K ⊔ A ⊔ B')) _).trans ?_⟩
  have s := dist_kernel_inf_sup e₁ b₁ (Class.sup _ k₁ a₁) ((compl_compl U).symm ▸ e₀) ((compl_compl U).symm ▸ Class.sup _ k₀ a₀)
  simp only [inf_comm (M' ⊓ N') (M ⊓ N), sup_comm _ (K ⊔ A)] at s
  rw [dist_kernel_inf_sup e₀ b₀ (Class.sup _ k₀ a₀) e₁ b₁, s]
  rw [Sys.rank_mul, Sys.rank_mul, mul_mul_mul_comm (sys M K).rank]
  simp only [Sys.rank_sys, ← excess_inf_sup_of_on_compl₂ m k ((compl_compl R).symm ▸ n) ((compl_compl R).symm ▸ a),
    ← excess_inf_sup_of_on_compl₂ m' k' ((compl_compl R').symm ▸ n') ((compl_compl R').symm ▸ a')] at d d' ⊢
  have r : exc (M' ⊓ N') B' ≤ (1 + δ) * exc (M' ⊓ N') (K' ⊔ A') := by
    linarith [excess_le_add_inf₂ (M' ⊓ N') B' (K' ⊔ A'), dist_inf_eq (M' ⊓ N') B' (K' ⊔ A'), exc_nonneg (M' ⊓ N' ⊓ B') (K' ⊔ A')]
  linarith [mul_le_mul d r (exc_nonneg ..) (dist_nonneg.trans d), mul_le_mul_of_nonneg_right d' (exc_nonneg (M ⊓ N) (K ⊔ A))]

namespace SteinbergRankThree.Surface.Var
open Hodge

variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {X Y : Sys Ω} {N A B : Ω.Sub Unit} {T : Frame Ω G P} {d d' δ : ℝ}

theorem DegLe.exists_relations (x : v.DegLe (sys N A) d) (l : A ≤ N) (z : A ≠ ⊥) (p : 0 < δ) : ∃ W, ∀ T ∈ v.frames, W ≤ T.width →
    On T.sitesᶜ N → On T.sitesᶜ A → ∀ᶠ α : Profile G in thin G, ∃ C, v.const C ∧ (∀ R, On R N → On R A → On (T.sites ∪ R) C) ∧ C ≤ T.space ⊓ N ∧
      0 < exc C (T.K v.pt α) ∧ dist (C ⊔ T.K v.pt α) (T.mark v.pt α A) ≤ δ * (T.unit * α.area) ∧
        exc C (T.K v.pt α) * (T.width - v.rad α T.width (sys C (T.K v.pt α))) ≤ (d * exc N A + δ) * (T.unit * α.area) := by
  obtain ⟨ε, e, s⟩ := exists_between (lt_min p ((rk_nonneg A).lt_of_ne' (by simpa)))
  obtain ⟨D, pos, W, h⟩ := relations_of_wide x.over d e
  obtain ⟨W', w⟩ := x.wide (div_pos e four_pos) pos
  refine ⟨max W W', fun T m big n a => ?_⟩
  filter_upwards [h T m (le_of_max_le_left big) N A n a rfl, w T m (le_of_max_le_right big), eventually_tower_fits m] with α h w f
  obtain ⟨C, c, o, le, near, rad⟩ := h w
  have u := mul_pos T.unit_pos (Divisor.area_pos.2 f.ne_zero)
  have s₁ := mul_lt_mul_of_pos_right (lt_min_iff.1 s).1 u
  have s₂ := mul_lt_mul_of_pos_right (lt_min_iff.1 s).2 u
  rw [excess_of_ge₂ l] at near
  refine ⟨C, c, o, le, by linarith [exc_nonneg C (T.K v.pt α ⊔ A)], ?_, by linarith⟩
  have one (K : Ω.Sub Unit) : K.pow Unit = K := by ext; simp
  rw [dist_eq_two_mul_excess, S.rk_mark f.fits _ a, T.excess_mark_right _ _ (by rw [one]; exact sup_le (le.trans inf_le_left) (T.K_le ..)), one, sup_comm A]
  linarith [excess_sup_le₂ C (T.K v.pt α) (T.K v.pt α ⊔ A), excess_eq_zero₂.2 (le_sup_left (a := T.K v.pt α) (b := A)),
    show exc C (T.K v.pt α) = rk (C ⊔ T.K v.pt α) - rk (T.K v.pt α) from rfl]

variable [v.Pointed]

theorem eventually_rank_mul_rad_le (y : v.variety.Finite Y) (m : T ∈ v.frames) (p : 0 < δ) : ∀ᶠ α : Profile G in thin G, ∀ Z : Sys Ω,
    Z.IsSub v.const (v.pad T α * Y) → Z.rank * v.rad α T.width Z ≤ Z.rank * (v.H ⬝ v.variety.cls Z) + δ * (T.unit * α.area) := by
  have b := T.width_pos
  obtain ⟨ε, e, s⟩ := exists_pos_mul_lt p (1 + T.width)
  filter_upwards [eventually_rad_le_stableRadius y.over m b e, eventually_tower_fits m] with α h f Z z
  have ar := Divisor.area_pos.2 f.ne_zero
  have u := mul_pos T.unit_pos ar
  obtain o | o := Z.rank_nonneg.eq_or_lt
  · simpa [← o] using (mul_pos p u).le
  have r : (v.pad T α * Y).rank ≤ T.unit * α.area := by
    rw [Sys.rank_mul, v.rank_pad f.fits]; exact mul_le_of_le_one_right u.le (Y.rank_le_size.trans Y.size_le_one)
  have fin := (f.finite.mul y).of_isSub z o
  have s := mul_lt_mul_of_pos_right s u
  obtain l | l := le_total (ε * (v.pad T α * Y).rank) Z.rank
  · linarith [mul_le_mul_of_nonneg_left ((h Z z l).trans (add_le_add (stableRadius_le_dot fin (by positivity)) le_rfl)) o.le,
      mul_le_mul_of_nonneg_left (z.rank_le.trans r) e.le, mul_pos (mul_pos b e) u]
  · linarith [mul_le_mul_of_nonneg_left (show v.rad α T.width Z ≤ _ from fin.over.rad_le (one_div_pos.2 ar) b.le) o.le, mul_pos e u,
      mul_le_mul_of_nonneg_left (l.trans (mul_le_mul_of_nonneg_left r e.le)) b.le, mul_nonneg o.le (v.tower.nef_H.dot_nonneg (Variety.nef_cls Z))]

theorem near_of_wide (x : X.Over v.const v.field) (h : ∀ δ > 0, ∀ D > 0, ∀ W, ∃ T ∈ v.frames, W ≤ T.width ∧ ∃ᶠ α : Profile G in thin G,
    α.area * (v.pad T α * X).hull v.const ((T.width + D) ^ 2 / α.area) ≤ T.width ^ 2 + 2 * T.width * (d + δ)) : v.Near X d := by
  refine ⟨X.size / X.rank, fun δ p => ?_⟩
  obtain ⟨ε, e, s⟩ := exists_pos_mul_lt (lt_min (mul_pos p x.pos) x.pos) (3 + |d + δ|)
  obtain ⟨D, pos, W, rel⟩ := relations_of_wide x d e
  obtain ⟨T, m, w, h⟩ := h _ (div_pos e four_pos) D pos W
  obtain ⟨N, A, R, -, j, n, a, rfl⟩ := X.exists_off T.countable
  rw [lt_min_iff, Sys.rank_sys] at s
  have ⟨kn, _, q⟩ := Sys.over_sys.1 x
  have y : (sys N ⊥).Over v.const v.const := Sys.over_const kn (by simpa using (q.trans_le (excess_le_rk₂ N A)).ne')
  refine ⟨T.width, fun η t => ?_⟩
  obtain ⟨α, h, rel, f, flat, rad⟩ := (h.and_eventually <| (rel T m w N A (On.compl n j) (On.compl a j) rfl).and <| (eventually_tower_fits m).and <|
    (eventually_flat_pad (v := v) T.width_pos (lt_min t e)).and <| eventually_rank_mul_rad_le (.const y) m e).exists
  obtain ⟨C, c, -, l, near, wide⟩ := rel h
  have flat := flat T m rfl
  have u := mul_pos T.unit_pos (Divisor.area_pos.2 f.ne_zero)
  have all := (flat.mono (min_le_right ..)).mul (.const y)
  have r {B} (o : On R B) : exc (T.space ⊓ N) (T.K v.pt α ⊔ B) = T.unit * α.area * exc N B := by
    rw [excess_inf_sup_of_on_compl₂ T.on_space (T.on_K ..) (On.compl n j) (On.compl o j), S.exc_K f.fits]
  have r₀ := r (Class.bot _)
  have r₁ := r a
  have rank := v.rank_pad f.fits
  rw [sup_bot_eq, excess_bot₂] at r₀
  rw [pad_mul_sys_off (On.compl n j) (Class.bot _), sup_bot_eq] at rad all
  have rad := rad _ (Sys.isSub_sys c l _)
  have chain := v.tower.nef_H.dot_le (Variety.chern_add_le all.finite c l)
  simp only [Variety.chern, dot_add, dot_smul, Sys.rank_sys] at chain rad
  clear r rel h
  generalize T.unit * α.area = U at *
  have quot := exc_sup_eq_sub_of_le l (T.K v.pt α)
  have dist : dist (T.space ⊓ N ⊓ (T.K v.pt α ⊔ C)) (T.space ⊓ N ⊓ (T.K v.pt α ⊔ A)) ≤ ε * U := by
    rw [dist_eq_two_mul_excess, Hulls.excess_inf_right_of_le₂ inf_le_left]
    linarith [excess_eq_rank_sub_rank_inf₂ (T.space ⊓ N) (T.K v.pt α ⊔ C), excess_eq_rank_sub_rank_inf₂ (T.space ⊓ N) (T.K v.pt α ⊔ A), excess_eq_zero₂.2 (le_sup_left (a := T.K v.pt α) (b := A)),
      (excess_mono₃ (inf_le_right (a := T.space ⊓ N)) le_rfl).trans (excess_sup_le₂ (T.K v.pt α) C (T.K v.pt α ⊔ A))]
  have close : |U * exc N A - exc (T.space ⊓ N) (T.K v.pt α ⊔ C)| ≤ ε * U := by
    rw [← r₁, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sub_sub_sub_cancel_left]; exact (abs_rk_sub_le ..).trans dist
  have s₁ := mul_lt_mul_of_pos_right s.1 u
  have s₂ := mul_lt_mul_of_pos_right s.2 u
  have eu := mul_pos e u
  have ab := mul_nonneg (abs_nonneg (d + δ)) eu.le
  have pos : 0 < exc (T.space ⊓ N) (T.K v.pt α ⊔ C) := by linarith [le_of_abs_le close]
  refine ⟨_, _, _, flat.mono (min_le_left ..), x, (div_mul_cancel₀ _ x.pos.ne').ge, (Sys.Covers.refl _ _).mono p.le,
    ⟨R, T.space, T.K v.pt α, N, A, _, n, a, On.compl T.on_space j.symm, On.compl (T.on_K ..) j.symm, rfl, rfl, rfl, inf_le_right.trans le_sup_left,
      dist.trans (by rw [rank, Sys.rank_sys]; linarith)⟩, all.finite.quot c l pos, le_of_mul_le_mul_left ?_ pos⟩
  have := le_of_abs_le ((abs_mul (d + δ) _).trans_le (mul_le_mul_of_nonneg_left close (abs_nonneg _)))
  linarith [mul_le_mul_of_nonneg_left all.dot_le (exc_nonneg (T.space ⊓ N) (T.K v.pt α)), congr($quot * T.width), congr($r₀ * ε),
    mul_le_mul_of_nonneg_left (rk_le_one N) eu.le]

theorem degLe_of_wide (x : X.Over v.const v.field) (h : ∀ δ > 0, ∀ D > 0, ∀ W, ∃ T ∈ v.frames, W ≤ T.width ∧ ∃ᶠ α : Profile G in thin G,
    α.area * (v.pad T α * X).hull v.const ((T.width + D) ^ 2 / α.area) ≤ T.width ^ 2 + 2 * T.width * (d + δ)) : v.DegLe X d :=
  degLe_of_near x (near_of_wide x h)

theorem Near.mul (h : v.Near X d) (h' : v.Near Y d') (x : X.Over v.const v.field) : v.Near (X * Y) (d + d') := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨C * C', fun δ p => ?_⟩
  obtain ⟨ε, e, s⟩ := exists_pos_mul_lt (lt_min p one_pos) 3
  rw [lt_min_iff] at s
  obtain ⟨b, h⟩ := h ε e
  obtain ⟨b', h'⟩ := h' ε e
  refine ⟨b + b', fun η t => ?_⟩
  obtain ⟨Z, X₁, Q, z, o, l, c, w, q, deg⟩ := h _ (half_pos t)
  obtain ⟨Z', Y₁, Q', z', o', l', c', w', q', deg'⟩ := h' _ (half_pos t)
  obtain ⟨R, M, K, N, A, B, n, a, m, k, e₁, e₂, e₃, le, near⟩ := w.mul w'
  refine ⟨_, _, _, add_halves η ▸ z.mul z', o.mul o', ?_, (c.mul c' o' x).mono (by linarith), ⟨R, M, K, N, A, B, n, a, m, k, e₁, e₂, e₃, le,
    near.trans (mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)))⟩, q.mul q', ?_⟩
  · rw [Sys.size_mul, Sys.rank_mul, mul_mul_mul_comm]
    exact mul_le_mul l l' (o'.pos.le.trans Y₁.rank_le_size) (o.pos.le.trans (X₁.rank_le_size.trans l))
  · rw [Variety.cls_mul q q', dot_add]; linarith

namespace DegLe

theorem near (x : v.DegLe X d) : v.Near X d := near_of_wide x.over fun _ p _ z W => by
  obtain ⟨W', h⟩ := x.wide p z
  obtain ⟨T, m, w⟩ := v.exists_frame (w := max (max W W') 1) (by positivity)
  exact ⟨T, m, by simp [w], (h T m (by simp [w])).frequently⟩

theorem stableRadius_le (x : v.DegLe X d) {r : ℝ} (p : 0 < r) : v.stableRadius X r ≤ d := x.near.stableRadius_le x.over p

theorem nonneg (x : v.DegLe X d) : 0 ≤ d := (stableRadius_nonneg x.over zero_le_one).trans (x.stableRadius_le one_pos)

theorem const (x : X.Over v.const v.const) : v.DegLe X 0 := by
  simpa [Variety.cls_const (V := v.variety) x] using v.bogomolov (.const x)

theorem one : v.DegLe 1 0 := const .one

theorem mul (x : v.DegLe X d) (y : v.DegLe Y d') : v.DegLe (X * Y) (d + d') := degLe_of_near (x.over.mul y.over) (x.near.mul y.near x.over)

theorem pow (x : v.DegLe X d) (m : ℕ) : v.DegLe (X ^ m) (m * d) := by
  induction m with
  | zero => simpa using one
  | succ n i => simpa [pow_succ, add_mul] using i.mul x

theorem volume_le (x : v.DegLe X d) (f : v.variety.Finite X) : v.variety.cls X ⬝ v.variety.cls X ≤ d ^ 2 := by
  obtain ⟨r, n, e⟩ : ∃ r ≥ 0, v.variety.cls X ⬝ v.variety.cls X = r ^ 2 := ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt (Variety.cls_dot_nonneg ..)).symm⟩
  have vol := Variety.hasVolume f
  rw [e] at vol ⊢
  refine pow_le_pow_left₀ n (not_lt.1 fun l => ?_) 2
  have p := x.nonneg.trans_lt l
  obtain ⟨ε, e, s⟩ := exists_pos_mul_lt (mul_pos p (sub_pos.2 l)) (1 + 2 * r)
  obtain ⟨η, h, t, lt⟩ := ((vol _ (sq_nonneg r) ε e).and (Ioo_mem_nhdsGT e)).exists
  obtain ⟨m, h, z⟩ := (h.and (eventually_gt_atTop 0)).exists
  have z : (0 : ℝ) < m := by exact_mod_cast z
  obtain ⟨T, mem, w⟩ := v.exists_frame (mul_pos t z)
  have h := v.tower.eventually_pads.1 h T mem w
  rw [Level.thin_bot] at h
  obtain ⟨α, h, rad, fit⟩ := (h.and ((((x.pow m).rad_le mem (mul_pos z p) (mul_pos z e))).and (eventually_tower_fits mem))).exists
  have κ := one_div_pos.2 (Divisor.area_pos.2 fit.ne_zero)
  have c := ((fit.over.mul (x.over.pow m)).hull_le_mul_rad κ (mul_pos z p).le).trans (mul_le_mul_of_nonneg_left rad (mul_pos z p).le)
  have h := (abs_le.1 h).1
  simp only [min_self, le_sub_iff_add_le, ← div_div, le_div_iff₀ (pow_pos z 2), mul_assoc, ← mul_pow, Stage.variety_const] at h
  rw [w] at c
  linarith [mul_lt_mul_of_pos_left s (pow_pos z 2), mul_lt_mul_of_pos_left lt (mul_pos p (pow_pos z 2))]

theorem dot_le (x : v.DegLe X d) : v.H ⬝ v.variety.cls X ≤ d := by
  by_cases f : v.variety.Finite X
  swap; · simpa [Variety.cls_of_not f] using x.nonneg
  refine v.tower.degree_le_of_volume fun t p => ?_
  obtain ⟨T, m, rfl⟩ := v.exists_frame p
  have c : IsClosed {a | (v.variety.cls X + a) ⬝ (v.variety.cls X + a) ≤ (d + v.H ⬝ a) ^ 2} := isClosed_le (by fun_prop) (by fun_prop)
  refine le_trans (c.mem_of_tendsto (v.tower.tendsto_pad m) ((v.tower.thin_fits m).mono fun α h => ?_)) (by simp)
  exact (Variety.cls_mul f h.finite ▸ (x.mul (v.bogomolov h.finite)).volume_le (f.mul h.finite) :)

end DegLe
end SteinbergRankThree.Surface.Var

import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.HammingPowers
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Local.Basic

noncomputable section
namespace RankTwoForms.SubsystemClass.Blocks
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X Y : SubsystemClass (Fun k)} {ξ η : S.SystemClass₂} {β β' γ δ t : ℝ}

def bulk (ξ : S.SystemClass₂) : ℝ := ξ.1 0 + ξ.1 1 + dot ξ ξ

theorem norm_le_of_bulk (a : Nef ξ) (b : Nef η) (l : ξ ≼ η) (d : δ ∈ Set.Ioo 0 1) (h : bulk η ≤ bulk ξ + δ ^ 2) : ‖η - ξ‖ ≤ δ := by
  obtain ⟨d0, d1⟩ := d
  have e := dot_self (η - ξ)
  simp only [dot_sub_left, dot_sub_right, dot_comm η ξ, Prod.fst_sub, Pi.sub_apply, bulk] at e h
  have := (l.dot a).trans (dot_comm η ξ ▸ l.dot b); have := dot_comm η ξ ▸ l.dot b; have := l.fst 0; have := l.fst 1
  have : δ ^ 2 ≤ δ := by nlinarith
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg d0.le).2 (Fin.forall_fin_two.2 ?_), le_of_sq_le_sq ?_ d0.le⟩
  · simp only [Prod.fst_sub, Pi.sub_apply, Real.norm_eq_abs, abs_le]; (repeat' constructor) <;> linarith
  · linarith [mul_le_of_le_one_right (sub_nonneg.2 (l.fst 0)) (show η.1 1 - ξ.1 1 ≤ 1 by linarith)]

theorem cauchySeq_of_le {x : ℕ → S.SystemClass₂} (a : ∀ n, Nef (x n)) (b : Nef η) (l : ∀ n, x n ≼ η)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ m in atTop, ∀ᶠ n in atTop, t • x m ≼ x n) : CauchySeq x := by
  have lo (n) : ‖x n‖ ≤ bulk (x n) := (a n).norm_le.trans (le_add_of_nonneg_right ((a n).dot_nonneg (a n)))
  have hi (n) : bulk (x n) ≤ bulk η := add_le_add (add_le_add ((l n).fst 0) ((l n).fst 1)) (((l n).dot (a n)).trans (dot_comm η _ ▸ (l n).dot b))
  refine Metric.cauchySeq_iff.2 fun ε e => ?_
  obtain ⟨δ, d0, d⟩ := exists_between (lt_min one_pos (show 0 < ε / 4 by positivity))
  rw [lt_min_iff] at d
  obtain ⟨t, ⟨t0, t1⟩, s⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT (one_pos (α := ℝ))) (nhdsWithin_le_nhds <|
    ContinuousAt.eventually_lt (f := fun t => (1 - t) * bulk η) (g := fun _ => δ ^ 2 / 4) (by fun_prop) (by fun_prop) (by simp; positivity))).exists
  have p : 0 < δ ^ 2 / 4 := by positivity
  obtain ⟨m, u, h⟩ := ((frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop fun n => (norm_nonneg _).trans (lo n)) (sub_lt_self _ p)).and_eventually (h t ⟨t0, t1⟩)).exists
  have : ∀ᶠ n in atTop, dist (x n) (t • x m) ≤ δ := by
    filter_upwards [h, eventually_lt_of_limsup_lt (lt_add_of_pos_right _ p) (isBoundedUnder_of (f := atTop) ⟨_, hi⟩)] with n h v
    rw [dist_eq_norm]
    refine norm_le_of_bulk ((a m).smul t0.le) (a n) h ⟨d0, d.1⟩ ?_
    have : bulk (x m) - 2 * ((1 - t) * bulk (x m)) ≤ bulk (t • x m) := by
      simp only [bulk, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, dot_smul_left, dot_smul_right]
      nlinarith [(a m).fst_nonneg 0, (a m).fst_nonneg 1, mul_nonneg (sq_nonneg (1 - t)) ((a m).dot_nonneg (a m))]
    nlinarith [hi m]
  obtain ⟨N, h⟩ := eventually_atTop.1 this
  exact ⟨N, fun i p j q => by linarith [h i p, h j q, dist_triangle_right (x i) (x j) (t • x m)]⟩

theorem le_of_tendsto {f g : ℕ → S.SystemClass₂} (a : Tendsto f atTop (𝓝 ξ)) (b : Tendsto g atTop (𝓝 η)) (h : ∀ᶠ n in atTop, f n ≼ g n) : ξ ≼ η :=
  ⟨fun i => le_of_tendsto_of_tendsto (tendsto_pi_nhds.1 a.fst_nhds i) (tendsto_pi_nhds.1 b.fst_nhds i) (h.mono fun _ h => h.fst i),
    fun n => le_of_tendsto_of_tendsto (tendsto_const_nhds.dot a) (tendsto_const_nhds.dot b) (h.mono fun _ h => h.dot n)⟩

theorem smul_le_smul (a : 0 ≼ ξ) (l : δ ≤ t) : δ • ξ ≼ t • ξ := (a.smul (sub_nonneg.2 l)).congr (by module)

theorem fixed_of_le (x : X.Over S.V.const S.V.field) (y : S.FixedSub Y) (l : X ≤ Y) : S.FixedSub X := ⟨x, whole_eq_of_le l ▸ y.whole⟩

theorem fixed_sub (x : S.FixedSub X) (p : 0 < X.share) : S.Fixed X.sub := x.whole.sub ⟨_, _, _, x.1.part, x.1.le, rfl, rfl⟩ (over_sub x.1 p).pos

theorem cls_mono (x : X.Over S.V.const S.V.field) (y : S.FixedSub Y) (l : X ≤ Y) : X.share • S.cls X.sub ≼ Y.share • S.cls Y.sub :=
  (div_anti (fixed_of_le x y l) y l).congr (by simp [Surf.div, whole_eq_of_le l])

variable (S X β) in
def mean (n : ℕ) : S.SystemClass₂ := (n : ℝ)⁻¹ • (term X β n).share • S.cls (term X β n).sub

variable (S X β) in
def limit : S.SystemClass₂ := limUnder atTop (mean S X β)

theorem nef_mean (n) : Nef (mean S X β n) := ((nef_cls _).smul (share_nonneg _)).smul (by positivity)

variable (x : S.FixedSub X)
include x

theorem div_term {n : ℕ} (p : 0 < n) : (n : ℝ)⁻¹ • S.div (term X β n) = S.cls X.whole - mean S X β n := by
  simp [Surf.div, mean, smul_sub, cls_pow x.whole, p.ne']

theorem mean_le (n) : mean S X β n ≼ S.cls X.whole := by
  obtain rfl | p := n.eq_zero_or_pos
  · simpa [mean] using (nef_cls (S := S) X.whole).nonneg
  · exact ((Surf.div_nonneg (x.hamming n ⌈β * n⌉₊)).smul (t := (n : ℝ)⁻¹) (by positivity)).congr (by simp [div_term x p])

theorem limit_zero : limit S X 0 = S.cls X.whole := Tendsto.limUnder_eq <| tendsto_nhds_of_eventually_eq <| (eventually_ne_atTop 0).mono fun n p => by
  simp [mean, term, x.1.share_hamming, sub_hamming_zero, cls_pow x.whole, p]

variable (z : 0 ≤ β) (l : β < X.share)
include z l

theorem tendsto_mean : Tendsto (mean S X β) atTop (𝓝 (limit S X β)) := by
  refine (cauchySeq_of_le nef_mean (nef_cls _) (mean_le x) fun t ⟨t0, t1⟩ => ?_).tendsto_limUnder
  obtain ⟨γ, g, g1⟩ := exists_between t1
  have g0 := t0.trans g
  obtain ⟨p, i, p1⟩ := exists_between ((div_lt_one g0).2 g)
  filter_upwards [eventually_covers x.1 z l S.rich ⟨g0, g1⟩, eventually_gt_atTop 0] with m ⟨σ, h⟩ m0
  filter_upwards [h p p1, ((tendsto_floor (a := γ / m) (by positivity)).const_mul p).eventually_const_le (u := t / m) (by field_simp at i ⊢; linarith)]
    with n ⟨Y, l, y, s, c⟩ j
  have := cls_covers (fixed_sub (fixed_of_le y (x.hamming ..) l) ((div_pos t0 g0).trans (i.trans s))) c
  refine .trans ?_ (((this.smul Y.share_nonneg).trans (cls_mono y (x.hamming ..) l)).smul (by positivity))
  simp only [mean, cls_pow (fixed_sub (x.hamming ..) σ), smul_smul]
  refine smul_le_smul (nef_cls _).nonneg ?_
  grw [(x.1.hamming ..).share_le_one, ← s]
  convert j using 1 <;> ring

theorem nef_limit : Nef (limit S X β) := .of_tendsto (tendsto_mean x z l) (.of_forall nef_mean)

theorem limit_le : limit S X β ≼ S.cls X.whole := le_of_tendsto (tendsto_mean x z l) tendsto_const_nhds (.of_forall (mean_le x))

theorem tendsto_div : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • S.div (term X β n)) atTop (𝓝 (S.cls X.whole - limit S X β)) :=
  ((tendsto_mean x z l).const_sub _).congr' ((eventually_gt_atTop 0).mono fun _ p => (div_term x p).symm)

theorem tendsto_cls : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • S.cls (term X β n).sub) atTop (𝓝 (limit S X β)) := by
  have s := tendsto_share_term x.1 z l
  refine Tendsto.congr' ((s.eventually_ne one_ne_zero).mono fun n p => ?_) (by simpa using (s.inv₀ one_ne_zero).smul (tendsto_mean x z l))
  simp only [mean, smul_smul]; congr 1; field_simp

theorem limit_concave (z' : 0 ≤ β') (i : β' < β) (j : β < γ) (l' : γ < X.share) :
    ((γ - β) / (γ - β')) • limit S X β' + (1 - (γ - β) / (γ - β')) • limit S X γ ≼ limit S X β := by
  have d : 0 < γ - β' := by linarith
  have e := div_mul_cancel₀ (γ - β) d.ne'
  have t0 := div_pos (sub_pos.2 j) d
  generalize (γ - β) / (γ - β') = t at *
  have t1 : t < 1 := by nlinarith
  have fits (n : ℕ) : ⌊t * n⌋₊ ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left n.cast_nonneg t1.le)
  have a := tendsto_floor t0.le
  have b : Tendsto (fun n : ℕ => (↑(n - ⌊t * n⌋₊) / n : ℝ)) atTop (𝓝 (1 - t)) := by simpa [fits, sub_div] using tendsto_self.sub a
  have a' := tendsto_top t0 a; have b' := tendsto_top (sub_pos.2 t1) b
  have := (((tendsto_share_term x.1 z' (i.trans l)).comp a').mul ((tendsto_share_term x.1 (z.trans j.le) l').comp b')).smul
    ((a.smul ((tendsto_cls x z' (i.trans l)).comp a')).add (b.smul ((tendsto_cls x (z.trans j.le) l').comp b')))
  rw [mul_one, one_smul] at this
  refine le_of_tendsto this (tendsto_mean x z l) ?_
  filter_upwards [a'.eventually ((eventually_ne_atTop 0).and ((tendsto_share_term x.1 z' (i.trans l)).eventually_const_lt one_pos)),
    b'.eventually ((eventually_ne_atTop 0).and ((tendsto_share_term x.1 (z.trans j.le) l').eventually_const_lt one_pos))] with n ⟨p, p'⟩ ⟨q, q'⟩
  have : term X β' ⌊t * n⌋₊ * term X γ (n - ⌊t * n⌋₊) ≤ term X β n := by
    grw [hamming_mul_le, Nat.add_sub_cancel' (fits n)]
    refine hamming_anti _ _ (Nat.ceil_le.2 ?_)
    grw [Nat.cast_add, ← Nat.le_ceil, ← Nat.le_ceil, Nat.cast_sub (fits n)]
    linear_combination (γ - β') * Nat.floor_le (a := t * n) (by positivity) + n * e
  refine .trans (.of_eq ?_) ((cls_mono ((x.1.hamming ..).mul (x.1.hamming ..)) (x.hamming ..) this).smul (by positivity))
  simp only [Function.comp, share_mul, sub_mul, cls_mul (fixed_sub (x.hamming ..) p') (fixed_sub (x.hamming ..) q'), term]
  generalize n - _ = u at *; generalize ⌊t * n⌋₊ = v at *; generalize X.hamming u _ = U, X.hamming v _ = V
  match_scalars <;> field_simp

end RankTwoForms.SubsystemClass.Blocks

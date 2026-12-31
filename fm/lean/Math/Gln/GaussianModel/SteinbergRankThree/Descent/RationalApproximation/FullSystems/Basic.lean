import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Defs
import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.FullSystems.Main

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y Z V K : ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ} {α β : 𝓕.Cl} {v σ Λ p s w : ℝ} {i : Fin 2}

theorem full_of_hull (x : 𝓕.Rational X) (p : 0 < v) (le : 𝓕.vol (𝓕.cls X) ≤ v) (h : v ≤ 𝓕.hull X v) :
    Full 𝓕 X ∧ 𝓕.vol (𝓕.cls X) = v := by
  have e := (price_hull_le_parameter₂ x.over p.le).antisymm h
  obtain rfl : 𝓕.vol (𝓕.cls X) = v := le.antisymm (by simpa [e, volume_eq_vol (.cls X), sq, p] using hull_pow_le x p.le)
  refine ⟨⟨x, p, fun {Λ} l => ?_⟩, rfl⟩
  obtain k | k := le_total (𝓕.vol (𝓕.cls X)) Λ
  · rw [min_eq_left k]
    exact le_antisymm (by simpa [volume_eq_vol (.cls X)] using hull_sub_le x p k e) (h.trans (hull_mono x.over p.le k))
  · have := hullOver_le_add (s := .univ) x.over l k
    rw [hullOver_univ x.over l, hullOver_univ x.over p.le] at this
    linarith [min_eq_right k, price_hull_le_parameter₂ x.over l]

theorem Full.hull_vol (x : Full 𝓕 X) : 𝓕.hullOver .univ X (𝓕.vol (𝓕.cls X)) = 𝓕.vol (𝓕.cls X) := by
  rw [hullOver_univ x.rational.over x.pos.le, x.hull x.pos.le, min_self]

theorem Full.congr (x : Full 𝓕 X) (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : Full 𝓕 Y :=
  have y := x.rational.congr e
  ⟨y, cls_congr e ▸ x.pos, fun l => by rw [← cls_congr e, ← x.hull l, ← hullOver_univ y.over l, ← hullOver_congr e, hullOver_univ x.rational.over l]⟩

theorem Full.price_two_term_hullOver_le_dot (x : 𝓕.Rational X) (n : Nef α) (e : 𝓕.vol α = s ^ 2) (p0 : 0 < p) (l : p ≤ s) :
    2 * s * (s / (p * (s + p)) * 𝓕.hullOver .univ X (p ^ 2) + 1 / (s + p) * 𝓕.hullOver .univ X (s ^ 2)) ≤ 𝓕.dot α (𝓕.cls X) := by
  have s0 := p0.trans_le l
  have b := bogomolov (s := .univ) (c := ![s / (p * (s + p)), 1 / (s + p)]) (Λ := ![p ^ 2, s ^ 2]) x
    (fun j _ => by fin_cases j <;> constructor <;> dsimp <;> positivity) fun r r0 => by
      simp only [Fin.sum_univ_two, Matrix.cons_val, Fintype.card_fin]
      field_simp
      obtain h | h := le_total r p
      · grw [min_le_left, min_le_left]; linear_combination r * (s + p) * h
      obtain k | k := le_total r s
      · grw [min_le_right (r ^ 2) (p ^ 2), min_le_left]; linear_combination p * mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 k)
      · grw [min_le_right, min_le_right]; linear_combination p * (s + p) * k
  simp only [Fin.sum_univ_two, Matrix.cons_val, Fintype.card_fin, volume_eq_vol (.cls X), vol_eq_dot] at b e
  have h := dot_hodge (n.dot_nonneg n) (𝓕.cls X)
  rw [show 𝓕.dot α α = 2 * s ^ 2 by linarith] at h
  simp only [hullOver_univ x.over (sq_nonneg _)]
  exact le_of_sq_le_sq (by linear_combination h + 4 * s ^ 2 * b) (n.dot_nonneg (.cls X))

theorem Full.le_fibre (x : Full 𝓕 X) (i) : 𝓕.deg X i ≤ 𝓕.hullOver {i} X (𝓕.deg X i) := by
  have o := x.rational.over
  have d : 𝓕.dot (𝓕.cls X) (𝓕.ruling (i - 1)) = 𝓕.deg X i := by rw [Varieties.dot_comm, dot_ruling, sub_add_cancel, degree_cls x.rational]
  refine le_of_forall_gt_imp_ge_of_dense fun Λ low => not_lt.1 fun lt => ?_
  have l0 := (hullOver_nonneg o (deg_nonneg X i)).trans_lt low
  have d0 := l0.trans lt
  replace low := (hullOver_mono o l0.le lt.le).trans_lt low
  obtain ⟨σ, σ0, low⟩ := Degree.exists_small (𝓕.hullOver {i} X Λ + · * Λ) (b := Λ) (by simpa)
  obtain ⟨s, s0, e⟩ : ∃ s > 0, 𝓕.vol (𝓕.cls X) = s ^ 2 := ⟨_, Real.sqrt_pos.2 x.pos, (Real.sq_sqrt x.pos.le).symm⟩
  obtain ⟨p, p0, ps, gap⟩ : ∃ p > 0, p < s ∧ 2 * s * Λ / (s + p) < 𝓕.deg X i :=
    ⟨s * Λ / 𝓕.deg X i, by positivity, by field_simp; linarith, by field_simp; linarith⟩
  obtain ⟨Δ, Δ0, eΔ⟩ : ∃ Δ > 0, s ^ 2 - Δ = p ^ 2 := ⟨s ^ 2 - p ^ 2, sub_pos.2 (by gcongr), by simp⟩
  have t0 := (Nef.cls X).dot_nonneg 𝓕.nef_rulings
  obtain ⟨δ, δ0, gap⟩ := Degree.exists_small (fun δ => 2 * s * Λ / (s + p) + δ * Λ / (σ * Δ) * 𝓕.deg X i) (b := 𝓕.deg X i) (by simpa)
  obtain ⟨ζ, ζ0, gap⟩ := Degree.exists_small (fun ζ => 2 * s * Λ / (s + p) + ζ * (4 * s / p + 𝓕.dot (𝓕.cls X) 𝓕.rulings) / δ +
    (δ * Λ + ζ) / (σ * Δ) * 𝓕.deg X i) (b := 𝓕.deg X i) (by simpa)
  obtain ⟨Y, a, y, h₁, h₂, -, z, le⟩ := exists_step (Finset.mem_univ (i - 1)) x.rational (u := s ^ 2) (ζ := ζ) (by simpa [← e, x.hull_vol]) le_rfl l0 σ0
    (by rw [hullOver_zero o, show Finset.univ.erase (i - 1) = {i} by fin_cases i <;> decide]; linarith) δ0 (Δ := Δ) (by linarith [pow_pos p0 2])
    ((div_lt_one (by positivity)).1 ((mul_lt_iff_lt_one_left d0).1 (gap.trans' (lt_add_of_pos_left _ (by positivity)))))
  have := (price_two_term_hullOver_le_dot y (.cls X) e p0 ps.le).trans ((Nef.cls X).dot_mono (le_sub_iff_add_le.2 le))
  rw [eΔ] at h₁
  grw [← sub_le_comm.1 h₁, ← sub_le_comm.1 h₂] at this
  simp only [z _ (Finset.mem_univ _), zero_smul, Finset.sum_const_zero, add_zero, map_sub, map_add, map_smul, smul_eq_mul, d,
    show 𝓕.dot (𝓕.cls X) (𝓕.cls X) = 2 * s ^ 2 by linarith [vol_eq_dot (𝓕.cls X)]] at this
  exact (mul_pos δ0 (sub_pos.2 gap)).not_ge (le_of_eq_of_le (by field_simp; ring) (sub_nonpos.2 this))

theorem Full.mul_axis (x : Full 𝓕 X) (v : 𝓕.Even V (Pi.single i w)) : Full 𝓕 (X * V) := by
  have w0 : 0 ≤ w := by simpa using v.nonneg i
  have d := 𝓕.deg_nonneg X (i + 1)
  have p := x.pos
  have r := x.rational.mul v.rational
  have h := newton (Finset.mem_univ i) x.rational.over (v.box (i := i) (by simp +contextual)) p.le d
  rw [x.hull_vol, show Finset.univ.erase i = {i + 1} by fin_cases i <;> decide, hullOver_univ r.over (by positivity)] at h
  grw [← x.le_fibre] at h
  refine (full_of_hull r (by positivity) (le_of_eq ?_) h).1
  simp [cls_mul x.rational v.rational, v.cls_axis, vol_eq_dot, Varieties.dot_comm (𝓕.cls X) (𝓕.ruling i), dot_ruling, degree_cls x.rational, degree_ruling]
  ring

theorem Full.mul_box (x : Full 𝓕 X) (b : 𝓕.Box V a) : Full 𝓕 (X * V) := by
  obtain ⟨W, w, e⟩ := b.exists_factors
  exact ((x.mul_axis (w 0)).mul_axis (w 1)).congr (e.mono fun n e => by simp [← e, mul_assoc])

theorem Full.vol_le_of_deg (x : 𝓕.Rational X) (d : ∀ i, 𝓕.deg X i ≤ a i) : 𝓕.vol (𝓕.cls X) ≤ ∏ i, a i :=
  (Cycles.vol_cls_le x).trans (Finset.prod_le_prod₀ (fun i _ => deg_nonneg X i) fun i _ => d i)

theorem boxLike_of_hull (x : 𝓕.Rational X) (p : ∀ i, 0 < a i) (d : ∀ i, 𝓕.deg X i ≤ a i) (h : ∏ i, a i ≤ 𝓕.hull X (∏ i, a i)) :
    BoxLike 𝓕 X ∧ 𝓕.deg X = a := by
  have ⟨f, v⟩ := full_of_hull x (Finset.prod_pos fun i _ => p i) (Full.vol_le_of_deg x d) h
  have e := (x.even_of_full p d h).deg_eq
  exact ⟨⟨f, by simp [v, e]⟩, e⟩

omit [∀ n, Complete (Ω n)] in
theorem BoxLike.deg_pos (z : BoxLike 𝓕 Z) : ∀ i, 0 < 𝓕.deg Z i :=
  Fin.forall_fin_two.2 ⟨pos_of_mul_pos_left (z.vol ▸ z.pos) (deg_nonneg ..), pos_of_mul_pos_right (z.vol ▸ z.pos) (deg_nonneg ..)⟩

omit [∀ n, Complete (Ω n)] in
theorem BoxLike.hull_prod (z : BoxLike 𝓕 Z) : 𝓕.hull Z (∏ i, 𝓕.deg Z i) = ∏ i, 𝓕.deg Z i := by simp [← z.vol, z.hull z.pos.le]

theorem BoxLike.even (z : BoxLike 𝓕 Z) : 𝓕.Even Z (𝓕.deg Z) := z.rational.even_of_full z.deg_pos (fun _ => le_rfl) z.hull_prod.ge

theorem BoxLike.dot_eq (z : BoxLike 𝓕 Z) (ξ) : 𝓕.dot ξ (𝓕.cls Z) = 𝓕.dot ξ (∑ i, 𝓕.deg Z i • 𝓕.ruling i) := by
  refine dot_eq_of_length (sq_eq_zero_iff.1 ?_) ξ
  rw [length_sq]
  simp [dot_rulings, Varieties.dot_comm (𝓕.cls Z) (𝓕.ruling _), dot_ruling, degree_cls z.rational, degree_ruling]
  linarith [z.vol, vol_eq_dot (𝓕.cls Z)]

theorem BoxLike.mul_box (z : BoxLike 𝓕 Z) (b : 𝓕.Box V a) : BoxLike 𝓕 (Z * V) := by
  refine ⟨z.toFull.mul_box b, ?_⟩
  simp [cls_mul z.rational b.even.rational, deg_mul z.rational b.even.rational, b.even.deg_eq, b.cls_eq, vol_eq_dot, z.dot_eq,
    Varieties.dot_comm (𝓕.cls Z) (𝓕.ruling _), dot_ruling, degree_ruling, degree_cls z.rational]
  ring

theorem Full.hull_le_of_vol {f : (Fin 2 → ℝ) → ℝ} (x : 𝓕.Rational X) (c : Continuous f) (e : f 0 = v) (v0 : 0 ≤ v)
    (h : ∀ (T : 𝓕.Pad) (K : ∀ n, Sys (Ω n)), ∀ σ > 0,
      (∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) ((X * T.sys) n) ∧ σ * ((X * T.sys) n).rank ≤ (K n).rank) → 𝓕.vol (𝓕.cls K) ≤ f T.width)
    (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ 𝓕.hull X v := by
  rw [← hullOver_univ x.over l, ← hullOver_univ x.over v0]
  refine Degree.le_of_small (𝓕.hullOver .univ X v + · * (4 + Λ)) fun δ d => ?_
  have u : 0 ≤ v + 3 * δ := by positivity
  obtain ⟨T, thin, late⟩ := ((((c.tendsto' _ _ e).comp (tendsto_pi_nhds.2 fun i => tendsto_width_free (Finset.mem_univ i))).eventually_le_const
    (lt_add_of_pos_right _ d)).and ((tendsto_hullOver .univ x.over u).eventually_le_const (lt_add_of_pos_right _ (lt_min d (mul_pos d d))))).exists
  obtain ⟨K, σ, k⟩ := T.exists_minimises .univ x.over u
  have s0 : 0 ≤ σ := ge_of_tendsto' k.share fun _ => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)
  suffices σ * 𝓕.hullOver .univ K Λ ≤ δ * Λ by
    linarith [k.hullOver_le x.over u l, mul_nonneg s0 u, min_le_left δ (δ * δ), hullOver_le_add (s := .univ) (Λ' := v + 3 * δ) x.over v0 (by linarith)]
  obtain rfl | s0 := s0.eq_or_lt
  · rw [zero_mul]; positivity
  have y := x.mul T.rational
  have sub : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) ((X * T.sys) n) ∧ σ / 2 * ((X * T.sys) n).rank ≤ (K n).rank := by
    rw [mul_comm X] at y ⊢
    filter_upwards [k.isSub, y.over, k.share.eventually_const_le (half_lt_self s0)] with n s y l using ⟨s, (le_div_iff₀ y.pos).1 l⟩
  have r := (y.of_share (half_pos s0) sub).1
  have b := hull_pow_le r u
  rw [volume_eq_vol (.cls K), ← hullOver_univ r.over u] at b
  grw [(h T K _ (half_pos s0) sub).trans thin] at b
  replace b : 𝓕.hullOver .univ K (v + 3 * δ) ≤ v + 2 * δ := le_of_sq_le_sq (b.trans (by simp; linarith [sq_nonneg δ])) (by positivity)
  exact mul_le_mul (le_of_mul_le_mul_right (by linear_combination k.deficit_le x.over u + σ * b + late + min_le_right δ (δ * δ)) d)
    (price_hullOver_le_of_nonneg r.over l) (hullOver_nonneg r.over l) d.le

end SteinbergRankThree.Descent

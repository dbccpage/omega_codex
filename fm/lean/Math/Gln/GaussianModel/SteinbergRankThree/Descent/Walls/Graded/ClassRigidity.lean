import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.PositiveWidthHull
import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformConvergence

noncomputable section
namespace SteinbergRankThree.Descent.Graded
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf Pieces Filter Topology
open scoped RealInnerProductSpace

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X Y : Sys (Fun k)} {D : S.Prim} {a l δ ε Λ : ℝ}

theorem two_mul_hull_le (x : S.Fixed X) (p : 0 < a) (l : 0 ≤ Λ) :
    2 * S.V.hull X (fun _ => a) Λ ≤ ((S.cls X).1 0 + a) * ((S.cls X).1 1 + a) - ‖(S.cls X).2‖ ^ 2 + Λ := by
  obtain ⟨B, b⟩ := S.V.family.exists_box fun _ => p.le
  have h := Varieties.hull_pow_le (b.even.rational.mul x) l
  have z := (Varieties.Nef.cls (𝓕 := S.V.family) (B * fun _ => X)).vol_nonneg
  rw [← S.V.hullAt_family, (Variety.modest x.isOver).hullAt_eq b (fun _ => p) l, show _ - _ = S.V.family.vol (S.V.family.cls (B * fun _ => X)) from ?_]
  · simp only [Fintype.card_fin, Nat.add_one_sub_one, pow_one, Varieties.volume_eq_vol (.cls _)] at h
    exact le_of_sq_le_sq (by linarith [sq_nonneg (S.V.family.vol (S.V.family.cls (B * fun _ => X)) - Λ)]) (by positivity)
  trans dot (S.cls X) (S.cls X) / 2 + a * ((S.cls X).1 0 + (S.cls X).1 1) + a ^ 2
  · rw [dot_self]; ring
  rw [dot_cls, Varieties.cls_mul b.even.rational x, b.cls_eq, Varieties.vol_eq_dot, ← Varieties.dot_apply]
  simp [Varieties.dot_comm (S.V.family.cls _) (S.V.family.ruling _), Varieties.dot_ruling, Varieties.degree_ruling, cls, degrees]; ring

theorem near_of_hodge {x y : ℝ} {E : S.Prim} (d : ‖D‖ ≤ 1 / 2) (z : 0 ≤ δ) (o : δ ≤ 1) (pos : 0 ≤ x + y - 2 * ⟪D, E⟫)
    (le : x + y - 2 * ⟪D, E⟫ ≤ 2 * (1 - ‖D‖ ^ 2) + δ) (vol : 1 - ‖D‖ ^ 2 - δ ≤ x * y - ‖E‖ ^ 2) : (x - 1) ^ 2 + (y - 1) ^ 2 ≤ 20 * δ ∧ ‖E - D‖ ^ 2 ≤ 20 * δ := by
  obtain ⟨Z, rfl⟩ : ∃ Z, E = D + Z := ⟨E - D, by simp⟩
  rw [inner_add_right, real_inner_self_eq_norm_sq] at pos le
  rw [norm_add_sq_real] at vol
  rw [add_sub_cancel_left]
  have c : |⟪D, Z⟫| ^ 2 ≤ (1 / 2 * ‖Z‖) ^ 2 := by grw [abs_real_inner_le_norm, d]
  rw [sq_abs] at c
  generalize ⟪D, Z⟫ = t at *
  obtain ⟨u, rfl⟩ : ∃ u, y = u + 2 + 2 * t - x := ⟨y - 2 - 2 * t + x, by ring⟩
  have a : 0 ≤ u + 2 := by linarith [sq_nonneg ‖D‖]
  have b : 0 ≤ δ - u := by linarith
  constructor <;> linarith [mul_nonneg a b, mul_nonneg z (show 0 ≤ 1 - u by linarith), sq_nonneg (u - 4 * t), sq_nonneg u, sq_nonneg ‖Z‖, sq_nonneg (x - 1 - u / 2 - t)]

theorem rigid (nef : Nef (1, D)) (d : ‖D‖ ≤ 1 / 2) (l0 : 0 < l) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 4) (a0 : 0 < a) (a1 : a ≤ l * ε ^ 2) (x : S.Fixed X) (sub : Y.IsSub S.V.const X)
    (le : dot (1, D) (S.cls X) ≤ l * (2 * (1 - ‖D‖ ^ 2) + ε ^ 2)) (h : l ^ 2 * (1 - ‖D‖ ^ 2 - ε ^ 2) * X.rank ≤ wide S Y a (l ^ 2 * (1 - ‖D‖ ^ 2))) :
    0 < Y.rank ∧ ‖S.cls Y - l • (1, D)‖ ≤ l * (12 * ε) := by
  have v0 : 3 / 4 ≤ 1 - ‖D‖ ^ 2 := by nlinarith [norm_nonneg D]
  have e2 : ε ^ 2 ≤ ε / 4 := by nlinarith
  have hodge {x y E} := near_of_hodge (x := x) (y := y) (E := E) (δ := 6 * ε ^ 2) d (by positivity) (by linarith)
  generalize 1 - ‖D‖ ^ 2 = v at le h v0 hodge
  have x0 := x.isOver.pos
  have w : 0 < v - ε ^ 2 := by linarith
  have z : 0 ≤ l ^ 2 * v := by positivity
  have y0 : 0 < Y.rank := Y.rank_nonneg.lt_of_ne' (left_ne_zero_of_mul (h.trans_lt' (by positivity)).ne')
  have y := x.sub sub y0
  have ⟨lo, hi⟩ := hull_mem y.isOver (fun _ => a0) z
  have share : (v - ε ^ 2) * X.rank ≤ v * Y.rank := le_of_mul_le_mul_left (by grw [wide, hi] at h; linarith) (pow_pos l0 2)
  have big : l ^ 2 * (v - ε ^ 2) ≤ S.V.hull Y (fun _ => a) (l ^ 2 * v) := le_of_mul_le_mul_left (by grw [wide, sub.rank_le] at h; linarith) x0
  have bog := two_mul_hull_le y a0 z
  have c := (cls_sub x sub).dot nef
  have pos := nef.dot_nonneg (nef_cls Y)
  obtain ⟨β, eq⟩ : ∃ β, S.cls Y = l • β := ⟨_, (smul_inv_smul₀ l0.ne' _).symm⟩
  obtain ⟨t, rfl⟩ : ∃ t, a = l * t := ⟨_, (mul_div_cancel₀ _ l0.ne').symm⟩
  simp only [eq, dot_smul_right, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← smul_sub, norm_smul, Real.norm_of_nonneg l0.le,
    mul_le_mul_iff_right₀ l0, mul_pos_iff_of_pos_left l0, mul_nonneg_iff_of_pos_left l0] at c pos bog a0 a1 ⊢
  replace c : dot (1, D) β ≤ 2 * v + 4 * ε ^ 2 := le_of_mul_le_mul_left (a := l * (v - ε ^ 2) * X.rank) (by
    linear_combination (l * dot (1, D) β) * share + v * c + (v * X.rank) * le + (l * X.rank * ε ^ 2) * (4 * e2 + e1 + v0 + (1 / 2) * (zero_le_one' ℝ))) (by positivity)
  simp only [dot, Pi.one_apply] at c pos
  have ⟨p, q⟩ := hodge (x := β.1 0 + t) (y := β.1 1 + t) (E := β.2) (by linarith) (by linarith) <|
    le_of_mul_le_mul_left (by linarith [sq_nonneg (l * ε)]) (pow_pos l0 2)
  use y0
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (r := 12 * ε) (by positivity)).2 fun i => ?_, le_of_sq_le_sq (a := ‖β.2 - D‖) (by linarith [sq_nonneg ε]) (by positivity)⟩
  have := abs_le_of_sq_le_sq' (a := β.1 i + t - 1) (b := 11 * ε)
    (by linarith [Finset.single_le_sum (fun i _ => sq_nonneg (β.1 i + t - 1)) (Finset.mem_univ i) |>.trans_eq (Fin.sum_univ_two _)]) (by positivity)
  exact abs_le (a := β.1 i - 1).2 ⟨by linarith, by linarith⟩

theorem abs_fst_sub_le {α β : S.SystemClass₂} (h : ‖α - β‖ ≤ δ) (i) : |α.1 i - β.1 i| ≤ δ := (norm_le_pi_norm (α - β).1 i).trans (norm_prod_le_iff.1 h).1

theorem eventually_hull_pow (x : S.Fixed X) (d : ‖D‖ ≤ 1 / 2) (l0 : 0 < l) (d0 : 0 < δ) (d1 : δ ≤ 1) (a0 : 0 < a) (h : ‖S.cls X - l • (1, D)‖ ≤ l * δ) :
    ∀ᶠ n : ℕ in atTop, (n * l) ^ 2 * (1 - ‖D‖ ^ 2 - 4 * δ) ≤ S.V.hull (X ^ n) (fun _ => n * a) ((n * l) ^ 2 * (1 - ‖D‖ ^ 2)) := by
  have deg i : |(S.cls X).1 i - l| ≤ l * δ := by simpa using abs_fst_sub_le h i
  have vol : l ^ 2 * (1 - ‖D‖ ^ 2 - 3 * δ) ≤ S.V.family.vol (S.V.family.cls fun _ => X) := by
    have lo i : l * (1 - δ) ≤ (S.cls X).1 i := by linarith [(abs_le.1 (deg i)).1]
    have hi : ‖(S.cls X).2‖ ≤ l * ‖D‖ + l * δ := (norm_le_norm_add_norm_sub' _ (l • D)).trans
      (add_le_add (by rw [norm_smul, Real.norm_of_nonneg l0.le]) (norm_prod_le_iff.1 h).2)
    rw [Varieties.vol_eq_dot, Varieties.dot_apply, ← dot_cls, dot_self]
    grw [hi, ← mul_le_mul (lo 0) (lo 1) (mul_nonneg l0.le (sub_nonneg.2 d1)) ((nef_cls X).fst_nonneg 0)]
    linear_combination (2 * l ^ 2 * δ) * d
  obtain ⟨θ, t0, pow⟩ := Varieties.Limit.le_hull_pow two_pos d0 (div_pos a0 l0)
  obtain ⟨τ, z, tail⟩ := ((eventually_ge_atTop 0).and
    (((Varieties.Rational.tendsto_tail x).comp (tendsto_id.atTop_mul_const l0)).eventually_le_const (mul_pos t0 l0))).exists
  filter_upwards [pow τ z, eventually_gt_atTop 0] with n pow n0
  obtain ⟨V, v, pow⟩ := pow _ _ S.V.family _ l l0 x (fun i => by nlinarith [(abs_le.1 (deg i)).2, x.cls_fst i]) tail
  have v0 : 0 ≤ 1 - ‖D‖ ^ 2 := by nlinarith [norm_nonneg D]
  rw [show a / l * (n * l) = n * a by field_simp] at v
  rw [← S.V.hullAt_family, (Variety.modest (x.pow n).isOver).hullAt_eq v (fun _ => by positivity) (by positivity)]
  refine le_trans (le_sub_iff_add_le.2 (le_min ?_ ?_)) (pow _ (by positivity))
  · linear_combination (n : ℝ) ^ 2 * vol
  · linear_combination (3 * (n * l) ^ 2) * d0

end SteinbergRankThree.Descent.Graded

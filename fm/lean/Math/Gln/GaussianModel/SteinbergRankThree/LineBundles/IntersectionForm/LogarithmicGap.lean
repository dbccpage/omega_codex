import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.GraphIdeals
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.TropicalFunctions

noncomputable section
namespace SteinbergRankThree.Bundles
open Half Half.Hs Set Filter Polynomial IsUltrametricDist
open scoped NNReal MatrixGroups Topology

variable [Datum] {𝕜 : Coef} {x y z : Hs} {r B B' : ℝ≥0} {f : Hs → Cl} {t : ℕ}

def logGap (y z : Hs) : ℝ≥0 := 1 ⊓ ⨆ a, ‖y.form a - z.form a‖₊ / ‖y.form a‖₊

@[simp] theorem logGap_le_one (y z) : logGap y z ≤ 1 := inf_le_left

theorem logGap_le_iff (l : r < 1) : logGap y z ≤ r ↔ ∀ a, ‖y.form a - z.form a‖₊ ≤ r * ‖y.form a‖₊ := by
  rw [logGap, inf_le_iff, or_iff_right l.not_ge, ciSup_le_iff' ⟨_, forall_mem_range.2 fun a => NNReal.div_le_of_le_mul (form_sub_le y z a)⟩]
  refine forall_congr' fun a => ?_
  obtain rfl | n := eq_or_ne a 0
  · simp
  exact div_le_iff₀ (by simpa)

theorem form_sub_le_logGap (l : logGap y z < 1) (a) : ‖y.form a - z.form a‖₊ ≤ logGap y z * ‖y.form a‖₊ := (logGap_le_iff l).1 le_rfl a

theorem nnnorm_eq_of_near {a b : Cl} (l : r < 1) (h : ‖a - b‖₊ ≤ r * ‖a‖₊) : ‖a‖₊ = ‖b‖₊ := by
  obtain rfl | n := eq_or_ne a 0
  · simp_all
  rw [← nnnorm_neg b]
  exact nnnorm_eq_of_add_nnnorm_lt_max (lt_max_of_lt_left ((sub_eq_add_neg a b ▸ h).trans_lt (mul_lt_of_lt_one_left (by simpa) l)))

theorem near_mul {a b c d : Cl} (l : r < 1) (h : ‖a - b‖₊ ≤ r * ‖a‖₊) (k : ‖c - d‖₊ ≤ r * ‖c‖₊) : ‖a * c - b * d‖₊ ≤ r * ‖a * c‖₊ := by
  rw [show a * c - b * d = (a - b) * c + b * (c - d) by ring]
  refine (nnnorm_add_le_max ..).trans (max_le ?_ ?_) <;> simp only [nnnorm_mul]
  · grw [h, mul_assoc]
  · grw [k, nnnorm_eq_of_near l h, mul_left_comm]

theorem near_inv {a b : Cl} (l : r < 1) (h : ‖a - b‖₊ ≤ r * ‖a‖₊) : ‖a⁻¹ - b⁻¹‖₊ ≤ r * ‖a⁻¹‖₊ := by
  have e := nnnorm_eq_of_near l h
  obtain rfl | n := eq_or_ne a 0
  · simp [nnnorm_eq_zero.1 (e.symm.trans nnnorm_zero)]
  have m : b ≠ 0 := by rintro rfl; simp [n] at e
  rw [inv_sub_inv n m, nnnorm_div, ← nnnorm_neg, neg_sub]
  grw [h]; rw [nnnorm_mul, ← e, nnnorm_inv, mul_div_assoc, div_self_mul_self']

theorem spread_of_logGap (l : logGap y z < 1) : spread y z = 1 := spread_eq_one.2 fun a => nnnorm_eq_of_near l (form_sub_le_logGap l a)

theorem logGap_eq_one (h : spread y z ≠ 1) : logGap y z = 1 := (logGap_le_one y z).eq_of_not_lt (mt spread_of_logGap h)

theorem le_logGap (b : r ≤ 1) (h : logGap y z < 1 → r ≤ logGap y z) : r ≤ logGap y z := (lt_or_ge _ 1).elim h b.trans

@[simp] theorem logGap_self (z) : logGap z z = 0 := by simp [logGap]

theorem logGap_comm (y z) : logGap y z = logGap z y := by
  suffices ∀ y z, logGap y z ≤ logGap z y from (this ..).antisymm (this ..)
  refine fun y z => le_logGap (by simp) fun l => (logGap_le_iff l).2 fun a => ?_
  rw [← nnnorm_neg, neg_sub, ← spread_eq_one.1 (spread_of_logGap l)]; exact form_sub_le_logGap l a

theorem logGap_triangle (x y z) : logGap x z ≤ logGap x y ⊔ logGap y z := by
  refine (lt_or_ge (logGap x y ⊔ logGap y z) 1).elim (fun l => (logGap_le_iff l).2 fun a => ?_) (logGap_le_one ..).trans
  have p := (logGap_le_iff l).1 le_sup_left a
  rw [← sub_add_sub_cancel _ (y.form a)]
  exact (nnnorm_add_le_max ..).trans (max_le p (nnnorm_eq_of_near l p ▸ (logGap_le_iff l).1 le_sup_right a))

@[simp] theorem logGap_smul (γ : GL (Fin 3) ℚ_[ℓ]) (y z) : logGap (γ • y) (γ • z) = logGap y z := by
  suffices ∀ (γ : GL (Fin 3) ℚ_[ℓ]) (y z), logGap (γ • y) (γ • z) ≤ logGap y z from (this ..).antisymm (by simpa using this γ⁻¹ (γ • y) (γ • z))
  refine fun γ y z => le_logGap (by simp) fun l => (logGap_le_iff l).2 fun a => ?_
  simp only [form_smul]; exact near_mul l (near_inv l (form_sub_le_logGap l _)) (form_sub_le_logGap l _)

theorem gap_le_logGap (y z) : gap y z ≤ logGap y z := by
  refine le_logGap (by simp) fun l => gap_le_iff.2 fun γ δ => ?_
  have k (γ) : ‖logForm γ y - logForm γ z‖₊ ≤ logGap y z * ‖logForm γ y‖₊ := by
    have h := form_sub_le_logGap l
    simp only [logForm, Fin.prod_univ_three]
    exact near_mul l (by simp) (near_mul l (near_mul l (near_inv l (h _)) (near_inv l (h _))) (near_inv l (h _)))
  have b (γ δ) : ‖logForm δ y * (logForm γ y - logForm γ z)‖₊ ≤ canon y * canon z * logGap y z := by
    rw [nnnorm_mul, ← canon_congr (spread_of_logGap l)]; grw [k, logForm_le, logForm_le]; exact le_of_eq (by ring)
  refine le_trans (le_of_eq (congrArg _ ?_)) ((nnnorm_add_le_max ..).trans (max_le (b γ δ) ((nnnorm_neg _).trans_le (b δ γ))))
  ring

theorem logGap_le_height (y z : Hs) : logGap y z ≤ height y * ‖y.vec - z.vec‖₊ :=
  inf_le_of_right_le (ciSup_le fun a => NNReal.div_le_of_le_mul (form_sub_le y z a))

theorem logGap_le_gap (y z) : logGap y z ≤ ℓ ^ 37 * gap y z := by
  obtain l | l := le_or_gt 1 (gap y z)
  · exact (logGap_le_one ..).trans (one_le_mul (one_le_pow₀ one_lt_ell.le) l)
  obtain ⟨γ, m⟩ := exists_smul_mem_chamber y
  rw [← gap_smul γ.toGL] at l ⊢; rw [← logGap_smul γ.toGL]; rw [sl_smul] at m
  generalize γ.toGL • y = y, γ.toGL • z = z at *
  grw [logGap_le_height, vec_sub_le_gap, height_le_spread y z, spread_le_of_gap l, mem_region_iff_height.1 (chamber_subset m)]
  exact le_of_eq (by ring)

def OnLine (x z : Hs) (s : Cl) (w : Hs) : Prop := ∀ a, w.form a = x.form a + (z.form a - x.form a) * s

theorem form_sub_le_of_spread (h : spread y z = 1) (a) : ‖y.form a - z.form a‖₊ ≤ logGap y z * ‖y.form a‖₊ := by
  obtain l | e := (logGap_le_one y z).lt_or_eq
  · exact form_sub_le_logGap l a
  simpa [e, sub_eq_add_neg, spread_eq_one.1 h] using nnnorm_add_le_max (y.form a) (-z.form a)

theorem exists_onLine (l : spread x z = 1) {s : Cl} (h : logGap x z * ‖s‖₊ < 1) : ∃ w, OnLine x z s w ∧ logGap x w ≤ logGap x z * ‖s‖₊ := by
  have e (a : Fin 3 → ℚ_[ℓ]) : ∑ i, a i • (x.vec i + (z.vec i - x.vec i) * s) = x.form a + (z.form a - x.form a) * s := by
    simp only [form_apply, Fin.sum_univ_three, Algebra.smul_def]; ring
  have k (a) : ‖x.form a - (x.form a + (z.form a - x.form a) * s)‖₊ ≤ logGap x z * ‖s‖₊ * ‖x.form a‖₊ := by
    rw [sub_add_cancel_left, ← neg_mul, neg_sub, nnnorm_mul]; grw [form_sub_le_of_spread l, mul_right_comm]
  have n : LinearIndependent ℚ_[ℓ] fun i => x.vec i + (z.vec i - x.vec i) * s :=
    Fintype.linearIndependent_iff.2 fun a o => congrFun (show a = 0 by simpa [(e a).symm.trans o] using nnnorm_eq_of_near h (k a))
  have o : OnLine x z s ⟨_, by simp, n⟩ := e
  exact ⟨_, o, (logGap_le_iff h).2 fun a => o a ▸ k a⟩

theorem exists_polynomial (h : IsFn 𝕜 f) (x z) : ∃ p : Cl[X], ∀ s w, OnLine x z s w → spread x w = 1 → ‖f w‖₊ = ‖p.eval s‖₊ := by
  suffices ∃ p q : Cl[X], ∀ s w, OnLine x z s w → spread x w = 1 → ‖q.eval s‖₊ = 1 ∧ p.eval s = f w * q.eval s from
    let ⟨p, q, k⟩ := this; ⟨p, fun s w a b => by simp [k s w a b]⟩
  induction h using IsFn.induction with
  | const c => exact ⟨C c, 1, by simp⟩
  | coord i =>
    exact ⟨C (coord x i) + C (coord z i - coord x i) * X, 1, fun s w a _ => by simpa [coord_eq] using (a (Pi.single (Fin.castSucc i) 1)).symm⟩
  | wall _ m =>
    obtain ⟨a, n, rfl⟩ := m
    have n : a ≠ 0 := by rintro rfl; simp at n
    refine ⟨C (x.form a)⁻¹, (C (x.form a) + C (z.form a - x.form a) * X) * C (x.form a)⁻¹, fun s w o l => ?_⟩
    simp only [eval_mul, eval_add, eval_C, eval_X, ← o a]
    simp [spread_eq_one.1 l, n]
  | add f g _ _ a b =>
    obtain ⟨⟨p, q, a⟩, p', q', b⟩ := And.intro a b
    exact ⟨p * q' + p' * q, q * q', fun s w o l => by simp [a s w o l, b s w o l]; ring⟩
  | mul f g _ _ a b =>
    obtain ⟨⟨p, q, a⟩, p', q', b⟩ := And.intro a b
    exact ⟨p * p', q * q', fun s w o l => by simp [a s w o l, b s w o l]; ring⟩

theorem nnnorm_eq_of_spread (h : IsFn 𝕜 f) (n : ∀ z, f z ≠ 0) (l : spread x z = 1) : ‖f x‖₊ = ‖f z‖₊ := by
  obtain ⟨p, k⟩ := exists_polynomial h x z
  have e := spread_eq_one.1 l
  rw [k 0 x (by simp [OnLine]) (spread_eq_one.2 fun _ => rfl), k 1 z (by simp [OnLine]) l]
  simp only [(IsAlgClosed.splits p).eval_eq_prod_roots, nnnorm_mul]; congr 1
  simp only [← nnnormHom_apply, map_multiset_prod, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun s m => ?_)
  have r {w} (o : OnLine x z s w) : spread x w ≠ 1 := fun d => by simpa [(isRoot_of_mem_roots m).eq_zero, n] using k s w o d
  have b : 1 ≤ ‖s‖₊ := le_of_not_gt fun b => by
    have c := (mul_le_of_le_one_left' (logGap_le_one x z)).trans_lt b
    obtain ⟨w, o, d⟩ := exists_onLine l c
    exact r o (spread_of_logGap (d.trans_lt c))
  have b' : 1 ≤ ‖1 - s‖₊ := le_of_not_gt fun b => by
    have c := (mul_le_of_le_one_left' (logGap_le_one z x)).trans_lt b
    obtain ⟨w, o, d⟩ := exists_onLine (spread_eq_one.2 fun a => (e a).symm) c
    exact r (w := w) (fun a => by rw [o a]; ring) (spread_eq_one.2 fun a => (e a).trans (spread_eq_one.1 (spread_of_logGap (d.trans_lt c)) a))
  have u := (nnnorm_add_le_max (1 - s) (-1)).trans (max_le le_rfl (by simpa using b'))
  have v := (nnnorm_add_le_max 1 (-s)).trans (max_le (by simpa using b) le_rfl)
  exact le_antisymm (by simpa [← sub_eq_add_neg] using u) (by simpa [sub_eq_add_neg] using v)

theorem nnnorm_eq_of_logGap (h : IsFn 𝕜 f) (n : ∀ z, f z ≠ 0) (l : logGap x z < 1) : ‖f x‖₊ = ‖f z‖₊ := nnnorm_eq_of_spread h n (spread_of_logGap l)

theorem exists_nnnorm_between {a b : ℝ≥0} (l : a < b) : ∃ s : Cl, a < ‖s‖₊ ∧ ‖s‖₊ < b := by
  obtain ⟨c, u, v⟩ := exists_between l
  have p := zero_le.trans_lt u
  obtain ⟨q, x, y⟩ := exists_rat_btwn (Real.logb_lt_logb one_lt_ell_real p v)
  obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq ((ℓ : Cl) ^ (-q.num)) q.pos
  have k : lg s = q := by
    rw [Rat.cast_def, eq_div_iff (by simp), mul_comm]; simpa using congrArg lg e
  have n : s ≠ 0 := ne_zero_pow q.den_ne_zero (e ▸ zpow_ne_zero _ (NeZero.ne _))
  refine ⟨s, ?_⟩
  rw [← rpow_logNorm n, k]
  exact ⟨u.trans ((rpow_logb p).ge.trans_lt (ell_rpow_strictMono x)), (ell_rpow_strictMono y).trans_eq (rpow_logb (p.trans v))⟩

theorem schwarz_logGap (h : IsFn 𝕜 f) (l : logGap x z < 1) (a : ∀ y, logGap x y < 1 → ‖f y‖₊ ≤ B)
    (b : ∀ y, logGap x y < 1 → ‖f y‖₊ ≤ B' * logGap x y ^ t) : ‖f z‖₊ ≤ B * logGap x z ^ t := by
  obtain ⟨p, k⟩ := exists_polynomial h x z
  obtain ⟨i, e⟩ := exists_eval_le_term p 1
  rw [k 1 z (by simp [OnLine]) (spread_of_logGap l)]
  refine e.trans ?_
  rw [nnnorm_one, one_pow, mul_one]
  have c (s : Cl) (m : logGap x z * ‖s‖₊ < 1) : ‖p.coeff i‖₊ * ‖s‖₊ ^ i ≤ B ⊓ B' * ‖s‖₊ ^ t := by
    obtain ⟨𝕜', j⟩ := (Coef.eventually_coeff_le p s).exists
    obtain ⟨u, g⟩ := 𝕜'.exists_general
    obtain ⟨w, o, d⟩ := exists_onLine (spread_of_logGap l) (s := s * u) (by simpa [g.nnnorm])
    rw [nnnorm_mul, g.nnnorm, mul_one] at d
    refine (j u g i).trans ((k _ w o (spread_of_logGap (d.trans_lt m))).ge.trans (le_inf (a w (d.trans_lt m)) ((b w (d.trans_lt m)).trans ?_)))
    grw [d, l, one_mul]
  obtain n | n := lt_or_ge i t
  · refine le_trans (le_of_forall_gt_imp_ge_of_dense fun ε q => ?_) zero_le
    obtain ⟨δ, d, q⟩ := exists_pos_mul_lt q B'
    obtain ⟨s, u, v⟩ := exists_nnnorm_between (lt_min d one_pos)
    rw [lt_min_iff] at v
    refine le_of_mul_le_mul_right ((c s ((mul_le_of_le_one_right' v.2.le).trans_lt l)).trans (inf_le_of_right_le ?_)) (pow_pos u i)
    grw [pow_le_pow_right_of_le_one' v.2.le n, pow_succ', ← mul_assoc, ← q, ← v.1]
  · refine ge_of_tendsto (((continuous_pow t).const_mul B).continuousWithinAt (s := Ioi (logGap x z))) ?_
    filter_upwards [Ioo_mem_nhdsGT l] with r m
    obtain ⟨s, u, v⟩ := exists_nnnorm_between m.1
    have o := zero_le.trans_lt u
    have := (c s⁻¹ (by rwa [nnnorm_inv, mul_inv_lt_iff₀ o, one_mul])).trans inf_le_left
    rw [nnnorm_inv, inv_pow, mul_inv_le_iff₀ (pow_pos o _)] at this
    grw [this, v, pow_le_pow_right_of_le_one' m.2.le n]

end SteinbergRankThree.Bundles

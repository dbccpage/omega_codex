import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.Main

namespace FormsAsCovers.Near
open Tests Space Sheaves Filter
open MvPolynomial (X C)
variable {P Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} (π : Patch Y k Λ) {w : Weight Λ} {B D F μ ξ η : P → ℝ} {c : ℝ}

structure Hyperplanes (ξ η : P → ℝ) : Prop where
  left (i) : X ξ - X (π.a i) ∈ Y.null (π.e - π.a i)
  right (j) : X η - X (π.b j) ∈ Y.null (π.e - π.b j)

variable {π}

theorem Hyperplanes.theta (h : Hyperplanes π ξ η) {i j} (l : F ≤ π.piece i j) :
    Y.toChow F (theta k ξ η) = Y.toChow F (π.theta i j) := by
  have x := null_mono (h.left i) fun p _ => (l p).trans (sub_le_sub_left (le_max_left ..) _)
  have y := null_mono (h.right j) fun p _ => (l p).trans (sub_le_sub_left (le_max_right ..) _)
  rw [Space.mem_null, map_sub, sub_eq_zero] at x y
  simp only [Near.theta, Patch.theta, geom, map_sum, map_mul, map_pow, map_neg, x, y]

theorem Hyperplanes.op_eq (h : Hyperplanes π ξ η) (adm : π.Admits w B c) (dD : D ∈ Y.Div) (dμ : μ ∈ Y.Div) (b : Below μ π.e)
    (l : ∀ p, 0 < π.e p → w (π.label p) ≠ 0 → |D p - μ p| ≤ c * π.main p) : ∀ᶠ T in Y.rich, ∀ a χ t, T.IsTest (T.LiesOn B) a χ → π.IsFar T w B χ t →
      ∀ M, T.LiesOn B M → T.op (X (weigh π.label w μ) * Near.theta k ξ η) χ M = T.op (X D) t M := by
  have dw := π.isLabel.weigh_div w dμ b
  have pc := adm.pos
  have tube i j : X (weigh π.label w μ) * Near.theta k ξ η - X D * π.form w i j ∈ Y.null (π.piece i j) := by
    have x := π.isLabel.null (((π.isLabel.label_constant_weigh w dμ b).mul (π.theta i j)).sub ((π.freezes_form w i j).mul (X μ))) (fun p _ => π.piece_le i j p)
      fun x => ⟨_, univ_mem, by convert Ideal.zero_mem _; ring⟩
    have y := X_mul_mem (u := D - μ) (π.form_null (w := w) (i := i) (j := j) pc.le fun p _ => l p)
    simp only [Space.mem_null, map_sub, map_mul, h.theta (i := i) (j := j) le_rfl, mk_X, cls_sub dD dμ] at x y ⊢
    linear_combination x - y
  have main (n : ℕ) (le : c ≤ n) : X (weigh π.label w μ) * Near.theta k ξ η ∈ Y.null (B - (n : ℝ) • π.e) := by
    obtain ⟨⟨K, cK, mK⟩, s, ps, b⟩ := And.intro π.isLabel.compact b
    obtain ⟨r, pr, bound⟩ := (cK.image w.continuous).isBounded.exists_pos_norm_le
    have on p (q : 0 < ((B - (n : ℝ) • π.e) ⊓ |weigh π.label w μ|) p) : 0 < π.e p ∧ w (π.label p) ≠ 0 :=
      have := mul_ne_zero_iff.1 (abs_pos.1 (lt_min_iff.1 q).2)
      ⟨pos_of_mul_pos_right ((abs_pos.2 this.2).trans_le (b p)) ps, this.1⟩
    refine X_mul_mem (null_cover (fun x : Fin k × Fin k => π.piece x.1 x.2) (fun _ => π.piece_div _ _) (r * s) (fun p q => ?_) fun x => ?_)
    · obtain ⟨i, j, e⟩ := π.exists_piece p
      refine ⟨(i, j), (min_le_right ..).trans ?_⟩
      grw [Pi.abs_apply, weigh, abs_mul, show |w (π.label p)| ≤ r from bound _ ⟨_, mK p (on p q).1, rfl⟩, b, e, mul_assoc]
    rw [Space.mem_null, h.theta inf_le_right, ← Space.mem_null]
    refine null_of_le (π.theta_null x.1 x.2) (c + 1) fun p q => ?_
    have o := on p (lt_min_iff.1 q).1
    have := adm.le p o.1 o.2; have := mul_le_mul_of_nonneg_right le o.1.le
    simp only [Pi.inf_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lt_min_iff] at q ⊢
    rw [mul_min_of_nonneg _ _ (by positivity)]
    have : 0 < π.main p := pos_of_mul_pos_right (by linarith) pc.le
    exact le_min ((min_le_right ..).trans (by nlinarith)) ((min_le_left ..).trans ((min_le_left ..).trans (by linarith)))
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_null (null_mono (D' := B ⊓ π.piece i j) (tube i j) fun p _ => min_le_right ..)
    (inf_div adm.div (π.piece_div i j)), eventually_countable_forall.2 fun n : ℕ =>
    (eventually_cover _ adm.div (π.part_div adm.div n) _ (π.exists_part B n)).and (eventually_imp_distrib_left.2 fun le =>
      eventually_null (null_mono (D' := B ⊓ π.part B n none) (main n le) fun p _ => min_le_right ..) (inf_div adm.div (π.part_div adm.div n _)))]
    with T tube main a χ t test far M on
  obtain ⟨n, le, zero⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop c).and far.eventually_main).exists
  have left {F N} (m : T.LiesOn (B ⊓ F) N) : T.LiesOn B N := m.mono fun p _ => min_le_left ..
  have right {F N} (m : T.LiesOn (B ⊓ F) N) : T.LiesOn F N := m.mono fun p _ => min_le_right ..
  refine sub_eq_zero.1 ((main n).1 _ (((thick_liesOn B).additive_op test.additive _).sub ((thick_liesOn B).additive_op far.additive _)) ?_ M on)
  rintro (_ | x) N m <;> rw [Pi.sub_apply]
  · rw [(main n).2 le (test.mono fun _ => left) m, (thick_liesOn _).op_congr (χ' := 0) zero _ (right m)]; simp
  · rw [(thick_liesOn _).op_congr (fun N m => far.cycle (left m) (right m)) _ m, ← op_mul]
    simpa only [map_sub, LinearMap.sub_apply, Pi.sub_apply] using tube x.1 x.2 (test.mono fun _ => left) m

end FormsAsCovers.Near

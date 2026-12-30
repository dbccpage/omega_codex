import Gln.GaussianModel.SteinbergForms.Leaf.Lists.VertexWeights
import Gln.GaussianModel.SteinbergForms.Leaf.Period.SiteLattices

namespace SteinbergForms.Leaf.Vertex

open Finset Filter Matrix Grids
open SteinbergRankThree.Datum (ℓ)
open Roots (log)
open scoped NNReal MatrixGroups

variable [SteinbergRankThree.Datum] {m : ℕ} (v : Vertex m) (k : Fin 2)

theorem generic_form (i) : ∀ᶠ z in v.generic, ‖v.form k i z‖₊ = v.metric k z := by
  filter_upwards [piece_mem (F := 1) (by simp [Primitive]), generic_le (metric_div v k)] with z h e
  have h (j) : ‖v.coord j z‖₊ = 1 := by simpa using h.2.1 j
  rw [eq_of_div_eq_one (e.trans (by simp [h]))]
  exact i.cases rfl fun i => eq_of_div_eq_one (by simpa [coord] using h (some (k, i)))

theorem generic_basis (i) : ∀ᶠ z in v.generic, z.wall k (v.basis k i) = v.metric k z * pw (v.height k i) := by
  filter_upwards [v.generic_form k i, generic_le (same_row v k i).norm_eq, generic_le (margin_log v)] with z a b o
  obtain ⟨c, x, y⟩ := row_dot v k i (z.vector k)
  rw [← a, b, nnnorm_form, y, map_mul, Roots.leg_teich, ← nnnorm_untilt, x, nnnorm_inv, nnnorm_toC, Shtuka.wall_eq o, nnnorm_form]; simp

theorem generic_wall (a : Fin (m + 1) → ℚ_[ℓ]) :
    ∀ᶠ z in v.generic, z.wall k (a ᵥ* v.basis k) = v.metric k z * univ.sup fun i => ‖a i‖₊ ^ (z.side k).size * pw (v.height k i) := by
  have H : ∀ᶠ z in v.generic, ∀ i, (z.side k).leg (a i • ((algebraMap ℚ_[ℓ] _ ∘ v.basis k i) ⬝ᵥ z.vector k)) ≤ z.wall k (a ᵥ* v.basis k) :=
    (eq_or_ne a 0).elim (by simp +contextual) fun o => eventually_all.2 (wall_terms v k o).2
  filter_upwards [H, eventually_all.2 (v.generic_basis k), generic_le (margin_log v)] with z h e o
  have E (i) : v.metric k z * (‖a i‖₊ ^ (z.side k).size * pw (v.height k i)) = (z.side k).leg (a i • ((algebraMap ℚ_[ℓ] _ ∘ v.basis k i) ⬝ᵥ z.vector k)) := by
    rw [Roots.leg_const_smul (Shtuka.side_ne o k), ← nnnorm_form, ← Shtuka.wall_eq o, e, mul_left_comm]
  refine eq_of_forall_ge_iff fun B => ?_
  simp only [NNReal.mul_finset_sup, E, Finset.sup_le_iff]
  exact ⟨fun l i _ => (h i).trans l, fun l => wall_sum v k o a ▸ Valuation.map_sum_le _ l⟩

theorem wall_single {z : Pt (m + 1)} (o : log z.base ≠ 0) (j) : z.wall k (Pi.single j 1) = (z.side k).leg (z.vector k j) := by
  rw [Shtuka.wall_eq o, nnnorm_form]; simp [dotProduct, Pi.single_apply]

open MvPolynomial in
theorem generic_incidence (b : v.basis = 1) (h : v.height = 0) (j) : ∀ᶠ z in v.generic, ‖z.incidence j‖ = 1 := by
  let F : MvPolynomial (Colour m) ℤ := 1 + ∑ i, X (some (0, i)) ^ ℓ ^ j * X (some (1, i))
  filter_upwards [piece_mem (F := F) fun e => by simpa [F] using congr(constantCoeff $e), eventually_all.2 fun k => eventually_all.2 (v.generic_form k)] with z ⟨o, c, u⟩ e
  replace u := (aeval_near (t := (v.coord · z)) (fun i => by simpa using (c i).2) (by simp) F).1.antisymm (by simpa using u)
  have M (k) : v.metric k z = 1 := by
    obtain ⟨i, e, -⟩ := Shtuka.cross o k
    have B (i) : v.basis k i = Pi.single i 1 := by ext; simp [b, one_eq_pi_single]
    simp only [metric, B, h, Pi.zero_apply, Rat.cast_zero, negPower_zero, div_one, wall_single k o]
    exact (Finset.sup_le fun j _ => Shtuka.leg_vector_le o k j).antisymm (le_sup_of_le (mem_univ i) e.ge)
  have s : ‖toC (scalar 0)‖₊ = 1 := by rw [nnnorm_toC]; simp
  have P (i) : v.form 0 i z = toC (z.period i) / toC (scalar 0) := by simp [form, b, h, one_apply]
  have K (i) : v.form 1 i z = z.base.sharp (z.kernel i) / toC (scalar 0) := by simp [form, b, h, one_apply]
  have p (i) : ‖toC (z.period i)‖₊ = 1 := by simpa only [P, M, nnnorm_div, s, div_one] using e 0 i
  have q (i) : z.base.leg (z.kernel i) = 1 := by simpa only [K, M, nnnorm_div, s, div_one, Roots.nnnorm_sharp] using e 1 i
  have N {x : ℂ_[ℓ]} (e : ‖x‖₊ = 1) : x ≠ 0 := by rintro rfl; simp at e
  have n := N (z.base.nnnorm_sharp _ |>.trans (q 0))
  obtain ⟨Q, D, d⟩ := Shtuka.dual_spec o
  have l := Roots.blur_lt_one D.ne
  have r (i) : z.base.leg (Q i) = 1 := by simpa [Pi.single_apply, q] using (D.second (Pi.single i 1)).symm.trans ((Shtuka.isDual_kernel o).second _)
  have near (i t) : ‖toC (z.dual i) * z.base.sharp (z.kernel t) - z.base.sharp (Q i * z.kernel t)‖₊ ≤ z.base.blur := by
    rw [← sub_sub_sub_cancel_right _ _ (z.base.sharp (Q i) * z.base.sharp (z.kernel t)), ← sub_mul]
    exact nn_sub_le (by simpa [q] using d i) (by simpa [q, r] using z.base.sharp_mul (Q i) (z.kernel t))
  have ratio (i) : ‖toC (z.dual i) - toC (z.dual 0) * (z.base.sharp (z.kernel i) / z.base.sharp (z.kernel 0))‖₊ ≤ z.base.blur := by
    have := Shtuka.leg_cross o D.kills (Shtuka.isDual_kernel o).kills (Pi.single i 1) (Pi.single 0 1)
    simp only [single_dotProduct, one_mul] at this
    rw [mul_div, sub_div' n]; simpa [q] using nn_sub_le (nn_add_le (near i 0) (Roots.sharp_sub_le (this.trans_le zero_le) (by simp [q, r]))) (near 0 i)
  have U : ‖∑ i, toC (z.period i) ^ ℓ ^ j * (toC (z.dual 0) * (z.base.sharp (z.kernel i) / z.base.sharp (z.kernel 0)))‖₊ = 1 := by
    have a : ‖toC (z.dual 0)‖₊ = 1 := (NormedField.valuation.map_eq_of_sub_lt ((d 0).trans_lt (by simpa [r]))).trans (by simp [r])
    refine .trans ?_ (show ‖toC (z.period 0) ^ ℓ ^ j * toC (z.dual 0) * aeval (v.coord · z) F‖₊ = 1 by simp only [nnnorm_mul, nnnorm_pow, p, a, u, one_pow, mul_one])
    simp only [F, map_add, map_sum, map_mul, map_pow, map_one, aeval_X, coord, P, K, div_div_div_cancel_right₀ (N s), Fin.sum_univ_succ, div_self n, mul_add, mul_one, mul_sum]
    have := N (p 0)
    congr 3; ext; rw [div_pow]; field_simp
  rw [← norm_toC]; refine NNReal.coe_eq_one.2 ((NormedField.valuation.map_eq_of_sub_lt (lt_of_le_of_lt ?_ (l.trans_eq U.symm))).trans U)
  simp only [Shtuka.incidence, map_sum, map_mul, map_pow, ← sum_sub_distrib, ← mul_sub]
  exact Valuation.map_sum_le _ fun i _ => by rw [NormedField.valuation_apply, nnnorm_mul, nnnorm_pow, p, one_pow, one_mul]; exact ratio i

theorem generic_base : ∀ᶠ z in v.generic, ‖z.base‖₊ = max ‖v.centre‖₊ (pw v.depth) := by simpa [Rim.size] using (same_base v 0).2.2

theorem exists_bounded (b : Fin 2 → GL (Fin (m + 1)) ℚ_[ℓ]) (H : ℝ) {c d : ℝ≥0} (p : 0 < c) (l : d < 1) : ∃ R < 1, ∀ v : Vertex m, v.basis = b →
    (∀ k i, |(v.height k i : ℝ)| ≤ H) → max ‖v.centre‖₊ (pw v.depth) ∈ Set.Icc c d → ∀ᶠ z in v.generic, ∃ γ : SL(m + 1, ℚ_[ℓ]), ‖(γ • z).entry‖ ≤ R := by
  obtain k | k := lt_or_ge d c; · exact ⟨0, by simp [k]⟩
  obtain ⟨s, o, S, size⟩ : ∃ s > 0, ∃ S, ∀ y : Roots ℂ_[ℓ], ‖y‖₊ ∈ Set.Icc c d → s ≤ y.size ∧ y.size ≤ S := by
    have n := neg_neg_of_pos (sub_pos.2 ell_inv_lt)
    exact ⟨_, mul_pos_of_neg_of_neg n (Real.logb_neg (x := d) ell_gt (p.trans_le k) l), _, fun y h =>
      ⟨mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le (x := ‖y‖) ell_gt (p.trans_le h.1) h.2) n.le, mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le (x := c) ell_gt p h.1) n.le⟩⟩
  obtain ⟨B, one, h⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun i => eventually_all.2 fun j =>
    (eventually_ge_atTop ‖b 1 i j‖₊).and (eventually_ge_atTop ‖((b 1)⁻¹).1 i j‖₊))).exists
  have := one_pos.trans_le one; have := negPower_pos H; have := negPower_pos (-H)
  have q : 0 < pw H / (B ^ S * (B ^ S * pw (-H))) := by positivity
  refine (Shtuka.exists_bounded SteinbergRankThree.Half.Cl (m + 1) (c := c) (d := d) p l q).imp fun R => .imp_right fun E v e k i => ?_
  subst e
  have G : ∀ᶠ z in v.generic, log z.base ≠ 0 ∧ ‖z.base‖₊ ∈ Set.Icc c d := .and (generic_le (margin_log v)) (v.generic_base.mono fun _ e => e ▸ i)
  have low (u : Fin (m + 1) → ℚ_[ℓ]) (n : ‖u‖₊ = 1) : ∀ᶠ z in v.generic, pw H / (B ^ S * (B ^ S * pw (-H))) ≤ z.wall 1 u := by
    obtain ⟨a, rfl⟩ := vecMul_surjective_iff_isUnit.2 (v.basis 1).isUnit u
    obtain ⟨t, T⟩ := Finite.exists_max (‖a ·‖₊)
    have A : 1 ≤ ‖a t‖₊ * B := n.ge.trans (pi_nnnorm_le_iff.2 fun j =>
      IsUltrametricDist.nnnorm_sum_le_of_forall_le (s := univ) fun i _ => nnnorm_mul_le_of_le (T i) (h i j).1)
    filter_upwards [G, v.generic_wall 1 a, eventually_all.2 fun j => v.generic_wall 1 (Pi.single j 1 ᵥ* ((v.basis 1)⁻¹).1)] with z ⟨n, i⟩ e f
    obtain ⟨j, w, -⟩ := Shtuka.cross n 1
    have x : 0 ≤ (z.side 1).size := o.le.trans (size _ i).1
    have y : B ^ (z.side 1).size ≤ B ^ S := NNReal.rpow_le_rpow_of_exponent_le one (size _ i).2
    have f := f j
    rw [vecMul_vecMul, Units.inv_mul, vecMul_one, wall_single 1 n, w, single_one_vecMul] at f
    have f : 1 ≤ v.metric 1 z * (B ^ S * pw (-H)) := f.trans_le (mul_le_mul' le_rfl (Finset.sup_le fun i _ =>
      mul_le_mul' ((NNReal.rpow_le_rpow (h j i).2 x).trans y) (negPower_anti (abs_le.1 (k 1 i)).1)))
    have A := NNReal.one_le_rpow A x
    grw [NNReal.mul_rpow, y] at A
    grw [div_le_iff₀ (by positivity), e, ← le_sup (mem_univ t), ← negPower_anti (abs_le.1 (k 1 t)).2]
    exact (le_mul_of_one_le_left' (one_le_mul f A)).trans_eq (by ring)
  generalize pw H / _ = δ at q E low
  obtain ⟨t, a, f, C⟩ := finite_cover_balls_of_compact (isCompact_sphere (0 : Fin (m + 1) → ℚ_[ℓ]) 1) (e := (min 1 (δ ^ s⁻¹) : ℝ≥0)) (by positivity)
  filter_upwards [G, f.eventually_all.2 fun u i => low u (NNReal.eq (by simpa using a i))] with z ⟨n, i⟩ low
  refine E z n i fun A => ?_
  obtain rfl | e := eq_or_ne A ⊥
  · obtain ⟨j, w, -⟩ := Shtuka.cross n 0
    obtain ⟨u, j', -⟩ := Set.mem_iUnion₂.1 (@C (Pi.single j 1) (by simp [Pi.norm_single]))
    exact .inl ⟨Pi.single j 1, by simp [Pi.norm_single], by simp, ((low u j').trans (Shtuka.second_le n u)).trans
      (le_of_eq_of_le (by simp [show ‖u‖₊ = 1 from NNReal.eq (by simpa using a j')]) ((wall_single 0 n j).trans w).ge)⟩
  obtain ⟨u, j, e⟩ := A.exists_mem_ne_zero_of_ne_bot e
  obtain ⟨r, -, e⟩ := SteinbergRankThree.Half.exists_norm_smul e
  obtain ⟨w, x, y⟩ := Set.mem_iUnion₂.1 (C (mem_sphere_zero_iff_norm.2 e))
  have y := lt_min_iff.1 (show ‖w - r • u‖₊ < _ from mem_ball_iff_norm'.1 y)
  refine .inr ⟨_, A.smul_mem r j, e.le, (le_max_iff.1 ((low w x).trans ((congrArg z.second (sub_add_cancel w (r • u))).ge.trans (z.second_add_le ..)))).resolve_left (not_le.2 ?_)⟩
  exact ((Shtuka.second_le n _).trans (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) y.1.le o.le (size _ i).1)).trans_lt ((NNReal.lt_rpow_inv_iff o).1 y.2)

end SteinbergForms.Leaf.Vertex

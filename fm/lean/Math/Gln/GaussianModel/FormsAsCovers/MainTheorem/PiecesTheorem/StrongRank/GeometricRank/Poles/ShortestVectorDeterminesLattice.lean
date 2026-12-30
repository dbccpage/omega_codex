import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.GreenFunctionLatticeSum
import Mathlib.Geometry.Manifold.SmoothApprox

noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong.Cancel
open Grand Grand.𝔸 Grand.Chain Set MeasureTheory Filter Topology FormsAsCovers.Tube FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders NumberField
open Matrix hiding vec diag
open Real (exp)

variable {d N : ℕ} {θ : ℝ}

abbrev IsTidy (φ : Test (Fin d) ℝ) : Prop := (φ 0 = 0 ∧ ∫ x, φ x = 0) ∧ ∀ x, φ x ≠ 0 → finite x ∈ lattice (Fin d) 1

theorem exists_tidy [NeZero d] (φ : Test (Fin d) ℝ) : ∃ ψ, IsTidy ψ ∧ ∀ c : Chain d, c.G ψ = c.G φ := by
  obtain ⟨ψ, a, b, same⟩ : ∃ ψ : Test (Fin d) ℝ, ψ 0 = 0 ∧ ∫ x, ψ x = 0 ∧ ∀ c : Chain d, c.G ψ = c.G φ :=
    ⟨φ - φ 0 • origin d - (∫ x, φ x) • Test.mirror (origin d), by simp [integral_origin (NeZero.ne d)], by
      rw [← Test.mirror_apply_zero (_ - _)]; simp only [map_smul, map_sub, Test.smul_apply, Test.sub_apply]; simp [integral_origin (NeZero.ne d)], by simp⟩
  have z : (ψ.level : ℚ)⁻¹ ≠ 0 := by simp
  exact ⟨shrink (ψ.level : ℚ)⁻¹ ψ, ⟨by simp [shrink_apply z _ 0, integral_shrink z, a, b], fun x ne => by
    have := ψ.hasLevel.support (shrink_apply z ψ x ▸ ne); rwa [LinearMap.map_smul finite, smul_mem_lattice_iff z, inv_mul_cancel₀ z] at this⟩, fun c => by simp [c.G_shrink_of_integral z b, a, same]⟩

theorem exists_test [NeZero d] {F : (Fin d → 𝔸) → ℝ} (cont : Continuous F) (ne : N ≠ 0) (level : ∀ x y, real x = real y → finite x - finite y ∈ lattice (Fin d) N → F x = F y) {a b c : ℝ}
    (a0 : 0 < a) (ab : a ≤ b) (bc : b < c) (pos : 0 < θ) : ∃ χ : Test (Fin d) ℝ, IsTidy χ ∧ (∀ x, c ≤ ‖real x‖ → χ x = 0) ∧
      ∀ x, finite x ∈ lattice (Fin d) 1 → ‖real x‖ ∈ Icc a b → |χ x - F x| ≤ θ := by
  classical
  have z : (N : ℚ) ≠ 0 := mod_cast ne
  let β : ContDiffBump (0 : Euc (Fin d)) := ⟨b, c, a0.trans_le ab, bc⟩; let γ : ContDiffBump (0 : Euc (Fin d)) := ⟨_, a, half_pos a0, half_lt_self a0⟩
  choose g smooth near _ using fun y => (cont.comp (show Continuous (vec · y) by unfold vec; fun_prop)).exists_contDiff_approx ⊤ continuous_const fun _ => pos
  have := QuotientAddGroup.discreteTopology (isOpen_lattice (ι := Fin d) z)
  obtain ⟨T, eq⟩ := ((isCompact_lattice (ι := Fin d) (q := 1)).image (QuotientAddGroup.continuous_mk (N := lattice (Fin d) N))).finite_of_discrete.exists_finset
  obtain ⟨ψ, val⟩ : ∃ ψ : Test (Fin d) ℝ, ∀ x, letI q : _ ⧸ lattice (Fin d) N := finite x; ψ x = if q ∈ T then β (real x) * g q.out (real x) else 0 :=
    ⟨∑ q ∈ T, Test.cell (β.hasCompactSupport.mul_right.toSchwartzMap (β.contDiff.mul (smooth q.out))) q.out N, fun x => by
      simp [Test.sum_apply, Test.cell_apply _ _ z, ← QuotientAddGroup.eq_iff_sub_mem]⟩
  let e (q : ℚ) := Test.cell ((γ.hasCompactSupport_normed (μ := volume)).toSchwartzMap γ.contDiff_normed) 0 q
  have narrow {q} (z : q ≠ 0) {x} (l : a ≤ ‖real x‖) : e q x = 0 := by simp [e, Test.cell_apply _ _ z, γ.normed_def, γ.zero_of_le_dist (x := real x) (by simpa)]
  have top : 0 < γ.normed volume 0 := div_pos (γ.pos_of_mem_ball (Metric.mem_ball_self a0)) γ.integral_pos
  have gap : 1 - (2 ^ d : ℝ)⁻¹ ≠ 0 := (sub_pos.2 (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (NeZero.ne d)))).ne'
  obtain ⟨u, v, first, second⟩ : ∃ u v, ψ 0 + u * γ.normed volume 0 = 0 ∧ (∫ x, ψ x) + u + v * (1 - (2 ^ d)⁻¹) = 0 :=
    ⟨-ψ 0 / γ.normed volume 0, -((∫ x, ψ x) + -ψ 0 / γ.normed volume 0) / (1 - (2 ^ d)⁻¹), by simp [top.ne'], by rw [div_mul_cancel₀ _ gap, add_neg_cancel]⟩
  refine ⟨ψ + u • e 1 + v • (e 1 - e 2), ⟨⟨by simpa [e, Test.cell_apply] using first, ?_⟩, fun x => not_imp_comm.1 fun no => ?_⟩,
    fun x l => by simp [narrow _ ((ab.trans bc.le).trans l), val, β.zero_of_le_dist (x := real x) (by simpa)], fun x m l => ?_⟩
  · rw [← Test.mirror_apply_zero (_ + _)]; simp only [map_add, map_smul, map_sub, Test.add_apply, Test.smul_apply, Test.sub_apply]
    simpa [e, Test.integral_cell, γ.integral_normed] using second
  · have off : (finite x : _ ⧸ lattice (Fin d) N) ∉ T := fun m => let ⟨y, m, e⟩ := (eq _).1 m; no (by simpa using sub_mem m (lattice_le_one (QuotientAddGroup.eq_iff_sub_mem.1 e)))
    simp [val, e, Test.cell_apply, no, off, show finite x ∉ lattice (Fin d) 2 from fun m => no (lattice_le_one (N := 2) m)]
  rw [level x (vec (real x) (finite x : _ ⧸ lattice (Fin d) N).out) rfl (QuotientAddGroup.eq_iff_sub_mem.1 (Quotient.out_eq' _).symm)]
  simpa [narrow _ l.1, val, (eq _).2 ⟨_, m, rfl⟩, β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 l.2), Real.dist_eq] using (near (finite x : _ ⧸ lattice (Fin d) N).out (real x)).le

theorem exists_equiv [NeZero d] (two : d ≤ 2) {v : Fin d → ℤ} (ne : v ≠ 0) (short : ‖ι v‖ < 7 / 5) : ∃ e : (Fin d → ℤ) ≃ (Fin d → ℤ), ‖ι v‖ = 1 ∧
    ∀ w, ‖ι (e w)‖ = ‖ι w‖ ∧ ι (e w) = w 0 • ι v + (∑ i : Fin d, i.1 * w i) • WithLp.toLp 2 (quarter d *ᵥ ι v) := by
  have square (w : Fin d → ℤ) : ‖ι w‖ = √(∑ i, w i ^ 2 : ℤ) := by simp [EuclideanSpace.norm_eq, ι]
  have low := one_le_norm ne
  simp only [square] at low short ⊢
  have one : ∑ i, v i ^ 2 = 1 := le_antisymm (Int.lt_add_one_iff.1 (Int.cast_lt.1 (((Real.sqrt_lt' (by simp)).1 short).trans (by norm_num)))) (mod_cast Real.one_le_sqrt.1 low)
  simp only [one, Int.cast_one, Real.sqrt_one, true_and]
  obtain rfl | rfl : d = 1 ∨ d = 2 := by have := NeZero.ne d; omega
  · rw [Fin.sum_univ_one] at one
    refine ⟨Function.Involutive.toPerm (v 0 • ·) fun w => by simp only [smul_smul, ← sq, one, one_smul], fun w => ⟨by simp [mul_pow, one], ?_⟩⟩
    ext i; simp [ι, Subsingleton.elim i 0, mul_comm]
  rw [Fin.sum_univ_two] at one
  refine ⟨⟨fun w => ![w 0 * v 0 - w 1 * v 1, w 0 * v 1 + w 1 * v 0], fun w => ![w 0 * v 0 + w 1 * v 1, w 1 * v 0 - w 0 * v 1], fun w => ?_, fun w => ?_⟩, fun w => ⟨?_, ?_⟩⟩
  iterate 2 ext i; fin_cases i <;> simp <;> grind
  · congr 2; simp; grind
  ext i; fin_cases i <;> simp [ι, quarter, mulVec, dotProduct, sub_eq_add_neg]

theorem norm_int_le (v : Fin d → ℤ) : ‖fun i => (v i : ℝ)‖ ≤ ‖ι v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le (ι v))

theorem finite_short (d) (r : ℝ) : {v : Fin d → ℤ | ‖ι v‖ < r}.Finite := (Set.Finite.pi' fun _ => finite_Icc (-⌈r⌉) ⌈r⌉).subset fun v l i =>
  abs_le.1 (Int.cast_le.1 (Int.cast_abs.trans_le ((PiLp.norm_apply_le (ι v) i).trans (l.out.le.trans (Int.le_ceil r)))))

theorem exists_decay (φ : Test (Fin d) ℝ) {a : ℝ} (pos : 0 < a) : ∃ u : (Fin d → ℤ) → ℝ, Summable u ∧ ∀ v x, a * ‖ι v‖ ≤ ‖real x‖ → ‖φ x‖ ≤ u v :=
  ⟨_, (Grand.BlurredBall.summable_int_weight d).mul_left ((1 + a⁻¹) ^ (d + 1) * φ.seminorm (d + 1)), fun v x l => by
    rw [le_mul_inv_iff₀' (by positivity)]
    grw [← φ.le_seminorm _ x, ← mul_assoc, ← mul_pow, norm_int_le, (le_inv_mul_iff₀ pos).2 l]; gcongr; linarith only [inv_pos.2 pos, norm_nonneg (real x)]⟩

def turning (M : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) 𝔸 := .of fun i j => (quarter d i j, M i j)

structure IsPure (s : ℝ) (M : Matrix (Fin d) (Fin d) ℤ) (σ : ℝ) (c : Chain d) : Prop where
  plain : IsPlain c ∧ IsPlain c.mirror
  turns : Turns c ∧ Turns c.mirror
  keeps {t : ℝ} : t ∈ c.times 1 → ∀ x ∈ c.group 1 t, turning M *ᵥ x ∈ c.group 1 t
  near : |σ - s| ≤ 1 / 10
  only (t : ℝ) : densityTime c t ≠ 0 → t = σ

theorem IsPure.green_zero [NeZero d] {s M σ} {c : Chain d} (k : IsPure s M σ c) (off : densityTime c σ = 0) (φ) : c.G φ = 0 := by
  by_cases line : HasRealLine c.core
  · exact (exists_tidy φ).elim fun ψ h => h.2 c ▸ k.plain.1.green_zero k.turns.1 k.plain.2 line (fun s => by_contra fun ne => ne (k.only s ne ▸ off)) h.1.1
  obtain ⟨ψ, tidy, same⟩ := exists_tidy (Test.mirror φ)
  rw [← c.mirror_mirror, mirror_G, ← same]
  exact k.plain.2.green_zero k.turns.2 (c.mirror_mirror.symm ▸ k.plain.1) (k.turns.1.hasRealLine k.plain.1.sharp line).2
    (fun σ => by_contra fun k => line (c.hasRealLine_core (c.inTube_mirror.1 (inTube_of_mem (densityTime_ne_zero.1 k).some_mem)))) tidy.1

theorem exists_ratio [NeZero d] (s M) (φ : Test (Fin d) ℝ) : ∃ C, ∀ ⦃σ⦄ ⦃c : Chain d⦄, IsPure s M σ c → densityTime c σ ≠ 0 → |c.G φ / densityTime c σ| ≤ C := by
  obtain ⟨ψ, tidy, same⟩ := exists_tidy φ
  obtain ⟨u, summable, bound⟩ := exists_decay ψ (Real.exp_pos ((-s - 1 / 10) / d))
  refine ⟨∑' v, u v, fun σ c k on => ?_⟩
  obtain ⟨_, -, O, x, -, mem, sum⟩ := k.plain.1.exists_orbit k.turns.1 k.plain.2 on k.only
  exact same c ▸ (sum ψ tidy.1 tidy.2).norm_le_of_bounded summable.hasSum fun v => bound v _ (by rw [(mem v).2.1, norm_node]; gcongr; linarith only [le_of_abs_le k.near])

set_option maxHeartbeats 800000 in
theorem exists_part [NeZero d] (s M) (φ : Test (Fin d) ℝ) (pos : 0 < θ) : ∃ χ, ∀ ⦃σ⦄ ⦃c : Chain d⦄, IsPure s M σ c → |c.G χ - max (c.G φ) 0| ≤ 2 * θ * densityTime c σ := by
  classical
  obtain ⟨ψ, tidy, same⟩ := exists_tidy φ
  obtain ⟨a, a0, radius⟩ : ∃ a > 0, ∀ {σ}, |σ - s| ≤ 1 / 10 → exp (-σ / d) ∈ Icc a (5 / 4 * a) := ⟨exp ((-s - 1 / 10) / d), Real.exp_pos _, fun {σ} l => by
    rw [abs_le] at l
    refine ⟨by gcongr; linarith, le_trans ?_ (mul_le_mul_of_nonneg_right (show exp (1 / 5) ≤ 5 / 4 from
      (Real.exp_bound_div_one_sub_of_interval (by simp) (by norm_num)).trans (by norm_num)) (Real.exp_pos _).le)⟩
    grw [← Real.exp_add, ← div_le_self (a := (1 / 5 : ℝ)) (by simp) (Nat.one_le_cast.2 (NeZero.pos d)), ← add_div]; gcongr; linarith⟩
  obtain ⟨u, summable, bound⟩ := exists_decay ψ a0
  obtain ⟨B, tail⟩ := ((tendsto_tsum_compl_atTop_zero u).eventually_le_const pos).exists
  obtain ⟨U, shell⟩ := ((finite_short d (7 / 5)).sdiff (t := {0})).exists_finset
  have count : (0 : ℝ) < U.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨Pi.single 0 1, (shell _).2 ⟨by norm_num [EuclideanSpace.norm_eq, ι, Pi.single_apply], by simp⟩⟩)
  let times (w : Fin d → ℤ) : (Fin d → 𝔸) →+ Fin d → 𝔸 := w 0 • .id _ + (∑ i : Fin d, i.1 * w i) • (turning M).mulVecLin.toAddMonoidHom
  have turn (x) : real (turning M *ᵥ x) = WithLp.toLp 2 (quarter d *ᵥ real x) ∧ finite (turning M *ᵥ x) = M.map Int.cast *ᵥ finite x :=
    have e := Chain.mulVec_vec (turning M) (real x) (finite x); ⟨congrArg real e, congrArg finite e⟩
  have reals (w x) : real (times w x) = w 0 • real x + (∑ i : Fin d, i.1 * w i) • WithLp.toLp 2 (quarter d *ᵥ real x) := by
    rw [← (turn x).1, ← map_zsmul, ← map_zsmul, ← map_add]; rfl
  have address (w) {x q} (m : finite x ∈ lattice (Fin d) q) : finite (times w x) ∈ lattice (Fin d) q := by
    change finite (w 0 • x + (∑ i : Fin d, i.1 * w i) • (turning M *ᵥ x)) ∈ _
    rw [map_add, map_zsmul, map_zsmul, (turn x).2]
    exact add_mem (zsmul_mem m _) ((lattice (Fin d) q).zsmul_mem (x := M.map Int.cast *ᵥ finite x) (fun i _ => show ∑ j, (M i j : 𝔸f) * finite x j ∈ multiples q from sum_mem fun j _ => by
      simpa using (multiples q).zsmul_mem (m j trivial) (M i j)) _)
  obtain ⟨χ, neat, far, near⟩ := exists_test (F := fun x => max (∑ w ∈ B, ψ (times w x)) 0 / U.card) (((continuous_finsetSum _ fun w _ => ψ.continuous.comp
    ((continuous_zsmul _).add ((continuous_const.matrix_mulVec continuous_id).zsmul _))).max continuous_const).div_const _) ψ.level_ne_zero
    (fun x y e m => congrArg (max · 0 / _) (Finset.sum_congr rfl fun w _ => ψ.hasLevel.periodic (by rw [reals, reals, e]) (by simpa only [map_sub] using address w (x := x - y) m)))
    a0 (b := 5 / 4 * a) (c := 7 / 5 * a) (by linarith) (by linarith) (div_pos pos count)
  refine ⟨χ, fun σ c k => ?_⟩
  obtain off | on := (densityTime_nonneg c σ).eq_or_lt'; · simp [k.green_zero off, off]
  obtain ⟨t, time, O, x, commutes, mem, sum⟩ := k.plain.1.exists_orbit k.turns.1 k.plain.2 on.ne' k.only
  have length (v) : ‖real (x v)‖ = exp (-σ / d) * ‖ι v‖ := by rw [(mem v).2.1, norm_node]
  have first : c.G χ / densityTime c σ = ∑ v ∈ U, χ (x v) := (sum χ neat.1 neat.2).unique (hasSum_sum_of_ne_finset_zero fun v no => by
    obtain rfl | ne := eq_or_ne v 0
    · rw [k.plain.1.inj time (mem 0).1 (zero_mem _) (by simpa using length 0), neat.1.1]
    exact far _ (by rw [length, mul_comm]; exact mul_le_mul (radius k.near).1 (not_lt.1 fun l => no ((shell v).2 ⟨l, ne⟩)) (by norm_num) (Real.exp_pos _).le))
  have second (v) (m : v ∈ U) : |χ (x v) - max (c.G ψ / densityTime c σ) 0 / U.card| ≤ 2 * θ / U.card := by
    obtain ⟨e, one, each⟩ := exists_equiv k.turns.1.two ((shell v).1 m).2 ((shell v).1 m).1
    have orbit (w) : x (e w) = times w (x v) := k.plain.1.inj time (mem _).1 (add_mem (zsmul_mem (mem v).1 _) (zsmul_mem (k.keeps time _ (mem v).1) _)) <| by
      rw [reals, (mem v).2.1, (mem _).2.1, node, node, (each w).2, map_add, map_zsmul, map_zsmul, smul_add, smul_comm, smul_comm (exp _) (∑ _, _), WithLp.ofLp_smul, mulVec_smul, ← commutes]; rfl
    have all := (B.hasSum_iff_compl.1 (e.hasSum_iff.2 (sum ψ tidy.1 tidy.2))).norm_le_of_bounded (summable.subtype _).hasSum fun w =>
      bound w.1 _ (by rw [length, (each _).1]; exact mul_le_mul_of_nonneg_right (radius k.near).1 (norm_nonneg _))
    simp only [Function.comp_apply, orbit] at all
    grw [abs_sub_le _ (max (∑ w ∈ B, ψ (times w (x v))) 0 / U.card), near _ (mem v).2.2 (by rw [length, one, mul_one]; exact radius k.near), ← sub_div, abs_div, abs_max_sub_max_le_abs,
      abs_sub_comm, abs_of_pos count, ← add_div, two_mul]
    gcongr; exact all.trans tail
  have := (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum second)
  rwa [Finset.sum_sub_distrib, ← first, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel₀ _ count.ne', mul_div_cancel₀ _ count.ne',
    ← zero_div (densityTime c σ), max_div_div_right on.le, ← sub_div, abs_div, abs_of_pos on, div_le_iff₀ on, same] at this

variable (d) [HasField d] [IsPrincipalIdealRing (𝓞 (Fld d))] [RankOne d] [IsGauss (Fld d)] [NeZero d]

theorem exists_turning : ∃ M, ∀ {c : Chain d}, c.IsFixed → c.z = 0 → ∀ {t}, t ∈ (square c).times 1 → ∀ x ∈ (square c).group 1 t, turning M *ᵥ x ∈ (square c).group 1 t := by
  obtain rfl | two : d = 1 ∨ d = 2 := by have := NeZero.ne d; have := le_two d; omega
  · exact ⟨0, fun _ _ _ _ x _ => by simp [show turning (d := 1) 0 = 0 by ext1 i j; simp [turning, quarter]]⟩
  obtain ⟨i, sq, comm⟩ := (exists_square d).choose_spec.2.2 two
  refine ⟨acting d i, fun {c} f z t time x m => ?_⟩
  obtain ⟨g, int, keeps⟩ := acts_view f z (one_mem _) i (by rintro rfl; simp at sq)
  replace keeps := square_eq (c := c) ▸ keeps.conj (Chain.join (exists_square d).choose 1)
  generalize (exists_square d).choose = R at comm keeps
  have re : (realGL ((Chain.join R 1)⁻¹ * g * Chain.join R 1)).1 = quarter d := by
    simp only [map_mul, map_inv, Chain.join, realGL_joinGL, Units.val_mul, mul_assoc, Units.inv_mul_eq_iff_eq_mul]
    exact .trans (congrArg (fun A : Matrix _ _ 𝔸 => A.map Prod.fst * R.1) int) comm
  have fin : (finiteGL ((Chain.join R 1)⁻¹ * g * Chain.join R 1)).1 = (acting d i).map Int.cast := by
    simp only [map_mul, map_inv, Chain.join, finiteGL_joinGL, map_one, inv_one, one_mul, mul_one]
    exact congrArg (fun A : Matrix _ _ 𝔸 => A.map Prod.snd) int
  rw [Chain.group_of_mem _ time] at m ⊢
  exact (show ((Chain.join R 1)⁻¹ * g * Chain.join R 1).1 = turning (acting d i) from Matrix.ext fun i j => Prod.ext (congrFun₂ re i j) (congrFun₂ fin i j)) ▸
    keeps _ (Chain.atomic_radius _ time) x m

end FormsAsCovers.Summit.Prime.Strong.Cancel

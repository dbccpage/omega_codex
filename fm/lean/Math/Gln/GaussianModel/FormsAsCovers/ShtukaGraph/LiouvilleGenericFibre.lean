import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.PairFibres
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.PrimeDetectingProfile
import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.Nonvanishing.Landau

namespace FormsAsCovers.Graph
open Grand Grand.Limit NumberField IsDedekindDomain Tube Filter Topology Real Finset
variable {n : ℕ} [HasField n]

variable (n) in
theorem exists_primes (C : ℝ) : ∃ (R : ℕ) (s : Finset (HeightOneSpectrum (𝓞 (Fld n)))), (∀ v ∈ s, step v ≤ 2 * R) ∧ C * exp (7 / 4 * R) < ∑ v ∈ s, step v := by
  by_contra! h
  have z : 0 ≤ C := by simpa using h 0 ∅
  have sum := (summable_exp_nat_mul_iff (a := -4⁻¹)).2 (by simp) |>.mul_left (C * exp 2)
  refine Automorphic.Opposite.not_summable_weight (F := Fld n) (.congr (f := fun v => step v / exp (step v)) ?_ fun v =>
    congrArg (step v / ·) (exp_log (Nat.cast_pos.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v).pos)))
  refine summable_of_sum_le (fun v => div_nonneg (step_pos' v).le (exp_pos _).le) fun s =>
    le_trans ?_ (sum.sum_le_tsum (s.image (⌈step · / 2⌉₊)) fun _ _ => by positivity)
  rw [← sum_fiberwise_of_maps_to fun v => mem_image_of_mem (⌈step · / 2⌉₊)]
  refine sum_le_sum fun R _ => (sum_le_sum (g := (step · / exp (2 * R - 2))) fun v m => ?_).trans ?_
  · have := step_pos' v; gcongr; linarith [(mem_filter.1 m).2 ▸ Nat.ceil_lt_add_one (half_pos this).le]
  · grw [← sum_div, h R _ fun v m => by linarith [(mem_filter.1 m).2 ▸ Nat.le_ceil (step v / 2)], mul_div_assoc, ← exp_sub, mul_assoc, ← exp_add]
    gcongr; linarith

variable {P : Type} [PairPlaces n P] {D V W : P → ℝ} {x : Cycle P}

theorem size_nef (h : Nef x) : ∃ C ≥ 0, ∀ φ : Exponent (base n), deg (cl (fun p => |(pair p).det.val φ|) * x) ≤ C * φ.val.chebNorm := by
  obtain e | ⟨H, c, rfl⟩ := h.cases
  · exact ⟨0, by simp [e]⟩
  obtain ⟨C, k⟩ := PairPlaces.size (IsConvex.sum (s := univ) fun i _ => c i)
  refine ⟨|C|, abs_nonneg _, fun φ => (prod_le_pow (deg ∘ₗ .mulLeft ℝ (cl fun p => |(pair p).det.val φ|))
    (fun x h => h.nonneg (IsDivisor.of_unit ((PairPlaces.dets P).unit _)).abs fun _ => abs_nonneg _) c).trans ?_⟩
  rw [Fintype.card_fin]
  exact (k φ).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Test.chebNorm_nonneg _))

theorem liouville (a : IsDivisor D) (b : IsDivisor V) (c : IsDivisor W) (h : Nef x) : ∃ y, Nef y ∧ ∃ C, ∀ u ∈ units P, ∀ Z, IsDivisor Z →
    (∀ p, 0 < D p → u p < V p → |Z p| ≤ |W p|) → deg (cl Z * (cl (fun p => max (min (D p) (V p - u p)) 0) * x)) ≤ C + 2 * deg (cl (fun p => |u p|) * y) := by
  obtain ⟨H, i, j⟩ : ∃ H, Dominates H D ∧ Dominates H V := let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, a.add_convex b.convex, a.convex.add_dominates b⟩
  obtain ⟨G, dom⟩ := c.abs
  have hH := i.convex.isDivisor
  refine ⟨_, h.cons dom.convex, deg (cl (fun p => 4 * |H p| + 3 * |D p| + 2 * |V p|) * (cl G * x)), fun u unit Z hZ le => ?_⟩
  have hu := IsDivisor.of_unit unit
  have all {u : P → ℝ} (a : IsDivisor u) : u ∈ under majorant := ⟨a, a.exists_le.imp fun _ => And.right⟩
  have m := i.min (v := fun p => V p - u p) (j.add_unit (neg_mem unit))
  replace m := m.max m.convex.dominates_zero
  have e := deg_apart (hZ.sub (c.abs.clip hZ)) ⟨_, m⟩ (.of_forall fun p => or_iff_not_imp_right.2 fun k =>
    sub_eq_zero.2 (clamp_eq_self_of_abs_le (le p (by clear * - k; grind) (by clear * - k; grind))).symm) x
  rw [cl_sub, sub_mul, map_sub, sub_eq_zero] at e
  refine e.trans_le (le_of_abs_le (((global P).dominated (all (c.abs.clip hZ)) (all c.abs) (.of_forall fun _ => abs_clip_le (abs_nonneg _)) m h).trans ?_))
  rw [Local.symm _ (all c.abs) (all m.convex.isDivisor)]
  refine le_of_abs_le (((global P).dominated (v := fun p => 4 * |H p| + 3 * |D p| + 2 * |V p| + 2 * |u p|) (all m.convex.isDivisor) (all (by fun_prop))
    (.of_forall fun p => by clear * -; grind (splits := 20)) dom h).trans_eq ?_)
  change deg (cl _ * _) = _
  rw [cl_add, add_mul, map_add, cl_mul]; simp

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]

variable (P) in
theorem isVertical_of_graph (σ : ℝ) {η : ℝ} (zη : 0 < η) : ∃ ε > 0, ∀ D V : P → ℝ, IsDivisor D → 0 ≤ D → IsDivisor V → (∀ p, pole p = 0 → 0 < D p →
    ∃ h, Stays (seen p h) ∧ |position h.1 - σ| ≤ ε ∧ graph (pair p).det (position h.1) * (1 + η) + D p ≤ V p ∧ V p ≤ duration (seen p h)) → IsVertical pole D := by
  obtain ⟨Φ, φ, A, cont, decay, norm, val⟩ := exists_theta (base n)
  have zA : 0 < A := by simpa using (decay 0).1.trans_le (decay 0).2
  obtain ⟨ε, zε, c, zc, ψ, smooth, compact, profiles⟩ := exists_profiles cont decay zη σ
  obtain ⟨H, _, hH, -, eH⟩ := (PairPlaces.dets P).flatOn_finite_band smooth compact
  refine ⟨ε, zε, fun D V hD D0 hV tube => ⟨convex_pole, fun _ => Chain.z_nonneg _, hD, D0, eq_zero_of_nef _ fun x nef => ?_⟩⟩
  rw [mul_assoc]
  refine ((nef.cons convex_pole).nonneg hD D0).eq_or_lt'.resolve_right fun pos => ?_
  obtain ⟨y, ny, C₀, bound⟩ := liouville hD (hV.sub hH.isDivisor) hV nef
  obtain ⟨C₁, z₁, size⟩ := size_nef ny
  have zd : (0 : ℝ) < fdeg n := mod_cast fieldDegree_pos n
  obtain ⟨C₂, total⟩ := (summable_exp_abs (c := -4⁻¹) (by simp)).mul_left (4 * c * C₁ * A)
  obtain ⟨R, S, small, many⟩ := exists_primes n ((|C₀| + 2 * C₂) / (deg (cl D * (cl pole * x)) / fdeg n))
  obtain ⟨s, sub, w, fast, ew, prof⟩ := profiles R
  obtain ⟨u, eu⟩ : ∃ u, u = fun p : P => ∑ j ∈ s, c * (1 + exp j) * (pair p).det.val (φ j) := ⟨_, rfl⟩
  have units (j) : (fun p : P => (pair p).det.val (φ j)) ∈ units P := (PairPlaces.dets P).unit _
  have unit : u ∈ Limit.units P := by rw [eu, ← sum_fn]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (units j)
  have sum {p : P} {h} (k : Stays (seen p h)) : HasSum (fun t => graph (pair p).det t * w t) (H p + u p) := by
    have fin := (pair p).isFinite_det.2 (isFinite_of_stays k)
    obtain ⟨M, le⟩ := (smooth.continuous.abs.mul (g := fun t => exp (-(t / 2))) (by fun_prop)).bddAbove_range_of_hasCompactSupport compact.abs.mul_right
    rw [← (eH p fin).1, eu]
    refine ((summable_graph (pair p).det_fixed (C := M) fun t => (mul_inv_le_iff₀ (exp_pos _)).1 (exp_neg _ ▸ le ⟨t, rfl⟩)).hasSum.add
      (hasSum_sum fun (j : ℤ) _ => (val j _ (pair p).det_fixed fin).mul_left _)).congr_fun fun t => ?_
    simp only [ew, mul_add (graph ..), mul_sum, mul_left_comm (graph ..)]
  have hX := (hD.min ((hV.sub hH.isDivisor).sub (.of_unit unit))).max .zero
  have v := (pair (Classical.choice (Divisors.nonempty P))).chain.prime
  obtain ⟨C, one, upper⟩ := IsProgression.exists_le fast
  have same := (isVertical_of_leg v (C := C) (hD.sub hX) (fun p => sub_nonneg.2 (max_le (min_le_left ..) (D0 p))) <| .of_forall fun p z l => by
    have le := le_mul_of_one_le_left l.le one
    suffices D p ≤ leg v p ∨ H p + u p + D p ≤ V p + C * leg v p by clear * - this l le; grind
    refine (le_or_gt _ _).imp_right fun big => ?_
    obtain ⟨h, k, near, i, j⟩ := tube p z (l.trans big)
    have nn := graph_nonneg (pair p).det (position h.1)
    have := upper (progression_of_stays v k l) (half_le_step v) l ((periods v k).1 (min_lt_of_left_lt (by nlinarith))) nn (sum k)
    linarith [mul_le_mul_of_nonneg_left (prof _ near).1 nn]).eq x
  have key := bound u unit (fun p => ∑ v ∈ S, leg v p) (((IsDivisor.of_unit (unit_legs S)).add (convex_pole.isDivisor.const_mul _)).congr
      fun _ => sub_add_cancel ..) fun p l lt => by
    obtain e | ne := eq_or_ne (∑ v ∈ S, leg v p) 0
    · simp only [e, abs_zero, abs_nonneg]
    obtain ⟨v, m, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
    have z := (leg_nonneg v p).lt_of_ne' ne
    have z' := pos_of_mul_pos_left z (step_pos' v).le
    obtain ⟨h, k, near, -, j⟩ := tube p (sharp_of_zFin z') l
    have low := (progression_of_stays v k z).min_le (step_pos' v) (small v m) (graph_nonneg _) fast (prof _ near).2 (sum k)
    rw [(periods v k).1 (by linarith), min_self] at low
    rw [sum_eq_single_of_mem v m fun w _ ne => mul_eq_zero_of_left (Chain.zFin_of_ne _ (prime_of_zFin z' ▸ ne)) _]
    exact abs_le_abs_of_nonneg z.le (by linarith)
  have cost : deg (cl (fun p => |u p|) * y) ≤ C₂ * exp (7 / 4 * R) := by
    refine (ny.mono (IsDivisor.of_unit unit).abs (.sum (s := s) fun j => (IsDivisor.of_unit (units j)).abs.const_mul (c * (1 + exp j))) fun p =>
      eu ▸ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by rw [abs_mul, abs_of_nonneg (by positivity)])).trans ?_
    grw [← sum_fn, map_sum, sum_mul, map_sum, ← sum_le_hasSum s (fun _ _ => by positivity) total, sum_mul]
    refine sum_le_sum fun j m => ?_
    have l : |(j : ℝ)| ≤ R := mod_cast abs_le.2 (mem_Icc.1 (sub m))
    generalize (j : ℝ) = j at l ⊢
    have a : (1 + exp j) * (1 + exp (-j)) ≤ 4 * exp |j| := by
      linarith [one_le_exp (abs_nonneg j), exp_le_exp.2 (le_abs_self j), exp_le_exp.2 (neg_le_abs j), show exp j * exp (-j) = 1 by simp [← exp_add]]
    grw [cl_mul, smul_mul_assoc, map_smul, smul_eq_mul, size, norm, ← l, mul_assoc _ (exp (_ * _)), ← exp_add,
      show |j| * -4⁻¹ + 7 / 4 * |j| = |j| / 2 + |j| by ring, exp_add]
    linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ c * C₁ * A * exp (|j| / 2) by positivity)]
  have e := cl_unit (unit_legs (P := P) S)
  rw [cl_sub, cl_mul, sub_eq_zero] at e
  rw [mul_assoc, cl_sub, sub_mul, map_sub, sub_eq_zero] at same
  rw [e, smul_mul_assoc, map_smul, mul_left_comm, ← same, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc] at key
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at many
  linarith [le_abs_self C₀, le_mul_of_one_le_right (abs_nonneg C₀) (one_le_exp (x := 7 / 4 * R) (by positivity))]

end FormsAsCovers.Graph

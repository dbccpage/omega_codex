import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.EntryTimes

noncomputable section
namespace FormsAsCovers.Tests.Flat
open Grand Grand.Limit Tube Set Metric Filter Topology MeasureTheory Real
variable {n : ℕ} {P : Type} [Divisors P] {t l : Fin n → ℤ} {w σ : ℝ} {g h : Label n}

theorem compact_β (hw : 0 < w) : HasCompactSupport (β (n := n) w) :=
  .intro (isCompact_closedBall 0 w) fun _ m => β_eq_zero hw (le_of_lt (by simpa using m))

variable (n) in
theorem lipschitz_β (hw : 0 < w) : ∃ K, LipschitzWith K (β (n := n) w) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (compact_β hw) (((Entry.round _ w).smooth 1).comp PiLp.contDiff_toLp) (by simp)

theorem exists_coef (l : Fin n → ℤ) : ∃ w > 0, w ≤ 8⁻¹ ∧ ∃ K, ∃ S ∈ 𝓝 std, LipschitzOnWith K (fun g => (2 * coef w g l)⁻¹) S ∧
    ∀ g ∈ S, coef w g l ∈ Ioo 0 (coef w std l + 1) := by
  have : ∀ᶠ s in 𝓝 0, 0 ≤ cos (2 * π * s ⬝ᵥ int l) := (Continuous.tendsto' (by fun_prop) 0 1 (by simp)).eventually_const_le one_pos
  obtain ⟨w, sub, small, (hw : 0 < w)⟩ := (((eventually_closedBall_subset this).filter_mono nhdsWithin_le_nhds).and
    ((eventually_small 1 (r := 8⁻¹)).and self_mem_nhdsWithin)).exists
  rw [one_mul] at small
  have pos : 0 < coef w std l := by
    simp only [coef, comb_std]
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) (by fun_prop) (compact_β hw).mul_left (fun s => ?_)
      (by simp [β, (Entry.isBump_round hw).zero])
    obtain k | k := le_total ‖s‖ w
    · exact mul_nonneg (sub (by simpa)) ((Entry.isBump_round hw).nonneg _)
    · simp [β_eq_zero hw k]
  obtain ⟨K, L⟩ := lipschitz_β n hw
  have e {g : Label n} (d : n * dist g std ≤ 8⁻¹) : ∫ s in cube _, cos (2 * π * s ⬝ᵥ int l) * β w (comb g s) = coef w g l :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun s m => by
      rw [β_eq_zero hw (by linarith [norm_comb d s, not_le.1 (mem_closedBall_zero_iff.not.1 m)]), mul_zero]
  have A : LipschitzOnWith (K * n) (coef w · l) {g | n * dist g std ≤ 8⁻¹} := .of_dist_le_mul fun g a h b => by
    rw [← e a, ← e b, dist_eq_norm, ← integral_sub integrable_cube integrable_cube, ← integral_const_cube (ι := Fin n) (_ * dist g h)]
    refine norm_integral_le_of_norm_le integrable_cube (ae_restrict_of_forall_mem isCompact_cube.measurableSet fun s m => ?_)
    grw [← mul_sub, norm_mul, ← dist_eq_norm, L.dist_le_mul, dist_comb, norm_eq_abs, abs_cos_le_one,
      (mem_closedBall_zero_iff.1 m).trans (c := 1) (by norm_num)]
    simp [mul_assoc]
  obtain ⟨K', S, m, B⟩ := ContDiffAt.exists_lipschitzOnWith (𝕂 := ℝ) (f := fun x : ℝ => (2 * x)⁻¹) (x := coef w std l) (by fun_prop (disch := positivity))
  have N := eventually_dist (n := n) n (r := 8⁻¹)
  exact ⟨w, hw, small, _, _, inter_mem N (A.continuousOn.continuousAt N (inter_mem m (Ioo_mem_nhds pos (lt_add_one _)))),
    B.comp (A.mono inter_subset_left) fun _ k => k.2.1, fun _ k => k.2.2⟩

theorem age_neg (c : Chain n) (l) : age c (-l) = age c l := by simp [age, enter]

variable (w) (T : (Fin n → ℝ) → ℝ) (y : (Fin n → ℤ) → ℝ) (t l h) in
def guess (s : Fin n → ℝ) : ℝ := T (comb h s) - y t + ∑ k ∈ Finset.Icc (-1) 1, β w (comb h (int k) - comb h s) * (y t - y k)

variable (l) in
def isolate (σ : ℝ) (Q : (Fin n → ℝ) → ℝ) : ℝ := -2 * σ * (∫ s in cube _, cos (2 * π * two s ⬝ᵥ int l) * Q (two s)) - ∑ i, Q (Pi.single i 1)

theorem isolate_sub (s : σ = 1 ∨ σ = -1) {Q Q' : (Fin n → ℝ) → ℝ} (a : Continuous Q) (b : Continuous Q') {e} (h : ∀ s, ‖s‖ ≤ 1 → |Q s - Q' s| ≤ e) :
    |isolate l σ Q - isolate l σ Q'| ≤ (2 + n) * e := by
  have x := norm_integral_le_of_norm_le (f := fun s => cos (2 * π * two s ⬝ᵥ int l) * (Q (two s) - Q' (two s))) (g := fun _ => 1 * e) integrable_cube
    (ae_restrict_of_forall_mem isCompact_cube.measurableSet fun s m => norm_mul_le_of_le (abs_cos_le_one _) (h _ (norm_two_le m)))
  have y := norm_sum_le_of_le .univ (f := fun i : Fin n => Q (std i) - Q' (std i)) fun i _ => h _ norm_std.le
  simp only [mul_sub, integral_const_cube, norm_eq_abs, Finset.sum_sub_distrib, Fin.sum_const, nsmul_eq_mul, std] at x y
  rw [integral_sub integrable_cube integrable_cube] at x
  rw [abs_le] at x y ⊢
  obtain rfl | rfl := s <;> constructor <;> simp only [isolate] <;> linarith

theorem Expands.isolate {T y b K} (E : Expands w T g y b) (cT : Continuous T) (s : σ = 1 ∨ σ = -1) (L : LipschitzWith K (β (n := n) w)) (ht : t ≠ 0)
    (hl : l ≠ 0) (d : n * dist h std ≤ 8⁻¹) (d' : 2 * n * dist h g * ‖int l‖ ≤ 4⁻¹) :
    ∃ x ≤ σ * (b l + b (-l) - 2 * y t) * coef w g l, (h = g → x = σ * (b l + b (-l) - 2 * y t) * coef w g l) ∧
      |isolate l σ (guess t w h T y) - x| ≤ (2 + n) * ∑ k ∈ Finset.Icc (-1) 1, K * dist (comb h (int k)) (comb g (int k)) * |y t - y k| := by
  have S := E.series ht h
  have a := abs_le.1 (S.second hl (by positivity) d')
  simp only [show coef w g (-l) = coef w g l by simp [coef], mul_comm (rest ..)] at a
  refine ⟨_, ?_, ?_, isolate_sub s (by unfold guess; fun_prop) S.continuous fun s k => ?_⟩
  · rw [Flat.isolate]; obtain rfl | rfl := s <;> linarith
  · rintro rfl
    have z i : rest w T h y (y t) (comb h (Pi.single i 1)) = 0 := int_single ▸ E.rest_int ..
    simp only [Flat.isolate, z, Finset.sum_const_zero] at a ⊢
    obtain rfl | rfl := s <;> linarith
  rw [E.rest_short _ (by linarith [norm_comb d s]), guess, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_le (E := ℝ) _ fun k _ => ?_
  rw [mul_comm (y t - y k), ← sub_mul]
  exact norm_mul_le_of_le (L.dist_le_mul_of_le (dist_sub_right ..).le) le_rfl

variable (n) in
def Short : Type := (Finset.Icc (-1 : Fin n → ℤ) 1).erase 0 deriving Fintype

theorem Short.ne_zero (k : Short n) : k.1 ≠ 0 := Finset.ne_of_mem_erase k.2

theorem Short.dist_le (k : Short n) : dist (comb g (int k.1)) (int k.1) ≤ n * dist g std := by
  have a : ‖int k.1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [int_apply, norm_eq_abs]
    exact mod_cast abs_le.2 ((Finset.mem_Icc.1 (Finset.mem_of_mem_erase k.2)).imp (· i) (· i))
  simpa using (dist_comb g std (int k.1)).trans (mul_le_of_le_one_right (by positivity) a)

theorem when_sub_le {c : Chain n} {k r C} (st : Stays (seen c g)) (e : ∀ k ≠ 0, arrive c (comb g (int k)) = r - age (seen c g) k) (ht : t ≠ 0) (hk : k ≠ 0)
    (le : age (seen c g) t + age (seen c g).mirror l ≤ C * duration (seen c g)) :
    |when c g t - when c g k| ≤ (1 + |C|) * (r + duration (seen c g) - arrive c (comb g (int k))) := by
  simp only [when, ht, hk, ite_false, e t ht, e k hk]
  have u := le.trans (mul_le_mul_of_nonneg_right (le_abs_self C) st.duration_pos.le)
  rw [abs_le]
  constructor <;> linarith [st.duration_pos, st.age_nonneg t, st.age_nonneg k, st.mirror.age_nonneg l, mul_nonneg (abs_nonneg C) (st.age_nonneg k)]

theorem isolate_le {c : Chain n} {K C} (st : Stays (seen c g)) (hw : 0 < w) (narrow : w ≤ 8⁻¹) (cT : Continuous (T c w)) (s : σ = 1 ∨ σ = -1)
    (L : LipschitzWith K (β (n := n) w)) (ht : t ≠ 0) (hl : l ≠ 0) (d : n * dist g std ≤ 8⁻¹)
    (le : age (seen c g) t + age (seen c g).mirror l ≤ C * duration (seen c g)) :
    isolate l σ (guess t w g (T c w) (when c g)) = σ * (2 * coef w g l * (duration (seen c g) + age (seen c g) t + age (seen c g).mirror l)) ∧
    ∃ b, (∀ k : Short n, EntersWithoutShortVector c (comb g (int k.1)) b) ∧ ∀ h, n * dist h std ≤ 8⁻¹ → 2 * n * dist h g * ‖int l‖ ≤ 4⁻¹ →
      isolate l σ (guess t w h (T c w) (when c g)) ≤ isolate l σ (guess t w g (T c w) (when c g)) + ((2 + n) * K * (1 + ‖C‖₊) : NNReal) *
        ∑ k : Short n, (b - arrive c (comb g (int k.1))) * min 1 ((1 : NNReal) * dist (comb h (int k.1)) (comb g (int k.1))) := by
  obtain ⟨r, E, lone⟩ := exists_expands st hw narrow d
  obtain ⟨x, -, ex, top⟩ := E.isolate cT s L ht hl d (by simp)
  simp only [dist_self, mul_zero, zero_mul, Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero, ex rfl] at top
  refine ⟨?_, _, fun k => (lone _ k.ne_zero).2, fun h a b => ?_⟩
  · simp only [top, when, ht, ite_false, (lone t ht).1, age_neg]; ring
  obtain ⟨x, lx, -, err⟩ := E.isolate cT s L ht hl a b
  rw [← Finset.sum_erase (a := 0) _ (by simp), ← Finset.sum_coe_sort] at err
  refine (sub_le_iff_le_add'.1 (le_of_abs_le err)).trans (add_le_add (lx.trans top.ge) ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun (k : Short n) _ => ?_
  grw [when_sub_le st (fun k z => (lone k z).1) ht k.ne_zero le]
  rw [NNReal.coe_one, one_mul, min_eq_right ((dist_triangle_right _ _ (int k.1)).trans (by linarith only [k.dist_le.trans a, k.dist_le.trans d]))]
  exact le_of_eq (by push_cast; rw [norm_eq_abs]; ring)

theorem fam_isolate {Z} {T : P → _ → ℝ} {y : P → _ → ℝ} (fT : FlatFam Z fun v p => T p v) (F₀ : FlatAt Z (y · t))
    (F : ∀ k ∈ Finset.Icc (-1) 1, FlatAt Z (y · k)) : FlatFam Z fun h p => isolate l σ (guess t w h (T p) (y p)) := by
  have a := fT.comp (k := fun x : Label n × _ => comb x.1 x.2) (by fun_prop)
  have b := FlatFam.sum _ fun k m => (FlatFam.const (F₀.sub (F k m))).mul (k := fun x : Label n × _ => β w (comb x.1 (int k) - comb x.1 x.2)) (by fun_prop)
  have G := (a.sub (.const F₀)).add b
  have c := (G.comp (k := fun x : Label n × _ => (x.1, two x.2)) (by fun_prop)).mul (k := fun x => cos (2 * π * two x.2 ⬝ᵥ int l)) (by fun_prop)
  have d := FlatFam.integral (f := fun h s p => cos (2 * π * two s ⬝ᵥ int l) * guess t w h (T p) (y p) (two s)) c
  have e := (d.mul (k := fun _ => -2 * σ) continuous_const).sub (.sum .univ fun i _ => G.comp (.prodMk_left (Pi.single i 1)))
  exact e

theorem IsUnits.flat_link {c : P → Chain n} (U : IsUnits c) (ht : t ≠ 0) (hl : l ≠ 0) : ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Near c ε Z g → ∀ C,
    (∀ p ∈ Z, age (seen (c p) (g p)) t + age (seen (c p) (g p)).mirror l ≤ C * duration (seen (c p) (g p))) →
    FlatAt Z fun p => duration (seen (c p) (g p)) + age (seen (c p) (g p)) t + age (seen (c p) (g p)).mirror l := by
  obtain ⟨w, hw, narrow, _, S, mS, L, co⟩ := exists_coef l
  obtain ⟨K, Lβ⟩ := lipschitz_β n hw
  filter_upwards [U.flat_weight_on mS L, eventually_near mS, U.flat_arrive ht, eventually_all.2 fun k : Short n => U.flat_arrive k.ne_zero, eventually_fine (n := n),
    eventually_small n (r := 16⁻¹), eventually_small (4 * n * ‖int l‖) (r := 4⁻¹), self_mem_nhdsWithin]
    with ε weight near Ft Fk d ε₁ ε₂ (ε₀ : 0 < ε) Z g N C le
  have ages {p} (m : p ∈ Z) := And.intro (N.stays m).duration_pos (And.intro ((N.stays m).age_nonneg t) ((N.stays m).mirror.age_nonneg l))
  suffices ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ConvexAt Z fun p =>
      σ * (2 * coef w (g p) l * (duration (seen (c p) (g p)) + age (seen (c p) (g p)) t + age (seen (c p) (g p)).mirror l)) by
    refine (weight Z g N _ (2 * (coef w std l + 1) * (1 + C)) ⟨(this 1 (.inl rfl)).congr fun _ _ => (one_mul _).symm,
      (this (-1) (.inr rfl)).congr fun _ _ => neg_eq_neg_one_mul _⟩ fun p m => ?_).congr fun p m => ?_ <;>
      obtain ⟨a, b⟩ := co _ (near (N.dist_le m))
    · obtain ⟨_, _, _⟩ := ages m
      rw [abs_of_nonneg (by positivity), mul_assoc _ (1 + C)]
      exact mul_le_mul (by linarith) (by linarith [le p m]) (by positivity) (by linarith)
    · exact (inv_mul_cancel_left₀ (by positivity) _).symm
  intro σ s
  obtain ⟨Y, -, eY, H⟩ := exists_convexAt (α := closedBall (std (n := n)) ε) (f := fun (k : Short n) a => comb a.1 (int k.1)) (fun _ => U)
    (fun k => one_le_int k.ne_zero) (fun _ => by fun_prop) fun k a => k.dist_le.trans (by grw [mem_closedBall.1 a.2, ε₁])
  choose! top b lone err using fun p (m : p ∈ Z) =>
    isolate_le (N.stays m) hw narrow ((U.fam_T w Z).1.continuous m) s Lβ ht hl (d (N.dist_le m)) (le p m)
  have F₀ : FlatAt Z fun p => when (c p) (g p) t := by simpa [when, ht] using Ft Z g N
  have F k (m : k ∈ Finset.Icc (-1) 1) : FlatAt Z fun p => when (c p) (g p) k := by
    by_cases z : k = 0 <;> simp only [when, z, ite_true, ite_false]
    exacts [.zero, Fk ⟨k, Finset.mem_erase_of_ne_of_mem z m⟩ Z g N]
  have G := (fam_isolate (l := l) (σ := σ) (w := w) (y := fun p => when (c p) (g p)) (U.fam_T w Z) F₀ F).1.comp
    (continuous_subtype_val (p := (· ∈ closedBall std ε)))
  have cY k : ConvexAt Z (Y k) := (Fk k Z g N).1.congr fun p m => eY k p ⟨g p, N.dist_le m⟩ _ (lone p m k)
  obtain ⟨v, cv, e⟩ := H ((2 + n) * K * (1 + ‖C‖₊)) 1 Z (fun a p => isolate l σ (guess t w a.1 (T (c p) w) (when (c p) (g p)))) (fun _ => 0)
    (.add (.add (.const (.of .zero)) G) (.const (.mul (by positivity) (.sum cY))))
    (fun p m k => (lone p m k).sharp) ⟨std, mem_closedBall_self ε₀.le⟩
  refine ⟨v, cv, fun p m => ?_⟩
  rw [(e p m).2 ⟨g p, N.dist_le m⟩ (fun _ => b p) (lone p m) fun a => err p m a.1 (d a.2) ?_, top p m, zero_add]
  grw [dist_triangle_right a.1 _ std, mem_closedBall.1 a.2, N.dist_le m]
  linarith only [ε₂]

end FormsAsCovers.Tests.Flat

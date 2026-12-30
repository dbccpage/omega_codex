import Gln.GaussianModel.TensorProducts.Cycles.Wall.Defs
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Points

noncomputable section
open Grand Grand.𝔸 Grand.Limit Finset
open GaussianTensorProducts.Window (admissibleWindowData₂ IsNear Patch span opens)
open scoped RealInnerProductSpace
namespace GaussianTensorProducts.Cycle.Wall

variable {n j : ℕ} {c : Chain n} {x top ε ε' s : ℝ} {t t' : Fin n → Fin n → 𝔸} {l : Fin n} {u v : Fin n → 𝔸}

theorem one_le_skew (n) : (1 : ℝ) ≤ skew n := Nat.one_le_cast.2 (show 0 < skew n by unfold skew; positivity)

theorem narrow_le (n) : 100 * (skew n ^ 2 * narrow n) ≤ (admissibleWindowData₂ n).ε ∧ 100 * (skew n * narrow n) ≤ (admissibleWindowData₂ n).ε ∧ 100 * narrow n ≤ (admissibleWindowData₂ n).ε ∧ 100 * narrow n ≤ 1 := by
  have a := one_le_skew n
  have b := le_mul_of_one_le_left (narrow_pos n).le a
  have e : 100 * (skew n ^ 2 * narrow n) = min (admissibleWindowData₂ n).ε 1 := by unfold narrow; field_simp
  have := le_min_iff.1 e.le
  refine ⟨this.1, ?_, ?_, ?_⟩ <;> nlinarith

theorem norm_le_sum (v : Euc (Fin n)) : ‖v‖ ≤ ∑ k, |v k| := abs_le_of_sq_le_sq' (by
  simpa [EuclideanSpace.norm_sq_eq] using sum_sq_le_sq_sum_of_nonneg (s := univ) fun k _ => abs_nonneg (v k)) (by positivity) |>.2

theorem norm_le {v : Euc (Fin n)} (h : ∀ k, |v k| ≤ 3) : ‖v‖ ≤ 3 * n := (norm_le_sum v).trans ((sum_le_sum fun k _ => h k).trans (by simp [mul_comm]))

theorem near_spec (h : IsNear ε l u) (e : ε ≤ 1 / 2) : real u ≠ 0 ∧ ‖real u‖ ≤ 3 * n := by
  refine ⟨fun z => ?_, norm_le fun k => ?_⟩
  · have := h.high l le_rfl; rw [z] at this; norm_num at this; linarith
  have a := h.low k; have b := h.high k; grind

theorem near_mono (h : IsNear ε l u) (e : ε ≤ ε') : IsNear ε' l u := ⟨h.int, h.low, fun k m => (h.high k m).trans e, h.residue⟩

theorem close_apply {N} (h : Close N ε u v) (k) : |real u k - real v k| ≤ ε := (PiLp.norm_apply_le (real u - real v) k).trans h.le

theorem near_close (h : IsNear ε l v) (low : ∀ k < l, |real v k| ≤ 3 / 2) (e : ε ≤ 1 / 2) (a : Close 2 ε u v) : IsNear (2 * ε) l u where
  int := by simpa using add_mem (lattice_le_one a.mem) h.int
  low k m := by linarith [low k m, close_apply a k, abs_sub_abs_le_abs_sub (real u k) (real v k)]
  high k m := (abs_sub_le _ (real v k) _).trans (by linarith [h.high k m, close_apply a k])
  residue k m := by simpa using add_mem (show finite u k - finite v k ∈ multiples 2 from mod_cast mem_lattice.1 a.mem k) (h.residue k m)

theorem span_le (h : ∀ l : Fin n, l < j → real (t l) ∈ points c s) : span j t ≤ points c s := (AddSubgroup.closure_le _).2 (Set.image_subset_iff.2 h)

theorem exists_opens_le (d : (admissibleWindowData₂ n).Deep c x top ε j t) (e : ε ≤ 2 * narrow n) (h : Patch c x ε' j t') (e' : ε' ≤ 2 * narrow n) (lt : l < j) :
    ∃ k : Fin n, k < j ∧ opens c x (t k) ≤ opens c x (t' l) := by
  obtain ⟨-, a, -, b⟩ := narrow_le n
  obtain ⟨k, m, least⟩ := exists_min_image {k : Fin n | k < j} (opens c x <| t ·) ⟨l, by simpa⟩
  obtain ⟨near, s, early, mem⟩ := h l lt
  obtain ⟨ne, size⟩ := near_spec near (by linarith)
  have mem : real (t' l) ∈ points c s := ⟨_, mem, rfl, near.int⟩
  refine ⟨k, by simpa using m, sub_le_sub_left ((FormsAsCovers.Tube.mem_points_iff ne mem).1 (span_le (fun i lt => ?_) ((admissibleWindowData₂ n).mem_span d early mem ?_ fun i le => ?_))) _⟩
  · obtain ⟨near, s, -, mem⟩ := d.patch i lt
    exact (FormsAsCovers.Tube.mem_points_iff (near_spec near (by linarith)).1 ⟨_, mem, rfl, near.int⟩).2 ((sub_le_sub_iff_left x).1 (least i (by simpa)))
  · have : (n : ℝ) ≤ skew n := Nat.cast_le.2 (n.le_succ.trans (Nat.le_mul_of_pos_right _ (by positivity)))
    have z := narrow_pos n
    grw [e, size, this]; nlinarith [one_le_skew n]
  have := near.high i (by omega)
  rw [ite_eq_right (by omega), sub_zero] at this; linarith

structure IsCentre (u : Fin n → Fin n → ℝ) : Prop where
  le (l k) : |u l k| ≤ 2
  dual (a) : ∃ ξ : Euc (Fin n), ξ a = 1 ∧ ∑ k, |ξ k| ≤ skew n ∧ ∀ l, ∑ k, ξ k * u l k = if l = a then 1 else 0

theorem isCentre {u : Fin n → Fin n → ℝ} (h : IsUnipotent (Matrix.of u).transpose) (le : ∀ l k, |u l k| ≤ 2) : IsCentre u := by
  have one : (Matrix.of u).transpose.det = 1 := (Matrix.det_of_isUpperTriangular h.1).trans (prod_eq_one fun i _ => h.2 i)
  let g : GL (Fin n) ℝ := .mkOfDetNeZero _ (one ▸ one_ne_zero)
  refine ⟨le, fun a => ⟨.toLp 2 (g⁻¹.1 a), ((unipotents n ℝ).inv_mem (x := g) h).2 a, ?_, fun l => ?_⟩⟩
  · refine (sum_le_sum (g := fun _ => (n.factorial * 2 ^ n : ℝ)) fun k _ => ?_).trans (by simp [skew, add_mul])
    have e : g⁻¹.1 = (Matrix.of u).transpose.adjugate := by rw [Matrix.coe_units_inv, Matrix.inv_def, show g.1.det = 1 from one]; simp [g]
    rw [e, WithLp.ofLp_toLp, Matrix.adjugate_apply]
    simpa using Matrix.det_le (abv := .abs) (A := (Matrix.of u).transpose.updateRow k (Pi.single a 1)) (x := 2) fun i j => by
      rw [Matrix.updateRow_apply, Pi.single_apply]; split_ifs <;> simp [le]
  exact (congr_fun₂ g.inv_mul a l).trans (by simp [Matrix.one_apply, eq_comm])

variable (n) in
theorem exists_centres : ∃ s : Finset (Fin n → Fin n → ℝ), (∀ u ∈ s, IsCentre u) ∧
    ∀ {ε} {j : ℕ} {t : Fin n → Fin n → 𝔸}, ε ≤ narrow n → (∀ l : Fin n, l < j → IsNear ε l (t l)) →
      ∃ u ∈ s, ∀ l : Fin n, l < j → ∀ k, |real (t l) k - u l k| ≤ 2 * narrow n := by
  obtain ⟨s, sub, fin, cover⟩ := Metric.finite_approx_of_totallyBounded (s := {u : Fin n → Fin n → ℝ | IsCentre u})
    ((isCompact_closedBall 0 2).totallyBounded.subset fun u h => by simpa [pi_norm_le_iff_of_nonneg] using h.le) _ (narrow_pos n)
  refine ⟨fin.toFinset, by simpa, fun {ε j t} e h => ?_⟩
  let v (l k : Fin n) : ℝ := if l < j ∧ k < l then real (t l) k else if k = l then 1 else 0
  obtain ⟨u, m, near⟩ := Set.mem_iUnion₂.1 (cover (isCentre (u := v) ⟨fun k l (h : l < k) => by simp [v, h.not_gt, h.ne'], by simp [v]⟩ fun l k => by
    unfold v; split_ifs with x; exacts [(h l x.1).low k x.2, by simp, by simp]))
  refine ⟨u, by simpa, fun l lt k => ?_⟩
  have a : |v l k - u l k| ≤ narrow n := (dist_le_pi_dist (v l) (u l) k).trans ((dist_le_pi_dist v u l).trans (le_of_lt near))
  have b : |real (t l) k - v l k| ≤ narrow n := by
    obtain x | x := lt_or_ge k l
    · simp [v, x, lt, (narrow_pos n).le]
    simpa [v, x.not_gt] using ((h l lt).high k x).trans e
  linarith [abs_sub_le (real (t l) k) (v l k) (u l k)]

variable (n) in
theorem exists_testObject_le (k : ℕ) : ∃ C ≥ 0, ∀ {c : Chain n} {x top ε j t s} {W : ℝ} (ξ v), (admissibleWindowData₂ n).Deep c x top ε j t → 2 ≤ W → ε * W ^ 2 ≤ (admissibleWindowData₂ n).ε → s < x →
    real v ∈ points c s → real v ∉ span j t → (1 + ‖real v‖) ^ (n + 2) * |(admissibleWindowData₂ n).probe j W ξ v| ≤ C / W ^ k := by
  obtain ⟨C, h⟩ := (admissibleWindowData₂ n).windowTest_decay (n + 2 + k)
  refine ⟨2 ^ k * |C|, by positivity, fun {c x top ε j t s W} ξ v d two small early mem out => ?_⟩
  obtain ⟨i, far⟩ : ∃ i : Fin n, W / 2 ≤ 1 + ‖real v‖ + if j ≤ i.1 then W * |real v i| else 0 := by
    contrapose! out
    obtain rfl | pos := n.eq_zero_or_pos
    · exact Subsingleton.elim 0 (real v) ▸ zero_mem _
    refine (admissibleWindowData₂ n).mem_span d early mem (le_trans (mul_le_mul_of_nonneg_left ?_ d.nonneg) small) fun i le => ?_
    · have := (le_add_of_nonneg_right (by positivity)).trans_lt (out ⟨0, pos⟩); nlinarith
    have := out i; rw [ite_eq_left le] at this; nlinarith [norm_nonneg (real v)]
  have := (h j W ξ v i two).trans (le_abs_self C)
  rw [pow_add _ (n + 2)] at this
  have : (1 + ‖real v‖) ^ (n + 2) * (W / 2) ^ k * |(admissibleWindowData₂ n).probe j W ξ v| ≤ |C| := le_trans (by gcongr ?_ ^ _ * ?_ ^ _ * _; exact le_add_of_nonneg_right (by positivity)) this
  grw [← this, div_pow]; exact le_of_eq (by field_simp)

theorem abs_theta_sub_le {ψ : Test (Fin n) ℝ} {δ : ℝ} (z : c.z = 0) (k : Window.IsCut c x) (level : ψ.level = 1) (early : s < x) (sub : span j t ≤ points c s) (pos : 0 ≤ δ)
    (h : ∀ v, real v ∈ points c s → real v ∉ span j t → (1 + ‖real v‖) ^ (n + 2) * |ψ v| ≤ δ) :
    |Window.theta j t ψ - c.mass 1 s ψ| ≤ δ * (2 * 5 ^ n) := by
  classical
  have clean : Clean c (1 / 2) x := fun s l => ⟨k.atomic l, fun u m a => k.clean l m fun i => (PiLp.norm_apply_le u i).trans (by linarith)⟩
  let g (u : Euc (Fin n)) := ψ (vec u 0)
  have a : HasSum (Set.indicator (points c s) g) (c.mass 1 s ψ) := by
    convert (Ages.Off.hasSum (ψ := ψ) ⟨z, level ▸ c.leg_prime.not_dvd_one⟩ (k.atomic early) early).add (hasSum_ite_eq 0 (ψ 0)) using 1
    · ext u
      obtain rfl | ne := eq_or_ne u 0
      · simp [g, early.not_ge]
      simp only [le_ageOf_iff ne early, ne, ite_false, add_zero, Set.indicator, SetLike.mem_coe]
      split_ifs with m
      · simpa [Ages.cleared, level, g] using (ψ.hasLevel.periodic (x := located c u) (y := vec u 0) rfl (by simpa [level] using (located_mem ne m).1)).symm
      rfl
    simp
  obtain ⟨b, le⟩ := clean.summable (by simp) (f := Set.indicator (points c s \ span j t) g) pos
    (fun u e => Set.indicator_of_notMem (fun m => (ageOf_pos_iff.2 ⟨fun e => m.2 (e ▸ zero_mem _), s, early, m.1⟩).ne' e) _) fun u _ => by
      rw [Set.indicator_apply]; split_ifs with m; exacts [h (vec u 0) m.1 m.2, by simpa]
  have e := (show Window.theta j t ψ = _ from _root_.tsum_subtype (span j t : Set (Euc (Fin n))) g).trans ((a.sub b.hasSum).congr_fun fun u => by
    simp [Set.indicator_sdiff (SetLike.coe_subset_coe.2 sub)]).tsum_eq
  rw [e, sub_sub_cancel_left, abs_neg]
  exact le.trans_eq (by norm_num)

end GaussianTensorProducts.Cycle.Wall

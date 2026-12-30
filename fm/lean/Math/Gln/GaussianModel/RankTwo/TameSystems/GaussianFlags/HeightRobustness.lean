import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.SemistableChains
import Gln.GaussianModel.MaassForms.Variety.Degree.Family

namespace Maass.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Set Varieties.Printed.Sheaves Varieties.Printed.Counting

variable {L : Lin} [World L] {x y : GaussianFoundations.Flag (L.Sub Unit)} {A B Z : L.Sub Unit} {S : Set Site} {a b T η Λ ρ : ℝ} {d : ℕ}
  {Φ : (ℝ → L.Sub Unit → ℝ) → ℝ}

theorem Chain.weight_le_add {μ : ℝ} (c : Chain S T η ⊥ ⊤ Φ) (l : 0 ≤ Λ) (m : 0 ≤ μ) (h : ∀ s : ℝ, |s| ≤ T → |s| ≤ Λ + μ * s ^ 2) (Y Z) :
    Φ (weight Y) ≤ Φ (weight Z) + Λ * dist Y Z + μ * Φ square := by
  have := c.weight_sub_le l m h Y Z
  simp at this
  rw [show dist Y Z = rk (Y ⊔ Z) - rk (Y ⊓ Z) by simp only [dist_eq_excess_add_excess, exc, sup_comm Z]; linarith [rk_sup_add_inf Y Z]]
  linarith

theorem exists_piece (q : IsSubbundlePair A B) (o : On S A) (o' : On S B) (lo : SlopesGe 0 A B a) (hi : SlopesLe 0 A B b) (h : -T ≤ a ∧ a ≤ b ∧ b ≤ T ∧ b ≤ a + η) :
    ∃ Φ, Chain S T η A B Φ := by
  obtain ⟨s, m, e⟩ := intermediate_value_Icc h.2.1 (f := (· * (rk B - rk A))) (by fun_prop)
    ⟨slopesGe_zero.1 lo A q.1 le_rfl q.le, slopesLe_zero.1 hi B q.2 q.le le_rfl⟩
  exact ⟨_, .piece s q o o' (by grind) e.symm (hi.mono (by grind))⟩

theorem exists_chain (e : 0 < η) (t : 0 ≤ T) (a : Gentle T A) (b : Gentle T B) (l : A ≤ B) (o : On S A) (o' : On S B) : ∃ Φ, Chain S T η A B Φ := by
  have lo (A) : SlopesGe 0 A B (-T) := slopesGe_zero.2 fun X x _ => slopesGe_zero.1 b.ge X x bot_le
  have sub {A B C : L.Sub Unit} {c} (h : SlopesLe 0 A B c) (l : C ≤ B) : SlopesLe 0 A C c := fun X x p q => h X x p (q.trans l)
  obtain ⟨n, h⟩ := exists_nat_ge (2 * T / η)
  suffices ∀ (n : ℕ) A c, IsSubbundlePair A B → On S A → SlopesLe 0 A B c → -T ≤ c → c ≤ T → c ≤ n * η - T → ∃ Φ, Chain S T η A B Φ from
    this n A T ⟨a.bdl, b.bdl, l⟩ o (sub a.le le_top) (by linarith) le_rfl (by linarith [(div_le_iff₀ e).1 h])
  intro n
  induction n with intro A c q o hi u v w
  | zero => exact exists_piece q o o' (lo A) hi (by grind)
  | succ n ih =>
    by_cases z : c ≤ -T + η
    · exact exists_piece q o o' (lo A) hi (by grind)
    have p := on_step q o o' (c - η)
    obtain ⟨_, f⟩ := exists_piece (T := T) (η := η) (subquotient_left_step q _) o p (slopesGe_step q _) (sub hi (step_le q _)) (by grind)
    obtain ⟨_, g⟩ := ih _ _ (subquotient_step_right q _) p (slopesLe_step q _) (by grind) (by grind) (by grind)
    exact ⟨_, f.append g⟩

noncomputable def firm (T : ℝ) (A : L.Sub Unit) : ℝ := 4 * tiltHt (T / 2) A - 3 * tiltHt T A

theorem continuous_tilt (l : 0 ≤ Λ) : Continuous (tiltHt Λ : L.Sub Unit → ℝ) := (LipschitzWith.of_le_add_mul' Λ (tiltHt_le_add l)).continuous

theorem integrable_tilt {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsFiniteMeasure μ] {A : U → L.Sub Unit} (m : StronglyMeasurable A) (l : 0 ≤ Λ) :
    Integrable (fun t => tiltHt Λ (A t)) μ :=
  .of_bound ((continuous_tilt l).comp_stronglyMeasurable m).aestronglyMeasurable Λ (.of_forall fun t => by
    grw [Real.norm_of_nonneg (tiltHt_nonneg l _), tiltHt_le_dist l (Class.top _), Galois.dist_le_card]; simp)

theorem intervalIntegrable_tilt (x : GaussianFoundations.Flag (L.Sub Unit)) (l : 0 ≤ Λ) (a b) : IntervalIntegrable (fun t => tiltHt Λ (x t)) volume a b :=
  ⟨integrable_tilt x.antitone.stronglyMeasurable l, integrable_tilt x.antitone.stronglyMeasurable l⟩

theorem Chain.moment_eq (c : Chain S T η ⊥ ⊤ Φ) (h : y.LawSupportedIn (Icc 0 b)) :
    IntegrableOn (fun t => Φ (weight (y t))) (Ioc 0 b) ∧ ∫ t in Ioc 0 b, Φ (weight (y t)) = Φ (moment y) :=
  (c.integrates y).on measurableSet_Ioc fun t => by
    rw [Flag.lawSupportedIn_Icc_iff] at h
    by_cases l : t ≤ 0
    · simp [l, l.not_gt, c.weight_of_ge (h.1 ▸ y.antitone l : ⊤ ≤ y t)]
    obtain r | r := le_or_gt t b
    exacts [by simp [l, not_le.1 l, r], by simp [l, r.not_ge, c.weight_of_le (h.2 t r).le]]

theorem exists_support (b : x.LawSupportedIn (Icc 0 1)) (o : ∀ t, On S (x t)) (t : 0 ≤ T) (e : 0 < η) :
    ∃ Φ, Chain S T η ⊥ ⊤ Φ ∧ (∫ r in (0)..1, firm T (x r)) + Φ (moment x) ≤ 6 * T * η := by
  classical
  have key (s : Finset ℝ) : ∀ B, Gentle T B → On S B → (∀ r ∈ s, move T (x r) ≤ B) →
      ∃ Φ, Chain S T η ⊥ B Φ ∧ ∀ r ∈ s, Φ (weight (move T (x r))) = -ht (move T (x r)) := by
    induction s using Finset.induction_on_min with intro B g p l
    | empty => simpa using exists_chain e t ⟨Class.bot _, slopesGe_zero.2 (by simp +contextual), (slopesLe_bot _).mono t⟩ g bot_le (Class.bot _) p
    | insert r s m ih =>
      have n v (h : v ∈ s) := move_mono t (x.antitone (m v h).le)
      obtain ⟨Φ, c, w⟩ := ih _ (gentle_move t _) (on_move (o r) T) n
      obtain ⟨Ψ, c'⟩ := exists_chain e t (gentle_move t _) g (l r (by simp)) (on_move (o r) T) p
      exact ⟨_, c.append c', Finset.forall_mem_insert .. |>.2 ⟨by simp [c.weight_of_ge, c'.weight_of_le], fun v h => by simp [w v h, c'.weight_of_le (n v h)]⟩⟩
  obtain ⟨s, net⟩ : ∃ s : Finset ℝ, ∀ r, ∃ v ∈ s, dist (x v) (x r) ≤ η := by
    obtain ⟨s, -, f, h⟩ := exists_subset_image_finite_and.1 (Metric.finite_approx_of_totallyBounded (s := (fun r => rk (x r)) '' univ)
      ((totallyBounded_Icc (0 : ℝ) 1).subset (by rintro _ ⟨r, -, rfl⟩; exact ⟨rk_nonneg _, rk_le_one _⟩)) η e)
    refine ⟨f.toFinset, fun r => ?_⟩
    obtain ⟨_, ⟨v, m, rfl⟩, l⟩ := mem_iUnion₂.1 (h ⟨r, trivial, rfl⟩)
    replace l := abs_lt.1 (show |rk (x r) - rk (x v)| < η from l)
    refine ⟨v, by simpa, ?_⟩
    obtain h | h := le_total r v
    · rw [dist_of_le (x.antitone h)]; linarith
    · rw [dist_comm, dist_of_le (x.antitone h)]; linarith
  obtain ⟨Φ, c, w⟩ := key s ⊤ ⟨Class.top _, (slopesGe_top _).mono (by simpa), slopesLe_zero.2 (by simp +contextual)⟩ (Class.top _) (by simp)
  obtain ⟨i, m⟩ := c.moment_eq b
  have j : IntegrableOn (fun r => firm T (x r)) (Ioc 0 1) :=
    (((intervalIntegrable_tilt x (by positivity) 0 1).const_mul 4).sub ((intervalIntegrable_tilt x t 0 1).const_mul 3)).1
  refine ⟨Φ, c, ?_⟩
  rw [← m, intervalIntegral.integral_of_le zero_le_one, ← integral_add j i]
  refine (integral_mono (j.add i) (integrable_const (6 * T * η)) fun r => ?_).trans (by simp)
  obtain ⟨v, m, n⟩ := net r
  have h : 0 ≤ T / 2 := by positivity
  have p := c.weight_le_add t le_rfl (by simp) (x r) (move T (x v))
  have q := tiltHt_le_add h (x r) (x v)
  rw [dist_comm] at p q
  simp only [Pi.add_apply, firm]
  linear_combination p + w v m + T * dist_triangle (move T (x v)) (x v) (x r) + 4 * q + 3 * tiltHt_le_add t (x v) (x r) +
    4 * tiltHt_le h (bdl_move_slope T (x v)) (x v) + 3 * move_eq t (x v) + 6 * T * n

theorem _root_.Maass.IsCopySum.mul_integral_firm_le (c : IsCopySum x d y) (b : x.LawSupportedIn (Icc 0 1)) (t : 0 ≤ T) {g : ℝ → ℝ} {v : ℝ} (i : Flag.Integrates g v)
    (h : ∀ r, ∃ Λ > 0, tiltHt Λ (y r) + d * T ^ 2 / Λ ≤ g r) : d * ∫ r in (0)..1, firm T (x r) ≤ v := by
  refine Degree.le_of_small (fun η => v + (6 * T + d) * d * η) fun η e => ?_
  obtain ⟨z, S, c', -, -, Φ, f, q, m⟩ := IsCopySum.exists_of_sites (x := x) (P := fun d y S => ∃ Φ, Chain S (d * T) (d * η) ⊥ ⊤ Φ ∧ Φ square ≤ d * T ^ 2 ∧
      d * (∫ r in (0)..1, firm T (x r)) + Φ (moment y) ≤ d * (6 * T * η))
    ⟨_, .piece 0 ⟨Class.bot _, Class.top _, le_top⟩ (Class.bot _) (Class.top _) (by simp) (by simp) (by simpa using slopesLe_bot _), by simp [square, moment]⟩
    (fun d y S S' g n o o' ⟨Φ, f, q, m⟩ => by
      obtain ⟨Ψ, f', m'⟩ := exists_support ((lawSupportedIn_copy_iff g).2 b) o' t e
      obtain ⟨Θ, k, u, v⟩ := f.mul f' n o o'
      have := f'.square_le
      simp [firm] at u v m m' this ⊢
      exact ⟨Θ, by simpa [add_mul] using k, by linarith, by linarith⟩) d
  obtain ⟨k, rfl⟩ := c'.exists_copy c
  obtain ⟨j, w⟩ := f.moment_eq (c'.lawSupportedIn_of_isCopySum b)
  have pos r : 0 ≤ g r := let ⟨Λ, l, h⟩ := h r; (add_nonneg (tiltHt_nonneg l.le _) (by positivity)).trans h
  have := integral_mono (μ := volume.restrict (Ioc (0 : ℝ) d)) (integrable_const (-(d * η))) (j.add i.integrable.integrableOn) fun r => by
    obtain ⟨Λ, l, h⟩ := h r
    have p := f.weight_le_add l.le (inv_nonneg.2 l.le) (fun s _ => by field_simp; nlinarith [sq_abs s, sq_nonneg (|s| - Λ), sq_nonneg s, sq_nonneg Λ]) (move Λ (z r)) (z r)
    have u := f.le_weight (bdl_move_slope Λ (z r)) (by positivity)
    simp at u h ⊢
    linear_combination p + u + h + move_eq l.le (z r) + Λ⁻¹ * q
  rw [integral_add' j i.integrable.integrableOn, w] at this
  grw [setIntegral_le_integral i.integrable (.of_forall pos), i.eq] at this
  simp at this
  linarith

theorem _root_.Maass.IsCopySum.firm_le_tiltHt_add_near_mean (c : IsCopySum x d y) (b : x.LawSupportedIn (Icc 0 1)) (p : 0 < d) (t : 0 < T) (r : 1 ≤ ρ) (l : 0 < Λ) :
    d * ∫ r in (0)..1, firm T (x r) ≤
      (∫ r in (d * x.mean - ρ * √d)..d * x.mean + ρ * √d, tiltHt (Λ * √d) (y r)) + d * (2 * ρ * T ^ 2 / Λ + 384 * Real.pi * T / ρ) := by
  have H := c.hoeffding b p
  have q : 0 < √d := by positivity
  have e : d = √d ^ 2 := by simp
  generalize d * x.mean = M, √d = s at *
  have le : M - ρ * s ≤ M + ρ * s := by nlinarith
  have i := intervalIntegrable_tilt y (Λ := Λ * s) (by positivity) (M - ρ * s) (M + ρ * s)
  refine c.mul_integral_firm_le b t.le (.congr (.add (f := (Ioc (M - ρ * s) (M + ρ * s)).indicator fun r => tiltHt (Λ * s) (y r) + d * T ^ 2 / (Λ * s))
    ⟨(integrable_indicator_iff measurableSet_Ioc).2 (i.add (by simp)).1, rfl⟩
    (.mul ⟨(integrable_inv_one_add_sq.comp_div q.ne').comp_sub_right M, rfl⟩ (384 * T * s / ρ))) (fun _ => rfl) ?_) fun v => ?_
  · rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le le, intervalIntegral.integral_add i (by simp),
      integral_sub_right_eq_self (fun r => (1 + (r / s) ^ 2)⁻¹), Measure.integral_comp_div (fun r => (1 + r ^ 2)⁻¹), integral_univ_inv_one_add_sq,
      intervalIntegral.integral_const, abs_of_pos q, e, smul_eq_mul, smul_eq_mul]
    field_simp; ring
  by_cases m : v ∈ Ioc (M - ρ * s) (M + ρ * s)
  · exact ⟨Λ * s, by positivity, by rw [indicator_of_mem m]; exact le_add_of_nonneg_right (by positivity)⟩
  rw [indicator_of_notMem m]
  obtain ⟨w, rfl⟩ : ∃ w, v = M + w * s := ⟨(v - M) / s, by field_simp; ring⟩
  have a : ρ ≤ |w| := by contrapose! m; constructor <;> nlinarith [abs_lt.1 m]
  have sq : Real.exp |w| = Real.exp (|w| / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have F := Real.pow_div_factorial_le_exp (|w| / 2) (by positivity) 3
  have P := Real.exp_pos (|w| / 2)
  specialize H w
  rw [sq] at H
  generalize Real.exp (|w| / 2) = E at *
  have k : tiltHt (T * s * E) (y (M + w * s)) ≤ T * s * E * (3 / E ^ 2) := by
    obtain h | h := le_total 0 w
    · grw [tiltHt_le_dist (by positivity) (Class.bot _)]; gcongr; simpa [dist_of_le, le_div_iff₀' (sq_pos_of_pos P)] using H.1 h
    · grw [tiltHt_le_dist (by positivity) (Class.top _), dist_comm]; gcongr; simpa [dist_of_le, le_div_iff₀' (sq_pos_of_pos P)] using H.2 h
  refine ⟨T * s * E, by positivity, ?_⟩
  grw [k, e]
  have : ρ * (1 + w ^ 2) ≤ |w| * (|w| ^ 2 + |w| ^ 2) := by rw [← sq_abs w]; gcongr; nlinarith
  norm_num [Nat.factorial, q.ne'] at F ⊢
  field_simp
  linarith

end Maass.Gauss

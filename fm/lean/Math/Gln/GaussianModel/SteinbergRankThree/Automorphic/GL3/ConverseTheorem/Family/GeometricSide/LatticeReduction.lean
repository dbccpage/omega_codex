import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Shear
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {ρ σ : ℝ} {x y : Adele k}

theorem small_mono (h : Small ρ x) (le : ρ ≤ σ) : Small σ x := ⟨h.1, h.2.trans le⟩

theorem small_zero (h : 0 ≤ ρ) : Small ρ (0 : Adele k) := ⟨isInt_zero, by simpa⟩

theorem small_mul (h : Small ρ x) (h' : Small σ y) : Small (ρ * σ) (x * y) :=
  ⟨h.1.mul h'.1, norm_mul_le_of_le h.2 h'.2⟩

theorem small_sub (h : Small ρ x) (h' : Small σ y) : Small (ρ + σ) (x - y) :=
  ⟨h.1.sub h'.1, norm_sub_le_of_le h.2 h'.2⟩

theorem small_sum {f : Fin n → Adele k} (h : ∀ i, Small ρ (f i)) : Small (n * ρ) (∑ i, f i) :=
  ⟨.sum fun i _ => (h i).1, by
    rw [Prod.fst_sum]; exact (norm_sum_le_of_le _ fun i _ => (h i).2).trans (by simp)⟩

def up {I J : Type} (M : Matrix I J k) : Matrix I J (Adele k) := M.map (principal k)

@[simp] theorem up_apply {I J : Type} (M : Matrix I J k) (i j) : up M i j = principal k (M i j) := rfl

theorem up_mul {I J L : Type} [Fintype J] (A : Matrix I J k) (B : Matrix J L k) : up (A * B) = up A * up B :=
  Matrix.map_mul

@[simp] theorem up_one : up (1 : Matrix (Fin n) (Fin n) k) = 1 := by simp [up]

@[simp] theorem up_zero {I J : Type} : up (0 : Matrix I J k) = 0 := by simp [up]

theorem up_smul {I J : Type} (c : k) (A : Matrix I J k) : up (c • A) = principal k c • up A :=
  Matrix.ext fun i j => by simp

theorem up_add {I J : Type} (A B : Matrix I J k) : up (A + B) = up A + up B := Matrix.ext fun i j => by simp

theorem up_sub {I J : Type} (A B : Matrix I J k) : up (A - B) = up A - up B := Matrix.ext fun i j => by simp

variable [IsImaginaryQuadratic k]

theorem eq_zero_of_small {a : k} (h : Small ρ (principal k a)) (lt : ρ < 1) : a = 0 := by
  by_contra ne
  exact ((one_le_norm_emb h.1 ne).trans h.2).not_gt lt

variable (k n) in
theorem dirichlet {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, ∀ c : Fin n → ℂ, ∃ m : ℕ, 0 < m ∧ m ≤ M ∧
    ∃ o : Fin n → k, ∀ i, IsInt (principal k (o i)) ∧ ‖m * c i - emb k (o i)‖ ≤ ε := by
  obtain ⟨R, hR, cov⟩ := exists_covering_radius k
  obtain ⟨t, -, fin, sub⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Fin n → ℂ) R) (half_pos hε)
  have := fin.fintype
  have key (c : Fin n → ℂ) : ∃ (p : t) (o : Fin n → k), ∀ i, IsInt (principal k (o i)) ∧ ‖c i - emb k (o i) - p.1 i‖ ≤ ε / 2 := by
    choose o h1 h2 using fun i => cov 1 one_ne_zero (c i, 0)
    obtain ⟨p, hp, h⟩ := Set.mem_iUnion₂.1 (@sub (fun i => c i - emb k (o i))
      (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hR.le).2 fun i => by simpa using h2 i)))
    refine ⟨⟨p, hp⟩, o, fun i => ⟨fun v => ?_, ?_⟩⟩
    · simpa using (h1 i).isInt v
    · rw [← dist_eq_norm]; exact (dist_le_pi_dist _ _ i).trans (Metric.mem_ball.1 h).le
  choose p o h using key
  refine ⟨Fintype.card t, fun c => ?_⟩
  obtain ⟨a, b, lt, e⟩ : ∃ a b : Fin (Fintype.card t + 1), a < b ∧ p (fun i => a.1 * c i) = p fun i => b.1 * c i := by
    obtain ⟨a, b, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun a : Fin (Fintype.card t + 1) => p fun i => a.1 * c i) (by simp)
    rcases ne.lt_or_gt with l | l
    exacts [⟨a, b, l, e⟩, ⟨b, a, l, e.symm⟩]
  refine ⟨b.1 - a.1, by omega, by omega, o (fun i => b.1 * c i) - o fun i => a.1 * c i, fun i => ⟨?_, ?_⟩⟩
  · simpa using (h _ i).1.sub (h _ i).1
  · refine le_trans (le_of_eq ?_) ((norm_sub_le_of_le (h (fun i => b.1 * c i) i).2 (h (fun i => a.1 * c i) i).2).trans_eq (add_halves ε))
    rw [e, Nat.cast_sub (Fin.le_def.1 lt.le), Pi.sub_apply, map_sub]; congr 1; ring

structure IsMinimal (M : Matrix (Fin n) (Fin n) (Adele k)) (μ : Fin n → ℝ) : Prop where
  pos (i) : 0 < μ i
  row (i j) : Small (μ i) (M i j)
  min (x : Fin n → k) (l) : (∀ j, Small (μ l / 2) (∑ i, principal k (x i) * M i j)) → x l = 0

omit [IsImaginaryQuadratic k] in
theorem sqrt_absDet_le {g : G k n} {μ : Fin n → ℝ} (h : ∀ i j, Small (μ i) (g i j)) : √(absDet g) ≤ n.factorial * ∏ i, μ i := by
  have int : IsInt g.1.det := by
    rw [det_apply']; exact .sum fun _ _ => (isInt_intCast _).mul (.prod fun _ _ => (h _ _).1)
  refine (Real.sqrt_le_iff.2 ⟨norm_nonneg _, mul_le_of_le_one_right (sq_nonneg _) int.finNorm_le⟩).trans ?_
  rw [← det_transpose, det_apply', Prod.fst_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => ∏ i, μ i) fun π _ => ?_).trans (by simp [Fintype.card_perm])
  rw [Prod.fst_mul, norm_mul, Prod.fst_prod, norm_prod]
  refine (mul_le_of_le_one_left (by positivity) ?_).trans (by gcongr with i; exact (h _ _).2)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e]

theorem sqrt_absDet_le' {g : G k n} {A : Matrix (Fin n) (Fin n) k} {μ : Fin n → ℝ} (hA : A.det ≠ 0)
    (h : ∀ i j, Small (μ i) ((up A * g.1) i j)) : √(absDet g) ≤ n.factorial * ∏ i, μ i := by
  have := sqrt_absDet_le (g := ofGlobal (.mkOfDetNeZero A hA) * g) h
  rwa [absDet_mul, absDet_of_mem_global (ofGlobal_mem _), one_mul] at this

theorem exists_minimal (g : G k n) : ∃ (A : Matrix (Fin n) (Fin n) k) (μ : _), A.det ≠ 0 ∧ IsMinimal (up A * g.1) μ := by
  let S := {p | ∃ (A : Matrix (Fin n) (Fin n) k) (μ : Fin n → ℝ), A.det ≠ 0 ∧ (∀ i, 0 < μ i) ∧
    (∀ i j, Small (μ i) ((up A * g.1) i j)) ∧ p = ∏ i, μ i}
  have ne : S.Nonempty := by
    obtain ⟨q, R, hq, h⟩ := exists_box_superset (Set.finite_range fun p : Fin n × Fin n => g p.1 p.2).isCompact
    refine ⟨_, (q : k) • 1, fun _ => q * max R 1, by simp [hq], fun _ => by positivity, fun i j => ?_, rfl⟩
    obtain ⟨h1, h2⟩ := h _ ⟨(i, j), rfl⟩
    rw [up_smul, up_one, Matrix.smul_mul, one_mul, Matrix.smul_apply, map_natCast, smul_eq_mul]
    exact ⟨h1, norm_mul_le_of_le (by simp) (le_max_of_le_left h2)⟩
  have low : √(absDet g) / n.factorial ∈ lowerBounds S := by
    rintro _ ⟨A, μ, hA, -, h, rfl⟩
    exact (div_le_iff₀' (by positivity)).2 (sqrt_absDet_le' hA h)
  have pos : 0 < sInf S := lt_of_lt_of_le (by have := absDet_pos g; positivity) (le_csInf ne low)
  obtain ⟨_, ⟨A, μ, hA, hμ, h, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne (lt_two_mul_self pos)
  refine ⟨A, μ, hA, hμ, h, fun x l hx => ?_⟩
  by_contra hl
  have det : (updateRow (1 : Matrix _ _ k) l x).det = x l := by
    rw [← cramer_transpose_apply, transpose_one, cramer_one]; rfl
  have : sInf S ≤ ∏ i, μ i * if i = l then 2⁻¹ else 1 := by
    refine csInf_le ⟨_, low⟩ ⟨updateRow 1 l x * A, _, by simp [det, hl, hA], fun i => ?_, fun i j => ?_, rfl⟩
    · have := hμ i; positivity
    · rw [up_mul, mul_assoc, mul_apply]
      by_cases e : i = l
      · simpa [e, div_eq_mul_inv] using hx j
      · simpa [e, one_apply] using h i j
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq'] at this
  simp only [Finset.mem_univ, ↓reduceIte] at this
  linarith

variable (k n) in
theorem minimal_finite : ∃ q : ℕ, q ≠ 0 ∧ ∀ (M : Matrix (Fin n) (Fin n) (Adele k)) μ, IsMinimal M μ →
    ∀ c : Fin n → Adele k, (∀ j, IsInt (∑ i, c i * M i j)) → ∀ i, IsInt ((q : Adele k) * c i) := by
  obtain ⟨T, hT⟩ := dirichlet k n (ε := 1 / (2 * (n + 1))) (by positivity)
  refine ⟨T.factorial, T.factorial_ne_zero, fun M μ h c hc => ?_⟩
  choose b hb using fun i => exists_sub_isMul one_ne_zero (c i)
  obtain ⟨m, m0, mT, o, ho⟩ := hT fun i => emb k (b i)
  have zero (i) : m * b i - o i = 0 := by
    by_contra ne
    obtain ⟨l, hl, mx⟩ := Set.exists_max_image {i | m * b i - o i ≠ 0} μ (Set.toFinite _) ⟨i, ne⟩
    refine hl (h.min (fun i => m * b i - o i) l fun j => ⟨?_, ?_⟩)
    · convert ((isInt_natCast m).mul (hc j)).sub (IsInt.sum (s := .univ) fun i _ =>
        (((isInt_natCast m).mul (hb i).isInt).add (ho i).1).mul (h.row i j).1) using 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [map_sub, map_mul, map_natCast]; ring
    · have := h.pos l
      rw [Prod.fst_sum]
      refine (norm_sum_le_of_le _ (n := fun _ => 1 / (2 * (n + 1)) * μ l) fun i _ => ?_).trans ?_
      · by_cases e : m * b i - o i = 0
        · simp only [e, map_zero, zero_mul, Prod.fst_zero, norm_zero]; positivity
        · exact norm_mul_le_of_le (by simpa using (ho i).2) ((h.row i j).2.trans (mx i e))
      · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp; linarith
  intro i
  obtain ⟨t, ht⟩ := Nat.dvd_factorial m0 mT
  convert (isInt_natCast t).mul (((isInt_natCast m).mul (hb i).isInt).add (ho i).1) using 1
  rw [ht, ← sub_eq_zero.1 (zero i), map_mul, map_natCast]; push_cast; ring

variable (k n) in
theorem minimal_step : ∃ T : ℝ, 0 ≤ T ∧ ∀ (M : Matrix (Fin n) (Fin n) (Adele k)) μ, IsMinimal M μ →
    ∀ (c : Fin n → ℂ) (B l), (∀ j, ‖∑ i, c i * (M i j).1‖ ≤ B) → (∀ i, μ l < μ i → c i = 0) → ‖c l‖ * μ l ≤ T * B := by
  obtain ⟨T, hT⟩ := dirichlet k n (ε := 1 / (4 * (n + 1))) (by positivity)
  have lt : 1 / (4 * (n + 1 : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  refine ⟨4 * T, by positivity, fun M μ h c B l hB hc => ?_⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB l)
  have μ0 := h.pos l
  by_cases cl : c l = 0
  · rw [cl, norm_zero, zero_mul]; positivity
  by_contra! big
  obtain ⟨m, m0, mT, o, ho⟩ := hT fun i => c i / c l
  have : o l = 0 := by
    refine h.min o l fun j => ⟨.sum fun i _ => (ho i).1.mul (h.row i j).1, ?_⟩
    have e : (∑ i, principal k (o i) * M i j).1 =
        m / c l * ∑ i, c i * (M i j).1 - ∑ i, (m * (c i / c l) - emb k (o i)) * (M i j).1 := by
      rw [Prod.fst_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Prod.fst_mul, principal_fst]; ring
    rw [e, show μ l / 2 = μ l / 4 + μ l / 4 by ring]
    refine norm_sub_le_of_le ?_ ((norm_sum_le_of_le _ (n := fun _ => 1 / (4 * (n + 1)) * μ l) fun i _ => ?_).trans ?_)
    · rw [norm_mul, norm_div, Complex.norm_natCast]
      calc _ ≤ T / ‖c l‖ * B := by gcongr; exact hB j
        _ ≤ _ := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    · rcases lt_or_ge (μ l) (μ i) with e | e
      · have : o i = 0 := eq_zero_of_small ⟨(ho i).1, by simpa [hc i e] using (ho i).2⟩ lt
        simp only [hc i e, this, zero_div, mul_zero, map_zero, sub_zero, zero_mul, norm_zero]; positivity
      · exact norm_mul_le_of_le (ho i).2 ((h.row i j).2.trans e)
    · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp; linarith
  have := (ho l).2.trans_lt lt
  simp_all

variable (k n) in
theorem minimal_infinite : ∃ C : ℝ, 0 < C ∧ ∀ (M : Matrix (Fin n) (Fin n) (Adele k)) μ, IsMinimal M μ →
    ∀ c : Fin n → ℂ, (∀ j, ‖∑ i, c i * (M i j).1‖ ≤ 1) → ∀ l, ‖c l‖ * μ l ≤ C := by
  obtain ⟨T, T0, hT⟩ := minimal_step k n
  suffices ∀ t : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (M : Matrix (Fin n) (Fin n) (Adele k)) μ, IsMinimal M μ →
      ∀ c : Fin n → ℂ, (∀ j, ‖∑ i, c i * (M i j).1‖ ≤ 1) → ∀ l, {i | μ l < μ i}.ncard < t → ‖c l‖ * μ l ≤ C by
    obtain ⟨C, C0, h⟩ := this (n + 1)
    exact ⟨C, C0, fun M μ hM c hc l => h M μ hM c hc l (Nat.lt_succ_of_le ((Set.ncard_le_card _).trans (by simp)))⟩
  intro t
  induction t with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ t ih =>
    obtain ⟨C, C0, ih⟩ := ih
    refine ⟨T * (1 + n * C) + 1, by positivity, fun M μ h c hc l hl => ?_⟩
    have := hT M μ h (fun i => c i - if μ l < μ i then c i else 0) (1 + n * C) l (fun j => ?_) (fun i hi => by simp [hi])
    · simp only [lt_irrefl, ↓reduceIte, sub_zero] at this; linarith
    simp only [sub_mul, Finset.sum_sub_distrib]
    refine norm_sub_le_of_le (hc j) ((norm_sum_le_of_le _ (n := fun _ => C) fun i _ => ?_).trans (by simp))
    split_ifs with e
    · refine (norm_mul_le_of_le le_rfl (h.row i j).2).trans (ih M μ h c hc i ?_)
      refine (Set.ncard_lt_ncard ?_).trans_le (Nat.le_of_lt_succ hl)
      exact ⟨fun _ h => e.trans h, fun h => lt_irrefl (μ i) (h e)⟩
    · simpa using C0.le

structure IsReduced (q : ℕ) (C : ℝ) (g : G k n) (A B : Matrix (Fin n) (Fin n) k) (μ : Fin n → ℝ)
    (w : Matrix (Fin n) (Fin n) (Adele k)) : Prop where
  inv : A * B = 1
  pos (i) : 0 < μ i
  anti : Antitone μ
  row (i j) : Small (μ i) ((up A * g.1) i j)
  dual : g.1 * w = up ((q : k) • B)
  col (i j) : Small (C / μ j) (w i j)

variable (k n) in
theorem exists_reduced : ∃ (q : ℕ) (C : ℝ), q ≠ 0 ∧ 0 < C ∧ ∀ g : G k n, ∃ A B μ w, IsReduced q C g A B μ w := by
  obtain ⟨q, hq, fin⟩ := minimal_finite k n
  obtain ⟨C, C0, inf⟩ := minimal_infinite k n
  refine ⟨q, q * C, hq, by positivity, fun g => ?_⟩
  obtain ⟨A, μ, hA, h⟩ := exists_minimal g
  obtain ⟨B, AB, BA⟩ : ∃ B, A * B = 1 ∧ B * A = 1 := ⟨A⁻¹, mul_nonsing_inv _ hA.isUnit, nonsing_inv_mul _ hA.isUnit⟩
  obtain ⟨w, gw, wM⟩ : ∃ w, g.1 * w = up B ∧ w * (up A * g.1) = 1 :=
    ⟨g⁻¹.1 * up B, Units.mul_inv_cancel_left _ _, by rw [mul_assoc, ← mul_assoc (up B), ← up_mul, BA, up_one, one_mul, Units.inv_mul]⟩
  have one (i j) : Small 1 (∑ l, w i l * (up A * g.1) l j) := by
    rw [← mul_apply, wM, one_apply]; split_ifs <;> simp [Small]
  let π := Tuple.sort fun i => -μ i
  refine ⟨A.submatrix π id, B.submatrix id π, μ ∘ π, .of fun i j => q * w i (π j), ?_, fun _ => h.pos _,
    fun i j le => neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -μ i) le), fun i j => h.row (π i) j, ?_, fun i j => ⟨?_, ?_⟩⟩
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, AB, submatrix_one_equiv]
  · refine Matrix.ext fun i j => ?_
    have := congrFun₂ gw i (π j)
    simp only [mul_apply, up_apply] at this
    simp [mul_apply, ← this, Finset.mul_sum, mul_left_comm]
  · exact fin _ _ h (w i) (fun j => (one i j).1) _
  · rw [mul_div_assoc]
    refine norm_mul_le_of_le (by simp) ((le_div_iff₀ (h.pos _)).2 (inf _ _ h (fun l => (w i l).1) (fun j => ?_) _))
    simpa only [Prod.fst_sum, Prod.fst_mul] using (one i j).2

end AutomorphicGLn.Family.GeometricSide₂.Shear

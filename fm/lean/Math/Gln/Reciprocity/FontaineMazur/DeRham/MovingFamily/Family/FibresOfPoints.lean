import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.Family.Shear
import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.Defs
import Gln.Reciprocity.FontaineMazur.Registers.Main

noncomputable section

open Finset Real Filter FontaineMazurTheory.Traces FontaineMazurTheory.Registers CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.DeRham.Moving

open Integral

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} [Registers G] {K : Type} [Fintype K] [Group K]
  {bad : Finset ℕ} {law : ℕ → K → ℝ} [UniformLaw bad law] {V : PlaceDepths P bad law}
  {Ω : Type} [Finite Ω] [AddCommGroup Ω] {act : K →* Equiv.Perm Ω} {E W : Bundle Λ}
  {t : Tensor E G.toBundle W} {S : (Pt K → ℝ) → E.Sub}
  {ε θ H ω b₀ b B η δ σ x : ℝ} {Φ : ℝ → RealFiltration G.Sub → RealFiltration G.Sub} {s : Finset ℕ}

theorem AreFibres.exists_point (fib : AreFibres V (onRegister act) t S ε θ H ω b₀ Φ) {y : Point G Ω}
    (le : b₀ ≤ b) (hb : 0 < b) (hω : 0 < ω) (hH : 0 < H) (hθ : 0 < θ) (hB : 0 < B) (hη : 0 < η) (one : η ≤ 1)
    (small : ε ≤ (B * η ^ 2) ^ 2) (cheap : HasBoundedSectionHeights (onRegister act) t S H b y.filt) (norm : ‖y‖ ≤ B)
    (tail : dist (y.filt.truncate 1) y.filt ≤ B * η ^ 4) :
    ∃ u : Point G Ω, ‖Φ b y.filt‖ ≤ 9 * B ∧ ‖u‖ ≤ 4 * B ∧ dist (Φ b y.filt) u.filt ≤ 18 * B * η ^ 2 ∧
      HtLE u.filt (4 * b * H / (θ * η ^ 4)) ∧ (V.model G).IsFibre (fun _ v => act v.1)
        ((V.model G).eta (fun _ v => act v.1) y 1 b) (40 * B * η) (ω / b) u := by
  obtain ⟨δ, agree⟩ := fib.agree le cheap
  have hX {p : ℕ} (hp : p.Prime) : 0 < p * (ω / b) := by have := hp.pos; positivity
  have below (n : ℕ) : B * η ^ n ≤ B := mul_le_of_le_one_right hB.le (pow_le_one₀ hη.le one)
  have n₁ {p : ℕ} (hp : p.Prime) : ‖markEta V (onRegister act) y.filt 1 b (p * (ω / b))‖ ≤ 4 * B := by
    grw [norm_markEta_le V _ _ hb (hX hp) le_rfl, Point.norm_filt, norm]
  have n₂ {p : ℕ} (hp : p.Prime) :
      ‖markEta V (onRegister act) (y.filt.truncate 1) 1 b (p * (ω / b))‖ ≤ 8 * B := by
    grw [norm_markEta_le V _ _ hb (hX hp) le_rfl]
    have : ‖y.filt.truncate 1‖ ≤ dist (y.filt.truncate 1) y.filt + ‖y.filt‖ := by
      simpa only [EuclideanCone.norm_def] using dist_triangle (y.filt.truncate 1) y.filt 0
    linarith [y.norm_filt, below 4]
  obtain ⟨pos, n₀⟩ : 0 < δ ∧ ‖Φ b y.filt‖ ≤ 9 * B := by
    obtain ⟨p, hp, a⟩ := exists_prime_of_eventually agree
    exact ⟨(a hp).pos, by linarith [le_of_sq_le_sq ((a hp).norm_sub_sq_le.trans small) (by positivity), n₂ hp, below 2]⟩
  replace agree : ∀ᶠ p : ℕ in atTop, p.Prime → Agree V (onRegister act) p 1 δ (145 * (B * η ^ 2) ^ 2) (Φ b y.filt)
      (markEta V (onRegister act) y.filt 1 b (p * (ω / b))) := agree.mono fun p a hp => by
    refine ((a hp).perturb n₀ n₀ (by linarith [n₂ hp]) (by linarith [n₁ hp])).mono ?_
    grw [dist_self, dist_markEta_le V _ _ _ hb (hX hp) le_rfl, tail, small]
    linarith
  obtain ⟨p, hp, a, large⟩ := exists_prime_of_eventually (agree.and
    (((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop pos).eventually_ge_atTop
      (b * H / θ / (B * η ^ 2) ^ 2)))
  obtain ⟨u, point, ht, n₃, near⟩ := (a hp).exists_point (Q := .std Ω 0)
    (isPoint_markEta V _ _ hb (hX hp) fun g => y.filt_relabel_perm (act g) ▸ (y.relabel (act g)).isPoint)
    (fib.htLE le cheap) (by positivity) large
  grw [n₁ hp] at n₃
  replace near : dist (Φ b y.filt) u ≤ 18 * B * η ^ 2 := by
    rw [div_div_cancel₀ (by positivity)] at near
    exact le_of_sq_le_sq (by linarith [sq_nonneg (B * η ^ 2)]) (by positivity)
  refine ⟨.mk u point, n₀, n₃, near, ht.mono ?_, by positivity, ⟨_, ht⟩, δ, pos, ?_⟩
  · refine le_trans (b := b * H / θ / (B * η ^ 2) ^ 2 * (4 * B) ^ 2 / 4) ?_ (le_of_eq (by field_simp))
    gcongr
    exacts [EuclideanCone.norm_nonneg _, n₁ hp]
  · filter_upwards [agree, (eventually_all_finset bad).2 fun q _ =>
      (tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos hω hb)).eventually_gt_atTop (q : ℝ)] with p a good hp
    have n := (n₁ hp).trans (show 4 * B ≤ 9 * B by linarith)
    have a := (a hp).perturb (h' := (Point.mk u point).filt) n₀ (n₃.trans (by linarith)) n n
    rw [dist_self, ← filt_eta V act y 1 hb (hX hp) good] at a
    have := a.expect_disagreement_le (c := 40 * B * η) (by
      grw [Point.filt_mk, near]
      nlinarith [mul_le_mul_of_nonneg_left (below 2) (show 0 ≤ B * η ^ 2 by positivity), sq_nonneg (B * η)])
      (by positivity)
    simp only [pow_one] at this
    exact this

theorem meanDefectLE_iff (good : ∀ q ∈ s, q.Prime ∧ q ∉ bad) (pos : 0 < δ) (y y' : ℕ → K → Point G Ω) :
    MeanDefectLE V s δ ε (fun q g => (y q g).filt) (fun q g => (y' q g).filt) ↔
      ((V.model G).integral s fun q v => ((V.model G).atDepth v (δ / q)).dis (y q v.1) (y' q v.1) ^ 2) ≤
        weight s * (2 * ε) := by
  have : δ * ((V.model G).integral s fun q v => ((V.model G).atDepth v (δ / q)).dis (y q v.1) (y' q v.1) ^ 2) =
      2 * ∑ q ∈ s, ∑ g, defect ((δ / q) • V q g) (y q g).filt (y' q g).filt := by
    rw [Model.integral, mul_sum, mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [← V.expect_disagreement_sq (good q hq).1 (good q hq).2 (div_pos pos (Nat.cast_pos.2 (good q hq).1.pos)), ← mul_assoc]
    congr 1
    ring
  rw [MeanDefectLE, ← mul_le_mul_iff_right₀ pos (c := weight s * (2 * ε)), this]
  constructor <;> intro h <;> linarith

omit [Registers G] [UniformLaw bad law] in
theorem MeanDefectLE.of_le {y y' z z' : ℕ → K → RealFiltration G.Sub} (h : MeanDefectLE V s δ ε y y')
    (good : ∀ q ∈ s, q.Prime ∧ q ∉ bad) (pos : 0 < δ) {c : ℝ}
    (le : ∀ q ∈ s, ∀ g, ∀ d : Λ, 0 ≤ d → defect d (z q g) (z' q g) ≤ defect d (y q g) (y' q g) + size d * c) :
    MeanDefectLE V s δ (ε + c) z z' := by
  unfold MeanDefectLE at h ⊢
  grw [add_mul, ← h, weight, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q hq => (sum_le_sum fun g _ =>
    le q hq g _ (smul_nonneg (by positivity) (V.nonneg q g))).trans_eq ?_
  rw [sum_add_distrib, ← sum_mul, sum_size_smul V (good q hq).1 (good q hq).2]
  ring

theorem div_mem_of_mem_window {X : ℝ} {q : ℕ} (hX : X ∈ Set.Icc (exp (2 * x)) (exp (4 * x)))
    (hq : q ∈ window x (exp x)) : X / q ∈ Set.Icc 1 (exp (4 * x)) := by
  obtain ⟨hp, -, lt⟩ := mem_window.1 hq
  rw [← exp_add, ← two_mul] at lt
  exact ⟨(one_le_div (mod_cast hp.pos)).2 (lt.le.trans hX.1),
    (div_le_self ((exp_pos _).le.trans hX.1) (mod_cast hp.one_le)).trans hX.2⟩

theorem mul_sum_inv_le_weight (x : ℝ) : x * ∑ q ∈ window x (exp x), (q : ℝ)⁻¹ ≤ weight (window x (exp x)) := by
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hp, ge, -⟩ := mem_window.1 hq
  exact mul_le_mul_of_nonneg_right ((le_log_iff_exp_le (mod_cast hp.pos)).2 ge) (by positivity)

theorem AreFibres.exists_isMoving (fib : AreFibres V (onRegister act) t S ε θ H ω b Φ) (y : ℝ → Point G Ω)
    (F : ℕ → K → Equiv.Perm Ω) (hb : 0 < b) (hω : 0 < ω) (hH : 0 < H) (hx : 0 < x) (hθ : θ ∈ Set.Ioc 0 1)
    (hB : B ∈ Set.Ioc 0 1) (hη : η ∈ Set.Ioc 0 1) (hσ : σ ∈ Set.Ioc 0 1) (small : ε ≤ (B * η ^ 2) ^ 2)
    (large : 6 * H ≤ θ * σ * x * (θ * B ^ 2 * η ^ 5)) (primes : weight (window x (exp x)) ∈ Set.Icc (x / 2) (2 * x))
    (unramified : ∀ p ∈ bad, p < exp x) (additive : ∀ g a a', act g (a + a') = act g a + act g a')
    (comm : ∀ q ∈ window x (exp x), ∀ g κ, Commute (F q g) (act κ))
    (norm : ∀ μ ∈ Set.Icc 1 (exp (4 * x)), ‖y μ‖ ≤ B)
    (tail : ∀ μ ∈ Set.Icc 1 (exp (4 * x)), dist ((y μ).filt.truncate 1) (y μ).filt ≤ B * η ^ 4)
    (cheap : ∀ μ ∈ Set.Icc 1 (exp (4 * x)), HasBoundedSectionHeights (onRegister act) t S H (b * μ) (y μ).filt)
    (closed : ∀ μ ∈ Set.Icc 1 (exp (4 * x)), G.points.move (shear id) (G.points.sum (y μ) (y μ)) ≤ B * η)
    (congruent : ∀ X ∈ Set.Icc (exp (2 * x)) (exp (4 * x)), ((V.model G).integral (window x (exp x)) fun q v =>
      ((V.model G).atDepth v (σ * (b * X) / q)).dis ((y X).relabel (act v.1)⁻¹) ((y (X / q)).relabel (F q v.1)) ^ 2) ≤
        θ * x) :
    ∃ Θ : ℝ → (V.model G).Point Ω, IsMoving (V.model G) (fun q v => F q v.1) 4 (200 * η) (θ * σ * b) x (B ^ 2) Θ ∧
      ∀ μ ∈ Set.Icc 1 (exp (4 * x)), (V.model G).IsFibre (fun _ v => act v.1)
        ((V.model G).eta (fun _ v => act v.1) (y μ) 1 (b * μ)) (40 * B * η) (ω / (b * μ)) (Θ μ) := by
  obtain ⟨⟨θ₀, θ₁⟩, ⟨B₀, B₁⟩, ⟨η₀, η₁⟩, σ₀, σ₁⟩ := And.intro hθ (And.intro hB (And.intro hη hσ))
  have le {μ} (hμ : μ ∈ Set.Icc 1 (exp (4 * x))) : b ≤ b * μ := le_mul_of_one_le_right hb.le hμ.1
  have : Nonempty (Point G Ω) := ⟨0⟩
  choose! Θ n₀ n₁ near ht fibre using fun μ hμ => fib.exists_point (le hμ) (hb.trans_le (le hμ)) hω hH θ₀ B₀ η₀ η₁
    small (cheap μ hμ) (norm μ hμ) (tail μ hμ)
  refine ⟨Θ, ⟨by positivity, fun μ hμ => ?_, fun μ hμ => (ht μ hμ).mono ?_, fun μ hμ => ?_, fun X hX => ?_⟩, fibre⟩
  · rw [sqrt_sq B₀.le]; exact n₁ μ hμ
  · have pos := hb.trans_le (le hμ)
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left large pos.le, mul_pos pos hH]
  · refine (shear_fibre_le (fibre μ hμ) (hb.trans_le (le hμ)) fun _ _ => additive _).trans ?_
    rw [sqrt_sq B₀.le]
    linarith [closed μ hμ, mul_pos B₀ η₀]
  have mem : X ∈ Set.Icc 1 (exp (4 * x)) := ⟨(one_le_exp (by positivity)).trans hX.1, hX.2⟩
  have X₀ := one_pos.trans_le mem.1
  have good (q) (hq : q ∈ window x (exp x)) : q.Prime ∧ q ∉ bad :=
    ⟨(mem_window.1 hq).1, fun h => (unramified q h).not_ge (mem_window.1 hq).2.1⟩
  have marks := (meanDefectLE_iff (V := V) (ε := θ) good (show 0 < σ * (b * X) by positivity)
    (fun _ g => (y X).relabel (act g)⁻¹) fun q g => (y (X / q)).relabel (F q g)).2
    ((congruent X hX).trans (by nlinarith [primes.1]))
  simp only [Point.filt_relabel_perm, map_inv] at marks
  have fibres := fib.congruent (x' := fun q => (y (X / q)).filt) (τ := fun q g => (Placement.std Ω 0).perm (F q g))
    (le mem) (cheap X mem) (fun q hq => ⟨(good q hq).1, (good q hq).2, by
      rw [mul_div_assoc]; exact ⟨le (div_mem_of_mem_window hX hq), cheap _ (div_mem_of_mem_window hX hq)⟩⟩)
    (fun q hq g κ => (comm q hq g κ).map _) σ₀ σ₁ (by
      have few : ∑ q ∈ window x (exp x), (q : ℝ)⁻¹ ≤ 2 := by nlinarith [mul_sum_inv_le_weight x, primes.2]
      have : θ * B ^ 2 * η ^ 5 ≤ 1 := by grw [θ₁, B₁, η₁]; simp
      grw [this] at large
      grw [few, ← primes.1]
      linarith) marks
  have points := fibres.of_le (z := fun _ _ => (Θ X).filt) (z' := fun q g => ((Θ (X / q)).relabel (F q g)).filt)
    (c := 648 * (B * η) ^ 2) good (by positivity) fun q hq g d hd => by
      have mem' := div_mem_of_mem_window hX hq
      have := size_nonneg hd
      have keeps (k : Discrete.LocalPerm) (z : RealFiltration G.Sub) : ‖k • z‖ = ‖z‖ := (G.perm k).norm_filt z
      rw [Point.filt_relabel_perm, mul_div_assoc]
      refine (defect_le_defect_add (h' := (Θ X).filt) hd (n₀ X mem) ((n₁ X mem).trans (by linarith))
        ((keeps ((Placement.std Ω 0).perm (F q g)) _).trans_le (n₀ _ mem'))
        ((keeps _ (Θ (X / q)).filt).trans_le ((n₁ _ mem').trans (by linarith)))).trans ?_
      grw [_root_.dist_smul, near X mem, near _ mem']
      linarith
  rw [meanDefectLE_iff good (by positivity), show θ * (σ * (b * X)) = θ * σ * b * X by ring] at points
  refine (integral_le_of_sq (c := 40 * B * η) (by positivity) (points.trans ?_)).trans ?_
  · refine mul_le_mul_of_nonneg_left ?_ (Window.weight_nonneg _)
    linarith [mul_le_of_le_one_right (sq_nonneg (B * η)) (pow_le_one₀ (n := 2) η₀.le η₁), sq_nonneg (B * η)]
  · grw [sqrt_sq B₀.le, primes.2]
    linarith [show 0 < x * B * η by positivity]

end FontaineMazurTheory.DeRham.Moving

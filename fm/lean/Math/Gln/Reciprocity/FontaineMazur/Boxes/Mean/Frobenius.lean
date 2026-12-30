import Gln.Reciprocity.FontaineMazur.Boxes.Mean.GrowingSequences
import Gln.Reciprocity.FontaineMazur.Boxes.Tight.DisplacedReadings
import Gln.Reciprocity.FontaineMazur.Boxes.Tight.Flat

noncomputable section

open Finset Real Filter Topology NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Boxes

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B} {R : L.Reader}
  {ι : InfinitePlace B.E} {β K : ℝ} {a : Γ → ℕ → ℂ} {κ : ℝ → ℂ}

namespace Mean.Run.Walks

variable {r : Run W L}

theorem isTight {D : ℕ → Type} [∀ t, AddCommGroup (D t)] [∀ t, Finite (D t)] (walks : r.Walks β a R ι D)
    (balanced : R.IsBalanced) (K : ℝ) (k : ℕ) : ∃ C : ℝ, ∀ᶠ t : ℕ in atTop, ∀ c : ℝ → Γ → D t → ℂ,
      (∀ z, IsSlope β a (r.x t) K (c · · z)) → (∀ u g, NearlyAdditive k fun z => along ι (c u g z)) →
      ∀ y ≥ r.x t, (r.S t).IsTight (data R t (r.S t) (fun u g z => along ι (c u g z)) y)
        ((r.S t).sum ((r.S t).neg _) 0) (C * (t : ℝ) ^ (7 / 8 : ℝ)) (exp y) := by
  obtain ⟨A, walk⟩ := walks
  obtain ⟨C, hC⟩ := balanced.isTight_displaced W k A
  refine ⟨C, ?_⟩
  filter_upwards [r.pow_le C, eventually_ge_atTop 1, eventually_le_mul K one_pos] with t far ht size c hc add y hy
  have := hC _ (r.coarse t) ht le_rfl (far.trans (exp_le_exp.2 hy)) 1
    (h := fun p v z => along ι (c (log p - y) ((r.S t).frob v) z)) fun _ _ _ => add _ _
  simp only [inv_one, one_mul, L.low_self] at this
  refine this fun b hb => le_trans (le_of_eq ?_) (walk t c (fun z => (hc z).mono (by linarith)) b hb y hy)
  have := R.rank_pos
  rw [balanced.total_eq]
  field_simp

theorem isTight_line (walks : r.Walks β a R ι B.Digits) (balanced : R.IsBalanced) (K : ℝ) :
    ∃ C : ℝ, ∀ᶠ t : ℕ in atTop, ∀ c, IsSlope β a (r.x t) K c → ∀ y ≥ r.x t,
      (r.S t).IsTight (data R t (r.S t) (line ι t c) y) ((r.S t).sum ((r.S t).neg _) 0)
        (C * (t : ℝ) ^ (7 / 8 : ℝ)) (exp y) :=
  (walks.isTight balanced (max B.radius 1 * K) #(B.ball (3 * B.radius))).imp fun _ h => h.mono fun t h c hc =>
    h (fun u g z => B.seed z ι * c u g) (fun z => hc.const_mul (norm_seed_apply_le ι z)) (nearlyAdditive_line ι t c)

theorem null_gap (walks : r.Walks β a R ι B.Digits) (balanced : R.IsBalanced) (ha : R.IsRealVector W ι β a)
    {q : ℕ} (hq : q.Prime) (good : q ∉ W.bad) (split : ∀ φ, W.IsFrob q φ → φ ∈ L.coarse)
    {c : ℕ → ℝ → Γ → ℂ} (hc : ∀ t, IsSlope β a (r.x t) K (c t)) (j : ℕ) :
    Null fun t => 𝔼 v : (r.S t).Place q, ((r.S t).atDepth v (exp (r.x t))).gap
      (graph R t (r.S t) (line ι t fun u => c t (u + j * log q)) (r.x t))
      ((r.S t).relabel ((L.act t (((r.S t).frob v)⁻¹ ^ j)).prodCongr (.refl _))
        (graph R t (r.S t) (line ι t (c t)) (r.x t))) := by
  have power (x) : (q : ℝ) ^ j * exp x = exp (x + j * log q) := by
    rw [exp_add, exp_nat_mul, exp_log (by exact_mod_cast hq.pos), mul_comm]
  have hA : 0 ≤ j * log q := by positivity
  generalize j * log q = A at *
  obtain ⟨K', shift⟩ : ∃ K', ∀ t, ∀ y ∈ Set.Icc 0 A, IsSlope β a (r.x t) K' fun u => c t (u + y) :=
    ⟨_, fun t y hy => (hc t).shift ((abs_of_nonneg hy.1).trans_le hy.2)⟩
  obtain ⟨C, tight⟩ := walks.isTight_line balanced K'
  obtain ⟨C₁, hC₁, bound⟩ := IsSlope.exists_bound ha.bounded β K'
  obtain ⟨C₂, congruent⟩ := R.displaced_congruent W
  have radius := B.radius_pos
  set D := ‖B.radix‖ + (B.radius * C₁ + 2)
  refine ((Null.const 1).add ((Null.flat C).add (Null.flat C))).mono ?_
  filter_upwards [tight, r.exp_pow_le D C₂, eventually_pow_le_exp (3 + D) C₂, eventually_le_mul 1 one_pos,
    eventually_rpow_le (1 + A) (by norm_num : (0 : ℝ) < 1 / 32) one_pos] with t tight far scale ht long
  simp only [rpow_zero, mul_one, one_mul] at long ht
  specialize shift t
  have level := r.level t
  clear hc
  generalize r.S t = S, r.x t = x, c t = s, (t : ℝ) ^ (1 / 32 : ℝ) = τ, C * (t : ℝ) ^ (7 / 8 : ℝ) = e at *
  have last := shift A ⟨hA, le_rfl⟩
  have d₁ := (tight _ last x le_rfl).dist_le (Λ := τ) (isBarycentre_graph ..)
    (S.isBarycentre _ 1 (exp_pos τ) (exp_pos x)) (by linarith)
    (by rw [← exp_add, log_exp, log_exp, abs_le]; constructor <;> linarith)
  have d₂ := Model.dist_le_of_isTight (m := S.sum (S.neg _) 0) (e := e) (Λ := τ)
    (X := exp x) (X' := exp (x + A)) (z := data R t S (line ι t s) x) (fun Y hY => by
      rw [Set.uIcc_of_le (by simpa using hA)] at hY
      obtain ⟨y, rfl⟩ : ∃ y, exp (x + y) = Y := ⟨log Y - x, by simp [exp_log ((exp_pos x).trans_le hY.1)]⟩
      rw [← data_shift R t S _ x y]
      exact tight _ (shift y (by simpa using hY)) _ (exp_le_exp.1 hY.1))
    (isBarycentre_graph ..) (S.isBarycentre _ 1 (exp_pos τ) (exp_pos _)) (by linarith)
    (by rw [log_exp, log_exp, abs_le]; constructor <;> linarith)
    (by rw [← exp_add, log_exp, log_exp, abs_le]; constructor <;> linarith)
  have invariant (k) (hk : k ∈ L.coarse) (u g) :
      line ι t (fun u => s (u + A)) u (k * g) = line ι t (fun u => s (u + A)) u g := by
    ext z
    exact congrArg (fun w => along ι (B.seed z ι * w)) (last.congr (ha.coarse_mul k hk g) u)
  have hD : 2 ≤ D := by linarith [_root_.norm_nonneg B.radix, mul_pos radius hC₁, show D = _ + _ from rfl]
  have size : t + 2 ≤ exp (D * t) := by nlinarith [add_one_le_exp (D * t)]
  have main := congruent S (le_refl t) level size invariant ⟨∅, by simp [exp_nonneg], fun u u' hu le hu' _ g z => by
      have : B.radius * C₁ ≤ exp ((B.radius * C₁ + 2) * t) := by
        nlinarith [add_one_le_exp ((B.radius * C₁ + 2) * t), mul_pos radius hC₁]
      have step := sub_nonneg.2 le
      grw [line, line, ← map_sub, ← mul_sub, len_along_le, norm_mul, norm_seed_apply_le,
        (bound last g hu le hu'.le).2, ← mul_assoc B.radius, this, ← mul_assoc, ← exp_add, ← add_mul]⟩
    (exp_pos τ) far (exp_pos x) (by
      grw [log_exp, mul_comm, ← scale]
      gcongr
      linarith) hq good j fun _ => 1
  replace main := main.trans (inv_le_one_of_one_le₀ (by linarith))
  grw [← main, ← Fintype.expect_const (ι := S.Place q) (60 * τ * √e + _), ← expect_add_distrib]
  refine expect_le_expect fun v _ => ?_
  have mem : (S.frob v)⁻¹ ^ j ∈ L.coarse := pow_mem (inv_mem (split _ (S.isFrob hq good v))) j
  grw [← Points.Pairing.gap_le_localDistance]
  refine (Points.Pairing.gap_le_gap_add_dist ..).trans (add_le_add le_rfl (add_le_add ?_ ?_))
  · rwa [centre_eq]
  rw [power, S.centre_eq_relabel (γ := 1)
    (z := fun u g => R.displaced S.toPoints t t g (line ι t (fun u => s (u + A)) u g)) (exp_pos _) (exp_pos _)
    ((L.act t ((S.frob v)⁻¹ ^ j)).prodCongr (.refl _)) fun u g => by
      rw [mul_one, ← inv_pow, inv_one, one_mul, invariant _ mem, R.displaced_mul _ le_rfl mem],
    S.dist_relabel, centre_eq]
  rwa [← data_shift R t S _ x A] at d₂

end Mean.Run.Walks

end FontaineMazurTheory.Boxes

import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.EnsembleLimits
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.GaussianVectors
noncomputable section
namespace SteinbergRankThree.Isogeny
open Matrix Filter Topology Cls Asymptotics Gaussian Chains MeasureTheory
open scoped Matrix.Norms.Elementwise
set_option linter.unusedSectionVars false
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]

def Cls.weightedMatrixPair (w : Bool → ℝ) : Matrix ι ι ℝ →ₗ[ℝ] Cls ι := .pi fun f => w f • .id

theorem Cls.weightedMatrixPair_apply (w) (X : Matrix ι ι ℝ) (f) : weightedMatrixPair w X f = w f • X := rfl

theorem Cls.weightedMatrixPair_single (f) (X : Matrix ι ι ℝ) : weightedMatrixPair (Pi.single f 1) X = Pi.single f X := by
  funext g; by_cases e : g = f <;> simp [weightedMatrixPair_apply, e]

theorem Cls.push_ten_eq_conj (A : Matrix κ ι ℝ) (w X) : push A (weightedMatrixPair w X) = weightedMatrixPair w (A * X * Aᵀ) := by funext f; simp [push, weightedMatrixPair_apply]

def Form.energy (Γ : Form κ) (w w' : Bool → ℝ) : ℝ := ∑ i, ∑ j, Γ (weightedMatrixPair w (single i j 1)) (weightedMatrixPair w' (single i j 1))

abbrev Form.total (Γ : Form κ) (f f' : Bool) : ℝ := Γ.energy (Pi.single f 1) (Pi.single f' 1)

theorem IsMoment.swap {Γ : Form κ} (h : IsMoment Γ) (X w i j) : Γ X (weightedMatrixPair w (single j i 1)) = Γ X (weightedMatrixPair w (single i j 1)) := by
  rw [← h.transpose]; congr 1; funext f; simp [weightedMatrixPair_apply]

theorem IsMoment.energy_nonneg {Γ : Form κ} (h : IsMoment Γ) (w) : 0 ≤ Γ.energy w w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h.nonneg _

theorem IsMoment.energy_add {Γ : Form κ} (h : IsMoment Γ) (w v) (t : ℝ) :
    Γ.energy (w + t • v) (w + t • v) = Γ.energy w w + 2 * t * Γ.energy w v + t ^ 2 * Γ.energy v v := by
  have e (X : Matrix κ κ ℝ) : weightedMatrixPair (w + t • v) X = weightedMatrixPair w X + t • weightedMatrixPair v X := by funext f; simp [weightedMatrixPair_apply, add_smul, mul_smul]
  simp only [Form.energy, e, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr! 2
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h.comm (weightedMatrixPair v _) (weightedMatrixPair w _)]
  ring

theorem IsMoment.energy_le {Γ : Form κ} (h : IsMoment Γ) (w v) : |2 * Γ.energy w v| ≤ Γ.energy w w + Γ.energy v v :=
  have k t := (h.energy_nonneg _).trans_eq (h.energy_add w v t)
  _root_.abs_le.2 ⟨by linarith [k 1], by linarith [k (-1)]⟩

structure Chains.Gauge (S : Chains ι) (φ : S.Chain → (ι → ℝ) → ℝ) (q : ℕ) : Prop where
  ne : q ≠ 0 := by norm_num
  le : q ≤ 4 := by norm_num
  smul (c) (t : ℝ) (s) : φ c (t • s) = t ^ (2 * q) * φ c s
  anti (s) : Antitone (φ · s)
  tame {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ → ℝ) : Tame S.size fun x => φ x.1 (x.2 *ᵥ s)

namespace State
variable {S : Chains ι} [L : Fact S.Lawful] (μ : State S κ) {g : S.Chain → Law (Cls ι)}

theorem growth_mul (R : Matrix ι κ ℝ) (A : Matrix κ α ℝ) : growth (R * A) ≤ (1 + Fintype.card κ) ^ 8 * growth A * growth R := by
  have : ‖R * A‖ ≤ Fintype.card κ * (‖R‖ * ‖A‖) := (norm_le_iff (by positivity)).2 fun i j =>
    (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (norm_entry_le_entrywise_sup_norm R) (norm_entry_le_entrywise_sup_norm A)).trans (by simp)
  simp only [growth, ← mul_pow]
  gcongr
  have : 0 ≤ ‖R‖ * ‖A‖ + Fintype.card κ + (1 + Fintype.card κ) * (‖R‖ + ‖A‖) := by positivity
  linarith

theorem tame_growth (A : Matrix κ α ℝ) : Tame S.size fun x => growth (x.2 * A) :=
  S.tame (.of_le ((isBigO_refl _ _).const_mul_left _) fun R => (abs_of_nonneg (zero_le_one.trans (one_le_growth _))).trans_le (growth_mul R A))

def pull (A : Matrix κ α ℝ) : State S α := μ.map (fun x => (x.1, x.2 * A)) S.one_le_size <| by
  simp only [size, mul_push]
  exact (tame_chainSigmaSq_push (nonneg_one.push A)).add (tame_growth A)

theorem instability_pull (A : Matrix κ α ℝ) (Z) : (μ.pull A).meanInstability Z = μ.meanInstability (push A Z) := by simp only [meanInstability, ← mul_push]; rfl

theorem form_pull (A : Matrix κ α ℝ) (X Y) : (μ.pull A).form g X Y = μ.form g (push A X) (push A Y) :=
  congrArg μ.val (funext fun x => congrArg₂ (fun U V => (g x.1).formBilinear U V) (mul_push x.2 A X) (mul_push x.2 A Y))

theorem along_pull (A : Matrix κ α ℝ) (φ s) : (μ.pull A).along φ s = μ.along φ (A *ᵥ s) := by simp only [along, mulVec_mulVec]; rfl

theorem has_pull {Z : Cls α} (z : Z.Nonneg) : (mean _).Has (fun x => μ.meanInstability (push (mat x) Z)) (∫ x, μ.meanInstability (push (mat x) Z) ∂gauss _) :=
  has_of_smul 4 (μ.isHeat.continuous ((continuous_push Z).comp continuous_mat) fun _ => z.push _) fun t x => by
    rw [mat_smul, smul_push, μ.isHeat.smul (z.push _) (sq_nonneg t), ← pow_mul]

theorem tame_pull : Tame growth fun x : κ × α → ℝ => (μ.pull (mat x)).val S.size := by
  have H := μ.has (S.tame (isBigO_refl _ _))
  refine .of_le ((μ.has_pull nonneg_one).1.add ((isBigO_refl _ _).const_mul_left ((1 + Fintype.card κ) ^ 8 * μ.val fun x => growth x.2))) fun x => ?_
  have K := μ.has (tame_growth (mat x))
  have e : (μ.pull (mat x)).val S.size = _ := (((μ.has_instability_push (nonneg_one.push (mat x))).add K).congr fun y => by rw [← mul_push]; rfl).2
  have l := K.le (H.mul ((1 + Fintype.card κ) ^ 8 * growth x)) fun y => (growth_mul _ _).trans <| by
    unfold growth; gcongr; exact (norm_le_iff (norm_nonneg _)).2 fun i j => norm_le_pi_norm x (i, j)
  rw [abs_of_nonneg (Mean.nonneg _ (isBigO_refl _ _) fun _ => zero_le_one.trans (S.one_le_size _)), e]
  linarith

variable (α) in
def avg : State S α := (mean (κ × α)).bind (fun x => μ.pull (mat x)) S.one_le_size μ.tame_pull

theorem instability_avg_eq_integral {Z : Cls α} (z : Z.Nonneg) : (μ.avg α).meanInstability Z = ∫ x, μ.meanInstability (push (mat x) Z) ∂gauss _ :=
  (congrArg (mean _).val (funext fun x => μ.instability_pull (mat x) Z)).trans (μ.has_pull z).2

theorem instability_avg_push_orthogonal {Z : Cls α} (z : Z.Nonneg) {O : Matrix α α ℝ} (h : Oᵀ * O = 1) : (μ.avg α).meanInstability (push O Z) = (μ.avg α).meanInstability Z := by
  simp only [μ.instability_avg_eq_integral z, μ.instability_avg_eq_integral (z.push O), ← mul_push]
  exact integral_rotate h (μ.isHeat.continuous (continuous_push Z) z.push)

theorem form_avg (b : S.Bounds g) (w w') (X Y : Matrix α α ℝ) : (μ.avg α).form g (weightedMatrixPair w X) (weightedMatrixPair w' Y) =
    μ.form g (weightedMatrixPair w 1) (weightedMatrixPair w' 1) * (X.trace * Y.trace) + (μ.form g).energy w w' * ((X * Yᵀ).trace + (X * Y).trace) := by
  refine (((wick ((μ.form g).compl₁₂ (weightedMatrixPair w) (weightedMatrixPair w')) X Y).congr
    (ψ := fun x => (μ.pull (mat x)).form g (weightedMatrixPair w X) (weightedMatrixPair w' Y)) fun x => by rw [form_pull, push_ten_eq_conj, push_ten_eq_conj]; rfl).2).trans ?_
  rw [mul_add, ← add_assoc]
  simp only [LinearMap.compl₁₂_apply, Form.energy]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (μ.isMoment b).swap (weightedMatrixPair w (single i j 1)) w' i j]

theorem eventually_instability_avg_le (f) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (μ.avg (Fin m)).meanInstability ((m : ℝ)⁻¹ • Pi.single f 1) ≤ μ.meanInstability (Pi.single f 1) + ε := by
  set Z : Cls κ := Pi.single f 1
  have z : Z.Nonneg := nonneg_single f .one
  obtain ⟨C, c0, c⟩ : ∃ C ≥ 0, ∀ W : Cls κ, W.Nonneg → μ.meanInstability W ≤ μ.meanInstability Z + ε / 2 + C * ‖W - Z‖ ^ 2 := by
    obtain ⟨C, c0, c⟩ := μ.slack.bound
    have := μ.isHeat.nonneg z
    have := μ.isHeat.nonneg nonneg_one
    let n : ℝ := Fintype.card κ
    let a := n * (μ.meanInstability Z + μ.meanInstability 1) + C * ‖Z‖ * (n * ‖(1 : Cls κ)‖ + 1)
    refine ⟨n ^ 2 * μ.meanInstability 1 + C * (n * ‖(1 : Cls κ)‖ + 1) + ε⁻¹ * a ^ 2 / 2, by positivity, fun W w => ?_⟩
    have h := μ.isHeat.near z w
    have k : μ.slack W ((n * ‖W - Z‖) • 1 - (W - Z)) ≤ C * (‖Z‖ + ‖W - Z‖) * (n * ‖W - Z‖ * ‖(1 : Cls κ)‖ + ‖W - Z‖) := by
      refine (abs_le.1 (c _ _)).2.trans ?_
      gcongr
      exacts [norm_le_norm_add_norm_sub' .., (norm_sub_le ..).trans (by rw [norm_smul, Real.norm_of_nonneg (by positivity)])]
    have l := two_mul_le_add_mul_sq (a := 1) (b := a * ‖W - Z‖) e
    simp only [a, n] at h k l ⊢
    linarith
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (C * (2 * Fintype.card κ ^ 2))).eventually_le_const (half_pos e)] with m m0 l
  have y : Nonneg ((m : ℝ)⁻¹ • Pi.single f 1 : Cls (Fin m)) := (nonneg_single f .one).smul (by positivity)
  let D (x : κ × Fin m → ℝ) : Matrix κ κ ℝ := (m : ℝ)⁻¹ • (mat x * (1 : Matrix (Fin m) (Fin m) ℝ) * (mat x)ᵀ) - 1
  have H (i j : κ) : (mean _).Has (fun x => D x i j ^ 2) ((1 + (1 : Matrix κ κ ℝ) i j ^ 2) / m) := by
    convert (((has_entries (α := Fin m) 1 1 i j i j).mul ((m : ℝ)⁻¹ ^ 2)).sub ((has_entry 1 i j).mul (2 * (m : ℝ)⁻¹ * (1 : Matrix κ κ ℝ) i j))).add
      (Mean.const _ ((1 : Matrix κ κ ℝ) i j ^ 2)) using 1
    · ext x; simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · simp only [isSymm_one.apply i j, one_apply_eq, transpose_one, Matrix.mul_one, trace_one, Fintype.card_fin]; field_simp; ring
  rw [μ.instability_avg_eq_integral y]
  refine ((μ.has_pull y).le ((Mean.const _ (μ.meanInstability Z + ε / 2)).add ((Mean.Has.sum .univ fun p : κ × κ => H p.1 p.2).mul C)) fun x => ?_).trans ?_
  · refine (c _ (y.push _)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ c0))
    rw [push_smul, push_single, ← Pi.single_smul, ← Pi.single_sub, Pi.norm_single, ← Real.le_sqrt (norm_nonneg _) (by positivity)]
    change ‖D x‖ ≤ _
    generalize D x = W
    exact (norm_le_iff (Real.sqrt_nonneg _)).2 fun i j => (Real.norm_eq_abs _).trans_le <| Real.abs_le_sqrt
      (Finset.single_le_sum (f := fun p : κ × κ => W p.1 p.2 ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (i, j)))
  · have : C * ∑ p : κ × κ, (1 + (1 : Matrix κ κ ℝ) p.1 p.2 ^ 2) / m ≤ C * ∑ _p : κ × κ, (2 : ℝ) / m := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right ?_ m.cast_nonneg) c0
      rw [one_apply]; split <;> norm_num
    rw [show C * ∑ _p : κ × κ, (2 : ℝ) / m = C * (2 * Fintype.card κ ^ 2) / m by simp; ring] at this
    linarith

def Below (φ : S.Chain → (ι → ℝ) → ℝ) (b : ℝ) : Prop := ∃ ψ, Integrable ψ (gauss κ) ∧ (∀ s, μ.along φ s ≤ ψ s) ∧ ∫ s, ψ s ∂gauss κ ≤ b

variable {μ} {φ : S.Chain → (ι → ℝ) → ℝ} {q : ℕ} {a b : ℝ}

theorem Below.mono (h : μ.Below φ a) (l : a ≤ b) : μ.Below φ b := let ⟨ψ, i, j, k⟩ := h; ⟨ψ, i, j, k.trans l⟩

theorem Below.avg (h : μ.Below φ b) (g : S.Gauge φ q) (s : α → ℝ) : (μ.avg α).along φ s ≤ b * (s ⬝ᵥ s) ^ q := by
  have e (t : ℝ) u : (μ.avg α).along φ (t • u) = t ^ (2 * q) * (μ.avg α).along φ u :=
    (((Mean.has _ (g.tame u)).mul _).congr fun x => by rw [mulVec_smul, g.smul]).2
  obtain rfl | ⟨t, u, n, rfl⟩ := exists_unit s
  · simpa [g.ne] using (e 0 0).le
  obtain ⟨ψ, i, j, k⟩ := h
  have p := preserving_mulVec (κ := κ) n
  have : (μ.avg α).along φ u ≤ b := (le_integral (Mean.has _ (Mean.tame_val S.one_le_size μ.tame_pull (g.tame u)))
    (p.integrable_comp_of_integrable i) fun x => (μ.along_pull (mat x) φ u).trans_le (j _)).trans ((Gaussian.integral_comp p i.1).trans_le k)
  rw [e]
  refine (mul_le_mul_of_nonneg_left this ((even_two_mul q).pow_nonneg t)).trans_eq ?_
  simp [n]; ring

theorem Below.step (h : μ.Below φ b) (g : S.Gauge φ q) {A : Matrix α α ℝ} (t : (A * Aᵀ).trace = 1) {ν : State S α}
    (c : ((μ.avg α).pull A).Coarser ν) : ∃ k ∈ Set.Icc 1 (moment (2 * q)), ν.Below φ (b * k) := by
  obtain ⟨i, m⟩ := length_le A t q g.ne g.le
  refine ⟨_, m, _, i.const_mul b, fun s => le_trans ?_ (h.avg g _), (integral_const_mul ..).le⟩
  rw [← along_pull]
  exact neg_le_neg_iff.1 ((LinearMap.map_neg _ _).ge.trans
    ((c _ (g.tame s).neg_left fun _ _ _ l => neg_le_neg (g.anti _ l)).trans (LinearMap.map_neg _ _).le))

end State

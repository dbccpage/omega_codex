import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.LipschitzBumps
import Gln.GaussianModel.Ramanujan.Automorphic.Volume.Torus

noncomputable section
namespace RamanujanBound.Cusp.Bounded
open NumberField MeasureTheory Measure GaussianFoundations.Ideles RamanujanBound.Statement Matrix Topology Filter Function Real
open scoped Pointwise Classical
variable {n N : ℕ} {E : Type} [Field E] [NumberField E] {f : GA n E → ℝ} {φ : GA n E → ℂ} {r s : ℝ} {t : Fin n → ℝ}

def spread (t : Fin n → ℝ) : ℝ := ‖fun p : Fin n × Fin n => t p.1 - t p.2‖

theorem spread_nonneg : 0 ≤ spread t := norm_nonneg _

theorem abs_le_spread (t : Fin n → ℝ) (i j) : |t i - t j| ≤ spread t := norm_le_pi_norm (fun p : Fin n × Fin n => t p.1 - t p.2) (i, j)

theorem spread_le (p : 0 ≤ r) (h : ∀ i j, t i - t j ≤ r) : spread t ≤ r :=
  (pi_norm_le_iff_of_nonneg p).2 fun _ => abs_sub_le_iff.2 ⟨h .., h ..⟩

variable (E) in
theorem exists_shift (t : Fin n → ℝ) : ∃ z u, ‖u‖ ≤ spread t ∧ torus E t = GeneralLinearGroup.scalar (Fin n) z * torus E u := by
  obtain ⟨a, h⟩ : ∃ a, ∀ i, |t i - a| ≤ spread t := by cases n; exacts [⟨0, finZeroElim⟩, ⟨t 0, (abs_le_spread t · 0)⟩]
  refine ⟨dilate E a, (t · - a), (pi_norm_le_iff_of_nonneg spread_nonneg).2 h, ?_⟩
  rw [show GeneralLinearGroup.scalar (Fin n) (dilate E a) = torus E fun _ => a from Units.ext rfl, ← torus_add]
  simp [Pi.add_def]

theorem exists_gap (l : 2 ≤ n) (a : Antitone t) : ∃ k, 0 < k ∧ k < n ∧ ∀ i j : Fin n, i < k → k ≤ j → t j - t i ≤ -(spread t / n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨k, h⟩ := Finite.exists_max fun k : Fin (n + 1) => t k.castSucc - t k.succ
  have p := sub_nonneg.2 (a k.castSucc_le_succ)
  have (i : Fin (n + 2)) : t 0 - t i ≤ i.1 * (t k.castSucc - t k.succ) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i e => simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ] at e ⊢; linarith [h i]
  have : spread t / (n + 2 : ℕ) ≤ t k.castSucc - t k.succ := (div_le_iff₀' (by positivity)).2 <| spread_le (by positivity) fun i j => by
    grw [a i.zero_le, this j, j.2]
  exact ⟨k + 1, by omega, by omega, fun i j p q => by linarith [@a i k.castSucc (Nat.le_of_lt_succ p), @a k.succ j q]⟩

theorem natCast_mem_small (N : ℕ) : (N : Adele E) ∈ small E N N :=
  ⟨by simpa only [map_natCast, norm_one, mul_one] using Nat.norm_cast_le (α := mixedEmbedding.mixedSpace E) N, fun v => by simp⟩

theorem dilate_mul_mem {z : Adele E} (m : z ∈ small E N r) (s : ℝ) : dilate E s * z ∈ small E N (r * exp s) :=
  mul_comm z _ ▸ mul_mem_small m ⟨by simp only [arch_dilate, norm_algebraMap', norm_eq_abs, abs_exp, le_rfl], fun v => by simp⟩

def Grows (s : ℝ) (φ : GA n E → ℂ) : Prop :=
  ∀ C, IsCompact C → ∃ A, ∀ t, Antitone t → ∀ c ∈ C, ‖φ (torus E t * c)‖ ≤ A * exp (s * spread t)

theorem conv_mul_eq (f : GA n E → ℝ) {C : Set (GA n E)} {c} (m : c ∈ C) (g) :
    conv f φ (g * c) = ∫ h in C * tsupport f, f (c⁻¹ * h) • φ (g * h) ∂haar := by
  rw [conv_mul, conv, setIntegral_eq_integral_of_forall_compl_eq_zero fun h o => ?_]
  rw [image_eq_zero_of_notMem_tsupport (f := f) fun r => o ⟨c, m, _, r, mul_inv_cancel_left ..⟩, zero_smul]

theorem Grows.difference (G : Grows s φ) (cont : Continuous φ) (ker : IsKernel f) (lip : IsLip f) {C : Set (GA n E)} (cpt : IsCompact C) :
    ∃ M ≠ 0, ∀ R, ∃ A, ∀ t, Antitone t → ∀ r ∈ Set.Icc 0 R, ∀ k < n, ∀ x : Fin n → Fin n → Adele E, (∀ i j, x i j ∈ small E M r) → ∀ c ∈ C,
      ‖conv f φ (torus E t * c) - conv f φ (torus E t * (unipotent k x * c))‖ ≤ A * r * exp (s * spread t) := by
  obtain ⟨M, ne, L, l⟩ := lip C cpt
  refine ⟨M, ne, fun R => ?_⟩
  obtain ⟨D, d, sub, mem⟩ : ∃ D, IsCompact D ∧ C ⊆ D ∧
      ∀ k < n, ∀ x : Fin n → Fin n → Adele E, (∀ i j, x i j ∈ small E M R) → ∀ c ∈ C, unipotent k x * c ∈ D :=
    ⟨_, cpt.union (.mul (isCompact_iUnion fun k : Fin n => (isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
      isCompact_small (K := E) (N := M) (r := R)).image (continuous_unipotent (k := k))) cpt), Set.subset_union_left,
      fun k l x m c o => .inr (Set.mul_mem_mul (Set.mem_iUnion.2 ⟨⟨k, l⟩, x, m, rfl⟩) o)⟩
  obtain ⟨A, a⟩ := G _ (d.mul ker.2)
  refine ⟨L * A * haar.real (D * tsupport f), fun t anti r p k lt x m c o => ?_⟩
  have i (y : GA n E) := ((ker.translate y).integrable cont.locallyIntegrable (torus E t)).restrict (s := D * tsupport f)
  rw [conv_mul_eq f (sub o), conv_mul_eq f (mem k lt x (fun i j => small_mono dvd_rfl p.2 (m i j)) c o), ← integral_sub (i _) (i _)]
  refine (norm_setIntegral_le_of_norm_le_const (C := L * r * (A * exp (s * spread t))) (d.mul ker.2).measure_lt_top fun h q => ?_).trans_eq (by ring)
  have : ‖f (c⁻¹ * h) - f ((unipotent k x * c)⁻¹ * h)‖ ≤ L * r := by
    rw [_root_.mul_inv_rev, mul_assoc]
    refine abs_sub_le_iff.2 ⟨unipotent_inv x ▸ l r p.1 k (-x) (by simpa) c o h, ?_⟩
    simpa only [mul_inv_cancel_left] using l r p.1 k x m c o ((unipotent k x)⁻¹ * h)
  rw [← sub_smul, norm_smul]
  exact mul_le_mul this (a t anti h q) (norm_nonneg _) ((norm_nonneg _).trans this)

theorem constant_term_mul (c : Continuous φ) (left : ∀ γ g, φ (global γ * g) = φ g) (z : IsCuspidal φ) (ne : N ≠ 0) {k} (p : 0 < k) (q : k < n) (g) :
    ∫ x, φ (unipotent k (fun i j => N * x i j) * g) ∂box n E = 0 := by
  let γ : GL (Fin n) E := heckeMatrix (.mk0 (N : E) (by simpa)) k
  have d : (global γ).1 = diagonal fun i : Fin n => if i < k then (N : Adele E) else 1 :=
    (diagonal_map (map_zero _)).trans (congrArg _ (funext fun i => by by_cases i < k <;> simp [*]))
  have (x : Fin n → Fin n → Adele E) : unipotent k (fun i j => N * x i j) = global γ * unipotent k x * (global γ)⁻¹ := by
    refine eq_mul_inv_of_mul_eq (Units.ext (Matrix.ext fun i j => ?_))
    simp only [Units.val_mul, d, mul_diagonal, diagonal_mul, unipotent_apply]
    split_ifs <;> first | omega | ring
  simpa only [this, mul_assoc, left] using (isCuspidal_iff c left).1 z k p q _

theorem unipotent_mul_torus {k : ℕ} (gap : ∀ i j : Fin n, i < k → k ≤ j → t j - t i ≤ s) (x : Fin n → Fin n → Adele E) :
    unipotent k x * torus E t = torus E t * unipotent k fun i j => (dilate E (min (t j - t i) s)).1 * x i j := by
  rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc]
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [conj_torus, unipotent_apply, unipotent_apply]
  split_ifs with a b b
  exacts [by omega, by simp [a], by rw [min_eq_left (gap i j b.1 b.2)]; ring, by ring]

theorem Grows.conv (G : Grows s φ) (l : 2 ≤ n) (cont : Continuous φ) (left : ∀ γ g, φ (global γ * g) = φ g) (z : IsCuspidal φ)
    (ker : IsKernel f) (lip : IsLip f) : Grows (s - (n : ℝ)⁻¹) (conv f φ) := by
  intro C cpt
  obtain ⟨M, ne, h⟩ := G.difference cont ker lip cpt
  obtain ⟨R, p, sub⟩ := exists_domain_subset E
  obtain ⟨A, h⟩ := h (M * R)
  refine ⟨A * (M * R), fun t anti c o => ?_⟩
  obtain ⟨k, pos, lt, gap⟩ := exists_gap l anti
  have cc := ker.continuous_conv cont.locallyIntegrable
  have zero := constant_term_mul cc (fun γ g => by simp only [Bounded.conv, mul_assoc, left]) (ker.isCuspidal cont left z) ne pos lt (torus E t * c)
  generalize Bounded.conv f φ = ψ at *
  have cm : Continuous fun (x : Fin n → Fin n → Adele E) i j => M * x i j := by fun_prop
  have int := integrable_box (cc.comp' (((continuous_unipotent (k := k)).comp' cm).mul_const (torus E t * c)))
  have : ψ (torus E t * c) = ∫ x, ψ (torus E t * c) - ψ (unipotent k (fun i j => M * x i j) * (torus E t * c)) ∂box n E := by
    rw [integral_sub (integrable_const _) int, zero, integral_const, probReal_univ, one_smul, sub_zero]
  rw [this]
  refine (norm_integral_le_of_norm_le_const (ae_mem_domain.mono fun x m => ?_)).trans_eq (by rw [probReal_univ, mul_one])
  rw [← mul_assoc _ _ c, unipotent_mul_torus gap, mul_assoc _ _ c]
  have q : 0 ≤ spread t / n := div_nonneg spread_nonneg n.cast_nonneg
  refine (h t anti (M * R * exp (-(spread t / n))) ⟨by positivity, mul_le_of_le_one_right (by positivity) (by simpa)⟩ k lt _
    (fun i j => ?_) c o).trans_eq ?_
  · refine small_mono dvd_rfl ?_ (dilate_mul_mem (mul_mem_small (natCast_mem_small M) (sub (m i j))) _)
    gcongr; exact min_le_right ..
  · simp only [mul_assoc, ← exp_add]; ring_nf

end RamanujanBound.Cusp.Bounded

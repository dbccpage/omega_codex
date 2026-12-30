import Gln.GaussianModel.RankTwo.Points.RandomPoints.Means
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.Transfer
import Gln.GaussianModel.RankTwo.Planes.Directions
import Gln.GaussianModel.RankTwo.Lattices.Hecke
import Gln.GaussianModel.RankTwo.Foundations.Weights.Inequalities
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Length

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations Maass Lattices Planes Filter Topology Finset Real
open scoped Nat MatrixGroups
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) (p : RayPrime) {θ h : ℝ} {s w : Leg} {P Q : Problem}

instance {P : Type} (u : Finset P) (c h) : (Weight.ofFinset u c h).IsFinite :=
  ⟨u, inferInstance, (c ·), (↑), fun k => h k k.2, fun f => by rw [Weight.ofFinset_apply, ← sum_coe_sort]⟩

theorem primeDeg_pos : 0 < log p / classDeg := div_pos (log_prime_pos p) (mod_cast classDeg_pos)

structure Parts where
  {κ : Type}
  [fintype : Fintype κ]
  V : κ → L.Div
  moduli : Moduli W univ V
  sum : ∑ k, V k = power W p 1

attribute [instance] Parts.fintype

def Parts.one : Parts W p := ⟨fun _ : Unit => power W p 1, ⟨fun _ _ => modulus_power one_pos, by simp⟩, by simp⟩

instance : Nonempty (Parts W p) := ⟨.one W p⟩

variable {W p}

namespace Parts
variable (D : Parts W p)

def mean : Weight D.κ := .ofFinset univ (fun k => ddeg (D.V k) / (log p / classDeg)) fun k m => (div_pos (D.moduli.modulus k m).pos (primeDeg_pos p)).le

instance : D.mean.IsFinite := by unfold mean; infer_instance
instance : D.mean.IsMean := ⟨by simp [mean, ← sum_div, ← map_sum, D.sum, (primeDeg_pos p).ne']⟩

theorem modulus (o : 0 < θ) (k) : Modulus W (θ • D.V k) := (D.moduli.modulus k (mem_univ k)).smul o

theorem sum_smul : ∑ k, θ • D.V k = power W p θ := by rw [← smul_sum, D.sum, smul_power, mul_one]

theorem le_power (o : 0 < θ) (k) : θ • D.V k ≤ power W p θ :=
  (single_le_sum (fun k _ => (D.modulus o k).nonneg) (mem_univ k)).trans_eq D.sum_smul

theorem disjoint (o : 0 < θ) : (univ (α := D.κ) : Set _).Pairwise fun j k => θ • D.V j ⊓ θ • D.V k = 0 := D.moduli.disjoint.imp fun _ _ => smul_inf_smul o.le

theorem mul_mean (f) : θ * (log p / classDeg) * D.mean f = ∑ k, ddeg (θ • D.V k) * f k := by
  have := log_prime_pos p; have := classDeg_pos
  simp only [mean, Weight.ofFinset_apply, mul_sum, map_smul, smul_eq_mul]; congr! 1; field_simp

theorem mean_distAt (o : 0 < θ) (X X' : L.Sub Unit) : (D.mean fun k => distAt (θ • D.V k) X X') = distAt (power W p θ) X X' :=
  mul_left_cancel₀ (mul_pos o (primeDeg_pos p)).ne' <| by
    rw [mul_mean, ← mul_distAt_sum X X' (fun k _ => (D.modulus o k).nonneg) (D.disjoint o), D.sum_smul, divisorDegree_power, mul_div_assoc]

end Parts

variable (Y : Rules W)

def localEx (p : RayPrime) (θ : ℝ) (P : Problem) : ℝ := ⨅ D : Parts W p, D.mean fun k => Y.ex P + Y.defect (θ • D.V k) P

theorem localEx_le_mean (D : Parts W p) : localEx Y p θ P ≤ D.mean fun k => Y.ex P + Y.defect (θ • D.V k) P :=
  ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => Weight.IsFinite.nonneg _ fun _ => add_nonneg (Y.ex_nonneg _) (Y.defect_nonneg ..)⟩ D

theorem ex_le_localEx : Y.ex P ≤ localEx Y p θ P :=
  le_ciInf fun D => D.mean.const_le (fun _ => le_add_of_nonneg_right (Y.defect_nonneg ..)) (.of_finite _)

theorem localEx_nonneg : 0 ≤ localEx Y p θ P := (Y.ex_nonneg P).trans (ex_le_localEx Y)

theorem localEx_le_defect : localEx Y p θ P ≤ Y.ex P + Y.defect (power W p θ) P :=
  (localEx_le_mean Y (.one W p)).trans (Weight.le_const _ (by simp [Parts.one, smul_power]) (.of_finite _))

theorem localEx_le : localEx Y p θ P ≤ 2 * Y.C := by grw [localEx_le_defect, Y.ex_le, Y.defect_le, two_mul]

@[fun_prop] theorem bdd_localEx {α : Type*} (p : α → RayPrime) (θ : α → ℝ) (P : α → Problem) : Bdd fun a => localEx Y (p a) (θ a) (P a) :=
  .of_mem fun _ => ⟨localEx_nonneg Y, localEx_le Y⟩

theorem localEx_le_add (o : 0 < θ) (c : Congruent W (power W p θ) h P Q) : localEx Y p θ Q ≤ localEx Y p θ P + Y.C * h :=
  le_ciInf_add fun D => by
    grw [localEx_le_mean Y D, Weight.IsFinite.mono _ fun k => Y.local_le (D.modulus o k) (c.of_le (D.le_power o k))]; simp

theorem distAt_le_localEx (o : 0 < θ) (c : Congruent W (power W p θ) h P Q) :
    distAt (power W p θ) (Y.val P) (Y.val Q) ^ 2 ≤ 2 * (localEx Y p θ P + Y.C * h) := (div_le_iff₀' two_pos).1 <| le_ciInf_add fun D => by
  grw [← D.mean_distAt o, D.mean.sq_le _ (.of_finite _), Weight.IsFinite.mono _ fun k => Y.distAt_le (D.modulus o k) (c.of_le (D.le_power o k))]; simp

theorem continuous_localEx (o : 0 < θ) (z) : Continuous fun B => localEx Y p θ ⟨B, s, w, z⟩ :=
  continuous_iff_continuousAt.2 fun B => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (g := fun g => Y.C * move (g * B⁻¹)) (fun _ => dist_nonneg) (fun g => by
    have n : Near (move (g * B⁻¹)) ⟨B, s, w, z⟩ ⟨g, s, w, z⟩ := by simpa using Near.of_move (P := ⟨B, s, w, z⟩) (g * B⁻¹)
    exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (localEx_le_add Y o (.near n)), sub_le_iff_le_add'.2 (localEx_le_add Y o (.near n.symm))⟩)
    (((continuous_move.comp (continuous_mul_const B⁻¹)).const_mul Y.C).tendsto' _ _ (by simp))

theorem eventually_depth {w : ℝ} (θ a : ℝ) (k : 0 < h) (q : 0 < w) :
    ∀ᶠ J : ℕ in atTop, ∃ j : ℕ, θ ≤ h * w * j ∧ ∀ (p : RayPrime) (s : ℝ), s ≤ a * p → j + (⌊s / w⌋₊ !).factorization p ≤ J := by
  refine (eventually_ge_atTop (⌈θ / (h * w)⌉₊ + 2 * ⌈a / w⌉₊)).mono fun J big =>
    ⟨_, (div_le_iff₀' (mul_pos k q)).1 (Nat.le_ceil _), fun p s l => le_trans (Nat.add_le_add_left ?_ _) big⟩
  refine (Nat.factorization_factorial_le_div_pred p.2 _).trans (Nat.div_le_of_le_mul ?_)
  have : ⌊s / w⌋₊ ≤ ⌈a / w⌉₊ * p := Nat.floor_le_of_le (by grw [l, Nat.cast_mul, ← Nat.le_ceil, mul_div_right_comm])
  nlinarith [show p.1 ≤ 2 * (p.1 - 1) by have := p.2.two_le; omega]

variable (W) in
theorem congruent_keeps {J j : ℕ} {γ} (m : γ ∈ keeps (p.asIdeal ^ J)) (l : (w : ℝ) ≤ s) (k : 0 ≤ h) (e : j + (⌊(s : ℝ) / w⌋₊ !).factorization p ≤ J) (B) :
    Congruent W (power W p (h * w * j)) h ⟨B, s, w, 0⟩ ⟨B * ofInt γ, s, w, 0⟩ := by
  simpa using (Exact.rational (W := W) (B := B) (γ := 1) (γ' := γ) {p} (fun _ => j) l k <| by
    simpa using fun _ => Ideal.pow_le_pow_right e (mem_keeps.1 m)).congruent

variable (W) in
theorem eventually_congruent (θ a : ℝ) (k : 0 < h) (w : Leg) : ∀ᶠ J : ℕ in atTop, ∀ (p : RayPrime) (s : Leg), (w : ℝ) ≤ s → s ≤ a * p →
    ∀ γ ∈ keeps (p.asIdeal ^ J), ∀ B, Congruent W (power W p θ) h ⟨B, s, w, 0⟩ ⟨B * ofInt γ, s, w, 0⟩ :=
  (eventually_depth θ a k w.pos).mono fun _ ⟨_, d, e⟩ p s l u _ m B => (congruent_keeps W m l k.le (e p s u) B).of_le (power_mono d)

end RankTwoForms.Points

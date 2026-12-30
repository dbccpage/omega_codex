import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.Defs
import Gln.Reciprocity.FontaineMazur.Registers.ApproximatelyEqualFiltrations
import Gln.Reciprocity.FontaineMazur.Traces.PrimesInIntervals

noncomputable section

open Finset Real Discrete FontaineMazurTheory.Registers
open FontaineMazurTheory.Traces (weight)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.Tate

variable {Λ : DepthSpace} {G : Ground Λ} (P : PrimeDepths Λ) {s s' : Finset ℕ} (t : ℝ)
  {z z' : ℕ → RealFiltration G.Sub} {y y' : RealFiltration G.Sub} {a h : ℝ}

theorem apart_pool (s : Finset ℕ) : Depth.Apart s fun p => (exp t / p) • P p :=
  (P.apart s).smul fun _ _ => by positivity

def pool (s : Finset ℕ) (z : ℕ → RealFiltration G.Sub) : RealFiltration G.Sub :=
  (exp t)⁻¹.toNNReal • barycentre s (fun p => (exp t / p) • P p) z

def gain (s : Finset ℕ) (z : ℕ → RealFiltration G.Sub) (y : RealFiltration G.Sub) : ℝ :=
  (exp t)⁻¹ * ∑ p ∈ s, pairing ((exp t / p) • P p) y (z p)

theorem coe_inv_exp : ((exp t)⁻¹.toNNReal : ℝ) = (exp t)⁻¹ := Real.coe_toNNReal _ (by positivity)

theorem gain_le (hy : HtLE y (exp t * h)) : gain P t s z y - h ≤ ⟪y, pool P t s z⟫ := by
  have := (isBarycentre_barycentre (apart_pool P t s) z).le_inner hy
  rw [pool, EuclideanCone.inner_smul_right, coe_inv_exp, gain]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (by positivity))
  field_simp

theorem htLE_pool (s : Finset ℕ) (z : ℕ → RealFiltration G.Sub) :
    HtLE (pool P t s z) (exp t * (gain P t s z (pool P t s z) - ‖pool P t s z‖ ^ 2)) := by
  refine ((isBarycentre_barycentre (apart_pool P t s) z).htLE.smul (exp t)⁻¹.toNNReal).mono (le_of_eq ?_)
  rw [gain, pool, sum_congr rfl fun p hp => pairing_smul_left ((apart_pool P t s).nonneg p hp) _ _ _,
    ← mul_sum, EuclideanCone.norm_smul, coe_inv_exp]
  field_simp

theorem perm_pool [Registers G] (g : LocalPerm) : g • pool P t s z = pool P t s fun p => g • z p := by
  rw [pool, smul_comm, G.perm_barycentre (apart_pool P t s), pool]

theorem pool_congr (eq : ∀ p ∈ s, z p = z' p) : pool P t s z = pool P t s z' := by
  rw [pool, barycentre_congr (x' := z') fun p hp => eq p hp ▸ .refl _ _, pool]

section

variable (hs : ∀ p ∈ s, p.Prime)

include hs

theorem sum_size_pool (a : ℝ) : (exp t)⁻¹ * ∑ p ∈ s, size ((exp t / p) • P p) * a = weight s * a := by
  rw [weight, mul_sum, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [size_smul, P.size_eq (hs p hp)]
  field_simp

theorem norm_pool_le (le : ∀ p ∈ s, ‖z p‖ ≤ a) : ‖pool P t s z‖ ≤ weight s * a := by
  rw [pool, EuclideanCone.norm_smul, coe_inv_exp, ← sum_size_pool P t hs]
  gcongr
  exact (norm_barycentre_le (apart_pool P t s) z).trans <| sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_left (le p hp) (size_nonneg ((apart_pool P t s).nonneg p hp))

theorem dist_pool_le (le : ∀ p ∈ s, dist (z p) (z' p) ≤ a) :
    dist (pool P t s z) (pool P t s z') ≤ weight s * a := by
  rw [pool, pool, EuclideanCone.dist_smul_smul, coe_inv_exp, ← sum_size_pool P t hs]
  gcongr
  exact (dist_barycentre_le (apart_pool P t s) z z').trans <| sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_left (le p hp) (size_nonneg ((apart_pool P t s).nonneg p hp))

theorem isBounded_pool (le : ∀ p ∈ s, (z p).IsBounded a) : (pool P t s z).IsBounded (weight s * a) := by
  have := (isBounded_barycentre (apart_pool P t s) le).smul (exp t)⁻¹.toNNReal
  rwa [coe_inv_exp, sum_size_pool P t hs] at this

theorem near_pool (le : ∀ p, Near (z p) 0 a) : Near (pool P t s z) 0 (weight s * a) := fun R hR => by
  choose u bounded near using fun p => le p R hR
  refine ⟨pool P t s u, ?_, ?_⟩
  · rw [mul_left_comm]; exact isBounded_pool P t hs fun p _ => bounded p
  · rw [mul_div_assoc]; exact dist_pool_le P t hs fun p _ => near p

theorem le_inner_pool (hy : HtLE y 0) (le : ∀ p ∈ s, a ≤ ⟪y, z p⟫) : weight s * a ≤ ⟪y, pool P t s z⟫ := by
  refine le_trans ?_ (gain_le P t (h := 0) (by simpa using hy))
  rw [sub_zero, gain, ← sum_size_pool P t hs]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by positivity)
  have := (apart_pool P t s).nonneg p hp
  exact (mul_le_mul_of_nonneg_left (le p hp) (size_nonneg this)).trans (inner_le_pairing this _ _)

theorem dist_smul_pool_sq_le (hy : HtLE y 0) (le : ∀ p ∈ s, a ≤ ‖z p‖ ^ 2 - dist y (z p) ^ 2) :
    dist ((weight s).toNNReal • y) (pool P t s z) ^ 2 ≤ ‖pool P t s z‖ ^ 2 - weight s ^ 2 * a := by
  have pos := Traces.Window.weight_nonneg s
  have := le_inner_pool P t hs (z := z) (a := (a + ‖y‖ ^ 2) / 2) hy fun p hp => by
    linarith [le p hp, EuclideanCone.dist_sq_eq y (z p)]
  rw [EuclideanCone.dist_sq_eq, EuclideanCone.norm_smul, EuclideanCone.inner_smul_left, Real.coe_toNNReal _ pos]
  nlinarith [mul_le_mul_of_nonneg_left this pos]

theorem pool_const (hy : HtLE y 0) : pool P t s (fun _ => y) = (weight s).toNNReal • y := by
  have h₁ := dist_smul_pool_sq_le P t hs (z := fun _ => y) (a := ‖y‖ ^ 2) hy (by simp)
  have h₂ := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (norm_pool_le P t hs (z := fun _ => y) fun _ _ => le_rfl) 2
  exact (dist_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

theorem gain_sub_le (le : ∀ p ∈ s, ‖z p‖ ≤ a) (y y' : RealFiltration G.Sub) :
    gain P t s z y - gain P t s z y' ≤ weight s * (a * dist y y') := by
  rw [gain, gain, ← mul_sub, ← sum_sub_distrib, ← sum_size_pool P t hs]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by positivity)
  have pos := (apart_pool P t s).nonneg p hp
  refine (le_abs_self _).trans ((abs_pairing_sub_le pos _ _ _ _).trans ?_)
  rw [dist_self, mul_zero, mul_zero, add_zero, mul_assoc]
  gcongr
  exacts [size_nonneg pos, le p hp]

theorem norm_pool_sq_le (le : ∀ p ∈ s, ‖z p‖ ≤ a) (apart : Disjoint s s') :
    ‖pool P t s' z‖ ^ 2 ≤
      ‖pool P t (s ∪ s') z‖ ^ 2 - 2 * gain P t s z (pool P t (s ∪ s') z) + (weight s * a) ^ 2 := by
  have test := gain_le P t (s := s ∪ s') (z := z) (htLE_pool P t s' z)
  have add (y) : gain P t (s ∪ s') z y = gain P t s z y + gain P t s' z y := by
    simp only [gain, sum_union apart, mul_add]
  have lip := gain_sub_le P t hs le (pool P t (s ∪ s') z) (pool P t s' z)
  rw [dist_comm] at lip
  rw [add] at test
  nlinarith [EuclideanCone.dist_sq_eq (pool P t s' z) (pool P t (s ∪ s') z),
    sq_nonneg (dist (pool P t s' z) (pool P t (s ∪ s') z) - weight s * a)]

end

def Close (δ : Λ) (ε : ℝ) (y y' : RealFiltration G.Sub) : Prop :=
  ∃ u u', dist y u ≤ ε ∧ dist y' u' ≤ ε ∧ defect δ u u' + defect δ u' u ≤ size δ * ε

variable {δ : Λ} {ε ε' B : ℝ} {u u' : RealFiltration G.Sub}

theorem Close.perturb (c : Close δ ε y y') (hδ : 0 ≤ δ) (h : dist u y ≤ ε') (h' : dist u' y' ≤ ε') :
    Close δ (ε + ε') u u' := by
  obtain ⟨v, v', d, d', le⟩ := c
  exact ⟨v, v', by linarith [dist_triangle u y v], by linarith [dist_triangle u' y' v'],
    le.trans (mul_le_mul_of_nonneg_left (by linarith [dist_nonneg (x := u) (y := y)]) (size_nonneg hδ))⟩

theorem Close.mono (c : Close δ ε y y') (hδ : 0 ≤ δ) (le : ε ≤ ε') : Close δ ε' y y' := by
  simpa using c.perturb (u := y) (u' := y') (ε' := ε' - ε) hδ (by simpa) (by simpa)

theorem norm_le_add_dist {X : Type*} [CatZeroCone X] (x y : X) : ‖y‖ ≤ ‖x‖ + dist x y := by
  have := dist_triangle_left y 0 x
  simp only [← EuclideanCone.norm_def] at this
  linarith

theorem Close.defect_le (c : Close δ ε y y') (hδ : 0 ≤ δ) (hε : ε ≤ B) (hB : 1 ≤ B) (h : ‖y‖ ≤ B) (h' : ‖y'‖ ≤ B) :
    defect δ y y' + defect δ y' y ≤ size δ * (17 * B * ε) := by
  obtain ⟨v, v', d, d', le⟩ := c
  have n : ‖v‖ ≤ 2 * B := by linarith [norm_le_add_dist y v]
  have n' : ‖v'‖ ≤ 2 * B := by linarith [norm_le_add_dist y' v']
  have h₁ := defect_le_defect_add (h' := y) (y' := y') hδ n (by linarith) n' (by linarith)
  have h₂ := defect_le_defect_add (h' := y') (y' := y) hδ n' (by linarith) n (by linarith)
  rw [dist_comm] at d d'
  have : ε + 8 * B * (dist v y + dist v' y') ≤ 17 * B * ε := by nlinarith [dist_nonneg (x := v) (y := y)]
  linarith [mul_le_mul_of_nonneg_left this (size_nonneg hδ)]

end FontaineMazurTheory.DeRham.Tate

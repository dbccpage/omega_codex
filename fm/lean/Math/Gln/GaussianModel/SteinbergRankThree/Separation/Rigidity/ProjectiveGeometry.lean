import Gln.GaussianModel.SteinbergRankThree.Separation.Rigidity.BoundedMatrices
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace SteinbergRankThree.Separation.Rigid
open Filter Topology Matrix Submodule
open scoped MatrixGroups

def vol (a b c : Vec) : ℝ := a ⬝ᵥ b ⨯₃ c

def Planar (F : Vec → Vec) : Prop := ∀ a b c, vol a b c = 0 → vol (F a) (F b) (F c) = 0

variable {F : Vec → Vec} {δ : ℝ}

theorem vol_eq (a b c : Vec) :
    vol a b c = a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) + a 2 * (b 0 * c 1 - b 1 * c 0) := by
  simp [vol, cross_apply, dotProduct, Fin.sum_univ_three]

theorem vol_smul (g : SL(3, ℝ)) (a b c : Vec) : vol (g • a) (g • b) (g • c) = vol a b c := by
  rw [← one_mul (vol a b c), ← g.2]
  simp only [vol_eq, smul_eq, det_fin_three, mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem vol_scale (r s t : ℝ) (a b c : Vec) : vol (r • a) (s • b) (t • c) = r * s * t * vol a b c := by
  simp only [vol_eq, Pi.smul_apply, smul_eq_mul]
  ring

theorem Planar.meet (h : Planar F) {v v' a b c d a' b' c' d' : Vec} (n : ∀ v ≠ 0, F v ≠ 0)
    (ha : a' ∈ ℝ ∙ F a) (hb : b' ∈ ℝ ∙ F b) (hc : c' ∈ ℝ ∙ F c) (hd : d' ∈ ℝ ∙ F d)
    (k : v ≠ 0 ∧ vol v a b = 0 ∧ vol v c d = 0 ∧ v' = (c' ⨯₃ d') ⨯₃ (a' ⨯₃ b') := by simp [vol_eq, cross_apply] <;> grind) : v' ∈ ℝ ∙ F v := by
  have (a b a' b' : Vec) (ha : a' ∈ ℝ ∙ F a) (hb : b' ∈ ℝ ∙ F b) (z : vol v a b = 0) : F v ⬝ᵥ a' ⨯₃ b' = 0 := by
    obtain ⟨s, rfl⟩ := mem_span_singleton.1 ha
    obtain ⟨t, rfl⟩ := mem_span_singleton.1 hb
    simp [show F v ⬝ᵥ _ = 0 from h _ _ _ z]
  have z : F v ⨯₃ v' = 0 := by
    rw [k.2.2.2, cross_cross_eq_smul_sub_smul', dotProduct_comm _ (F v), this _ _ _ _ ha hb k.2.1, this _ _ _ _ hc hd k.2.2.1]
    simp
  simpa [z, LinearIndependent.pair_iff' (n v k.1), mem_span_singleton] using crossProduct_ne_zero_iff_linearIndependent (v := F v) (w := v')

theorem Planar.fixed (h : Planar F) (c : Close δ F) (d : δ < 1) (X : ![1, 0, 0] ∈ ℝ ∙ F ![1, 0, 0]) (Y : ![0, 1, 0] ∈ ℝ ∙ F ![0, 1, 0])
    (Z : ![0, 0, 1] ∈ ℝ ∙ F ![0, 0, 1]) (U : ![1, 1, 1] ∈ ℝ ∙ F ![1, 1, 1]) (v : Vec) : v ∈ ℝ ∙ F v := by
  have n : ∀ v ≠ 0, F v ≠ 0 := fun v => c.ne_zero d
  let Φ (x x' : ℝ) := ![x', x', 1] ∈ ℝ ∙ F ![x, x, 1]
  have point {x x' y y'} (a : Φ x x') (b : Φ y y') : ![x', y', 1] ∈ ℝ ∙ F ![x, y, 1] := h.meet n a Y b X
  have line {m m' x x' b b'} (hm : Φ m m') (hx : Φ x x') (hb : Φ b b') : Φ (m * x + b) (m' * x' + b') := by
    have s : ![1, m', 0] ∈ ℝ ∙ F ![1, m, 0] := h.meet n X Y Z (point U hm)
    have t : ![x', m' * x' + b', 1] ∈ ℝ ∙ F ![x, m * x + b, 1] := h.meet n hx Y (point Z hb) s
    exact h.meet n Z U t X
  have small (x : ℝ) (k : |x| ≤ 1) : ∃ x', Φ x x' := by
    have z : F ![x, x, 1] 2 ≠ 0 := fun z => by
      have o : ‖![x, x, 1]‖ = 1 := le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp [Fin.forall_fin_succ, k]))
        (by simpa using norm_le_pi_norm ![x, x, 1] 2)
      exact d.not_ge (by simpa [z, o, -sub_cons] using (norm_le_pi_norm _ 2).trans (c ![x, x, 1]))
    obtain ⟨s, hs⟩ := mem_span_singleton.1 Z
    obtain ⟨t, ht⟩ := mem_span_singleton.1 U
    have e := vol_scale 1 s t (F ![x, x, 1]) (F ![0, 0, 1]) (F ![1, 1, 1])
    rw [hs, ht, h _ _ _ (by simp [vol_eq])] at e
    simp [vol_eq, neg_add_eq_zero] at e
    exact ⟨(F ![x, x, 1] 2)⁻¹ * F ![x, x, 1] 0, mem_span_singleton.2 ⟨(F ![x, x, 1] 2)⁻¹, by ext i; fin_cases i <;> simp [z, e]⟩⟩
  have total (x : ℝ) : ∃ x', Φ x x' := by
    have nat (n : ℕ) : Φ n n := by
      induction n with
      | zero => rwa [Nat.cast_zero]
      | succ n ih => simpa using line U ih U
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have p := (abs_nonneg x).trans_lt hn
    obtain ⟨y, k⟩ := small (x / n) (by simpa [abs_div, div_le_one p] using hn.le)
    exact ⟨y * n, by simpa [p.ne'] using line k (nat n) Z⟩
  choose φ hφ using total
  have uniq {x x'} (k : Φ x x') : φ x = x' := by
    obtain ⟨s, hs⟩ := mem_span_singleton.1 k
    obtain ⟨t, ht⟩ := mem_span_singleton.1 (hφ x)
    simp [funext_iff, Fin.forall_fin_succ] at hs ht
    grind
  let f : ℝ →+* ℝ := ⟨⟨⟨φ, uniq U⟩, fun x y => uniq (by simpa using line (hφ x) (hφ y) Z)⟩, uniq Z,
    fun x y => uniq (by simpa using line U (hφ x) (hφ y))⟩
  have same (x : ℝ) : Φ x x := by simpa only [show φ x = x from Real.ringHom_apply f x] using hφ x
  have all (x y : ℝ) := point (same x) (same y)
  by_cases z : v = 0
  · simp [z]
  by_cases k : v 2 = 0
  · exact h.meet n X Y Z (all (v 0) (v 1)) ⟨z, by simp [vol_eq, cross_apply, funext_iff, Fin.forall_fin_succ, k, mul_comm]⟩
  · have p := all (v 0 / v 2) (v 1 / v 2)
    exact h.meet n p Y (smul_mem _ (v 2) p) X ⟨z, by simp [vol_eq, cross_apply, funext_iff, Fin.forall_fin_succ, mul_div_cancel₀ _ k]⟩

theorem exists_frame {U : Set SL(3, ℝ)} (hU : U ∈ 𝓝 1) : ∃ δ > 0, ∀ F, Close δ F →
    ∃ m ∈ U, (∀ i, m • (Pi.single i 1 : Vec) ∈ ℝ ∙ F (Pi.single i 1)) ∧ m • (1 : Vec) ∈ ℝ ∙ F 1 := by
  obtain ⟨W, hW, sub⟩ := (mem_nhds_subtype _ _ _).1 hU
  let B (q : (Fin 3 → Vec) × Vec) := (of q.1)ᵀ
  let M (q : (Fin 3 → Vec) × Vec) := B q * diagonal ((B q).cramer q.2)
  let o : (Fin 3 → Vec) × Vec := (fun i => Pi.single i 1, 1)
  have cB : Continuous B := Continuous.matrix_transpose continuous_fst
  have oB : B o = 1 := by ext; simp [B, o, Pi.single_apply, one_apply]
  have tM : Tendsto M (𝓝 o) (𝓝 1) := (cB.matrix_mul (cB.matrix_cramer continuous_snd).matrix_diagonal).tendsto' _ _ (by simp [oB]; rfl)
  have tD : Tendsto (fun q => (M q).det) (𝓝 o) (𝓝 1) := (continuous_id.matrix_det.tendsto' 1 _ det_one).comp tM
  have tN := ((tD.rpow_const (p := ((3 : ℕ) : ℝ)⁻¹) (by simp)).inv₀ (by simp)).smul tM
  rw [Real.one_rpow, inv_one, one_smul] at tN
  obtain ⟨δ, p, k⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((tD.eventually_const_lt one_pos).and (tN.eventually_mem hW))
  refine ⟨δ, p, fun F c => ?_⟩
  let q : (Fin 3 → Vec) × Vec := (fun i => F (Pi.single i 1), F 1)
  obtain ⟨d, w⟩ := k (x := q) (max_le ((dist_pi_le_iff p.le).2 fun i => by simpa [q, o, dist_eq_norm, Pi.norm_single] using c (Pi.single i 1))
    (by simpa [q, o, dist_eq_norm] using c 1))
  refine ⟨⟨_, ?_⟩, sub w, fun i => ?_, ?_⟩
  · rw [det_smul, Fintype.card_fin, inv_pow, Real.rpow_inv_natCast_pow d.le three_ne_zero, inv_mul_cancel₀ d.ne']
  all_goals
    change (_ • M q) *ᵥ _ ∈ _
    rw [smul_mulVec]
    refine smul_mem _ _ (mem_span_singleton.2 ?_)
  · exact ⟨(B q).cramer q.2 i, by ext; simp [M, B, q, mul_comm]⟩
  · exact ⟨_, (mulVec_cramer (B q) q.2).symm.trans (by ext; simp [M, mulVec, dotProduct])⟩

theorem exists_matrix {U : Set SL(3, ℝ)} (hU : U ∈ 𝓝 1) :
    ∃ δ > 0, δ ≤ 1 / 100 ∧ ∀ F, Close δ F → Planar F → ∃ m ∈ U, ∀ v, m • v ∈ ℝ ∙ F v := by
  obtain ⟨δ, p, k⟩ := exists_frame (inter_mem hU (inv_mem_nhds_one _ (eventually_close (δ := 1 / 2) one_half_pos)))
  refine ⟨min δ (1 / 100), by positivity, min_le_right _ _, fun F c h => ?_⟩
  obtain ⟨m, ⟨u, s : Close _ (m⁻¹ • ·)⟩, X, Y⟩ := k F (c.mono (min_le_left _ _))
  replace c := c.mono (min_le_right _ _)
  have e (v : Vec) : m • v ∈ ℝ ∙ F v ↔ v ∈ ℝ ∙ (m⁻¹ • F v) := by simp only [mem_span_singleton, ← smul_comm m⁻¹, inv_smul_eq_iff]
  have t {v w : Vec} (k : m • v ∈ ℝ ∙ F v) (z : v = w) := (e w).1 (z ▸ k)
  refine ⟨m, u, fun v => (e v).2 (Planar.fixed (F := (m⁻¹ • F ·)) (δ := 3 / 4) (fun a b c z => (vol_smul ..).trans (h a b c z)) (fun w => ?_)
    (by norm_num) (t (X 0) ?_) (t (X 1) ?_) (t (X 2) ?_) (t Y ?_) v)⟩
  · linarith [s (F w), c w, c.le w, norm_sub_le_norm_sub_add_norm_sub (m⁻¹ • F w) (F w) w, norm_nonneg w]
  all_goals ext i; fin_cases i <;> rfl

end SteinbergRankThree.Separation.Rigid

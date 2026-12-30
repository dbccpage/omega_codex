import Gln.PadicHodgeTheory.DeRham.TateSen.Matrices
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.PadicExponential

noncomputable section

open DeRhamLocal Polynomial Filter Topology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

section
variable {B Λ : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedCommRing Λ] [NormOneClass Λ]
  [IsUltrametricDist Λ] [CompleteSpace Λ] [Algebra B Λ] (const : ∀ b, ‖algebraMap B Λ b‖ ≤ ‖b‖) {p : ℕ} [Fact p.Prime]

variable (B) in
def gen (s : Set Λ) : Subring Λ := (Algebra.adjoin B s).topologicalClosure.toSubring

variable (B) in
def Ortho (y : Λ) : Prop := ‖y‖ ≤ 1 ∧ ∀ (P : B[X]) (i : ℕ), ‖P.coeff i‖ ≤ ‖aeval y P‖

omit [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormOneClass Λ] [IsUltrametricDist Λ] [CompleteSpace Λ] in
theorem isClosed_gen (s : Set Λ) : IsClosed (gen B s : Set Λ) := isClosed_closure

omit [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormOneClass Λ] [IsUltrametricDist Λ] [CompleteSpace Λ] in
theorem map_mem_gen {B' Λ' : Type} [CommRing B'] [NormedCommRing Λ'] [Algebra B' Λ'] {s : Set Λ} {s' : Set Λ'} {F : Λ →+* Λ'}
    (cont : Continuous F) (c : ∀ b, F (algebraMap B Λ b) ∈ Algebra.adjoin B' s') (h : ∀ y ∈ s, F y ∈ Algebra.adjoin B' s') {m : Λ}
    (mem : m ∈ gen B s) : F m ∈ (Algebra.adjoin B' s').topologicalClosure := by
  have k : Set.MapsTo F (Algebra.adjoin B s : Set Λ) (Algebra.adjoin B' s' : Set Λ') := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap b => exact c b
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  exact k.closure cont mem

namespace GenAux

omit [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormOneClass Λ] [IsUltrametricDist Λ] [CompleteSpace Λ] in
theorem exists_seq {y m : Λ} (mem : m ∈ gen B {y}) :
    ∃ P : ℕ → B[X], Tendsto (fun k => aeval y (P k)) atTop (𝓝 m) := by
  obtain ⟨x, hx, lim⟩ := mem_closure_iff_seq_limit.mp (show m ∈ closure (Algebra.adjoin B {y} : Set Λ) from mem)
  have k : ∀ n, ∃ P : B[X], aeval y P = x n := fun n => by
    have := hx n
    rw [Algebra.adjoin_singleton_eq_range_aeval] at this
    exact this
  choose P hP using k
  exact ⟨P, by simpa only [hP] using lim⟩

variable [NormedAlgebra ℚ_[p] B]

variable (p) in
def tay (n : ℕ) : B[X] →ₗ[B] B :=
  Polynomial.lsum fun i : ℕ => ((i : ℚ_[p]) ^ n / n.factorial) • LinearMap.id

omit [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] in
theorem tay_apply (n : ℕ) (P : B[X]) :
    tay p n P = ∑ i ∈ P.support, ((i : ℚ_[p]) ^ n / n.factorial) • P.coeff i := rfl

omit [NormOneClass B] [CompleteSpace B] [NormOneClass Λ] [IsUltrametricDist Λ] [CompleteSpace Λ] in
theorem norm_tay_le {y : Λ} (ortho : Ortho B y) (n : ℕ) (P : B[X]) : ‖tay p n P‖ ≤ ‖aeval y P‖ * (p : ℝ) ^ n := by
  rw [tay_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [norm_smul, mul_comm]
  refine mul_le_mul (ortho.2 P i) ?_ (norm_nonneg _) (norm_nonneg _)
  rw [div_eq_mul_inv, norm_mul, ← Nat.cast_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans
    (AnalyticAux.norm_inv_factorial n)

theorem hasSum_tay {x : B} (h : ‖x - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (P : B[X]) :
    HasSum (fun n => padicBanachLog p x ^ n * tay p n P) (aeval x P) := by
  have k := hasSum_sum (s := P.support) fun i _ => (hasSum_pow h i).mul_left (P.coeff i)
  rw [coe_aeval_eq_eval, eval_eq_sum, Polynomial.sum_def]
  refine k.congr_fun fun n => ?_
  rw [tay_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, mul_smul_comm, mul_comm]

end GenAux

include const

omit [CompleteSpace B] [CompleteSpace Λ] in
theorem norm_map_sub_le {y : Λ} (ortho : Ortho B y) {γ : Λ →+* Λ} (cont : Continuous γ) (lin : ∀ b, γ (algebraMap B Λ b) = algebraMap B Λ b)
    {e : B} (map : γ y = e • y) (le : ‖e - 1‖ ≤ 1) {m : Λ} (mem : m ∈ gen B {y}) : ‖γ m - m‖ ≤ ‖e - 1‖ * ‖m‖ := by
  obtain ⟨P, lim⟩ := GenAux.exists_seq mem
  refine le_of_tendsto_of_tendsto' (((cont.tendsto m).comp lim).sub lim).norm (lim.norm.const_mul ‖e - 1‖) fun k => ?_
  show ‖γ (aeval y (P k)) - aeval y (P k)‖ ≤ ‖e - 1‖ * ‖aeval y (P k)‖
  have eq : γ (aeval y (P k)) - aeval y (P k)
      = ∑ i ∈ (P k).support, algebraMap B Λ ((e ^ i - 1) * (P k).coeff i) * y ^ i := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, lin, map_pow, map, Algebra.smul_def, map_mul, map_sub, map_pow, map_one]
    ring
  rw [eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  have n1 : ‖y ^ i‖ ≤ 1 := (norm_pow_le y i).trans (pow_le_one₀ (norm_nonneg _) ortho.1)
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) n1).trans ((const _).trans ?_))
  exact (norm_mul_le _ _).trans
    (mul_le_mul (AnalyticAux.norm_pow_sub_one_le le i) (ortho.2 _ i) (norm_nonneg _) (norm_nonneg _))

omit [NormOneClass Λ] [IsUltrametricDist Λ] [CompleteSpace Λ] in
theorem exists_taylor [NormedAlgebra ℚ_[p] B] {y : Λ} (ortho : Ortho B y) {m : Λ} (mem : m ∈ gen B {y}) : ∃ D : ℕ → B,
    (∀ n, ‖D n‖ ≤ ‖m‖ * (p : ℝ) ^ n) ∧ ∀ v : Λ →ₐ[B] B, Continuous v → ‖v y - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 →
      HasSum (fun n => padicBanachLog p (v y) ^ n * D n) (v m) := by
  have _ := const
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p0 : (0 : ℝ) < p := zero_lt_one.trans p1
  obtain ⟨P, lim⟩ := GenAux.exists_seq mem
  have cau : ∀ n, CauchySeq fun k => GenAux.tay p n (P k) := fun n => by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp lim.cauchySeq (ε / (p : ℝ) ^ n) (by positivity)
    refine ⟨N, fun a ha b hb => ?_⟩
    have := hN a ha b hb
    rw [dist_eq_norm, ← map_sub] at this ⊢
    exact (GenAux.norm_tay_le ortho n _).trans_lt ((lt_div_iff₀ (by positivity)).mp this)
  choose D hD using fun n => cauchySeq_tendsto_of_complete (cau n)
  have bd : ∀ n, ‖D n‖ ≤ ‖m‖ * (p : ℝ) ^ n := fun n =>
    le_of_tendsto_of_tendsto' (hD n).norm (lim.norm.mul_const _) fun k => GenAux.norm_tay_le ortho n _
  refine ⟨D, bd, fun v cont near => ?_⟩
  have nL : ‖padicBanachLog p (v y)‖ ≤ (p : ℝ)⁻¹ ^ 2 := (LogAux.norm_small near).le.trans near
  have term : ∀ (n : ℕ) (d : B), ‖d‖ ≤ (‖m‖ + 1) * (p : ℝ) ^ n →
      ‖padicBanachLog p (v y) ^ n * d‖ ≤ (‖m‖ + 1) * (p : ℝ)⁻¹ ^ n := fun n d hd => by
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_pow_le _ n).trans (pow_le_pow_left₀ (norm_nonneg _) nL n))
      hd (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [mul_left_comm, ← mul_pow, pow_two, mul_assoc, inv_mul_cancel₀ p0.ne', mul_one]
  have sb : Summable fun n : ℕ => (‖m‖ + 1) * (p : ℝ)⁻¹ ^ n :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1)).mul_left _
  have sm : Summable fun n => padicBanachLog p (v y) ^ n * D n :=
    Summable.of_norm_bounded sb fun n => term n _
      ((bd n).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have t1 := tendsto_tsum_of_dominated_convergence (f := fun k n => padicBanachLog p (v y) ^ n * GenAux.tay p n (P k))
    (g := fun n => padicBanachLog p (v y) ^ n * D n) sb (fun n => (hD n).const_mul _) (by
      filter_upwards [lim.norm.eventually (eventually_le_nhds (lt_add_one ‖m‖))] with k hk n
      exact term n _ ((GenAux.norm_tay_le ortho n _).trans (mul_le_mul_of_nonneg_right hk (by positivity))))
  have t2 : Tendsto (fun k => ∑' n, padicBanachLog p (v y) ^ n * GenAux.tay p n (P k)) atTop (𝓝 (v m)) := by
    refine ((cont.tendsto m).comp lim).congr fun k => ?_
    rw [(GenAux.hasSum_tay near (P k)).tsum_eq, aeval_algHom_apply]
    rfl
  rw [← tendsto_nhds_unique t1 t2]
  exact sm.hasSum

end

theorem GenAux.exists_solution {A : Type} [NormedRing A] [IsUltrametricDist A] [CompleteSpace A] {T T₀ : Subring A}
    {γ : A →+* A} {R : A → A} {c : ℝ} (h : TateSen T T₀ γ R c) (solve : Solvable T γ R)
    {N : A} (hN : N ∈ T) (near : c * (c * ‖N‖) ≤ 1 / 2) :
    ∃ V ∈ T, ‖V‖ ≤ c * (c * ‖N‖) ∧ γ V - V = R (N + N * γ V) - (N + N * γ V) + V * R (N + N * γ V) := by
  have c0 : 0 ≤ c := zero_le_one.trans h.one_le
  have up : ∀ r : ℝ, 0 ≤ r → r ≤ c * r := fun r hr => le_mul_of_one_le_left hr h.one_le
  have small : ∀ (x V : A), ‖V‖ ≤ 1 / 2 → ‖V * x‖ ≤ ‖x‖ := fun x V hV =>
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
  let S : Set A := {V : A | V ∈ T ∧ R V = 0 ∧ ‖V‖ ≤ 1 / 2}
  haveI : CompleteSpace S := (MatAux.isClosed_ball h).completeSpace_coe
  haveI : Nonempty S := ⟨⟨0, zero_mem _, h.proj_id 0 (zero_mem _), by simp⟩⟩
  let G : A → A := fun V => N + N * γ V
  have GT : ∀ V ∈ T, G V ∈ T := fun V hV => add_mem hN (mul_mem hN (h.map_mem V hV))
  have RT : ∀ V ∈ T, R (G V) ∈ T := fun V hV => h.le (h.proj_mem _ (GT V hV))
  have Gn : ∀ V ∈ S, ‖G V‖ ≤ ‖N‖ := fun V hV => by
    refine MatAux.add_le le_rfl ((norm_mul_le _ _).trans ?_)
    rw [h.norm_map]
    exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [hV.2.2])
  have Rn : ∀ V ∈ S, ‖R (G V)‖ ≤ c * ‖N‖ := fun V hV =>
    (h.norm_proj _ (GT V hV.1)).trans (mul_le_mul_of_nonneg_left (Gn V hV) c0)
  have ex : ∀ V : S, ∃ Y : S, ‖(Y : A)‖ ≤ c * (c * ‖N‖) ∧ γ Y - Y = R (G V) - G V + V * R (G V) := by
    rintro ⟨V, hV⟩
    have g := GT V hV.1
    have r := RT V hV.1
    obtain ⟨Y, hY, h0, e⟩ := solve (R (G V) - G V + V * R (G V)) (add_mem (sub_mem r g) (mul_mem hV.1 r)) (by
      rw [h.proj_add _ (sub_mem r g) _ (mul_mem hV.1 r), MatAux.proj_sub h r g,
        h.proj_id _ (h.proj_mem _ g), (h.proj_mul _ (h.proj_mem _ g) _ hV.1).2, hV.2.1]
      simp)
    have n : ‖Y‖ ≤ c * (c * ‖N‖) := by
      refine (h.lower Y hY h0).trans (mul_le_mul_of_nonneg_left ?_ c0)
      rw [e]
      exact MatAux.add_le (MatAux.sub_le (Rn V hV) ((Gn V hV).trans (up _ (norm_nonneg _))))
        ((small _ _ hV.2.2).trans (Rn V hV))
    exact ⟨⟨Y, hY, h0, n.trans near⟩, n, e⟩
  choose f nf hf using ex
  have con : ContractingWith (1 / 2) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun V V' => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have z : R ((f V : A) - f V') = 0 := by
      rw [MatAux.proj_sub h (f V).2.1 (f V').2.1, (f V).2.2.1, (f V').2.2.1, sub_zero]
    have e : γ ((f V : A) - f V') - ((f V : A) - f V')
        = R (G V - G V') - (G V - G V') + (V * R (G V - G V') + ((V : A) - V') * R (G V')) := by
      rw [map_sub, sub_sub_sub_comm, hf, hf, MatAux.proj_sub h (GT _ V.2.1) (GT _ V'.2.1)]
      noncomm_ring
    have d1 : ‖G V - G V'‖ ≤ ‖N‖ * ‖(V : A) - V'‖ := by
      have : G V - G V' = N * γ ((V : A) - V') := by
        simp only [G, map_sub]
        noncomm_ring
      rw [this, ← h.norm_map ((V : A) - V')]
      exact norm_mul_le _ _
    have d2 : ‖R (G V - G V')‖ ≤ c * (‖N‖ * ‖(V : A) - V'‖) :=
      (h.norm_proj _ (sub_mem (GT _ V.2.1) (GT _ V'.2.1))).trans (mul_le_mul_of_nonneg_left d1 c0)
    have d3 : ‖((V : A) - V') * R (G V')‖ ≤ c * (‖N‖ * ‖(V : A) - V'‖) := by
      rw [← mul_assoc, mul_comm (c * ‖N‖)]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (Rn _ V'.2) (norm_nonneg _))
    have d4 := MatAux.add_le (MatAux.sub_le d2 (d1.trans (up _ (by positivity))))
      (MatAux.add_le ((small _ _ V.2.2.2).trans d2) d3)
    rw [← e] at d4
    refine (h.lower _ (sub_mem (f V).2.1 (f V').2.1) z).trans ((mul_le_mul_of_nonneg_left d4 c0).trans ?_)
    have := mul_le_mul_of_nonneg_right near (norm_nonneg ((V : A) - V'))
    push_cast
    linarith
  have fx : f (con.fixedPoint f) = con.fixedPoint f := con.fixedPoint_isFixedPt
  have e := hf (con.fixedPoint f)
  have n := nf (con.fixedPoint f)
  rw [fx] at e n
  exact ⟨_, (con.fixedPoint f).2.1, n, e⟩

theorem exists_descent_near {A : Type} [NormedRing A] [IsUltrametricDist A] [CompleteSpace A] {T T₀ : Subring A} {γ : A →+* A} {R : A → A}
    {c : ℝ} (h : TateSen T T₀ γ R c) (solve : Solvable T γ R) (one : ‖(1 : A)‖ ≤ 1) {U : A} (mem : U ∈ T) (near : c ^ 4 * ‖U - 1‖ ≤ 1 / 2) :
    ∃ M ∈ T, ∃ V ∈ T₀, ‖M - 1‖ ≤ c ^ 2 * ‖U - 1‖ ∧ U * γ M = M * V := by
  have _ := one
  have hN : U - 1 ∈ T := sub_mem mem (one_mem _)
  have near' : c * (c * ‖U - 1‖) ≤ 1 / 2 := by
    refine le_trans ?_ near
    rw [← mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by norm_num)) (norm_nonneg _)
  obtain ⟨V, hV, nV, e⟩ := GenAux.exists_solution h solve hN near'
  have m := h.proj_mem _ (add_mem hN (mul_mem hN (h.map_mem V hV)))
  generalize R (U - 1 + (U - 1) * γ V) = W at e m
  refine ⟨1 + V, add_mem (one_mem _) hV, 1 + W, add_mem (one_mem _) m, ?_, ?_⟩
  · rwa [add_sub_cancel_left, pow_two, mul_assoc]
  · have : U * γ (1 + V) - (1 + V) * (1 + W)
        = γ V - V - (W - (U - 1 + (U - 1) * γ V) + V * W) := by
      rw [map_add, map_one]
      noncomm_ring
    rwa [← e, sub_self, sub_eq_zero] at this

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

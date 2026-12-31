import Gln.GaussianModel.RationalPoints.Construction.Plane.Limit.ChernFormApproximation

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane.Limit
open Filter Topology Matrix Zeros SlopeInstability Mixture
open scoped NNReal RealInnerProductSpace
variable {Z : Flow} {S : Spectrum Z} {π : S.Zero} {e : S.N} {Ω : Type*} {I α : Ω → Type*} [∀ ω, Fintype (I ω)] [∀ ω, DecidableEq (I ω)]
  [∀ ω, Lattice (α ω)] [∀ ω, BoundedOrder (α ω)] [∀ ω, RankLattice (α ω)] {M : ∀ ω, Member e (I ω) (α ω)} {W : ℕ → Mixture (View M)} {D : ℝ}

theorem exists_axes (x : Dir e (Fin 2)) : ∃ (σ : Side) (K : ℝ≥0) (R : Mixture _), (dirs e _).mix (dirac x + R) = (K : ℝ) • (dirs e _).mix (axes e σ) ∧
    ∀ v ∈ R.support, v.isLeft = x.isLeft := by
  obtain x | x := x
  · obtain ⟨K, R, k⟩ := (positive_real (e := e) (I := Fin 2)).exists_le (dirac x)
    exact ⟨.A, K, .map .inl R, LinearMap.ext fun g => by simpa [Directions.mix_apply, axes, axis, mul_add] using (k _ g.1.mem).symm,
      fun v m => by obtain ⟨_, _, rfl⟩ := mem_map m; rfl⟩
  · obtain ⟨K, R, k⟩ := (positive_basis (J := Fin 2)).exists_le (dirac x)
    exact ⟨.M, K, .map .inr R, LinearMap.ext fun g => by simpa [Directions.mix_apply, axes, axis, mul_add] using (k _ g.2.2).symm,
      fun v m => by obtain ⟨_, _, rfl⟩ := mem_map m; rfl⟩

namespace Good
variable (h : Good W D)
include h

theorem error_dir (x) : Means W (·.error x x) 0 := by
  obtain ⟨σ, K, R, k, -⟩ := exists_axes x
  refine means_squeeze (means_mul (K ^ 2 * 2) (means_add (h.error (σ, some 0)) (h.error (σ, some 1)))) (by simp) fun n p m => ?_
  simp only [p.error_self, View.errorAt, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨by positivity, Finset.sum_le_sum fun b _ => ?_⟩
  have A := (h.rational n p m).size_nonneg (dirac x) b
  have B := LinearMap.congr_fun k (pull p.L ((M p.ω).size b))
  simp only [axes, Directions.mix_add, Directions.mix_dirac, ev_axis, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at A B
  grw [mul_assoc, ← add_sq_le, ← mul_pow, ← B]
  exact pow_le_pow_left₀ A (le_add_of_nonneg_right ((h.rational n p m).size_nonneg R b)) 2

theorem second_entry (σ τ s t s' t') : Means W (·.extra fun g => entry σ s t g * entry τ s' t' g) (expected D σ τ s t s' t') :=
  means_congr (h.second_sum σ τ (fun i j k l => s i * t j * s' k * t' l) fun g => by simp only [entry_apply, dotProduct, mulVec, Fin.sum_univ_two]; ring)
    (fun _ => rfl) (by simp only [expected, dotProduct, Fin.sum_univ_two]; congr 1; ring)

theorem disc_vectors (t s) : Means W (·.disc (.inr t) (.inr s)) 0 :=
  means_congr (means_sub (h.second_entry .M .M (t ·) (t ·) (s ·) (s ·)) (h.second_entry .M .M (t ·) (s ·) (t ·) (s ·)))
    (fun p => (p.extra_sub ..).symm.trans (congrArg p.extra (funext fun g => by simp [Directions.ch, polar_snd, snd_apply]))) (by simp [expected])

protected theorem split : Good (fun n => Mixture.map View.split (W n)) 0 where
  rank n := (eval_map ..).trans (h.rank n)
  rational n _ mem := by obtain ⟨p, m, rfl⟩ := mem_map mem; exact h.rational n p m
  instability a := by
    simp only [Means, eval_map]
    exact means_squeeze (h.error a) rfl fun n p m => let ⟨R, k⟩ := (h.rational n p m).exists_test a
      ⟨DegreeData.instability_nonneg (c := (M p.ω).split) (p := test a ∘ₗ pull p.L) (k ▸ (M p.ω).finite_split.mix R), (h.rational n p m).instability_split a⟩
  error a := by simp only [Means, eval_map]; exact h.error a
  moments a k := by simp only [eval_map]; exact h.moments a k
  second σ τ i j k l := by simp [Means, expected, show ∀ (p : View M) f, p.split.extra f = 0 from fun _ _ => sub_self _]

variable [∀ ω, CompleteSpace (α ω)] (minimal : Spectrum.N.Minimal π e)
include minimal

theorem disc_of_re {x v a} (k : Means W (·.extra fun g => (dirs e _).ch x v (re g)) a) : Means W (·.disc x v) a :=
  h.of_re minimal ((LinearMap.mul ℝ ℝ).compl₁₂ ((dirs e _).ev x) ((dirs e _).ev v) - (dirs e _).mixed x v) k

theorem tendsto_disc_inl_inl (x v) : Means W (·.disc (.inl x) (.inl v)) 0 := by
  refine h.disc_of_re minimal (h.second_sum .A .A (fun i j k l =>
    (⟪(x i).1, (x j).1⟫ * ⟪(v k).1, (v l).1⟫ - ⟪star (x i).1 * (v j).1, star (x k).1 * (v l).1⟫) / ‖e‖ ^ 4) fun g => ?_)
  change Form.ofMatrix e (mat .A g) x * Form.ofMatrix e (mat .A g) v - ⟪(Form.ofMatrix e (mat .A g)).kappa x v, (Form.ofMatrix e (mat .A g)).kappa x v⟫ = _
  simp only [Form.kappa_ofMatrix x v (isSymm_mat g .A), Form.ofMatrix_apply, Fin.sum_univ_two, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem disc_mixed (x t) : Means W (·.disc (.inl x) (.inr t)) (D * ‖∑ i, (t i : ℝ) • (x i).1‖ ^ 2 / ‖e‖ ^ 2) := by
  refine h.disc_of_re minimal (means_congr (h.second_sum .A .M (fun i j k l => ⟪(x i).1, (x j).1⟫ / ‖e‖ ^ 2 * t k * t l) fun g => ?_) (fun _ => rfl) ?_)
  · rw [Directions.sum_chernForm_inl_inr]
    change Form.ofMatrix e (mat .A g) x * g.2.1 t = _
    simp only [Form.ofMatrix_apply, snd_apply, entry_apply, dotProduct, mulVec, Fin.sum_univ_two]; ring
  · rw [← real_inner_self_eq_norm_sq (∑ _, _)]
    simp only [Fin.sum_univ_two, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, reduceCtorEq, ite_false]; ring

theorem instability_dir (x) : Means W (·.instability x) 0 := by
  obtain ⟨σ, K, R, k, s⟩ := exists_axes x
  have U {x v : Dir e (Fin 2)} (s : x.isLeft = v.isLeft) : Means W (·.upper x v) 0 := by
    have : Means W (·.disc x v) 0 := by
      obtain x | x := x <;> obtain v | v := v <;> cases s
      exacts [h.tendsto_disc_inl_inl minimal x v, h.disc_vectors x v]
    exact means_congr (means_add this (means_mul 2⁻¹ (means_add (h.error_dir x) (h.error_dir v)))) (fun _ => rfl) (by simp)
  refine means_squeeze (means_add (means_add (means_mul (K ^ 2) (h.instability_axes σ)) (means_mul 2 (means_eval R fun v m => U (s v m))))
    (means_eval R fun v m => means_eval R fun w n => U ((s v m).trans (s w n).symm))) (by simp) fun n p m => ?_
  have A := DegreeData.instability_nonneg ((h.rational n p m).finite (dirac x))
  have B := (h.rational n p m).instability_le (dirac x) R
  simp only [k, View.instabilityAt, LinearMap.smul_comp, DegreeData.instability_smul _ _ _ K.coe_nonneg, Directions.mix_dirac, eval_dirac] at A B
  exact ⟨A, B⟩

theorem isFlat : IsFlat W D := by
  obtain ⟨f, k⟩ := h.near minimal
  refine ⟨h.rank, h.instability_dir minimal, h.error_dir, h.tendsto_disc_inl_inl minimal, h.disc_vectors, h.disc_mixed minimal,
    ⟨fun p j => re (f (p, j)), fun _ _ => isReal_re minimal _, fun ℓ => ⟨Tendsto.congr (fun n => eval_pieces W n _) (k ℓ).1, fun i => ?_⟩⟩, h.second_entry⟩
  obtain rfl | n := eq_or_ne i 0
  exacts [⟨1, by simp [h.rank]⟩, by simpa only [eval_pieces] using (k ℓ).2 i n]

end Good
end GaussianFoundations.Points.Construction.Plane.Limit

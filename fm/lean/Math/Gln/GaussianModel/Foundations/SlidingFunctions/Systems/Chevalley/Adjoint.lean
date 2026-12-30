import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Chevalley.SingularValues

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Chevalley
open Matrix Finset Complex
variable {ι κ S G : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype S]

def Stable (ρ : G → Matrix ι ι ℂ) (W : Submodule ℂ (ι → ℂ)) : Prop := ∀ g, ∀ v ∈ W, ρ g *ᵥ v ∈ W

theorem re_compress (A : Matrix ι κ ℂ) (x : ι → ℝ) (j) : ((Aᴴ * rdiag x * A) j j).re = ∑ i, x i * normSq (A i j) := by
  rw [mul_apply, re_sum]; congr! 1 with i; simp [rdiag, normSq_apply]; ring

theorem re_gram (A : Matrix ι κ ℂ) (j) : ((Aᴴ * A) j j).re = ∑ i, normSq (A i j) := by simpa using re_compress A (fun _ => 1) j

theorem trace_dilate {A B : Matrix ι κ ℂ} {x : ι → ℝ} {y : κ → ℝ} (n : Aᴴ * A = Bᴴ * B) (h : dilate x * A = B * dilate y) :
    let t := (Bᴴ * rdiag x * B - Aᴴ * rdiag x * A).trace.re
    0 ≤ t ∧ (t = 0 → dilate x * B = A * dilate y) := by
  intro t
  have b (i j) : B i j = Real.exp (x i - y j) * A i j := by
    have := congrFun₂ h i j
    simp [rdiag] at this
    simp [exp_sub, div_mul_eq_mul_div, this]
  have p {z : ℝ} (n : z ≠ 0) : 0 < z * (Real.exp (z + z) - 1) := by
    obtain l | l := n.lt_or_gt
    · exact mul_pos_of_neg_of_neg l (by simpa)
    · exact mul_pos l (by simpa)
  let c (j i) := (x i - y j) * (Real.exp (x i - y j + (x i - y j)) - 1) * normSq (A i j)
  have c0 (j i) : 0 ≤ c j i := mul_nonneg (by by_cases z : x i - y j = 0; simp [z]; exact (p z).le) (normSq_nonneg _)
  have e : t = ∑ j, ∑ i, c j i := by
    simp only [t, trace, re_sum, diag_apply, Matrix.sub_apply, sub_re, re_compress]
    congr! 1 with j
    have : ∑ i, y j * (normSq (A i j) - normSq (B i j)) = 0 := by simp [← Finset.mul_sum, ← re_gram, n]
    rw [← add_zero (_ - _), ← this, ← sum_sub_distrib, ← sum_add_distrib]
    congr! 1 with i
    simp only [c, b, normSq_mul, normSq_ofReal, Real.exp_add]; ring
  rw [e, ← Fintype.sum_prod_type']
  refine ⟨sum_nonneg fun _ _ => c0 _ _, fun z => ?_⟩
  ext i j
  by_cases q : x i - y j = 0
  · simp [rdiag, b, sub_eq_zero.1 q, mul_comm]
  · have := (sum_eq_zero_iff_of_nonneg fun _ _ => c0 _ _).1 z (j, i) (mem_univ _)
    simp [rdiag, b, normSq_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (p q).ne')]

theorem SingularValueDecomposition.trace_moment {g : Matrix ι ι ℂ} {k : Matrix κ κ ℂ} {E : Matrix ι κ ℂ} (d : SingularValueDecomposition g) (n : Eᴴ * E = 1) (h : g * E = E * k) :
    0 ≤ (Eᴴ * d.moment * E).trace.re ∧ ((Eᴴ * d.moment * E).trace.re = 0 → gᴴ * E = E * kᴴ) := by
  obtain ⟨b, i⟩ : ∃ b, b * g = 1 := ⟨_, mul_eq_one_comm.1 d.mul_inv⟩
  obtain ⟨e⟩ := nonempty_singularValueDecomposition (.of_mul_eq_one_right (b := k) (Eᴴ * b * E) (by
    rw [Matrix.mul_assoc, ← h, Matrix.mul_assoc, ← Matrix.mul_assoc b, i, Matrix.one_mul, n]))
  have n' (A : Matrix κ κ ℂ) : Eᴴ * (E * A) = A := by simp [← Matrix.mul_assoc, n]
  have t (U : Matrix ι ι ℂ) {V : Matrix κ κ ℂ} (v : V * Vᴴ = 1) :
      ((Uᴴ * E * V)ᴴ * rdiag d.x * (Uᴴ * E * V)).trace = (Eᴴ * (U * rdiag d.x * Uᴴ) * E).trace := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]; rw [trace_mul_comm]; simp [Matrix.mul_assoc, v]
  rw [d.eq, e.eq] at h
  have := trace_dilate (A := d.Vᴴ * E * e.V) (B := d.Uᴴ * E * e.U) (x := d.x) (y := e.x) (by simp [Matrix.mul_assoc, n'])
    (by simpa [Matrix.mul_assoc] using congrArg (d.Uᴴ * · * e.V) h)
  rw [trace_sub, t _ e.hU', t _ e.hV', ← trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub] at this
  refine ⟨this.1, fun z => ?_⟩
  rw [d.eq, e.eq]
  simpa [Matrix.mul_assoc] using congrArg (d.V * · * e.Uᴴ) (this.2 z)

theorem exists_isometry (W : Submodule ℂ (ι → ℂ)) : ∃ (m : ℕ) (E : Matrix ι (Fin m) ℂ), Eᴴ * E = 1 ∧ ∀ v, v ∈ W ↔ ∃ u, E *ᵥ u = v := by
  let X : Submodule ℂ (EuclideanSpace ℂ ι) := W.comap (WithLp.linearEquiv 2 ℂ _).toLinearMap
  let b := stdOrthonormalBasis ℂ X
  have e (u) : (of fun i j => (b j).1 i) *ᵥ u = (∑ j, u j • b j).1.ofLp := by ext; simp [mulVec, dotProduct, mul_comm]
  refine ⟨_, of fun i j => (b j).1 i, ?_, fun v => ⟨fun m => ⟨b.repr ⟨.toLp 2 v, m⟩, by rw [e, b.sum_repr]⟩, ?_⟩⟩
  · ext i j
    rw [one_apply, ← b.inner_eq_ite, Submodule.coe_inner, PiLp.inner_apply]
    simp [mul_apply, mul_comm]
  · rintro ⟨u, rfl⟩; rw [e]; exact (∑ j, u j • b j).2

theorem Stable.compress {ρ : G → Matrix ι ι ℂ} {W} (h : Stable ρ W) {E : Matrix ι κ ℂ} (n : Eᴴ * E = 1)
    (w : ∀ v, v ∈ W ↔ ∃ u, E *ᵥ u = v) (g) : ρ g * E = E * (Eᴴ * ρ g * E) := by
  refine ext_iff_mulVec.2 fun u => ?_
  obtain ⟨v, e⟩ := (w _).1 (h g _ ((w _).2 ⟨u, rfl⟩))
  simp only [← mulVec_mulVec, ← e]; simp [n]

theorem Balanced.stable {g : S → Matrix ι ι ℂ} (b : Balanced g) {W} (h : Stable g W) : Stable (fun s => (g s)ᴴ) W := by
  obtain ⟨d, z⟩ := b
  obtain ⟨m, E, n, w⟩ := exists_isometry W
  have t (s) := (d s).trace_moment n (h.compress n w s)
  intro s v m
  obtain ⟨u, rfl⟩ := (w v).1 m
  rw [mulVec_mulVec, (t s).2 ((sum_eq_zero_iff_of_nonneg fun s _ => (t s).1).1 ?_ s (mem_univ _)), ← mulVec_mulVec]
  · exact (w _).2 ⟨_, rfl⟩
  · rw [← re_sum, ← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, z]; simp

end GaussianFoundations.SlidingFunctions.Chevalley

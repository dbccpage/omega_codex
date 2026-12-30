import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.NefAdjoint

namespace SteinbergRankThree.Descent.Base.Terms
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Variety Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X Z : Sys Ω} {a : V.Cl} (f : V.Cl →L[ℝ] ℝ)
  (mono : ∀ N M A, V.Finite (sys N A) → V.Finite (sys M A) → N ≤ M → exc N A = exc M A → f (V.cls (sys N A)) ≤ f (V.cls (sys M A)))
include mono

theorem le_of_incl (x : V.Finite X) (z : V.Finite Z) (h : Sys.Incl V.const 0 X Z) : f (V.cls X) ≤ f (V.cls Z) := by
  obtain ⟨Q, N, A, M, C, q, p, e, rfl, l, d, s⟩ := h
  have o : (sys Q ⊥).Over V.const V.const := Sys.over_const q p
  have y := e ▸ x.mul (.const o)
  have n := (Sys.over_sys.1 y.over).1
  have r : exc N C = exc M C := by linarith [Hulls.exc_sup_eq_sub_of_le l C, exc_nonneg M (C ⊔ N), sup_comm N C ▸ s]
  have w := z.sub n l (r ▸ (Sys.over_sys.1 z.over).2.2)
  have c {A C} (e : N ⊓ A = N ⊓ C) : Sys.Covers V.const 0 (sys N A) (sys N C) := fun _ m _ l => by simp [Sys.hull_mul_congr n m.source l e]
  rw [zero_mul, dist_le_zero] at d
  simpa [(cls_le_of_covers y (c d)).antisymm (cls_le_of_covers w (c d.symm)), e, cls_mul x (.const o), cls_const o] using mono N M C w z l r

theorem le_of_cls_le (x : V.Finite X) (z : V.Finite Z) (l : V.cls X ≤ V.cls Z) : f (V.cls X) ≤ f (V.cls Z) := by
  refine (isClosed_le continuous_const f.continuous).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨H, _, h, big, -⟩ := V.exists_timelike
  replace h := Polarised.Finite.of_width h
  obtain ⟨C, c, norm⟩ := ((nef_cls H).timelike big).exists_norm_le
  obtain ⟨δ, d, small⟩ := (((by fun_prop : Continuous fun δ : ℝ => C * (2 * δ ^ 2 + V.cls H ⬝ V.cls H * δ)).tendsto 0).eventually_lt_const
    (u := ε ^ 2) (by simp [e])).exists_gt
  obtain ⟨m, p, R, r, deg⟩ := exists_isRoof_pow_riemann x z l (h.mul z) (by
    simp only [cls_mul h z, add_dot, dot_add]; linarith [V.cls_dot_nonneg H Z, V.cls_dot_nonneg Z H, V.cls_dot_nonneg Z Z]) d
  replace p : (0 : ℝ) < m := by positivity
  refine ⟨(m : ℝ)⁻¹ • V.cls R, ?_, ?_⟩
  · rw [Set.mem_ofPred, map_smul, le_inv_smul_iff_of_pos p, ← map_smul, ← cls_pow x]
    exact le_of_incl f mono (x.pow m) r.finite r.left
  have le := cls_le_of_incl r.right (z.pow m) r.finite
  rw [cls_pow z, ← le_inv_smul_iff_of_pos p] at le
  rw [← inv_mul_le_iff₀ p, ← dot_smul, cls_mul h z] at deg
  have n := ((nef_cls R).smul (inv_pos.2 p).le).dot_le le
  generalize (m : ℝ)⁻¹ • V.cls R = a at le deg n
  simp only [add_dot] at deg
  have u := le H
  have v := le Z
  rw [dist_eq_norm']
  refine lt_of_pow_lt_pow_left₀ 2 e.le ((norm _).trans_lt (lt_of_le_of_lt ?_ small))
  rw [sub_eq_add_neg (2 * _), ← mul_neg]
  gcongr <;> simp only [dot_sub, sub_dot] <;> linarith [dot_comm a (V.cls H), dot_comm a (V.cls Z), dot_comm (V.cls Z) (V.cls H)]

theorem nonneg_of_mono (p : 0 ≤ a) : 0 ≤ f a := by
  have closed : IsClosed {a | 0 ≤ f a} := isClosed_le continuous_const f.continuous
  refine closed.mem_of_tendsto (((by fun_prop : Continuous fun δ : ℝ => a + δ • axis).tendsto' 0 a (by simp)).mono_left
    (nhdsWithin_le_nhds (s := .Ioi 0))) (eventually_nhdsWithin_of_forall fun δ (d : 0 < δ) => closed.closure_subset ?_)
  have t := ((continuous_sub_right a).tendsto' (a + δ • axis) _ (add_sub_cancel_left ..)).eventually
    ((nef_axis.smul d.le).timelike (by simp [d])).eventually
  refine (((mem_closure_iff_frequently.1 (dense_cls_sub _)).and_eventually t).mono ?_).mem_closure
  rintro _ ⟨⟨X, Z, x, z, s, q, rfl⟩, t⟩
  have l := le_of_cls_le f mono x z (sub_nonneg.1 (nonneg_of_smul_nonneg_of_pos_left (p.trans (sub_nonneg.1 t.nonneg)) q))
  simpa using smul_nonneg q.le (sub_nonneg.2 l)

end SteinbergRankThree.Descent.Base.Terms

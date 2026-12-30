import Gln.GaussianModel.RankTwo.Descent.TowerBound
import Gln.GaussianModel.RankTwo.Descent.WeakLimits
import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses.Defs

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf
open scoped RealInnerProductSpace
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {A B : Coeff S} {X : ℕ → Sys (Fun A.k)}

theorem Coeff.dot_family (A : Coeff S) (X : ℕ → Sys (Fun A.k)) (Z : Sys (Fun A.k)) (t : ℝ) :
    letI 𝓕 := A.surf.V.family
    𝓕.dot (𝓕.cls X + t • 𝓕.cls fun _ => Z) (𝓕.cls X + t • 𝓕.cls fun _ => Z) =
      𝓕.dot (𝓕.cls X) (𝓕.cls X) + 2 * t * dot (A.surf.cls Z) (A.proj X) + t ^ 2 * dot (A.surf.cls Z) (A.surf.cls Z) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [Varieties.dot_apply, dot_cls_proj, dot_cls]
  rw [mul_comm (Varieties.Cl.toChow (A.surf.V.family.cls X)) (Varieties.Cl.toChow (A.surf.V.family.cls fun _ => Z))]
  ring

theorem Coeff.Spec.Takes.dot_proj_le {x : A.Spec B} {η ν} (h : x.Takes η ν) (v : dot η η ≤ dot ν ν) (r : A.surf.V.family.Rational X)
    (l : ∀ n, (X n).kernel ≤ (X n).source) : dot ν (B.proj fun n => Fun.sys x.point (X n)) ≤ dot η (A.proj X) := by
  have p : A.surf.IsPoint B.surf x.point := ⟨_, _, _, S.surf, _, _, S.surf.isChange _, S.surf.isChange _, x.comm⟩
  set X' := fun n => Fun.sys x.point (X n)
  set c := A.surf.V.family.dot (A.surf.V.family.cls X) (A.surf.V.family.cls X) - B.surf.V.family.dot (B.surf.V.family.cls X') (B.surf.V.family.cls X') with e
  have k (t : ℝ) (t0 : 0 ≤ t) : (η, ν) ∈ {q : A.surf.SystemClass₂ × B.surf.SystemClass₂ |
      2 * t * dot q.2 (B.proj X') + t ^ 2 * dot q.2 q.2 ≤ c + 2 * t * dot q.1 (A.proj X) + t ^ 2 * dot q.1 q.1} := by
    refine closure_minimal ?_ (isClosed_le (by fun_prop) (by fun_prop)) h
    rintro _ ⟨Z, ⟨z, m⟩, rfl⟩
    have := p.dot_self_le (X := ![X, fun _ => Z]) (c := ![1, t]) (Fin.forall_fin_two.2 ⟨r, z⟩) (Fin.forall_fin_two.2 ⟨l, fun _ => m⟩)
      (Fin.forall_fin_two.2 ⟨zero_le_one, t0⟩)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, Coeff.dot_family] at this
    simp only [Set.mem_setOf_eq, e]
    linarith
  refine le_of_tendsto_of_tendsto (b := atTop) tendsto_const_nhds (g := fun t : ℝ => dot η (A.proj X) + c / 2 / t)
    (by simpa using tendsto_const_nhds.add (tendsto_id.const_div_atTop (c / 2))) ?_
  filter_upwards [eventually_gt_atTop 0] with t t0
  have := k t t0.le
  simp only [Set.mem_setOf_eq] at this
  rw [← sub_le_iff_le_add', le_div_iff₀ t0]
  nlinarith [mul_le_mul_of_nonneg_left v (sq_nonneg t)]

end RankTwoForms.Descent

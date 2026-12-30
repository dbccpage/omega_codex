import Gln.GaussianModel.Ramanujan.Automorphic.AdelicAction
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AlgebraGroups

noncomputable section

namespace SteinbergForms

open NumberField GaussianFoundations.Ideles Function Matrix

variable {Γ Ω ι : Type} [Group Γ] [Countable Γ] [MulAction Γ Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Fintype ι]

theorem isAdelic_of_span {K : Type} [Field K] [NumberField K] {S : Finset (Place K)} (u : ι → Ω → Away S) (meas : ∀ i, Measurable (u i))
    (inj : ∀ x y, (∀ i, u i x = u i y) → x = y) (h : ∀ (γ : Γ) i, (fun x => u i (γ • x)) ∈ Submodule.span K (.range u)) : RamanujanBound.IsAdelic Γ Ω := by
  classical
  let W := Submodule.span K (.range u)
  have stable (γ : Γ) : W ≤ W.comap (LinearMap.funLeft K _ (γ • ·)) := Submodule.span_le.2 (Set.forall_mem_range.2 (h γ))
  have borel {f} (m : f ∈ W) : Measurable f := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 m
    simp only [Finset.sum_fn, Pi.smul_apply]; simp only [Algebra.smul_def]
    fun_prop
  have : MeasurableConstSMul Γ Ω := ⟨fun γ => ((Measurable.of_eval (f := fun x i => u i x) meas).measurableEmbedding fun x y e =>
    inj x y (congrFun e)).measurable_comp_iff.1 (.of_eval fun i => borel (h γ i))⟩
  let : Module ℚ W := .compHom _ (algebraMap ℚ K)
  have : IsScalarTower ℚ K W := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite K W := .span_of_finite _ (Set.finite_range _)
  have : Module.Finite ℚ W := .trans K _
  let b := Module.finBasis ℚ W
  let T (γ : Γ) : W →ₗ[ℚ] W := ((LinearMap.funLeft K _ (γ • ·)).restrict (stable γ)).toAddMonoidHom.toRatLinearMap
  have hT (γ f x) : (T γ f).1 x = f.1 (γ • x) := rfl
  have expand (f : W) (x) : Away.adele (f.1 x) = ∑ j, algebraMap K _ (b.repr f j) * Away.adele ((b j).1 x) := by
    conv_lhs => rw [← b.sum_repr f]
    simp only [Submodule.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Away.adele (Away.proj S (algebraMap K _ (b.repr f j)) * (b j).1 x) = _
    rw [map_mul, Away.adele_proj, mul_comm (Away.adele 1), mul_assoc, ← map_mul, one_mul]
  refine RamanujanBound.Cusp.isAdelic_of_adeles (E := K) (a := fun (γ : Γ) (_ : Ω) => γ) (u := fun x j => Away.adele ((b j).1 x))
    (ρ := ⟨⟨fun γ => (LinearMap.toMatrix b b (T γ))ᵀ, ?_⟩, fun γ δ => ?_⟩) (fun _ _ => .const _) (fun _ _ _ => rfl)
    (.of_eval fun j => Away.continuous_adele.measurable.comp (borel (b j).2)) (fun x y e => inj x y fun i => Away.adele_injective ?_) fun γ x i => ?_
  · simp [show T 1 = 1 by ext f x : 3; simp [hT]]
  · dsimp only
    rw [show T (γ * δ) = T δ * T γ by ext f x : 3; simp [hT, mul_smul]]
    simp [LinearMap.toMatrix_mul]
  · have := expand ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩
    exact (this x).trans ((Finset.sum_congr rfl fun j _ => congrArg _ (congrFun e j)).trans (this y).symm)
  · simp only [MonoidHom.coe_mk, OneHom.coe_mk, transpose_apply, LinearMap.toMatrix_apply, ← expand, hT]

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Place F)}

theorem isAdelic_of_sums (u : ι → Ω → Alg B (Away S)) (meas : ∀ i, Measurable (u i)) (inj : ∀ x y, (∀ i, u i x = u i y) → x = y)
    (h : ∀ (γ : Γ) i, ∃ (a b : ι → B) (c : B), ∀ x, u i (γ • x) = ∑ j, Alg.of _ (a j) * u j x * Alg.of _ (b j) + Alg.of _ c) : RamanujanBound.IsAdelic Γ Ω := by
  let v (o : Option (ι × Fin (n ^ 2))) (x : Ω) : Away S := o.elim 1 fun p => Alg.coords (u p.1 x) p.2
  have mem (o) : v o ∈ Submodule.span F (.range v) := Submodule.subset_span ⟨o, rfl⟩
  refine isAdelic_of_span v ?_ (fun x y e => inj x y fun i => Alg.coords.injective (funext fun k => e (some (i, k)))) ?_
  · rintro (_ | p)
    exacts [measurable_const, ((continuous_apply p.2).comp Alg.coords.continuous).measurable.comp (meas _)]
  rintro γ (_ | ⟨i, k⟩)
  · exact mem none
  obtain ⟨a, b, c, e⟩ := h γ i
  convert add_mem (Submodule.sum_mem _ fun p (_ : p ∈ Finset.univ) => Submodule.smul_mem _ ((basisD B).repr (a p.1 * basisD B p.2 * b p.1) k) (mem (some p)))
    (Submodule.smul_mem _ ((basisD B).repr c k) (mem none)) using 1
  ext x : 1
  simp only [v, Option.elim, e, map_add, map_sum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type]
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) (by simp [Alg.coords_apply, Algebra.smul_def])
  conv_lhs => rw [← (Alg.basis B _).sum_repr (u j x)]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, Finset.sum_apply, mul_smul_comm, smul_mul_assoc, Alg.basis_apply, ← map_mul, map_smul]
  exact Finset.sum_congr rfl fun l _ => by simp [-map_mul, Alg.coords_apply, Algebra.smul_def (R := F), mul_comm]

theorem isAdelic_of_affine (u : ι → Ω → Alg B (Away S)) (meas : ∀ i, Measurable (u i)) (inj : ∀ x y, (∀ i, u i x = u i y) → x = y)
    (h : ∀ (γ : Γ) i, ∃ a b c : B, ∀ x, u i (γ • x) = Alg.of _ a * u i x * Alg.of _ b + Alg.of _ c) : RamanujanBound.IsAdelic Γ Ω := by
  classical
  refine isAdelic_of_sums u meas inj fun γ i => ?_
  obtain ⟨a, b, c, e⟩ := h γ i
  exact ⟨Pi.single i a, fun _ => b, c, fun x => by rw [e, Fintype.sum_eq_single i fun j ne => by simp [ne]]; simp⟩

theorem isAdelic_of_mul (u : Ω → Alg B (Away S)) (meas : Measurable u) (inj : Injective u)
    (h : ∀ γ : Γ, ∃ a b : B, ∀ x, u (γ • x) = Alg.of _ a * u x * Alg.of _ b) : RamanujanBound.IsAdelic Γ Ω :=
  isAdelic_of_affine (fun _ : Unit => u) (fun _ => meas) (fun _ _ e => inj (e ())) fun γ _ => let ⟨a, b, e⟩ := h γ; ⟨a, b, 0, by simpa⟩

end SteinbergForms

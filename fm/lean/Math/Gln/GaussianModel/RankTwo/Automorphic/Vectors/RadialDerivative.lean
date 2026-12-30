import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.DifferentiationUnderIntegral

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate
open Polynomial hiding map map_mul map_add map_one map_pow map_sub map_sum map_smul map_neg map_zero
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical NNReal
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {R : Space f} {S : Finset (Place F)} {φ : Fn F} {Ω : Set (GA F)} {D : Module.End ℂ (Fn F)}

@[elab_as_elim] theorem monic_induction {P : ∀ p : ℂ[X], p.Monic → Prop} (one : P 1 monic_one)
    (step : ∀ r p m, P p m → P ((X - C r) * p) ((monic_X_sub_C r).mul m)) {p} (m : p.Monic) : P p m := by
  suffices ∃ m, P p m from this.2
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic m]
  induction p.roots using Multiset.induction with
  | empty => exact ⟨_, one⟩
  | cons r s ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact ⟨_, step r _ _ ih.2⟩

theorem exists_sum_poly {B ι : Type} [Ring B] [Algebra ℂ B] (θ : ι → B) (c : ∀ i j, Commute (θ i) (θ j)) (N : B → Prop) (zero : N 0)
    (add : ∀ a b, N a → N b → N (a + b)) (mul : ∀ a, N a → ∀ b ∈ Algebra.adjoin ℂ (.range θ), N (a * b)) (s : Finset ι)
    (h : ∀ i ∈ s, ∃ p : ℂ[X], p.Monic ∧ N (aeval (θ i) p)) : ∃ p : ℂ[X], p.Monic ∧ N (aeval (∑ i ∈ s, θ i) p) := by
  let A := Algebra.adjoin ℂ (.range θ)
  let : CommRing A := { mul_comm := (Algebra.isMulCommutative_adjoin ℂ (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; intros; exact c i j)).1.1 }
  let I : Ideal A := ⟨⟨⟨{a | N a}, add _ _⟩, zero⟩, fun b a m => by rw [smul_eq_mul, mul_comm]; exact mul a m b b.2⟩
  have e (a : A) : IsIntegral ℂ (Ideal.Quotient.mkₐ ℂ I a) ↔ ∃ p : ℂ[X], p.Monic ∧ N (aeval a.1 p) := exists_congr fun p => and_congr_right' <| by
    rw [← aeval_def, aeval_algHom_apply, ← aeval_subalgebra_coe]; exact Ideal.Quotient.eq_zero_iff_mem
  have := IsIntegral.sum _ fun i m => (e ⟨θ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩).2 (h i m)
  rwa [← map_sum, e, AddSubmonoidClass.coe_finsetSum] at this

theorem Space.Has.operator (m : R.Has S φ) (d : D ∈ operators F) : R.Has S (D φ) := by
  induction d using Algebra.adjoin_induction generalizing φ with
  | mem _ d => obtain ⟨Y, rfl⟩ := d; exact m.der Y
  | algebraMap c => exact m.smul c
  | add _ _ _ _ p q => exact (p m).add (q m)
  | mul _ _ _ _ p q => exact p (q m)

theorem Space.Has.exists_right (m : R.Has S φ) (h : GA F) : ∃ T, R.Has T (rightBy h φ) :=
  ⟨S ∪ Set.Finite.toFinset (eventually_localLevel h ⊤), (m.mono Finset.subset_union_left).right fun _ n _ =>
    Set.notMem_compl_iff.1 fun m => n (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 m))⟩

theorem Smooth.operator_le (s : Smooth φ) (d : D ∈ operators F) (c : IsCompact Ω) : ∃ K : ℝ≥0, ∀ k ∈ Ω, ‖D (rightBy k φ)‖ ≤ K := by
  rw [operators, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← FreeMonoid.mrange_lift] at d
  induction d using Submodule.span_induction with
  | mem _ d =>
    obtain ⟨L, rfl⟩ := d
    obtain ⟨K, -, l⟩ := s.norm_iteratedRightDeriv_rightBy_le L.toList
    obtain ⟨B, b⟩ := c.bddAbove_image (f := fun k => K * stretch k ^ L.toList.length) (by fun_prop)
    exact ⟨B.toNNReal, fun k m => FreeMonoid.lift_apply der L ▸ (l k).trans ((b ⟨k, m, rfl⟩).trans B.le_coe_toNNReal)⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ p q => exact ⟨p.choose + q.choose, fun k m => norm_add_le_of_le (p.choose_spec k m) (q.choose_spec k m)⟩
  | smul a _ _ p => obtain ⟨K, l⟩ := p; exact ⟨‖a‖₊ * K, fun k m => by grw [LinearMap.smul_apply, norm_smul, l k m]; rfl⟩

def radial (σ : F →+* ℂ) := lie σ !![1, 0; 0, 0]

theorem aeval_comp_of_mul {B : Type} [Ring B] [Algebra ℂ B] {a e : B} (h : a * e = e * a + e) (p : ℂ[X]) : aeval a (p.comp (X - C 1)) * e = e * aeval a p := by
  have : SemiconjBy e a (a - 1) := by simp [SemiconjBy, sub_mul, h]
  simp [aeval_comp]; simp [aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum, (this.pow_right _).eq]

variable (R)

theorem Space.exists_radial (σ : F →+* ℂ) (A : ℕ) : ∃ p : ℂ[X], p.Monic ∧ ∃ D ∈ operators F, ∀ {S φ}, R.Has S φ → aeval (radial σ) p φ = (lieE σ ^ A) (D φ) := by
  induction A with
  | zero => exact ⟨1, monic_one, 1, one_mem _, by simp⟩
  | succ A ih =>
  obtain ⟨p, mon, D, d, ih⟩ := ih
  obtain ⟨q, mon', h⟩ : ∃ q : ℂ[X], q.Monic ∧ ∀ {S φ}, R.Has S φ → aeval (radial σ) q φ = lieE σ (lie σ (-!![0, 0; 1, 0]) φ) := by
    refine ⟨X ^ 2 - C (R.centre σ + 1) * X + C ((R.centre σ ^ 2 + 2 * R.centre σ - R.casimir σ) / 4), by monicity!, fun {S φ} m => ?_⟩
    have e : lieH σ = radial σ + radial σ - lie σ 1 := by
      rw [radial, ← map_add, ← map_sub]; refine congrArg (lie σ) ?_; ext i j; fin_cases i <;> fin_cases j <;> simp
    have h {φ} (m : R.Has S φ) : lieH σ φ = radial σ φ + radial σ φ - R.centre σ • φ := by rw [e, ← m.centre]; rfl
    have := m.casimir σ
    simp only [Vectors.casimir, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, Module.End.mul_apply, h m, map_add, map_sub,
      map_smul, map_neg, h (φ := radial σ φ) (m.lie ..), sq, map_mul (aeval _), aeval_X, aeval_C, Module.algebraMap_end_apply, lieF] at this ⊢
    linear_combination (norm := module) (1 / 4 : ℂ) • this
  refine ⟨p.comp (X - C 1) * q, (mon.comp_X_sub_C 1).mul mon', _, mul_mem d (lie_mem_operators σ (-!![0, 0; 1, 0])), fun m => ?_⟩
  have : radial σ * lieE σ = lieE σ * radial σ + lieE σ := (lie_mul ..).trans (congrArg (_ + lie σ ·) (by ext i j; fin_cases i <;> fin_cases j <;> simp))
  rw [map_mul, Module.End.mul_apply, h m, ← Module.End.mul_apply, aeval_comp_of_mul this, Module.End.mul_apply, ih (m.lie ..), pow_succ']; rfl

theorem Space.exists_radial_sum (s : Finset (F →+* ℂ)) (A : ℕ) : ∃ p : ℂ[X], p.Monic ∧ ∃ D : (F →+* ℂ) → operators F, ∀ S φ, R.Has S φ →
    aeval (∑ σ ∈ s, radial σ) p φ = ∑ σ ∈ s, (lieE σ ^ A) ((D σ).1 φ) := by
  refine exists_sum_poly radial (fun σ τ => sub_eq_zero.1 (by simp [radial, lie_bracket, -Matrix.cons_mul]))
    (fun T => ∃ D : (F →+* ℂ) → operators F, ∀ S φ, R.Has S φ → T φ = ∑ σ ∈ s, (lieE σ ^ A) ((D σ).1 φ)) ⟨0, by simp⟩
    (fun _ _ ⟨D, p⟩ ⟨E, q⟩ => ⟨D + E, fun S φ m => by simp [p S φ m, q S φ m, Finset.sum_add_distrib]⟩) (fun _ ⟨D, p⟩ b d => ?_) s fun σ i => ?_
  · have : b ∈ operators F := Algebra.adjoin_le (Set.range_subset_iff.2 fun _ => lie_mem_operators _ _) d
    exact ⟨(D · * ⟨b, this⟩), fun S φ m => p S _ (m.operator this)⟩
  · obtain ⟨p, mon, D, d, h⟩ := R.exists_radial σ A
    exact ⟨p, mon, Pi.single σ ⟨D, d⟩, fun S φ m => by rw [Finset.sum_eq_single_of_mem σ i] <;> simp +contextual [h m]⟩

end Automorphic.Vectors

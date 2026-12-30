import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Graphs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CanonicalWeight

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Filter Finset
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] {σ : Scale}

namespace Degrees

theorem exists_factor : ∃ (γ : Γ) (z : Hs), ‖z.factor (unitMat γ)⁻¹‖₊ ≠ 1 := by
  by_contra! h
  obtain ⟨R, k⟩ : ∃ R : ℕ, ∀ z : Hs, canon z ≤ (ℓ ^ R) ^ 3 := by
    obtain ⟨_, R, -, k⟩ := Bundles.exists_bounded Hs Γ G
    refine ⟨R, fun z => ?_⟩
    obtain ⟨γ, -, m⟩ := k 1 z
    grw [← canon_inv_smul γ⁻¹ z, nnnorm_inv, h, inv_inv, canon_le, mem_region_iff_height.1 m]; simp
  obtain ⟨z⟩ : Nonempty Hs := inferInstance
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt ((ℓ ^ R) ^ 3 / canon z) one_lt_ell
  refine ((div_lt_iff₀ (canon_pos z)).1 l).not_ge (le_trans ?_ (k (Matrix.GeneralLinearGroup.mkOfDetNeZero (.diagonal ![(ℓ : ℚ_[ℓ]) ^ n, 1, 1])
    (by simp [Fin.prod_univ_three, NeZero.ne ℓ]) • z)))
  simp [canon_smul, Hs.factor, Hs.form_apply, Fin.sum_univ_three, Fin.prod_univ_three, ← NNReal.coe_le_coe]

def Has (μ : PiLine ι) (k : ι → ℕ) : Prop := μ.factor = (∑ a, k a • Line.canon a).factor

variable {μ ν : PiLine ι} {k n : ι → ℕ}

theorem Has.zero : Has (0 : PiLine ι) 0 := by simp [Has]

theorem Has.add (a : Has μ k) (b : Has ν n) : Has (μ + ν) (k + n) := by
  simp only [Has, Pi.add_apply, add_nsmul, sum_add_distrib] at *; ext; simp only [Line.add_factor, a, b]

theorem Has.unique (a : Has μ k) (b : Has μ n) : k = n := funext fun i => by
  classical
  obtain ⟨γ, z, h⟩ := exists_factor
  have := congr(‖$(a.symm.trans b) (Pi.mulSingle i γ) fun _ => z‖)
  rw [Line.sum_factor, Line.sum_factor, Fintype.prod_eq_single i (by simp +contextual), Fintype.prod_eq_single i (by simp +contextual)] at this
  simp only [Line.nsmul_factor, Line.canon_factor, Pi.mulSingle_eq_same, ← pow_mul, norm_pow, norm_inv] at this
  simpa using pow_right_injective₀ (by simp) (inv_ne_one.2 (NNReal.coe_ne_one.2 h)) this

theorem has_canon [DecidableEq ι] (a : ι) : Has (.canon a) (Pi.single a 1) := by simp [Has, Pi.single_apply]

theorem has_graph [DecidableEq ι] (e : Edge ι) : Has (.graph e) (Pi.single e.a graphCostWidth + Pi.single e.b graphCostWidth) := by
  simp only [Has, Pi.add_apply, add_nsmul, sum_add_distrib, Pi.single_apply, ite_smul, zero_nsmul, sum_ite_eq', mem_univ, ite_true, ← nsmul_add]; rfl

theorem exists_has (μ : admissible ι) : ∃ k, Has μ.1 k := by
  classical
  obtain ⟨ν, m, h⟩ := μ.2
  refine Exists.imp (fun _ => h.factor.symm.trans) (?_ : ∃ k, Has ν k); clear h
  induction m using AddSubmonoid.closure_induction with
  | mem _ m => obtain ⟨a | e, rfl⟩ := m; exacts [⟨_, has_canon a⟩, ⟨_, has_graph e⟩]
  | zero => exact ⟨_, .zero⟩
  | add _ _ _ _ a b => exact ⟨_, a.choose_spec.add b.choose_spec⟩

end Degrees

open Degrees

@[irreducible] def degree : admissible ι →+ ι → ℕ := have h μ := (exists_has (ι := ι) μ).choose_spec
  ⟨⟨fun μ => (exists_has μ).choose, (h 0).unique .zero⟩, fun μ ν => (h _).unique ((h μ).add (h ν))⟩

theorem has_degree (μ : admissible ι) : Has μ.1 (degree μ) := by rw [degree]; exact (exists_has μ).choose_spec

theorem degree_congr {μ ν : admissible ι} (e : μ.1.factor = ν.1.factor) : degree μ = degree ν := (has_degree μ).unique (e.trans (has_degree ν))

@[simp] theorem degree_canon [DecidableEq ι] (a : ι) : degree ⟨_, canon_mem a⟩ = Pi.single a 1 := (has_degree _).unique (has_canon a)

@[simp] theorem degree_graph [DecidableEq ι] (e : Edge ι) : degree ⟨_, graph_mem e⟩ = Pi.single e.a graphCostWidth + Pi.single e.b graphCostWidth :=
  (has_degree _).unique (has_graph e)

@[simp] theorem degree_twist (e : Edge ι) : degree ⟨_, twist_mem e⟩ = degree ⟨_, graph_mem e⟩ := degree_congr rfl

theorem Degrees.same (μ : admissible ι) (w : ℝ) : (μ.1.cocycle (σ := σ) w).Same (.pi fun a => canonical (degree μ a * w)) := fun γ =>
  (eventually_all.2 fun a => eventually_exponent_nat_mul (degree μ a) w).mono fun i e => funext fun z => by
    simp [show _ = _ from has_degree μ, Cocycle.pi, canonical, e, ← prod_pow, ← pow_mul, mul_assoc]

end SteinbergRankThree.Picard

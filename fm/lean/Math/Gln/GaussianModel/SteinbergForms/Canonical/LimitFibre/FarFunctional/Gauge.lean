import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.NarrowFormIdeals

noncomputable section
namespace SteinbergForms.Canonical.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filling Filling.FilledFibreForms Lifting Filter
open SteinbergRankThree (Bop)
open scoped NNRat
variable [SteinbergRankThree.Datum] {n q : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {A : Cox n} {Y : Fibre n K} {Z : Y.Pt → Bool} {S : Set Site} {c : ℝ}

theorem height_div (D : Poles n) : Y.gauss.height D.div = 0 := by
  have z (j i x) : Y.gauss.height (.single (.coord j i) x) = 0 := by rw [← Finsupp.smul_single_one, map_smul, Y.gauss_height, smul_zero]
  simp only [Poles.div, AddMonoidHom.mk'_apply, map_sum, z, Finset.sum_const_zero]

theorem low_of_height {D f} (z : Y.gauss.height D = 0) : f ∈ Y.sec S D → Y.Low 0 f
  | ⟨a, i, _, e⟩ => ⟨a, e, (Fibre.integral_iff.2 i).vanishes.ae.mono fun _ l => Bop.deep_iff.2 (by simpa [z] using l)⟩

structure Marked.Action (γ : Marked A q) (Y : Fibre n K) (Z : Y.Pt → Bool) (S : Set Site) (c : ℝ) extends toCox : A.Action Y S where
  pos : 0 < c
  germ (a) : res a ∈ Y.germs S
  scalar (t) : res (γ.ϖ t) = (pw (t * c) : Y.Pt → Bop K)
  low {p t a} : γ.Low p t a → Y.Low (if Z · = p then t * c else 0) (res a)

namespace Marked.Action
variable {γ : Marked A q} (ρ : γ.Action Y Z S c)

theorem low_eval {p t a} (h : γ.Low p t a) (D) : Y.Low (if Z · = p then t * c else 0) (ρ.eval (.single D a)) := by
  simpa using (ρ.low h).mul (Y.low_of_mem (a := 0) (D := -D) (by simpa using ρ.unit_mem D))

abbrev gauge (w : ℚ≥0) {u : ℚ≥0} (p : 0 < u) : Gauge Y Z S where
  A := A.scheme.nets
  parts := (γ.weak w u).parts
  le := ρ.le
  φ := ρ.eval
  germ s := by
    induction s using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h k => simpa using add_mem h k
    | single D g => rw [ρ.eval_single]; exact mul_mem (ρ.germ g) (Y.mem_germs (ρ.unit_mem D))
  mem m := by simpa [Divisor.hodge] using ρ.eval_mem m
  unit k i := ⟨ρ.unit.toMonoidHom.toHomUnits (.ofAdd (Poles.axis k i)), ((ρ.eval_single ..).trans (by
    rw [map_one, one_mul]; exact congrArg ρ.unit (a₂ := Poles.axis k i) (by ext a b; by_cases a = k <;> by_cases b = i <;> simp [Poles.ofExp, Scheme.coord, *]))).symm, ρ.unit_mem _,
      by simpa using! ρ.unit_mem (-Poles.axis k i)⟩
  δ := u * c
  pos := mul_pos (by positivity) ρ.pos
  scalar := ⟨Bop.power K (u * c), by simp, (ρ.eval_single ..).trans (by simp [ρ.scalar]), fun _ _ _ => by erw [diag_scalarMap, act_scalarMap]⟩
  low {p a s} m := by
    change s ∈ γ.ideal p w u _ at m
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨D, e, a, -, l, -, -, -, rfl⟩ := m; exact ρ.low_eval l _
    | zero => rw [map_zero]; exact .zero
    | add _ _ _ _ h k => rw [map_add]; exact h.add k
    | smul x s _ h =>
      have := (low_of_height (height_div 0) (ρ.res_mem ((A.sec 0).smul_mem x A.one_mem))).mul h
      rwa [zero_add, ← mul_one (ρ.res _), ← ρ.unit.map_zero_eq_one, ← ρ.eval_single, ← map_mul, ← AddMonoidAlgebra.smul_single, ← AddMonoidAlgebra.one_def, smul_one_mul] at this

end Marked.Action
end SteinbergForms.Canonical.Limit

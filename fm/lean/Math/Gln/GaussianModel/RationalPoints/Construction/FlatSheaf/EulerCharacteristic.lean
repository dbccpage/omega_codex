import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Main
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.PositiveMixture

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset
variable {Z : Flow} {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

namespace Flat.Round
variable {S : Zeros.Spectrum Z} [ShiftRightModule S U] {q : Form U}

theorem exists_abs_le (p : q.PosDef) (g : Form U) : ∃ C > 0, ∀ x, |g x| ≤ C * q x := by
  let b := Module.finBasis ℝ U
  choose A a using fun i => p.exists_sq_le (b.coord i)
  choose B h using fun i => p.exists_sq_le (g.bil (b i))
  refine ⟨∑ i, (A i + B i : ℝ) + 1, by positivity, fun x => ?_⟩
  have e : g x = ∑ i, b.coord i x * g.bil (b i) x := by simpa [-Module.Basis.sum_repr] using congrArg (g.bil · x) (b.sum_repr x).symm
  grw [e, abs_sum_le_sum_abs, add_mul, ← le_add_of_nonneg_right (by simpa using p.nonneg x), sum_mul]
  exact sum_le_sum fun i _ => abs_le.2 ⟨by nlinarith [a i x, h i x, sq_nonneg (b.coord i x + g.bil (b i) x)],
    by nlinarith [a i x, h i x, sq_nonneg (b.coord i x - g.bil (b i) x)]⟩

theorem mem_span_eval (ℓ : Module.Dual ℝ (Form U)) : ℓ ∈ Submodule.span ℝ (Set.range (Form.eval (E := U))) := by
  rw [Submodule.span_eq_top_of_ne_zero fun g n => by contrapose! n; exact Form.ext fun x => n _ ⟨x, rfl⟩]; trivial

theorem exists_abs_le₂ (p : q.PosDef) (f : U → Form U) (h : ∀ v, (f · v) ∈ forms U) : ∃ C, ∀ x v, |f x v| ≤ C * (q x * q v) := by
  have k (ℓ : Module.Dual ℝ (Form U)) : (fun x => ℓ (f x)) ∈ forms U := by
    induction mem_span_eval ℓ using Submodule.span_induction with
    | mem _ m => obtain ⟨v, rfl⟩ := m; exact h v
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
    | smul t _ _ a => exact Submodule.smul_mem _ t a
  let b := Module.finBasis ℝ (Form U)
  choose A _ a using fun i => exists_abs_le p ⟨_, k (b.coord i)⟩
  choose B _ l using fun i => exists_abs_le p (b i)
  refine ⟨∑ i, A i * B i, fun x v => ?_⟩
  rw [← b.sum_repr (f x), Form.sum_apply, sum_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => (abs_mul ..).trans_le
    ((mul_le_mul (a i x) (l i v) (abs_nonneg _) ((abs_nonneg _).trans (a i x))).trans_eq (by ring)))

end Flat.Round

namespace Vars.Regular
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {ι : Type} [Finite ι] {V : Vars c} {Y Y' : L.Sub ι}

theorem exists_low (h : V.Regular Y Y') [ShiftRightModule c.spectrum U] (f : ShiftEquivariantMap U (Axis c → c.spectrum.N)) :
    ∃ q : Form U, ∀ x v, -(q x * q v) ≤ (V.euler Y' - V.euler Y) (f x) (f v) := by
  classical
  obtain ⟨σ, s, r, G, g, e⟩ := h.exists_sum
  obtain ⟨q, p⟩ := Form.exists_posDef U
  have this (a : σ) : ∃ C, ∀ x v, |r a * V.euler (G a) (f x) (f v)| ≤ C * (q x * q v) := by
    obtain ⟨I, t, F, g, k⟩ := g a
    let χ (x : U) : Form U := (r a / ∏ i ∈ t, (F i).width) • .comap (.pi fun i => (ShiftEquivariantMap.proj (F i)).comp f) (g.chi t (f x ∘ F))
    refine (Flat.Round.exists_abs_le₂ p χ fun v => ?_).imp fun _ l x v => le_of_eq_of_le (congrArg _ ?_) (l x v)
    · convert (χ v).mem using 2; exact congrArg (r a / _ * ·) (WeightedConfiguration.DeterminantCycleExpansion.der₂_comm ..)
    · rw [k.euler_eq, mul_div_assoc', mul_div_right_comm]; rfl
  choose C l using this
  refine ⟨√|∑ a ∈ s, C a| • q, fun x v => neg_le_of_abs_le ?_⟩
  have := mul_nonneg (p.nonneg x) (p.nonneg v)
  grw [Form.smul_apply, Form.smul_apply, mul_mul_mul_comm, Real.mul_self_sqrt (abs_nonneg _), ← le_abs_self (∑ a ∈ s, C a), e, Finset.sum_apply,
    Finset.sum_apply, abs_sum_le_sum_abs, sum_mul]
  exact sum_le_sum fun a _ => l a x v

end Vars.Regular
end GaussianFoundations.Points.Construction

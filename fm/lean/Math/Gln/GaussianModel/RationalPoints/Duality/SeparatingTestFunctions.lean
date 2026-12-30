import Gln.GaussianModel.Foundations.Zeros.Margin.Long
import Gln.GaussianModel.RationalPoints.Duality.IsotypicComponents

noncomputable section
namespace GaussianFoundations.Points.UnitaryFlowRepresentation
open Zeros Margins MeasureTheory Filter Topology ComplexConjugate
open Complex (I)
open scoped ComplexOrder Classical
variable {Z : Flow} (S : Spectrum Z) {σ : URep Z} (h : σ.Irreducible) (t : ℝ)
include h

theorem mean_char {χ} (m : χ ∈ Irr Z) (x : ℂ) : σ.mean (x • star χ) = (if σ.char = χ then x / σ.dim else 0) • 1 := by
  obtain ⟨ρ, i, rfl⟩ := m
  ext a b
  have : σ.mean (x • star ρ.char) a b = x * ∫ g, σ.hom g a b * conj (ρ.char g) ∂haar Z := by
    rw [← integral_const_mul, URep.mean_apply]; congr with g; simp; ring
  rw [this]
  split_ifs with e
  · simp [← e, h.integral_entry_char, Matrix.one_apply, div_eq_mul_inv]
  · simp [h.integral_entry_char_ne i e]

theorem exists_peak : ∃ f : ℕ → Z → ℝ, (∀ n, f n ∈ flowTestFunctions Z ∧ 0 ≤ f n) ∧ Tendsto (fun n => (trace σ.char t (f n)).re) atTop (𝓝 σ.dim) ∧
    Tendsto (fun n => traceSq S.τ (f n)) atTop (𝓝 (weight σ t * (S.m σ.char t * σ.dim) / 2)) := by
  let T := ![t, -t, 0]
  let X := ![σ.char, star σ.char, 1]
  let w : Fin 3 → ℝ := ![1, 1, 2 * σ.dim]
  let g (χ s) := ∑ k, if s = T k ∧ χ = X k then w k else 0
  have irr (k) : X k ∈ Irr Z := by fin_cases k; exacts [⟨σ, h, rfl⟩, Irr.star ⟨σ, h, rfl⟩, one_mem_irr]
  have pos : 0 < g σ.char t := by simp [g, Fin.sum_univ_three, T, X, w]; positivity
  have d : (0 : ℝ) < σ.dim := mod_cast h.dim_pos
  obtain ⟨x, x0, hx⟩ : ∃ x : ℝ, 0 ≤ x ∧ x * g σ.char t / σ.dim = 1 := ⟨σ.dim / g σ.char t, by positivity, by field_simp⟩
  obtain ⟨f, a⟩ := exists_approaches T (fun k => ((x * w k : ℝ) : ℂ) • star (X k))
    (fun k => by obtain ⟨ρ, -, e⟩ := irr k; exact SMulMemClass.smul_mem _ (star_mem (e ▸ ρ.char_mem))) fun z => by
      have l : ‖Complex.exp (t * Z.pos z * I) * σ.char z‖ ≤ σ.dim := by simpa [Complex.norm_exp] using σ.norm_char_le z
      have := Complex.zero_le_real.2 (mul_nonneg x0 (show 0 ≤ 2 * (Complex.exp (t * Z.pos z * I) * σ.char z).re + 2 * σ.dim by
        linarith [abs_le.1 ((Complex.abs_re_le_norm _).trans l)]))
      rw [Complex.ofReal_mul, Complex.ofReal_add, ← Complex.add_conj] at this
      refine this.trans_eq ?_
      simp [Fin.sum_univ_three, ← Complex.exp_conj, T, X, w]; ring
  generalize hc : (fun (ρ : URep Z) s => ∑ k, if s = T k then ρ.mean (((x * w k : ℝ) : ℂ) • star (X k)) else 0) = c at a
  have val {ρ : URep Z} (i : ρ.Irreducible) (s) : c ρ s = ((x * g ρ.char s / ρ.dim : ℝ) : ℂ) • 1 := by
    simp only [← hc, mean_char i (irr _), g, Finset.mul_sum, Finset.sum_div, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases p : s = T k <;> by_cases q : ρ.char = X k <;> simp [p, q]
  have one : c σ t = 1 := by rw [val h, hx]; simp
  refine ⟨f, a.mem, ?_, .div_const ?_ 2⟩
  · simpa [one, Function.comp_def, σ.trace_eq t (flowTestFunctions.isBdd (a.mem _).1)] using
      ((by fun_prop : Continuous fun M : Matrix σ.ι σ.ι ℂ => M.trace.re).tendsto _).comp (a.tendsto σ t)
  let P : Finset _ := {(σ.char, t), (star σ.char, -t)}
  have card : P.card = weight σ t := by
    simp only [P, weight, Finset.card_insert_eq_ite, Finset.mem_singleton, Prod.mk.injEq, Finset.card_singleton, eq_comm (a := σ.char),
      CharZero.eq_neg_self_iff]
  have key := S.tendsto_terms (a.dominated 0) (F := atTop) (g := fun χ s => if (χ, s) ∈ P then σ.dim else 0) fun χ s n => by
    split_ifs with m
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : χ = σ.char ∧ t = s ∨ χ = star σ.char ∧ s = -t := by simpa [P, eq_comm (a := t)] using m
      all_goals simpa [trace_star, one] using a.tendsto_trace (one ▸ .one _ : IsStarProjection (c σ t)) 0
    obtain ⟨ρ, i, rfl⟩ := S.irr n
    have centre : ¬ (s = 0 ∧ ρ.char = 1) := fun e => zero_notMem_zetaZeros (ordinates_one S ⟨_, by simpa using e.2, e.1 ▸ n⟩)
    have : g ρ.char s = 0 := Finset.sum_eq_zero fun k _ => if_neg fun e => by
      fin_cases k
      exacts [m (by simp [P, e, T, X]), m (by simp [P, e, T, X]), centre e]
    have e : c ρ s = 0 := by simp [val i, this]
    simpa [e] using a.tendsto_trace (σ := ρ) (t := s) (by simp [e]) 0
  rwa [tsum_eq_sum (s := P) (by simp +contextual [Spectrum.terms]), Finset.sum_eq_card_nsmul (b := S.m σ.char t * σ.dim)
    (by simp [Spectrum.terms, P, S.conj]), nsmul_eq_mul, card] at key

theorem peak {a b : ℝ} (le : ∀ ψ ∈ flowTestFunctions Z, 0 ≤ ψ → a * (trace σ.char t ψ).re ≤ traceSq S.τ ψ + b) :
    a * σ.dim ≤ weight σ t * (S.m σ.char t * σ.dim) / 2 + b := by
  obtain ⟨f, m, x, y⟩ := exists_peak S h t
  exact le_of_tendsto_of_tendsto' (x.const_mul a) (y.add_const b) fun n => le _ (m n).1 (m n).2

end GaussianFoundations.Points.UnitaryFlowRepresentation

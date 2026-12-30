import Gln.GaussianModel.SteinbergForms.Legs.Ordinary.LocalLinearAlgebra
import Gln.GaussianModel.SteinbergForms.Legs.Heights.Main
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.IntegralSections
import Gln.GaussianModel.SteinbergForms.Theta.Torus.Defs

noncomputable section
namespace SteinbergForms.Legs.Problem
open Abelian Maass Theta Ordinary Filter Topology MvPowerSeries Submodule Module
open Heights (fld fld_mono)
open Congr (integralSections₂ good)
open scoped Pointwise

variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {x : Problem V ι α} {S : Set (V → MvPowerSeries ι Qbar)} {τ : Scale}

@[simps] def polarised (x : Problem V ι α) : Polarised x.A := { x with pol := x.H, posDef := x.ample.posDef, real := subset_span x.ample.rational }

theorem eventually_le_pow (x : Problem V ι α) : ∀ᶠ n in atTop, x.Θ n ≤ x.A.Θ x.Λ x.H ^ n := by
  obtain ⟨c, h⟩ := Torus.Θ_le_mul fun _ : Fin 1 => x.ample
  have two (k : ℕ) : x.Θ (2 ^ k) = x.A.Θ x.Λ x.H ^ 2 ^ k := by
    induction k with
    | zero => simp [Θ]
    | succ k h => rw [pow_succ 2, pow_mul, ← h, sq, (x.ample.nsmul (by positivity)).Θ_sq, Θ, mul_nsmul]
  refine eventually_atTop.2 ⟨_, Nat.le_induction (two c).le fun n l k => ?_⟩
  grw [pow_succ, ← k]
  simpa only [Θ, Fin.sum_univ_one, succ_nsmul] using h (fun _ => n) 0 (c.lt_two_pow_self.le.trans l)

namespace Generators
variable (h : x.Generators S)
include h

theorem eventually_span : ∀ᶠ n in atTop, x.Θ n ≤ .span Qbar (S ^ n) := by simpa only [← span_pow, h.span] using x.eventually_le_pow

theorem eventually_good : ∀ᶠ K in atTop, ∀ P, ∀ n > 0, ∀ F ∈ S ^ n, F ∈ good P x K n := by
  have m {F} (f : F ∈ S) : F ∈ x.A.Θ x.Λ x.H := h.span ▸ subset_span f
  filter_upwards [h.finite.eventually_all.2 fun F f => (Torus.overNumberField x.ample (m f) 0).eventually_series] with K k P n p
  exact pow_induction (Q := fun n F => F ∈ good P x K n)
    (fun F f => ⟨⟨by simpa [Θ] using m f, fun a _ => P.v_le_of_isIntegral (h.integral F f a)⟩, k F f⟩) (fun _ _ _ => Congr.good_mul) p

theorem exists_denominator (P : QPlace) : ∃ l : ℕ, ∀ᶠ n in atTop, ∀ F ∈ integralSections₂ P x n, (P.p : Qbar) ^ (l * n) • F ∈ Submodule.span P.v.integer (S ^ n) := by
  obtain ⟨K, model⟩ := x.A.exists_model x.Λ
  have refl : LeAt P.p x.Λ x.Λ := fun a m => ⟨1, by simp, by simpa⟩
  obtain ⟨X⟩ := model { P with K } le_rfl x.Λ refl refl
  obtain ⟨c, p, sp, mul⟩ := ((eventually_gt_atTop 0).and (h.eventually_span.and (Congr.eventually_le_mul X))).exists
  let π (l : ℕ) := Submodule.span P.v.integer {(P.p : V → MvPowerSeries ι Qbar) ^ l}
  have key {n} (p : 0 < n) (sp : x.Θ n ≤ .span Qbar (S ^ n)) : ∀ᶠ l in atTop, π l * integralSections₂ P x n ≤ .span _ S ^ n := by
    obtain ⟨t, e⟩ : (integralSections₂ P x n).FG := Congr.integralSections_fg (P := { P with K }) X p
    simp only [← e, π, span_mul_span, span_le, Set.singleton_mul, Set.image_subset_iff, span_pow]
    refine t.eventually_all.2 fun F f => ?_
    obtain ⟨r, c, G, rfl⟩ := mem_span_set'.1 (sp (e.le (subset_span f)).1)
    filter_upwards [eventually_all.2 fun j => ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one P.v_lt).mul_const (P.v (c j))).eventually_le_const (u := 1) (by simp)] with l k
    rw [Set.mem_preimage, Finset.mul_sum]
    refine sum_mem fun j _ => ?_
    convert (Submodule.span P.v.integer (S ^ n)).smul_mem ⟨P.p ^ l * c j, by simpa [Valuation.mem_integer_iff] using k j⟩ (subset_span (G j).2) using 1
    change _ = (P.p ^ l * c j : Qbar) • (G j).1; rw [mul_smul, Algebra.smul_def (_ ^ l : Qbar), map_pow, map_natCast]
  obtain ⟨l, a, b⟩ := ((key p sp).and (key one_pos (by simp [h.span, Θ]))).exists
  refine ⟨l, (eventually_ge_atTop c).mono fun n le F f => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  have : π l ^ (c + k) * integralSections₂ P x (c + k) ≤ .span _ S ^ (c + k) := by
    have one : π l ≤ 1 := span_le.2 (Set.singleton_subset_iff.2 (Submodule.mem_one.2 ⟨P.p ^ l, by simp⟩))
    have mul : integralSections₂ P x (c + k) ≤ integralSections₂ P x c * integralSections₂ P x 1 ^ k := mul k
    grw [mul, pow_add, pow_add, mul_mul_mul_comm, ← mul_pow, b, pow_one, pow_le_pow_right_of_le_one' one p, pow_one, a]
  rw [span_pow S] at this
  rw [Algebra.smul_def, map_pow, map_natCast, pow_mul]; exact this (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _) f)

variable {n : τ → ℕ} {s : ℝ} (pos : 0 < s) (t : Tendsto (fun i => (n i / τ.N i : ℝ)) τ.𝒰 (𝓝 s))
include pos t

omit h in
theorem _root_.SteinbergForms.Legs.Ordinary.tendsto_degree : Tendsto n τ.𝒰 atTop :=
  tendsto_natCast_atTop_iff.1 ((t.pos_mul_atTop pos (tendsto_natCast_atTop_iff.2 τ.tendsto_N)).congr' ((τ.tendsto_N.eventually_ne_atTop 0).mono fun i h => by simp [h]))

theorem exists_basis (v : Valuation Qbar NNReal) : ∃ b : x.polarised.Basis τ s, (∀ i u, b.sec i u ∈ S ^ n i) ∧
    (∀ i, S ^ n i ⊆ Submodule.span v.integer (.range (b.sec i))) ∧ ∀ᶠ i in τ.𝒰, b.dim i = x.dim (n i) := by
  have (i : τ) : ∃ (d : ℕ) (b : Fin d → _), (∀ u, b u ∈ S ^ n i) ∧ LinearIndependent Qbar b ∧ S ^ n i ⊆ Submodule.span v.integer (.range b) := by
    have f : (S ^ n i).Finite := by induction n i with | zero => simp | succ k f => exact f.mul h.finite
    obtain ⟨T, l, indep, sp⟩ := exists_adapted v f
    obtain ⟨d, b, rfl⟩ := (f.subset l).fin_embedding
    exact ⟨d, b, fun u => l ⟨u, rfl⟩, (linearIndepOn_id_range_iff b.injective).1 indep, sp⟩
  choose d b mem indep sp using this
  have large := tendsto_degree pos t
  have dim : ∀ᶠ i in τ.𝒰, d i = x.dim (n i) := by
    filter_upwards [large.eventually_gt_atTop 0, large.eventually h.eventually_span] with i p l
    have : .span Qbar (.range (b i)) = x.Θ (n i) := le_antisymm (span_le.2 (Set.range_subset_iff.2 fun u =>
      pow_induction (Q := fun n F => F ∈ x.Θ n) (fun F f => by simpa [Θ, h.span] using subset_span (R := Qbar) f)
        (fun _ _ _ f g => by rw [Θ, add_nsmul]; exact Torus.mul_mem_Θ f g) p _ (mem i u)))
      (l.trans (span_le.2 ((sp i).trans (span_subset_span ..))))
    rw [dim, ← Torus.vol_nsmul, ← Torus.finrank_Θ (x.ample.nsmul p).posDef (x.ample.nsmul p).even, ← Θ, ← this, finrank_span_eq_card (indep i), Fintype.card_fin]
  refine ⟨⟨d, (n · • x.H), b, (t.smul_const x.H).congr fun i => by module, ((t.pow _).mul_const _).congr' (dim.mono fun i e => ?_),
    ⟨(x.H, ·) '' S, s + 1, h.finite.image _, Set.forall_mem_image.2 fun F f => ⟨x.ample, h.span.le (subset_span f)⟩, ?_⟩, .of_forall indep⟩, mem, sp, dim⟩
  · simp [e, Problem.dim]; ring
  filter_upwards [t.eventually_le_const (lt_add_one s), τ.tendsto_N.eventually_gt_atTop 0] with i l p u
  obtain ⟨f, e⟩ := Set.mem_pow.1 (mem i u)
  exact ⟨List.ofFn fun j => (x.H, (f j).1), by simp, by simpa using (div_le_iff₀ (mod_cast p)).1 l, by simp [Function.comp_def], by simpa [Function.comp_def]⟩

theorem exists_coords (P : QPlace) : ∃ (b : x.polarised.Basis τ s) (l : ℕ), ∀ᶠ K in atTop, ∀ᶠ i in τ.𝒰, b.dim i = x.dim (n i) ∧ (∀ u, b.sec i u ∈ integralSections₂ P x (n i)) ∧
    ∀ F ∈ good P x K (n i), ∃ z : _ → Qbar, ∑ u, z u • b.sec i u = (P.p : Qbar) ^ (l * n i) • F ∧ ∀ u, z u ∈ fld K ∧ P.v (z u) ≤ 1 := by
  obtain ⟨b, mem, sp, dim⟩ := h.exists_basis pos t P.v
  obtain ⟨l, den⟩ := h.exists_denominator P
  refine ⟨b, l, h.eventually_good.mono fun K good => ?_⟩
  filter_upwards [dim, b.indep, (tendsto_degree pos t).eventually (den.and (eventually_gt_atTop 0))] with i dim indep ⟨den, p⟩
  have good (u) := good P _ p _ (mem i u)
  refine ⟨dim, (good · |>.1), fun F f => ?_⟩
  obtain ⟨z, e⟩ := (mem_span_range_iff_exists_fun _).1 (span_le.2 (sp i) (den F f.1))
  replace e : ∑ u, (z u).1 • b.sec i u = _ := e
  obtain ⟨y, k⟩ := (mem_span_range_iff_exists_fun _).1 (mem_span_subfield (fld K) (coeff (σ := ι)) (fun _ h => MvPowerSeries.ext h)
    ((mem_span_range_iff_exists_fun Qbar (v := (b.sec i · 0)) (x := (P.p : Qbar) ^ (l * n i) • F 0)).2 ⟨(z · |>.1), by simpa using congr($e 0)⟩)
    (Set.forall_mem_range.2 (good · |>.2)) fun d => (fld K).mul_mem (pow_mem (natCast_mem ..) _) (f.2 d))
  have : ∑ u, (y u).1 • b.sec i u = (P.p : Qbar) ^ (l * n i) • F := sub_eq_zero.1 (Torus.eq_zero_of_jet (a := 0)
    (sub_mem (sum_mem fun u _ => smul_mem _ _ (good u).1.1) (smul_mem _ _ f.1.1)) (by simpa [sub_eq_zero, Subfield.smul_def] using k))
  exact ⟨_, e, fun u => ⟨Fintype.linearIndependent_iffₛ.1 indep _ _ (this.trans e.symm) u ▸ (y u).2, (z u).2⟩⟩

end SteinbergForms.Legs.Problem.Generators

import Gln.GaussianModel.RationalPoints.Construction.Configurations.Bonds
import Gln.GaussianModel.RationalPoints.Construction.Configurations.RiemannRoch

noncomputable section
namespace GaussianFoundations.Points.Construction.WeightedConfiguration
open Finset Zeros.Spectrum MeasureTheory
open Rules (mass comass)
variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} {I : Type*} [DecidableEq I] {s t : Finset I} {F : I → Axis c} {x : I → Z → ℝ}

theorem integral_sq_conv {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b : ℝ} (h : MemLp (· - a) 2 μ) (k : MemLp (· - b) 2 ν)
    (z : ∫ σ, σ - a ∂μ = 0) : ∫ σ, (σ - (a + b)) ^ 2 ∂(μ ∗ ν) = (∫ σ, (σ - a) ^ 2 ∂μ) * ν.real .univ + μ.real .univ * ∫ σ, (σ - b) ^ 2 ∂ν := by
  have i := h.integrable_sq.comp_fst ν
  have j := ((h.integrable one_le_two).const_mul 2).mul_prod (k.integrable one_le_two)
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  simp only [add_sub_add_comm, add_sq]
  rw [integral_add (i.fun_add j) (k.integrable_sq.comp_snd μ), integral_add i j, integral_prod_mul (fun σ => 2 * (σ - a)) (· - b),
    integral_fun_fst fun σ => (σ - a) ^ 2, integral_fun_snd fun σ => (σ - b) ^ 2, integral_const_mul, z]
  simp [mul_comm]

theorem Apart.along_eq {S : Zeros.Spectrum Z} {g : WeightedConfiguration S I} (h : g.Apart s t) : g.along F (s ∪ t) x = g.along F s x ⊓ g.along F t x := by
  refine eq_of_forall_le_iff fun X => ?_
  simp +contextual [along, states, ambient, or_imp, forall_and, h.2, h.symm.2]; tauto

namespace Bond
variable [c.Spectral] [c.spectrum.Growth] (b : Bond c.spectrum) {m : Matching I} {V : Submodule ℝ c.spectrum.N} [FiniteDimensional ℝ V]

theorem slopesGe (f : Fits F s m.w x) (v : ∀ i ∈ s, c.spectrum.classOf (x i) ∈ V) :
    SlopesGe 0 ⊥ ((b.gas m).along F s x) (-∑ i ∈ s, comass (x i) - 2 * spread V * ∑ i ∈ s, ‖c.spectrum.classOf (x i)‖ ^ 2 / m.w i) ∧
    SlopesGe 0 ⊥ (ambient F s m.w x) (-∑ i ∈ s, comass (x i) - 2 * spread V * ∑ i ∈ s, ‖c.spectrum.classOf (x i)‖ ^ 2 / m.w i) := by
  have k (i) (a : i ∈ s) : c.spectrum.Margin (x i) (m.w i / 2) (2 * spread V * (‖c.spectrum.classOf (x i)‖ ^ 2 / m.w i)) :=
    (margin_spread (f.2 i a).1 (v i a) (half_pos (m.pos i))).mono le_rfl (le_of_eq (by ring))
  rw [mul_sum]
  exact ⟨slopesGe_along (b.spare m s) f k, slopesGe_ambient (fun _ => (b.spare m s).lt) f k⟩

theorem variance_le (k : m.Closed s) (f : Fits F s m.w x) (v : ∀ i ∈ s, c.spectrum.classOf (x i) ∈ V) :
    ∫ σ, (σ + ∑ i ∈ s, comass (x i) - (b.gas m).chern s (c.spectrum.classOf ∘ x)) ^ 2 ∂slopes ⊥ ((b.gas m).along F s x) ≤
      rk ((b.gas m).along F s x) * (2 * spread V ^ 2 * ∑ i ∈ s, m.size (c.spectrum.classOf ∘ x) i ^ 2) := by
  let a (t) := (b.gas m).chern t (c.spectrum.classOf ∘ x) - ∑ i ∈ t, comass (x i)
  let μ (t) := slopes ⊥ ((b.gas m).along F t x)
  let C (t : Finset I) := 2 * spread V * ∑ i ∈ t, ‖c.spectrum.classOf (x i)‖ ^ 2 / m.w i
  have q {t} (l : t ⊆ s) := isSubbundlePair_bot (subquotient_along_ambient (g := b.gas m) (f.subset l)).1
  have total {t} (l : t ⊆ s) : (μ t).real .univ = rk ((b.gas m).along F t x) := by simp [μ, slopes_univ (q l)]
  have each {t} (k : m.Closed t) (l : t ⊆ s) : MemLp (· - a t) 2 (μ t) ∧ ∫ σ, σ - a t ∂μ t = 0 ∧ ∀ᵐ σ ∂μ t, |σ - a t| ≤ C t := by
    have f := f.subset l; have r := rk_along (b.room m t) f; have p := b.rank_bondConfiguration_pos k
    have W := prod_pos (s := t) fun i _ => (F i).width_pos
    have pos := pos_of_mul_pos_right (r.symm ▸ p) W.le
    have e : ht ((b.gas m).along F t x) = -(a t * rk ((b.gas m).along F t x)) := mul_left_cancel₀ W.ne' <| by
      rw [ht_along (b.room m t) f, mul_neg, mul_left_comm, r]; simp only [a, chern_apply]; field_simp; ring
    have lo := (b.slopesGe f fun i n => v i (l n)).1; have hi := slopesLe_along (g := b.gas m) f
    have lo' := slopesGe_zero.1 lo _ Bdl.bot le_rfl bot_le; have hi' := slopesLe_zero.1 hi _ (q l).2 bot_le le_rfl
    rw [e, ht_bot, rk_bot, sub_zero, zero_sub, neg_neg, mul_le_mul_iff_left₀ pos] at lo' hi'
    have bound : ∀ᵐ σ ∂μ t, |σ - a t| ≤ C t := by
      filter_upwards [(slopesGe_iff_ae (q l)).1 lo, (slopesLe_iff_ae (q l)).1 hi] with σ _ _ using abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨.of_bound (by fun_prop) _ bound, ?_, bound⟩
    rw [integral_sub (integrable_slopes (q l)) (integrable_const _), integral_slopes (q l), integral_const, total l, e]; simp [mul_comm]
  suffices ∀ t, m.Closed t → t ⊆ s → ∫ σ, (σ - a t) ^ 2 ∂μ t ≤ rk ((b.gas m).along F t x) * (2 * spread V ^ 2 * ∑ i ∈ t, m.size (c.spectrum.classOf ∘ x) i ^ 2) by
    simpa only [a, sub_sub_eq_add_sub] using this s k le_rfl
  intro t k
  induction k using Matching.Closed.induction with
  | empty => exact fun l => (integral_eq_zero_of_ae ((each (t := ∅) nofun l).2.2.mono (by simp [C]))).trans_le (by simp)
  | union i t k _ d ih =>
    rw [union_subset_iff]; rintro ⟨l, l'⟩
    have h := b.apart (m.closed_pair i) d
    obtain ⟨int, zero, bound⟩ := each (m.closed_pair i) l
    have ind : Indep ((b.gas m).along F {i, m.p i} x) ((b.gas m).along F t x) := On.indep_compl (S := ⋃ j ∈ ({i, m.p i} : Finset I), (F j).sites)
      (on_along _ fun j n => Set.subset_iUnion₂_of_subset j n le_rfl) (on_along _ fun j n => Disjoint.subset_compl_left <|
        Set.disjoint_iUnion₂_left.2 fun k a => f.1 k (l a) j (l' n) (disjoint_iff_ne.1 d k a j n))
    have e : a ({i, m.p i} ∪ t) = a {i, m.p i} + a t := by
      simp only [a, h.chern_eq (b.rank_bondConfiguration_pos (m.closed_pair i)).ne' (b.rank_bondConfiguration_pos k).ne', sum_union d, Form.add_apply]; ring
    have one := integral_mono_ae int.integrable_sq (integrable_const (C {i, m.p i} ^ 2)) (bound.mono fun σ l => sq_le_sq.2 (l.trans (le_abs_self _)))
    have small : C {i, m.p i} ^ 2 ≤ 2 * spread V ^ 2 * ∑ j ∈ {i, m.p i}, m.size (c.spectrum.classOf ∘ x) j ^ 2 := by
      rcases eq_or_ne (m.p i) i with n | n
      · exact (le_add_of_nonneg_left (sq_nonneg (C {i, m.p i}))).trans_eq (by simp [C, n, Matching.size]; ring)
      · exact le_of_eq (by simp [C, sum_pair n.symm, Matching.size, m.invol, m.one, n, n.symm]; ring)
    rw [show μ _ = μ {i, m.p i} ∗ μ t from (congrArg _ h.along_eq).trans (adds_sub_sub (q l).2 (q l').2 ind).slopes_eq, e,
      integral_sq_conv int (each k l').1 zero, h.along_eq, ind.rk_inf, sum_union d, ← total l]
    grw [one, ih l', ← total l', integral_const, small]
    exact le_of_eq (by simp only [smul_eq_mul]; ring)

end Bond
end GaussianFoundations.Points.Construction.WeightedConfiguration

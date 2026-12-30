import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.SaturatedQuotient
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Signs.ToriFactor

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Curves Filter

variable [Datum] [TatePeriod] {K : Lin} [Tensor K] [ValuedField K] {I V : Type} [Fintype I] [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] [Nonsingular K V]
  {φ : (weights I).S →+* Module.End (UnitBallSubring₆ K) V} {A B : Pieces φ} {n : ℕ}

variable (I) in
def ampleWeight : (weights I).nef := ⟨(⟨_, tame_of_mem_powers (line_mem_powers _)⟩, 1), nef_line _, zero_le_one⟩

theorem ampleWeight_fst (k : ℕ) : (k • ampleWeight I).1.1.1 = k • (polar I (I × Fin 2)).line _ := rfl

theorem exists_ampleWeight (μ : (weights I).nef) : ∃ N > 0, ∃ ν δ, (N • ampleWeight I : (weights I).nef).1 - (μ + ν).1 = (weights I).wt δ := by
  obtain ⟨π, g, n⟩ := Line.Tame.exists_nef (-μ.1.1).2
  have ⟨_, d, e⟩ := g
  obtain ⟨m, o, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop (μ.1.2 i))).exists
  have v (γ z) : (d • (polar I (I × Fin 2)).line _ - π).factor γ z = 1 := by
    rw [Line.factor_sub, div_eq_one_iff_eq (π.ne_zero γ z), Line.factor_nsmul, e]; rfl
  refine ⟨d + m, by omega, ⟨(⟨π, tame_of_mem_powers g⟩ + -μ.1.1 + m • (ampleWeight I).1.1, fun i => d + m - μ.1.2 i), n.add ((nef_line _).nsmul m),
    fun i => by have := l i; dsimp; omega⟩, ⟨_, Line.isVertical v⟩, Prod.ext (Subtype.ext (.trans ?_ (Line.vert_log v).symm)) (funext fun i => ?_)⟩
  · change (d + m) • (polar I (I × Fin 2)).line _ - (μ.1.1.1 + (π + -μ.1.1.1 + m • (polar I (I × Fin 2)).line _)) = _; rw [add_nsmul]; abel
  · change (d + m) • (1 : ℤ) - (μ.1.2 i + (d + m - μ.1.2 i)) = 0; simp

namespace Pieces

variable (A) in
def generic (a : (weights I).nef) : ℝ := rlen (A.obj a) (deep 1 (A.obj a))

theorem Lattices.rlen_sink_eq_mul_generic (h : A.Lattices) (m : ℕ) (a) : rlen (A.obj a) (A.obj (uniformizerPowWeight I m + a)) = m * A.generic a := by
  rw [← h.deep, generic, (h.isLat a).rlen_deep_eq_mul_rdim m.cast_nonneg, (h.isLat a).rlen_deep_eq_mul_rdim zero_le_one, one_mul]

theorem Lattices.generic_eq (h : A.Lattices) {a b : (weights I).nef} {δ} (w : b - a = (weights I).wt δ) : A.generic b = A.generic a := by
  have z (a : (weights I).nef) : a.1 - (uniformizerPowWeight I 1 + a).1 = (weights I).wt (constant I (1 : ℕ)) := (sub_add_cancel_right ..).trans (neg_neg _)
  simpa only [start_quot (constant_nonneg 1) (z _), h.rlen_sink_eq_mul_generic, Nat.cast_one, one_mul] using h.size_vertical (.start _ _) w

theorem Saturates.hasDim (h : A.Saturates B) (x : A.Lattices) (y : B.Lattices) {C : ℝ}
    (g : ∀ᶠ k : ℕ in atTop, A.generic (k • ampleWeight I) - B.generic (k • ampleWeight I) ≤ C * k ^ n) : (A.modulo B).HasDim n := by
  have good (m) := h.modulo.good (constant_nonneg m) (zero_sub_negConstWeight m)
  have eq (m : ℕ) (c) : ((A.modulo B).quot (uniformizerPowWeight I m) 0).hilbert c = m * (A.generic c - B.generic c) := by
    have e := h.length_add (constant_nonneg m) (zero_sub_negConstWeight m) c
    have f := ENNReal.add_ne_top.1 (e.trans_ne ((x.near (constant_nonneg m) (zero_sub_negConstWeight m)).finite c))
    rw [zero_add] at e f
    rw [mul_sub, ← x.rlen_sink_eq_mul_generic, ← y.rlen_sink_eq_mul_generic, rlen, ← e, ENNReal.toReal_add f.1 f.2]; exact (add_sub_cancel_right ..).symm
  intro a b δ p w c μ _
  obtain ⟨⟨m, l⟩, ⟨N, -, ν, ε, e⟩, N', o, ν', ε', e'⟩ := And.intro δ.2.exists_le (And.intro (exists_ampleWeight (b + c)) (exists_ampleWeight μ))
  refine ⟨m * (|C| * (N + N') ^ n), Eventually.frequently ?_⟩
  filter_upwards [(tendsto_atTop_mono (g := (N + · * N')) (fun _ => by dsimp; nlinarith) tendsto_id).eventually g, eventually_ge_atTop 1] with k g k₁
  have v : ((N + k * N') • ampleWeight I).1 - (b + (c + k • μ) + (ν + k • ν')).1 = (weights I).wt (ε + k • ε') := by
    rw [map_add, map_nsmul, ← e, ← e']; simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul]; module
  have up := (good m).difference_nonneg (b + (c + k • μ)) fun _ : Fin 1 => ν + k • ν'
  rw [show (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} by decide, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty, add_zero,
    eq _ (_ + (ν + _)), ← x.generic_eq v, ← y.generic_eq v] at up
  refine le_trans ?_ ((ENNReal.ofReal_toReal ((good m).finite (b + (c + k • μ)))).ge.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [length_modulo p w, length_modulo (constant_nonneg m) (zero_sub_negConstWeight m), zero_add]
    refine relLength_mono le_rfl (sup_le_sup_right (A.mono (δ := constant I m - δ) (sub_nonneg.2 fun g z => le_of_abs_le (l g z)) ?_) _)
    rw [map_sub, ← w, ← zero_sub_negConstWeight]; simp only [AddSubmonoid.coe_add, AddSubmonoid.coe_zero]; abel
  · have : C * (N + k * N' : ℕ) ^ n ≤ |C| * (N + N') ^ n * k ^ n := by
      grw [mul_assoc, ← mul_pow, le_abs_self C]; gcongr; norm_cast; nlinarith
    grw [mul_assoc, ← this, ← g]
    simpa [NefGradedModule.hilbert] using up

end SteinbergRankThree.Bundles.Pieces

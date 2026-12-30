import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Bezout
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Main

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal
open Fibre

variable {F : Lin} [Tensor F] [Complete F] [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} {v : S.Var} [v.Pointed]

theorem dense_finite_top (top : v.field = ⊤) : Dense {A : F.Sub Unit | v.variety.Finite (sys ⊤ A)} := by
  have proper (A : F.Sub Unit) (p : 0 < exc ⊤ A) : A ∈ closure {A | v.variety.Finite (sys ⊤ A)} := Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨A', -, d, fin⟩ := v.tower.exists_finite (A := A) (show v.field A from top ▸ trivial) (lt_min e p)
    rw [lt_min_iff] at d
    exact ⟨A', fin ⊤ v.const.top (by linarith [excess_triangle₄ ⊤ A' A, excess_le_dist₂ A' A, dist_comm A A', d.2]), d.1⟩
  intro A
  obtain p | p := (exc_nonneg ⊤ A).lt_or_eq
  · exact proper A p
  rw [top_unique (excess_eq_zero₂.1 p.symm), ← closure_closure, Metric.mem_closure_iff]; intro ε e
  obtain ⟨η, p, l⟩ := exists_between (lt_min e one_pos)
  rw [lt_min_iff] at l
  obtain ⟨C, -, -, -, r⟩ := (rich_top (Ω := F)).exists_between (N' := (⊥ : F.Sub Unit)) (N := ⊤) (t := 1 - η) trivial trivial le_top
    (by simpa using l.2.le) (by simpa using p.le)
  have : exc ⊤ C = η := by simp [excess_of_ge₂, r]
  exact ⟨C, proper C (this ▸ p), by simpa [dist_eq_excess_add_excess, this, excess_eq_zero₂.2 le_top] using l.1⟩

theorem Multiplicity.hasCells (M : Multiplicity v.variety) (top : v.field = ⊤) : M.HasCells where
  dense := dense_finite_top top
  cell s η p := by
    have near : ∀ᶠ u in 𝓝 (1 : G), ∀ A ∈ s, exc A (v.act u A) ≤ η / 3 := s.eventually_all.2 fun A _ =>
      have a : v.field A := top ▸ trivial
      ((continuous_excess₃ (continuous_const (y := A)) (v.act.continuous a)).tendsto' 1 0 (by simp [v.act.one_apply a])).eventually_le_const (by positivity)
    obtain ⟨ψ, ne, sub⟩ := (thin_ne_zero.and (thin_support (inter_mem near (interior_mem_nhds.2 S.nhd_mem)))).exists
    rw [Set.subset_inter_iff] at sub
    have pos := Divisor.area_pos.2 ne
    obtain ⟨Γ, vΓ, van, C, c, loc⟩ := Cell.exists_local v top (subset_interior_iff_mem_nhdsSet.1 sub.2) s.finite_toSet.isCompact (δ := η / 3) (by positivity)
    obtain ⟨Δ, vΔ, -, -, fills⟩ := Cell.exists_fills v top (sub.2.trans interior_subset) one_half_pos
    have vl : (Γ.inf (.smul 1 Δ)).Valid v.variety.toPolarised := ⟨vΓ, vΔ⟩
    have t : 0 < (η / (3 * C)).toNNReal := by positivity
    refine ⟨_, _, ?_, by exact vl, (fills M one_pos vΓ (by simpa using van)).scale vl t, fun B y w A m => ?_⟩
    · norm_num; positivity
    refine (mul_le_mul_right (inf_le_left (a := Γ.order y w)) _).trans (ENNReal.mul_le_of_forall_lt fun a x b l => ?_)
    obtain rfl | n := eq_or_ne b 0
    · simp
    have q : 0 < b.toReal / C := div_pos (ENNReal.toReal_pos n l.ne_top) c
    obtain ⟨u, mem, h⟩ := loc y w _ q (by rw [mul_div_cancel₀ _ c.ne', ENNReal.ofReal_toReal l.ne_top]; exact l.le)
    have e := (reducedExcess_le_excess _ _ q).trans (((w.j.toPoint.comp y.x).excess_spec_le ..).trans (sub.1 mem A m))
    have := (excMod_triangle (w.j (y.x A)) _ _ q).trans (add_le_add e (h A m))
    grw [x, ← Arc.le_ord q, this]
    nth_rw 1 [← ENNReal.ofReal_toReal l.ne_top]
    rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end SteinbergRankThree.Gauss

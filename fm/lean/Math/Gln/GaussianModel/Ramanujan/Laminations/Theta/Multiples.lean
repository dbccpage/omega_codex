import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HilbertPolynomial
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties

namespace RamanujanBound.Variety

open Filter Topology Module

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {a : X.G}

theorem Polarises.tendsto_finrank_div (h : X.Polarises a) (V : X.Mod) [Module.Finite X.A V] {d : ℕ} (l : ∀ x ∈ X.supp V, x.dim < d) (g : X.G) :
    Tendsto (fun n : ℕ => (finrank k (V.deg (g + n • a)) : ℝ) / n ^ d) atTop (𝓝 0) := by
  obtain rfl | pos := d.eq_zero_or_pos
  · refine tendsto_const_nhds.congr' ((h.eventually_eq_bot V ?_ g).mono fun n e => by beta_reduce; rw [e]; simp)
    exact V.null_iff.2 (Set.eq_empty_of_forall_notMem fun x m => by simpa using l x m)
  obtain ⟨P, le, e⟩ := (Coherent.of_finite (M := V)).exists_polynomial (r := d - 1) (fun x m => Nat.le_sub_one_of_lt (l x m)) g a
  refine (((P.map (algebraMap ℚ ℝ)).div_tendsto_atTop_zero_of_degree_lt (.X ^ d) (Polynomial.degree_lt_degree (by simp; omega))).comp
    tendsto_natCast_atTop_atTop).congr' ((h.eventually_good V g).mono fun n G => ?_)
  have := congrArg (algebraMap ℚ ℝ) (e n)
  rw [natCast_zsmul, G.euler] at this
  rw [Function.comp_apply, Polynomial.eval_natCast_map]
  simpa using congrArg (· / (n : ℝ) ^ d) this.symm

theorem Polarises.exists_complement [X.Integral] (h : X.Polarises a) {t : X.Form} (ht : t.val ∉ X.torsion X.A) :
    ∃ W : ℕ → Submodule k X.A, Tendsto (fun n : ℕ => (finrank k (W n) : ℝ) / n ^ X.dim) atTop (𝓝 0) ∧
      ∀ n, W n ≤ X.deg (n • a) ∧ ∀ x ∈ X.deg (n • a), ∃ y ∈ X.deg (n • a - t.deg), t.val * y - x ∈ W n := by
  let V := X.O.quot (Ideal.span {t.val})
  have (g : X.G) : ∃ W : Submodule k X.A, finrank k W ≤ finrank k (V.deg g) ∧ W ≤ X.deg g ∧ ∀ x ∈ X.deg g, ∃ y ∈ X.deg (g - t.deg), t.val * y - x ∈ W := by
    obtain ⟨s, e⟩ := LinearMap.exists_rightInverse_of_surjective _
      (LinearMap.range_eq_top.2 (((Ideal.span {t.val}).mkQ.restrictScalars k).submoduleMap_surjective (X.deg g)))
    refine ⟨((X.deg g).subtype ∘ₗ s).range, LinearMap.finrank_range_le _, by rintro _ ⟨v, rfl⟩; exact (s v).2, fun x m => ?_⟩
    obtain ⟨y, c⟩ := Ideal.mem_span_singleton.1 ((Submodule.Quotient.eq _).1 congr(($e ⟨_, x, m, rfl⟩).1))
    refine ⟨_, neg_mem (X.O.proj_mem _ y), -⟨_, x, m, rfl⟩, ?_⟩
    have d : t.val * y ∈ X.deg g := c ▸ sub_mem (s _).2 m
    rw [mul_neg, ← smul_eq_mul, ← X.O.proj_smul t.mem, smul_eq_mul, X.O.proj_of_mem d, ← c]
    refine (map_neg ..).trans ?_
    simp
  choose W le H using fun n : ℕ => this (n • a)
  refine ⟨W, squeeze_zero (fun _ => by positivity) (fun n => ?_) (h.tendsto_finrank_div V (d := X.dim) (fun x m => Point.dim_lt_of_ne ?_) 0), H⟩
  · rw [zero_add]; gcongr; exact le n
  · rintro rfl
    exact ht (X.generic_ideal ▸ Module.annihilator_le_of_mem_support m (Ideal.annihilator_quotient.ge (Ideal.mem_span_singleton_self _)))

end RamanujanBound.Variety

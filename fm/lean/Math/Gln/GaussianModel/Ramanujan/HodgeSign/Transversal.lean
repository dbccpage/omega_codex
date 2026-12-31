import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.Defs
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.Codimension

namespace RamanujanBound.Sign

open Function Variety Smoothness

variable {k : Type} [Field k] {X : Variety k} {ι : Type} [Fintype ι] {y : X.Point}

variable (y) in
noncomputable def differential : X.A →+ Derivation k X.A y.ideal.ResidueField → y.ideal.ResidueField := .mk' (fun a D => D a) fun _ _ => by ext; simp

theorem independent_iff {t : ι → X.A} : Independent k y.ideal t ↔ LinearIndependent y.ideal.ResidueField (differential y ∘ t) := by
  rw [← LinearIndependent.iff_fractionRing (X.A ⧸ y.ideal), Fintype.linearIndependent_iff, (Ideal.Quotient.mk_surjective.comp_left (α := ι)).forall]
  simp only [comp_apply, Ideal.Quotient.eq_zero_iff_mem, funext_iff, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Independent,
    ← algebraMap_smul (R := X.A) (X.A ⧸ y.ideal)]
  rfl

theorem independent_sigma [Subsingleton ι] {c : ι → ℕ} {t : ∀ i, Fin (c i) → X.A} (h : ∀ i, Independent k y.ideal (t i)) :
    Independent k y.ideal (Sigma.uncurry t) := fun a e ⟨i, j⟩ =>
  h i (fun j => a ⟨i, j⟩) (fun D => by rw [← e D, Fintype.sum_sigma, Fintype.sum_subsingleton _ i]; rfl) j

variable [X.Projective] [X.Integral]

theorem exists_equations {z : X.Point} (le : z ≤ y) (smooth : Algebra.IsSmoothAt k y.ideal) (cut : (X.cut z.ideal).SmoothAlong ⊥) :
    ∃ t : Fin (X.dim - z.dim) → X.A, Independent k y.ideal t ∧ (∀ i, t i ∈ z.ideal) ∧ ∀ a ∈ z.ideal, ∃ b ∉ y.ideal, b * a ∈ Ideal.span (.range t) := by
  obtain ⟨c, u, ind, eqn⟩ := cut.exists_independent le smooth
  obtain rfl : c = X.dim - z.dim := by simpa only [Point.height_eq, Nat.cast_inj, List.length_ofFn] using eqn.length_eq_height le
  refine ⟨_, ind, fun i => eqn.mem _ (by simp), ?_⟩
  rw [show Ideal.span (.range fun i => (u i).val) = .ofList ((List.ofFn u).map Form.val) from congrArg Ideal.span (by ext; simp)]
  exact eqn.span

theorem independent_of_span (smooth : Algebra.IsSmoothAt k y.ideal) (cut : (X.cut y.ideal).SmoothAlong ⊥) {t : ι → X.A} (mem : ∀ i, t i ∈ y.ideal)
    (card : Fintype.card ι ≤ X.dim - y.dim) (span : ∀ a ∈ y.ideal, ∃ b ∉ y.ideal, b * a ∈ Ideal.span (.range t)) : Independent k y.ideal t := by
  obtain ⟨u, ind, zero, -⟩ := exists_equations le_rfl smooth cut
  have mul (b) {a} (m : a ∈ y.ideal) : differential y (b * a) = algebraMap _ y.ideal.ResidueField b • differential y a := by
    ext; simp [differential, Algebra.smul_def, m]
  rw [independent_iff, linearIndependent_iff_card_le_finrank_span] at ind ⊢
  have := FiniteDimensional.span_of_finite y.ideal.ResidueField (Set.finite_range (differential y ∘ t))
  refine card.trans (le_trans (by simp) (ind.trans (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)))))
  have m := zero i
  obtain ⟨b, n, h⟩ := span _ m
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  refine (Submodule.smul_mem_iff _ (mt Ideal.algebraMap_residueField_eq_zero.1 n)).1 ?_
  rw [comp_apply, ← mul b m, ← e, map_sum]
  exact sum_mem fun j _ => mul _ (mem j) ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem crossing_of_transversal {z : ι → X.Point} (along : ∀ i, X.SmoothAlong (z i).ideal) (smooth : ∀ i, (X.cut (z i).ideal).SmoothAlong ⊥)
    (h : ∀ y, IsMax y → ∀ i j, i ≠ j → z i ≤ y → z j ≤ y → (∀ l, z l ≤ y → l = i ∨ l = j) ∧ (z i).dim + (z j).dim = X.dim ∧
      (X.cut y.ideal).SmoothAlong ⊥ ∧ ∀ a ∈ y.ideal, ∃ b ∉ y.ideal, b * a ∈ (z i).ideal ⊔ (z j).ideal) : Crossing z := fun y max => by
  classical
  choose t ind mem span using fun i : {i // z i ≤ y} => exists_equations i.2 (along i y i.2) (smooth i)
  replace span (i) (l : z i ≤ y) (a) (m : a ∈ (z i).ideal) :
      ∃ b ∉ y.ideal, b * a ∈ Ideal.span (Sigma.uncurry t '' ((fun j : Σ i : {i // z i ≤ y}, Fin (X.dim - (z i).dim) => j.1.1) ⁻¹' {i})) := by
    obtain ⟨b, n, m⟩ := span ⟨i, l⟩ a m
    refine ⟨b, n, Ideal.span_mono ?_ m⟩
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨⟨i, l⟩, j⟩, rfl, rfl⟩
  refine ⟨Σ i : {i // z i ≤ y}, Fin (X.dim - (z i).dim), inferInstance, fun j => j.1.1, Sigma.uncurry t, ?_, fun j => ⟨j.1.2, mem j.1 j.2⟩, span⟩
  obtain _ | ⟨i, j, ne⟩ := subsingleton_or_nontrivial {i // z i ≤ y}
  · exact independent_sigma ind
  obtain ⟨two, dim, cut, sup⟩ := h y max i j (Subtype.coe_ne_coe.2 ne) i.2 j.2
  refine independent_of_span (along i y i.2) cut (fun j => Point.le_def.1 j.1.2 (mem j.1 j.2)) ?_ fun a m => ?_
  · rw [Fintype.card_sigma, Fintype.sum_eq_add i j ne fun l n => ((two l l.2).elim (n.1 ∘ Subtype.ext) (n.2 ∘ Subtype.ext)).elim]
    simp only [Fintype.card_fin, Point.dim_eq_zero.2 max]; omega
  · obtain ⟨b, n, m⟩ := sup a m
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 m
    obtain ⟨b₁, n₁, m₁⟩ := span i i.2 u hu
    obtain ⟨b₂, n₂, m₂⟩ := span j j.2 v hv
    refine ⟨b₁ * b₂ * b, y.isPrime.mul_notMem (y.isPrime.mul_notMem n₁ n₂) n, ?_⟩
    convert add_mem (Ideal.mul_mem_left _ b₂ (Ideal.span_mono (Set.image_subset_range ..) m₁))
      (Ideal.mul_mem_left _ b₁ (Ideal.span_mono (Set.image_subset_range ..) m₂)) using 1
    linear_combination -(b₁ * b₂) * e

end RamanujanBound.Sign

import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.Defs

namespace SteinbergRankThree.Descent.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter Topology RankTwoForms.Nagata

variable {G : HaarGroup} {B : Base G} {K : RankTwoForms.Ground} (σ : Same B.V K)

class Agrees : Prop where
  rational {u} (t : Tendsto u 𝒩 atTop) {X} : (family B.V t).Over X → ((fam K u).Rational fun n => image σ (X n)) → (family B.V t).Rational X
  hull {u} (t : Tendsto u 𝒩 atTop) {X Λ} : (family B.V t).Over X → 0 ≤ Λ →
    (family B.V t).hull X (2 * Λ) = 2 * (fam K u).hull (fun n => image σ (X n)) Λ

variable {u : ℕ → ℕ} (t : Tendsto u (hyperfilter ℕ) atTop) {X : ℕ → Sys B.Ω} {Λ C : ℝ}

theorem rational_image (x : ∀ᶠ n in 𝒩, B.V.Width (X n) (C * (family B.V t).unit n)) : (fam K u).Rational fun n => image σ (X n) := by
  obtain ⟨D, norm⟩ := B.V.exists_norm_cls_le
  obtain ⟨L, l, bound⟩ := σ.cl.toContinuousLinearMap.bound
  have f := x.mono fun n x => (σ.fixed (B.V.width_over x)).2 (.of_width x)
  refine (Varieties.Over.rational_of_terms (𝓕 := fam K u) (a := fun _ => L * D * C) (f.mono fun _ f => f.isOver) f fun i c lt => ?_).1
  filter_upwards [x, f] with n x f
  refine (f.cls_fst i).ge.trans ((Real.le_norm_self _).trans ((norm_le_pi_norm _ i).trans ((norm_fst_le _).trans ?_)))
  rw [← σ.cl_cls (.of_width x)]
  refine (bound _).trans ?_
  have := ((fam K u).unit_pos n).le
  grw [norm _ _ x, ← lt.le]
  simp [mul_assoc]

variable [Agrees σ]

theorem rational_of_image (x : (family B.V t).Over X) (r : (fam K u).Rational fun n => image σ (X n)) : (family B.V t).Rational X :=
  Agrees.rational t x r

theorem hull_eq (x : (family B.V t).Over X) (l : 0 ≤ Λ) : (family B.V t).hull X (2 * Λ) = 2 * (fam K u).hull (fun n => image σ (X n)) Λ :=
  Agrees.hull t x l

end SteinbergRankThree.Descent.Pads

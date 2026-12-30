import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.SystemSequences
import Gln.GaussianModel.RankTwo.TameSystems.Limit.ClassConvergence

noncomputable section
namespace RankTwoForms.Descent.Volumes
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Varieties
open scoped RealInnerProductSpace
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Quadrics S f}
  {X Y X' Y' : ℕ → Sys (Fun K)} {a : ℕ → ℝ} {p : ℕ → ℝ × ℝ} {s : ℝ × ℝ} {U U' : Set Lattices.Lat}

theorem IsTyped.tendsto_inner (x : IsTyped Q s a p X U) (y : IsTyped Q s a p Y Uᶜ) (x' : IsTyped Q s a p X' U') (y' : IsTyped Q s a p Y' U'ᶜ) :
    letI m := (MeasureTheory.volume (α := Lattices.Lat)).real
    Tendsto (fun n => ⟪((S.surf.map f).cls (X n)).2, ((S.surf.map f).cls (X' n)).2⟫) (hyperfilter ℕ) (𝓝 (s.1 * s.2 * (m (U ∩ U') - m U * m U'))) := by
  set c := fun x => (x ∈ U, x ∈ U')
  have m (i) : MeasurableSet (c ⁻¹' {i}) := (x.measurable.mem.prodMk x'.measurable.mem) (.singleton i)
  have ⟨h, k⟩ := And.intro (x.sided m {i | i.1} rfl) (y.sided m {i | i.1}ᶜ rfl)
  have ⟨h', k'⟩ := And.intro (x'.sided m {i | i.2} rfl) (y'.sided m {i | i.2}ᶜ rfl)
  have v₁ := h.vol_eq (u := 3 * s.1) (v := 3 * s.2) k (by simp only [Set.indicator_compl, Pi.sub_apply, Pi.one_apply]; grind) (by simp [cls_mul h.rational k.rational, x.degree_add y])
  have v₂ := h'.vol_eq (u := 3 * s.1) (v := 3 * s.2) k' (by simp only [Set.indicator_compl, Pi.sub_apply, Pi.one_apply]; grind) (by simp [cls_mul h'.rational k'.rational, x'.degree_add y'])
  have v₃ := (h.mul h').vol_eq (u := 3 * s.1 + 3 * s.1) (v := 3 * s.2 + 3 * s.2) (k.mul k') (by simp only [Set.indicator_compl, Pi.sub_apply, Pi.add_apply, Pi.one_apply]; grind) (by
    rw [mul_mul_mul_comm X, cls_mul (h.mul k).rational (h'.mul k').rational]
    simp [cls_mul h.rational k.rational, cls_mul h'.rational k'.rational, x.degree_add y, x'.degree_add y'])
  have mean (μ : Prop × Prop → ℝ) : mean Q c μ = μ (False, False) + (μ (True, False) - μ (False, False)) * (Q.above U).mass + (μ (False, True) - μ (False, False)) * (Q.above U').mass +
      (μ (True, True) - μ (True, False) - μ (False, True) + μ (False, False)) * (Q.above (U ∩ U')).mass := by
    nth_rw 1 [← mean_const (Q := Q) (c := c) (μ (False, False))]
    simp only [mean_eq, Weight.mass_restrict, Weight.prob, ← Q.w.const_mul, ← Q.w.map_add]
    congr with z
    by_cases u : Q.plane z ∈ U <;> by_cases v : Q.plane z ∈ U' <;> simp [c, u, v]
    ring
  rw [cls_mul h.rational h'.rational] at v₃
  simp only [mean, Q.mass_above x.measurable, Q.mass_above x'.measurable, Q.mass_above (x.measurable.inter x'.measurable), vol_eq_dot] at v₁ v₂ v₃
  convert ((((x.degrees 0).2.mul (x'.degrees 1).2).add ((x.degrees 1).2.mul (x'.degrees 0).2)).sub (x.converges.tendsto_dot x'.converges)).div_const 2 using 2 with n
  · erw [dot_apply, ← Surf.dot_cls (S := S.surf.map f) (X n) (X' n)]
    simp [Surf.dot, Surf.cls]
  · simp [dot_comm ((family S f).cls X')] at v₁ v₂ v₃
    simp only [(x.degrees _).1, (x'.degrees _).1, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

end RankTwoForms.Descent.Volumes

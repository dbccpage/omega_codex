import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.CellTests

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main.Choices.Frame
open Products.Lat (Dir)
variable {G : Given} {C : Choices G} {Q : Fin 2 → C.T.P → ℝ} {H : (Summit.convex C.Top).Convex} (F : C.Frame Q H) {W : Products.Lat.Stage F.frame} (S : Products.Generic.Site W) {n : F.ι}
  {α β : ℕ} {x y : ℝ} (fast : (β + 1) * x = S.L.f * (legUnit * F.N' n)) (slow : (α + 1) * y = legUnit * ⌈Real.exp (F.L n / 9)⌉₊ * F.N n)
include fast slow

theorem legs_eq {u v : Deg H} (p : u.1 = x • C.fast ∘ C.place 0) (q : v.1 = y • C.slow ∘ C.place 0) :
    (β + 1) • u = F.frame.deg (S.L.up 1) n ∧ (α + 1) • v = F.frame.deg (Dir.slow.by 1) n := by
  constructor <;> refine Subtype.ext ?_ <;> simp only [Products.Lat.Leg.up, Products.Lat.Frame.deg_by, Products.Lat.Frame.dir, Submodule.coe_smul_of_tower, F.fast, F.slow, p, q] <;>
    match_scalars
  exacts [by linear_combination fast, by linear_combination slow]

theorem meanTest_eq [C.HasGrids] (a : Fin 2 → signs) (k) {w : Prime.Weight C.Λ} {ρ : C(w.zone.Space, ℝ)} {ψ : ℝ → ℝ} {r l c : ℝ} (cutoff : ∀ v, ψ (GaussianFoundations.Flow.pos _ (w.graph v)) = r * ρ v)
    (factor : l⁻¹ * r = c * F.N n ^ (C.factorParameters a k).lines.length) (μ) [MeasureTheory.IsFiniteMeasure μ] (j) (o : Deg H) (χ) :
    ((c * (W.unit n / ((α + 1) * (β + 1))) * (F.area S n * F.N n ^ (C.factorParameters a k).lines.length)) • (C.meanTest a k H w ρ μ j ∘ₗ Products.Rough.shift o)) χ =
      Grand.fdeg G.n * x * y * ∫ v, (letI z := (C.tower.towerLevels.C j).q (w.graph v); l⁻¹ * ψ (GaussianFoundations.Flow.pos _ z) * C.density a k j H (Products.Rough.shift o χ) z) ∂μ := by
  have pos (v) : ψ (GaussianFoundations.Flow.pos _ ((C.tower.towerLevels.C j).q (w.graph v))) = r * ρ v := (congrArg ψ ((C.tower.towerLevels.C j).onto.3 _)).trans (cutoff v)
  have area : c * (W.unit n / ((α + 1) * (β + 1))) * (F.area S n * F.N n ^ (C.factorParameters a k).lines.length) = Grand.fdeg G.n * x * y * (l⁻¹ * r) := by
    have := W.pos n; rw [factor, Frame.area, ← fast, ← slow]; field_simp
  rw [area]; simp only [pos, mul_assoc, MeasureTheory.integral_const_mul]
  exact (mul_assoc ..).trans (congrArg _ ((mul_assoc ..).trans (congrArg _ ((mul_assoc ..).trans (congrArg _ (mul_assoc ..))))))

end FormsAsCovers.Summit.Main.Choices.Frame

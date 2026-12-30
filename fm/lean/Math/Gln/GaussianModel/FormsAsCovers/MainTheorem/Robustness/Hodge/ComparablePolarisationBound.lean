import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DeepSheafTests

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Grand.GradedComplexes FormsAsCovers.Language Transport Filter Topology Ranks

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] {A : Rich 𝔸} {g h q Ω W : G} {θ a b Δ : ℝ} {E X : 𝔸.Mod R} {κ : Kind 𝒜} {t : 𝔸.Mod R → ℝ}

theorem Like.has (l : Like A h q X E) (n : h ∈ A.nef) (s : κ.Small A q) (e : κ.Has h E) : κ.Has h X where
  thick := by
    obtain ⟨c, u⟩ := l.under
    refine squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun θ m =>
      le_of_add_le_of_nonneg_left (u.thin m.1.le m.2.le (.refl (A.nef.smul_mem m.1.le n)) κ.U) (mul_nonneg m.1.le (size_nonneg ..))) ?_
    simpa using (e.thick.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size h E))).const_mul c
  kill y m := ObjectProperty.hom_ext _ (kills_id.1 (l.kills (s.kill y m) (kills_id.2 (congrArg (·.hom) (e.kill y m)))))
  unit y m := have := e.unit y m; (l.avoids (s.unit y m) ((isFin _).ι.map_isIso (Shear.sec y.cen y.g E))).iso.isIso_hom

theorem addsNear (add : κ.IsAdditive h t) (n : h ∈ A.nef) (s : κ.Small A q) (e : κ.Has h E) : AddsNear A h q E t :=
  fun _ _ _ k x y z => add k (x.has n s e) (y.has n s e) (z.has n s e)

theorem abs_le_hodge [NeZero r] [Algebra ℚ R] {P : Type} (X : Tests.Cox 𝔸 P) (nef : Ω ∈ A.nef) (am : IsAmple A (q + Ω)) (pos : 0 ≤ X.ord Ω) (le : X.ord Ω ≤ X.ord W)
    (dom : Dom A q W) (s : κ.Small A q) (add : κ.IsAdditive (q + Ω) t) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (Δ0 : 0 ≤ Δ) (p : 0 ≤ θ) (l : θ ≤ 1) (d : Dom A (θ • (q + Ω)) g)
    (bound : ∀ F, κ.Has (q + Ω) F → |t F| ≤ a * size (q + Ω) F + b * (thin κ.U (q + Ω) g F + θ * size (q + Ω) F))
    (edge : ∀ F, κ.Has (q + Ω) F → Shear.sec (X.form W).cen W F = 0 → |t F| ≤ Δ * size (q + Ω) F + b * (thin κ.U (q + Ω) g F + θ * size (q + Ω) F))
    (e : κ.Has (q + Ω) E) : |t E| ≤ hodgeCostConstant r * (a * size q E + Δ * size (q + Ω) E + 2 * b * (thin κ.U (q + Ω) g E + θ * size (q + Ω) E)) := by
  obtain ⟨I, N, k, sz⟩ := exists_hodge X nef am pos le dom E
  grw [k.test (addsNear add am.nef s e), abs_add_le, bound I (k.image.has am.nef s e), edge N (k.kernel.has am.nef s e) (ObjectProperty.hom_ext _ (kills_id.1 k.kills)),
    k.image_le.thin p l d, k.kernel_le.thin p l d, sz, k.kernel_le.size]
  linarith

end FormsAsCovers.Summit.Robustness.Hodge

import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Product.EnergyMinimisation
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Defs

noncomputable section
namespace SteinbergRankThree.Descent.Product
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Flag Maass Maass.Norms RankTwoForms RankTwoForms.Slopes

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) (i : Fin 2)

structure HasHeight (x : GaussianFoundations.Flag (V.field.lin.Sub Unit)) (u : ℝ) : Prop where
  bdl : ∀ᵐ t, Bdl ((V.height i).emb (V.field.incl (x t)))
  integrates : Integrates (fun t => ht ((V.height i).emb (V.field.incl (x t)))) u

variable {V} in
theorem IsEnergyMinimisingPair.hasHeight {R Y} {x x' : GaussianFoundations.Flag (V.field.lin.Sub Unit)} (h : IsEnergyMinimisingPair (On R ·) (On Rᶜ ·) Y x x') (y : Bdl ((V.height i).emb (V.field.incl Y))) :
    ∃ u u', HasHeight V i x u ∧ HasHeight V i x' u' ∧ u + u' ≤ ht ((V.height i).emb (V.field.incl Y)) := by
  have := plenty V.le V.packings V.swaps
  let j : Ext V.const V.field (V.const.preimage V.field.incl) := Ext.toLin ⟨.refl _, V.le, id, fun _ _ _ => rfl⟩ V.le fun _ _ _ => id
  have inv {ι : Type} [Finite ι] (X : V.field.lin.Sub ι) : j.emb (V.field.incl X) = X := V.field.toLin_incl X
  let _ := (j.frames (fibre V i)).world fun _ _ X => inv X ▸ j.mem_closure i (V.field.incl_mem X)
  have tilt (X : V.field.lin.Sub Unit) (Λ : ℕ) : tiltHt Λ ((V.height i).emb (V.field.incl X)) = tiltHt Λ X := by
    obtain e | p := (Λ.cast_nonneg (α := ℝ)).eq_or_lt
    · simp [← e]
    have := good_neBot V i p
    have e := add_left_cancel (tendsto_nhds_unique (count V i (V.field.incl_mem X) p.le p).1 (j.cost_tendsto_tilt_frameExtension (fibre V i) (V.field.incl_mem X) p.le p))
    rw [inv, ← Frames.Computes.skewHt (𝓐 := j.frames (fibre V i)) (Frames.height_le_iff _) p.le p] at e
    simpa [skewHt_self] using e
  have key (X : V.field.lin.Sub Unit) (c) : Bdl ((V.height i).emb (V.field.incl X)) ∧ ht ((V.height i).emb (V.field.incl X)) ≤ c ↔ Bdl X ∧ ht X ≤ c := by
    simp only [Change.ht_le_iff, tilt]
  have has {x : GaussianFoundations.Flag (V.field.lin.Sub Unit)} (f : x.height ≠ ⊤) : HasHeight V i x x.height.toReal :=
    have b := (ae_finiteHeight f).mono fun t b => (key _ _).2 ⟨b, le_rfl⟩
    have e := b.mono fun t b => ((key _ _).1 ⟨b.1, le_rfl⟩).2.antisymm b.2
    ⟨b.mono fun _ b => b.1, (integrates_ht f).1.congr e, (MeasureTheory.integral_congr_ae e).symm.trans (integrates_ht f).2⟩
  obtain ⟨b, l⟩ := (key Y _).1 ⟨y, le_rfl⟩
  have k := h.height_le b
  obtain ⟨f, f'⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top k)
  exact ⟨_, _, has f, has f', ENNReal.toReal_add f f' ▸ (ENNReal.toReal_le_of_le_ofReal (ht_nonneg b) k).trans l⟩

theorem dot_chern {k : Lin} [Tensor k] [Complete k] {S : Surf k} {A} (a : S.V.Subsheaf A) :
    Surf.dot (1, 0) (S.chern A) = ∑ i, ht ((S.V.height i).emb A) := by simp [← Surf.poles_eq_chern, Surf.poles_fst a, add_comm]

theorem IsEnergyMinimisingPair.slopeBound {k : Lin} [Tensor k] [Complete k] {S : Surf k} {P Q A B A' Y μ} {u : Fin 2 → ℝ} {x x' : GaussianFoundations.Flag (S.V.field.lin.Sub Unit)}
    (h : IsEnergyMinimisingPair P Q Y x x') (f : ∀ i, HasHeight S.V i x (u i)) (s : S.SlopeBound (1, 0) (S.V.field.incl A) (S.V.field.incl B) μ)
    (z : S.V.Subsheaf (S.V.field.incl A)) (a : P A) (a' : Q A') (b : P B) (lo : A ⊔ A' ≤ Y) (hi : Y ≤ B ⊔ A') :
    (1 - rk A') * Surf.dot (1, 0) (S.chern (S.V.field.incl A)) - ∑ i, u i ≤ μ * (rk Y - rk (A ⊔ A')) := by
  rw [dot_chern z]
  refine h.bound a a' b lo hi (H := fun X => ∑ i, ht ((S.V.height i).emb (S.V.field.incl X))) (by simp) (by simp)
    (.sum _ fun i => (f i).integrates) ((Filter.eventually_all.2 fun i => (f i).bdl).mono fun t b lo hi => ?_)
  have y : S.V.Subsheaf (S.V.field.incl (x t)) := ⟨by simp, b⟩
  simpa only [dot_chern z, dot_chern y, Emb.rk_eq] using s y (S.V.field.incl.mono lo) (S.V.field.incl.mono hi)

end SteinbergRankThree.Descent.Product

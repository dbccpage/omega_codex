import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SectionAlgebra
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.TwistBounds
import Gln.GaussianModel.RationalPoints.Construction.Poincare.PullbackSlopes

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf
open Lin.Sub Zeros
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι U : Type} [Finite ι] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K]
  [Module k K.M] [Linear k K] {W : FlatSheaf k U K} {x v : U} {N : Submodule ℝ S.N} [IsProbeSpace N] {Y₁ Y₂ : K.Sub ι} {A a b c m s : ℝ} {φ : N}

theorem sSup_test {L : Lin} [World L] {Y : L.Sub ι} (y : Bdl Y) (high : h0 Y ⊤ (-s) = 0) (low : h1 ⊥ Y (b - s) = 0) :
    sSup ((fun X => -ht X - s * rk X - b * exc Y X) '' {X | Bdl X}) = -ht Y - s * rk Y := by
  refine IsGreatest.csSup_eq ⟨⟨Y, y, by simp⟩, ?_⟩
  rintro _ ⟨X, x, rfl⟩
  have := GaussianFoundations.le_h0 (GaussianFoundations.isSubbundlePair_top y) (Bdl.sup y x) le_sup_left le_top (-s)
  have := GaussianFoundations.le_h1 (GaussianFoundations.isSubbundlePair_bot y) (Bdl.inf y x) bot_le inf_le_left (b - s)
  simp only [excess_eq_rank_sub_rank_inf₂]; linarith [GaussianFoundations.ht_sup_add_inf y x, congrArg (s * ·) (rk_sup_add_inf Y X)]

structure Sections.Ready (G : W.Sections x N A) (v : U) (a m c : ℝ) (Y₁ Y₂ : K.Sub ι) : Prop where
  nonneg : 0 ≤ m
  pos : 0 ≤ c
  s₀ : W.h1 x ⊥ (Y₁ ⊓ Y₂) a = 0
  s₁ : W.Safe x A a m Y₁
  s₂ : W.Safe x A a m Y₂
  s₃ : W.Safe x A a m (Y₁ ⊔ Y₂)
  add : W.ht x (Y₁ ⊔ Y₂) - W.ht x Y₁ = W.ht x Y₂ - W.ht x (Y₁ ⊓ Y₂)
  neutral : W.Neutral v Y₁
  fin₂ : W.Fin v Y₂
  cap : W.Capped v c (Y₁ ⊔ Y₂)
  low : ∀ a' ∈ Set.Icc (a - m) (a + m), G.sheaf.h1 (v, 0) ⊥ (G.Ψ a' Y₂) c = 0

namespace Sections.Ready
variable {G : W.Sections x N A} (h : G.Ready v a m c Y₁ Y₂) {Y : K.Sub ι}
include h

theorem le : a ≤ A := by linarith [h.s₁.le', h.nonneg]

theorem rank (s : W.Safe x A a m Y) : A * rk (G.Ψ a Y) = a * rk Y - W.ht x Y :=
  G.rk_Ψ_eq s.fin h.le (W.h1_eq_zero (W.isBundleQuotientAlong_bot s.fin) s.h1 (sub_le_self _ h.nonneg))

theorem eq (s : W.Safe x A a m Y) : G.Ψ a Y = G.Φ Y ⊓ (G.T a).pow ι := G.Ψ_eq s.fin h.le (W.h0_eq_zero (W.isBundleQuotientAlong_top s.fin) s.h0 (by linarith [h.nonneg]))

theorem sup_eq : G.Φ Y₁ ⊔ G.Ψ a Y₂ = G.Φ Y₁ ⊔ G.Ψ a (Y₁ ⊔ Y₂) := by
  have r := G.Ψ_inf Y₁ Y₂ ▸ rk_sup_add_inf (G.Ψ a Y₁) (G.Ψ a Y₂)
  have sup : G.Ψ a Y₁ ⊔ G.Ψ a Y₂ = G.Ψ a (Y₁ ⊔ Y₂) := eq_of_le_of_rk_le (sup_le (G.Ψ_mono le_sup_left) (G.Ψ_mono le_sup_right)) <| le_of_mul_le_mul_left
    (by linear_combination h.rank h.s₃ - h.rank h.s₁ - h.rank h.s₂ + G.rk_Ψ_eq (Class.inf _ h.s₁.fin h.s₂.fin) h.le h.s₀ - h.add + a * rk_sup_add_inf Y₁ Y₂ +
      A * r.symm) G.pos
  rw [← sup, ← sup_assoc, sup_eq_left.2 (G.Ψ_le_Φ (Y := Y₁))]

theorem fin_Ψ (φ) : G.sheaf.Fin (v, φ) (G.Ψ a Y₂) := h.eq h.s₂ ▸ Class.inf _ (G.fin_Φ φ h.fin₂) (Class.pow _ (G.fin_T ..))
theorem fin (φ) : G.sheaf.Fin (v, φ) (G.Φ Y₁ ⊔ G.Ψ a Y₂) := Class.sup _ (G.fin_Φ φ (W.fin_of_neutral h.neutral)) (h.fin_Ψ φ)

theorem h0_eq (room : Room φ.1 m) (l : c + m ≤ s) : G.sheaf.h0 (v, φ) (G.Φ Y₁ ⊔ G.Ψ a Y₂) ⊤ (-s) = 0 := by
  refine G.sheaf.h0_eq_zero (G.sheaf.isBundleQuotientAlong_top (h.fin φ)) (h.sup_eq ▸ G.h0_twist (b := -c) room h.s₁ h.s₃ le_sup_left h.neutral h.cap.fin fun a' mem => ?_) (by linarith)
  have t : G.sheaf.Neutral (v, 0) (G.Φ Y₁ ⊔ (G.T a').pow ι) := Class.sup _ (G.neutral_Φ 0 h.neutral) (Class.pow _ (G.neutral_T ..))
  have t' := G.sheaf.fin_of_neutral t
  rw [G.Ψ_eq h.s₃.fin (mem.2.trans h.s₃.le') (W.h0_eq_zero (W.isBundleQuotientAlong_top h.s₃.fin) h.s₃.h0 (by linarith [mem.2])), inf_comm,
    ← sup_inf_assoc_of_le _ (G.Φ.mono le_sup_left)]
  exact ((Capped.of_le t' t le_rfl h.pos (by simp [t'])).inf ⟨G.fin_Φ 0 h.cap.fin, by
    simpa only [← G.h0_Φ 0 h.cap.fin (Class.top _) le_top, Lax.map_top] using h.cap.le⟩).eq le_rfl

theorem h1_eq (room : Room φ.1 m) (l : c + m ≤ s) : G.sheaf.h1 (v, φ) ⊥ (G.Φ Y₁ ⊔ G.Ψ a Y₂) s = 0 := by
  have f := G.fin_Φ φ (W.fin_of_neutral h.neutral)
  refine ((G.sheaf.h1_bot_sup_le f (h.fin_Ψ φ) s).trans_eq ?_).antisymm (G.sheaf.h1_nonneg (G.sheaf.isBundleQuotientAlong_bot (h.fin φ)) _)
  rw [G.sheaf.h1_of_nonneg (G.sheaf.isBundleQuotientAlong_bot f) (G.neutral_Φ φ h.neutral) (by linarith [h.pos, h.nonneg]),
    G.sheaf.h1_eq_zero (G.sheaf.isBundleQuotientAlong_bot (h.fin_Ψ φ)) (G.h1_twist room h.s₂ h.fin₂ h.low) l, add_zero]

theorem ht_le (room : Room φ.1 m) : G.sheaf.ht (v, φ) (G.Φ Y₁ ⊔ G.Ψ a Y₂) ≤ (c + m) * rk (Y₁ ⊔ Y₂) := by
  have := (G.sheaf.le_h1 (G.sheaf.isBundleQuotientAlong_bot (h.fin φ)) (Class.bot _) le_rfl bot_le _).trans_eq (h.h1_eq room le_rfl)
  have p := add_nonneg h.pos h.nonneg
  grw [← G.Φ.rk_eq, Hom.map_sup, ← G.Ψ_le_Φ (a := a) (Y := Y₂)]; simpa using this

theorem ht_pure (room : Room φ.1 m) : A * G.sheaf.ht (0, φ) (G.Φ Y₁ ⊔ G.Ψ a Y₂) = (rk (Y₁ ⊔ Y₂) - rk Y₁) * ‖φ.1‖ ^ 2 := by
  rw [h.sup_eq, G.ht_sup_twist room h.s₁ h.s₃ le_sup_left (W.neutral_zero _) (W.fin_zero _), mul_sub, G.ht_twist room h.s₃ (W.fin_zero _),
    G.ht_twist room h.s₁ (W.fin_zero _), Prod.mk_zero_zero]
  simp [sub_mul]

theorem attained (room : Room φ.1 m) (l : c + m ≤ s) (l' : s + c + m ≤ b) :
    G.test (v, φ) a s b Y₁ Y₂ = -G.sheaf.ht (v, φ) (G.Φ Y₁ ⊔ G.Ψ a Y₂) - s * rk (G.Φ Y₁ ⊔ G.Ψ a Y₂) := by
  rw [Values.test, ← h.eq h.s₂, sSup_test (G.sheaf.bundle_eval_of_fin (h.fin φ)) (by simpa [FlatSheaf.h0] using h.h0_eq room l)
    (by simpa [FlatSheaf.h1] using h.h1_eq room (s := b - s) (by linarith)), PartialRankEmbedding.rk_eq _ (h.fin φ), FlatSheaf.ht]

theorem test_eq (room : Room φ.1 m) (l : c + m ≤ s) (l' : s + c + m ≤ b) :
    let vol Y := -(A * G.sheaf.ht (v, 0) (G.Ψ a Y)) + 2 * (W.form Y).bil (Probe.mul x φ.1) v - rk Y * ‖φ.1‖ ^ 2 - s * (a * rk Y - W.ht x Y)
    A * G.test (v, φ) a s b Y₁ Y₂ = vol (Y₁ ⊔ Y₂) - vol Y₁ - s * A * rk Y₁ := by
  have r := rk_sup_add_inf (G.Φ Y₁) (G.Ψ a (Y₁ ⊔ Y₂))
  rw [show G.Φ Y₁ ⊓ G.Ψ a (Y₁ ⊔ Y₂) = G.Ψ a Y₁ by rw [h.eq h.s₃, h.eq h.s₁, ← inf_assoc]; simp, G.Φ.rk_eq] at r
  rw [h.attained room l l', h.sup_eq]
  linear_combination -A * G.ht_sup_twist room h.s₁ h.s₃ le_sup_left h.neutral h.cap.fin - G.ht_twist room h.s₃ h.cap.fin +
    G.ht_twist room h.s₁ (W.fin_of_neutral h.neutral) - s * A * r - s * h.rank h.s₃ + s * h.rank h.s₁

end Sections.Ready
end GaussianFoundations.Points.Construction.FlatSheaf

import Gln.GaussianModel.MaassForms.RichFields.LimitsOfTypes
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv ValuedField

variable {Ω K : Lin} {P G ι κ : Type} [Finite ι] [Finite κ]

theorem rk_map_eq_excess [Ranked K] (f : Mat ι κ) (X : K.Sub ι) : rk (X.map f) = exc X (ker f) := by linarith [rk_exact f X, excess_eq_rank_sub_rank_inf₂ X (ker f)]

theorem excess_map_eq_comap [Ranked K] (f : Mat ι κ) (X : K.Sub ι) (Y) : exc (X.map f) Y = exc X (Y.comap f) := by
  have a : (X ⊓ Y.comap f).map f = X.map f ⊓ Y := by ext; aesop
  have b : X ⊓ Y.comap f ⊓ ker f = X ⊓ ker f := by ext; aesop
  have := rk_exact f (X ⊓ Y.comap f)
  rw [a, b] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]

variable [Sited Ω] [Tensor K] [ValuedField K] (w : Weight P)

def Lossless (A : P → K.Sub ι) : Prop :=
  ∀ C, ∀ ε > 0, ∀ᶠ θ in atTop, (w fun z => exc (A z) C) ≤ (w fun z => exc (redMod θ (A z)) (redMod θ C)) + ε

variable {w} {A B : P → K.Sub ι}

theorem tendsto_loss_iff {u : P → ℝ} {v v' : ℝ → P → ℝ} (e : ∀ θ > 0, ∀ z, v θ z = v' θ z) (le : ∀ θ > 0, ∀ z, v θ z ≤ u z) (b : Bdd u := by fun_prop)
    (b' : ∀ θ, Bdd (v' θ) := by fun_prop) : Tendsto (fun θ => w fun z => u z - v θ z) atTop (𝓝 0) ↔ ∀ ε > 0, ∀ᶠ θ in atTop, w u ≤ w (v' θ) + ε := by
  have k : ∀ᶠ θ in atTop, (w fun z => u z - v θ z) = w u - w (v' θ) ∧ w (v' θ) ≤ w u :=
    (eventually_gt_atTop 0).mono fun θ p => ⟨by simp [e θ p], w.mono (fun z => e θ p z ▸ le θ p z) (b' θ) b⟩
  refine ⟨fun h ε p => ?_, fun h => tendsto_order.2 ⟨fun ε p => ?_, fun ε p => ?_⟩⟩
  · filter_upwards [k, h.eventually_le_const p] with θ k h; linarith [k.1]
  · filter_upwards [k] with θ k; linarith [k.1, k.2]
  · filter_upwards [k, h _ (half_pos p)] with θ k h; linarith [k.1]

theorem lossless_iff : Lossless w A ↔ ∀ C, Tendsto (fun θ => w fun z => exc (A z) C - excMod θ (A z) C) atTop (𝓝 0) :=
  forall_congr' fun C => (tendsto_loss_iff (fun _ p z => excMod_eq_excess (A z) C p) fun _ p z => reducedExcess_le_excess (A z) C p).symm

theorem eventually_excess_redMod_map (f : Mat ι κ) (C : K.Sub ι) {ε} (e : 0 < ε) : ∀ᶠ θ in atTop, exc (redMod θ (C.map f)) ((redMod θ C).map f) ≤ ε := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_test_atTop f C).eventually_const_le (sub_lt_self _ e)] with θ p h
  rw [excess_of_ge₂ ((redMod θ).map_le ..), (redMod θ).rk_eq, ← test_eq_rk ..]; linarith

theorem eventually_excess_inf_redMod (C D : K.Sub ι) {ε} (e : 0 < ε) : ∀ᶠ θ in atTop, exc (redMod θ C ⊓ redMod θ D) (redMod θ (C ⊓ D)) ≤ ε := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_excMod_atTop C D).eventually_const_le (sub_lt_self _ e)] with θ p h
  rw [excMod_eq_excess .., excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, (redMod θ).rk_eq] at h
  rw [excess_of_ge₂ ((redMod θ).inf_le ..), (redMod θ).rk_eq]; linarith

theorem eventually_excess_comap_redMod (f : Mat ι κ) (C : K.Sub κ) {ε} (e : 0 < ε) : ∀ᶠ θ in atTop, exc ((redMod θ C).comap f) (redMod θ (C.comap f)) ≤ ε := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_excMod_atTop (.map f ⊤) C).eventually_const_le (sub_lt_self _ (half_pos e)),
    eventually_excess_redMod_map f (⊤ : K.Sub ι) (half_pos e)] with θ p h k
  rw [excMod_eq_excess ..] at h
  rw [(redMod θ).map_top] at k
  rw [excess_of_ge₂ ((redMod θ).comap_le ..), (redMod θ).rk_eq, rk_comap, rk_comap]
  linarith [excess_triangle₄ (redMod θ (.map f ⊤)) (.map f ⊤) (redMod θ C)]

namespace Lossless
variable [w.IsMean]

theorem of_le {B : P → K.Sub κ} (h : Lossless w B) (k : ∀ C, ∃ D, ∀ ε > 0, ∀ᶠ θ in atTop, ∀ z,
    exc (A z) C - exc (redMod θ (A z)) (redMod θ C) ≤ exc (B z) D - exc (redMod θ (B z)) (redMod θ D) + ε) : Lossless w A := fun C ε e => by
  obtain ⟨D, k⟩ := k C
  filter_upwards [h D _ (half_pos e), k _ (half_pos e)] with θ h k
  have := w.mono k
  simp at this; linarith

theorem inf (h : Lossless w A) (R) : Lossless w fun z => A z ⊓ R := h.of_le fun C => ⟨R ⊓ C, fun ε e => by
  filter_upwards [eventually_excess_inf_redMod R C e] with θ k z
  simp only [excess_eq_rank_sub_rank_inf₂, (redMod θ).rk_eq, inf_assoc]
  have a := rk_mono ((inf_le_inf_right (redMod θ C) ((redMod θ).inf_le (A z) R)).trans (inf_assoc ..).le)
  have b := excess_inf_inf (redMod θ (A z)) (redMod θ R ⊓ redMod θ C) (redMod θ (A z)) (redMod θ (R ⊓ C))
  linarith [rk_le_rk_add_excess (redMod θ (A z) ⊓ (redMod θ R ⊓ redMod θ C)) (redMod θ (A z) ⊓ redMod θ (R ⊓ C)), excess_self₃ (redMod θ (A z))]⟩

theorem map (h : Lossless w A) (f : Mat ι κ) : Lossless w fun z => (A z).map f := h.of_le fun C => ⟨C.comap f, fun ε e => by
  filter_upwards [eventually_excess_comap_redMod f C e] with θ k z
  have := excess_mono₃ ((redMod θ).map_le (A z) f) (le_refl (redMod θ C))
  rw [excess_map_eq_comap] at this ⊢
  linarith [excess_triangle₄ (redMod θ (A z)) ((redMod θ C).comap f) (redMod θ (C.comap f))]⟩

theorem comap (h : Lossless w A) (f : Mat κ ι) : Lossless w fun z => (A z).comap f := h.of_le fun C => ⟨C.map f, fun ε e => by
  filter_upwards [eventually_excess_redMod_map f C e] with θ k z
  have := excess_mono₃ (le_refl (redMod θ C)) ((redMod θ).comap_le (A z) f)
  rw [← excess_map_eq_comap] at this
  rw [excess_swap₂ C, excess_swap₂ (redMod θ C), excess_swap₂ (C.map f), excess_swap₂ (redMod θ (C.map f)), excess_map_eq_comap]
  simp only [(redMod θ).rk_eq]
  linarith [excess_triangle₄ (redMod θ (C.map f)) ((redMod θ C).map f) (redMod θ (A z))]⟩

theorem of_near (h : ∀ ε > 0, ∃ B, Lossless w B ∧ ∀ᶠ z in w.ae, dist (A z) (B z) < ε) : Lossless w A := fun C ε e => by
  obtain ⟨B, b, d⟩ := h _ (half_pos e)
  filter_upwards [b C _ (half_pos e)] with θ b
  have := w.mono_ae (f := fun z => exc (A z) C + exc (redMod θ (B z)) (redMod θ C))
    (g := fun z => exc (B z) C + exc (redMod θ (A z)) (redMod θ C) + ε / 2) (d.mono fun z d => by
    linarith [excess_triangle₄ (A z) (B z) C, excess_triangle₄ (redMod θ (B z)) (redMod θ (A z)) (redMod θ C), (redMod θ).excess_spec_le (B z) (A z), dist_eq_excess_add_excess (A z) (B z)])
  simp at this; linarith

theorem of_tracks {k : SubField Ω} {j : PartialFieldEmb k K} {x : G → Ω.Sub Unit} {a : P → G → K.Sub Unit} {X}
    (h : ∀ (α : Type) [Finite α] (p : α → Perm Site) g, Lossless w fun z => blockOf (a z) p g) (t : Tracks w.ae (fun _ => j) a x A X) : Lossless w A :=
  of_near fun ε e => let ⟨r, _, d⟩ := t ε e; ⟨_, (((h r.α (fun i => (r.g i).1) fun i => (r.g i).2).comap _).inf _).map _, d⟩

theorem test (h : Lossless w A) (f : Mat ι κ) : Tendsto (fun θ => w fun z => rk ((A z).map f) - test θ f (A z)) atTop (𝓝 0) := by
  refine (tendsto_loss_iff (fun _ p z => test_eq_rk f (A z) p) fun _ p z => test_le_rk_map f (A z) p).2 fun ε e => ?_
  filter_upwards [h (ker f) _ (half_pos e), eventually_excess_comap_redMod f (⊥ : K.Sub κ) (half_pos e)] with θ h k
  have := w.mono fun z => excess_triangle₄ (redMod θ (A z)) (ker f) (redMod θ (ker f))
  rw [(redMod θ).map_bot] at k
  simp only [rk_map_eq_excess]
  simp at this; linarith

theorem excMod (h : Lossless w fun z => (A z).prod (B z)) : Tendsto (fun θ => w fun z => exc (A z) (B z) - excMod θ (A z) (B z)) atTop (𝓝 0) :=
  (h.test (.fst + .snd)).congr' <| (eventually_gt_atTop 0).mono fun θ p => w.congr fun z => by
    rw [excMod_eq_test .., exc, Lin.Sub.sup_eq_map]; ring

end Lossless
end RankTwoForms.Points

import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.KoszulHomologyLength
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.LimitAlongLevels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SubquotientRanks

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound Filter Topology Finset
variable {ι : Type} {𝒰 : Ultrafilter ι} {r N N' n : ℕ} {L : ι → Stage r} {M M' : ∀ i, (L i).Mod} {σ : (∀ i, (L i).Mod) → ℝ}

theorem IsFit.anti (h : IsFit 𝒰 N' M) (l : N ≤ N') : IsFit 𝒰 N M := h.imp fun _ k => k.mono fun _ k n m => k n (Icc_subset_Icc_right l m)

theorem IsRank.mono (h : IsRank 𝒰 N σ) (l : N ≤ N') : IsRank 𝒰 N' σ := ⟨fun e a b => h.ext e (a.anti l) (b.anti l), fun a b => h.sum (a.anti l) (b.anti l), fun f a b e =>
  (h.near f (a.anti l) (b.anti l) (e.mono fun _ => (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right l) fun _ _ _ => isoError_nonneg _).trans)).trans
    (mul_le_mul_of_nonneg_right (mod_cast l) ((sum_nonneg fun _ _ => isoError_nonneg _).trans e.exists.choose_spec))⟩

variable (𝒰) in
def irr (n : ℕ) (M : ∀ i, (L i).Mod) : ℝ := limUnder 𝒰 fun i => koszulHomologyLength₃ (L i).ample.axes (M i) (n • (L i).h)

theorem sum_window_le {f : ℕ → ℝ} (p : ∀ k, 0 ≤ f k) (z : n ≠ 0) (l : n + r < N) : ∑ k ∈ range (r + 2), f (n + k) ≤ ∑ k ∈ Icc 1 N, f k := by
  rw [← sum_image (g := (n + ·)) (add_right_injective n).injOn]; exact sum_le_sum_of_subset_of_nonneg (by grind) fun k _ _ => p k

theorem tendsto_irr {m} (b : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, len ((M i).obj (n • (L i).h)) ≤ m) (z : n ≠ 0) (l : n + r < N) :
    Tendsto (fun i => koszulHomologyLength₃ (L i).ample.axes (M i) (n • (L i).h)) 𝒰 (𝓝 (irr 𝒰 n M)) := by
  refine tendsto_nhds_limUnder (((isCompact_Icc (a := 0) (b := 2 ^ (r + 1) * ∑ _ ∈ Icc 1 N, m)).ultrafilter_le_nhds' (𝒰.map _) (b.mono fun i b => ?_)).imp fun _ => And.right)
  refine ⟨koszulHomologyLength_nonneg₂, koszulHomologyLength_le₂.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (sum_le_sum b)) (by positivity))⟩
  simpa only [add_smul] using! sum_window_le (f := fun n => len ((M i).obj (n • (L i).h))) (fun _ => len_nonneg _) z l

theorem IsFit.tendsto_irr (h : IsFit 𝒰 N M) (z : n ≠ 0) (l : n + r < N) : Tendsto (fun i => koszulHomologyLength₃ (L i).ample.axes (M i) (n • (L i).h)) 𝒰 (𝓝 (irr 𝒰 n M)) :=
  Ranks.tendsto_irr (h.choose_spec.mono fun _ k n m => (k n m).1) z l

theorem isRank_irr (z : n ≠ 0) (l : n + r < N) (big : 2 ^ (r + 1) ≤ N) : IsRank 𝒰 N (irr (L := L) 𝒰 n) := by
  refine ⟨fun {T} e a b => ?_, fun a b => by simp only [irr, defect_biprod]; exact ((a.tendsto_irr z l).add (b.tendsto_irr z l)).limUnder_eq, fun f a b e => ?_⟩
  · refine le_of_tendsto_of_tendsto (a.tendsto_irr z l) ((tendsto_irr ((a.choose_spec.and e).mono fun i k n m => le_trans ?_ (k.1 n m).1) z l).add (b.tendsto_irr z l))
      (e.mono fun _ => defect_le_add_of_shortExact₂)
    exact (le_add_of_nonneg_right (len_nonneg _)).trans (len_add _ ((GrMod.shortExact_iff _).1 k.2 (n • (L i).h))).ge
  refine le_of_tendsto ((a.tendsto_irr z l).sub (b.tendsto_irr z l)).abs (e.mono fun i e => (abs_koszulHomologyLength_sub_le_sum_isoError (f i)).trans ?_)
  refine mul_le_mul (mod_cast big) (le_trans ?_ e) (sum_nonneg fun _ _ => isoError_nonneg _) N.cast_nonneg
  convert sum_window_le (f := fun n => isoError ((f i).app (n • (L i).h))) (fun _ => isoError_nonneg _) z l using 2
  rw [add_smul]; rfl

theorem Extends.mono {t} (h : Extends 𝒰 N t σ) (l : N ≤ N') : Extends 𝒰 N' t σ := ⟨h.toIsRank.mono l, fun deep p => (h.rows deep p).mono fun _ k => k.trans <|
  add_le_add (mul_le_mul (mod_cast l) (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right l) fun _ _ _ => Transport.Frame.irreg_nonneg ..)
    (sum_nonneg fun _ _ => Transport.Frame.irreg_nonneg ..) N'.cast_nonneg) le_rfl⟩

theorem extends_zero : Extends (L := L) 𝒰 N 0 0 := ⟨⟨by simp, by simp, fun _ _ _ e => by
  simpa using mul_nonneg N.cast_nonneg ((sum_nonneg fun _ _ => isoError_nonneg _).trans e.exists.choose_spec)⟩, fun _ p => .of_forall fun _ => by
  simpa using add_nonneg (mul_nonneg N.cast_nonneg (sum_nonneg fun _ _ => Transport.Frame.irreg_nonneg ..)) p.le⟩

theorem extends_irr (z : n ≠ 0) (l : n + r < N) (big : 2 ^ (r + 1) ≤ N) : Extends (L := L) 𝒰 N 0 (irr 𝒰 n) := ⟨isRank_irr z l big, fun {Q ε} deep p => by
  have t := (deep.isFit N).1.tendsto_irr z l
  filter_upwards [t.eventually_const_lt (sub_lt_self _ p)] with i k
  rw [Pi.zero_apply, Pi.zero_apply, sub_zero, abs_of_nonneg (ge_of_tendsto' t fun _ => koszulHomologyLength_nonneg₂)]
  refine sub_le_iff_le_add.1 (k.le.trans ((defect_coh_le_sum_irreg _).trans (mul_le_mul (mod_cast big) ?_ (sum_nonneg fun _ _ => Transport.Frame.irreg_nonneg ..) N.cast_nonneg)))
  simpa only [add_smul] using! sum_window_le (f := fun n => Transport.Frame.irreg (Q i) (n • (L i).h)) (fun _ => Transport.Frame.irreg_nonneg ..) z l⟩

end FormsAsCovers.Summit.Robustness.Ranks

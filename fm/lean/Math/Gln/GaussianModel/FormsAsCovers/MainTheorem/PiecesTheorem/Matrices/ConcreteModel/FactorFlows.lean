import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.BoundedSequenceFields
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.SampleHeights
import Gln.GaussianModel.AllRanks.AmbientModel.Codes.Main

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Tuples Closed
open Grand.Volume (Exact)
open OpHom (ofFEmb)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {F F' : CoverField L} {ι : Type} [Finite ι] {s t T : ℝ}

theorem height_ne (𝓣 : F.Two) : F.height₁ ≠ F.height₂ := fun e => by
  obtain ⟨⟨w, r, s⟩, w', r', s'⟩ := And.intro (𝓣.follows_legs 0 0) (𝓣.follows_legs 1 0)
  have a := (s 1 one_pos).tilt zero_le_one
  have b := (s' 1 one_pos).tilt zero_le_one
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e] at a b
  have k := (r.tilt 1 zero_le_one).symm.trans ((tendsto_nhds_unique a b).trans (r'.tilt 1 zero_le_one))
  have := Real.log_pos one_lt_two
  simp at k; grind

theorem tilt_sum (𝓣 : F.Two) (X) : F.sqSizes.tilt X 1 = (squareConstsHeight F true).tilt X 1 + (squareConstsHeight F false).tilt X 1 := by
  classical unfold CoverField.sqSizes; convert! Finset.sum_pair (f := (·.tilt X 1)) (height_ne 𝓣)

theorem tilt_of_sight {τ : SitedFieldEmbedding F.Sq F'.Sq} {b c} (e : ∀ A : F.Sq.Sub Unit, sight F' b (τ A) = sight F c A) (X : Sys F.Sq) : (squareConstsHeight F' b).tilt (sysMap τ X) T = (squareConstsHeight F c).tilt X T := by
  obtain ⟨N, A, rfl⟩ : ∃ N A, sys N A = X := ⟨X.source, X.kernel, by simp⟩
  rw [sysMap_sys, Height.tilt_sys _ trivial trivial, Height.tilt_sys _ trivial trivial, Emb.excess_hom_eq]
  exact congrArg₂ (fun A B => tiltHt T (A ⊓ B) / _) (e N) (e A)

theorem sight_swapped (b) (A : F.Sq.Sub ι) : sight F b (F.swap A) = sight F (!b) A := by cases b <;> simp [sight]

theorem const_swapped {A : F.Sq.Sub ι} : F.sqConsts A → F.sqConsts (F.swap A) := by rintro ⟨C, -, rfl⟩; exact ⟨C, trivial, (F.swap_const C).symm⟩


variable (F s t) in
abbrev turn : SitedFieldEmbedding F.Sq F.Sq := F.swap.comp (F.flows s t)

theorem turn_turn (A : F.Sq.Sub ι) : turn F s t (turn F (-t) (-s) A) = A := by simp [F.swap_flows]

theorem turn_const {A : F.Sq.Sub ι} (m : F.sqConsts A) : turn F s t A = A := by
  rw [SitedFieldEmbedding.comp_apply, Diagonal.flows_const s t m]; obtain ⟨C, -, rfl⟩ := m; exact F.swap_const C

theorem tilt_turn {X c} (h : Sized F X c) (z : 0 ≤ T) : F.sqSizes.tilt (sysMap (turn F s t) X) T ≤ F.sqSizes.card * ((max s t).exp * c) := by
  have small {t} (l : t ≤ 0) {A : F.lin.Sub Unit} (b : Bdl (F.incl A)) : Bdl (F.incl (F.flow t A)) ∧ ht (F.incl (F.flow t A)) ≤ ht (F.incl A) := by
    have k := mul_le_of_le_one_left (ht_nonneg b) (Real.exp_le_one_iff.2 l)
    rw [show F.incl (F.flow t A) = frob L t (F.incl A) by simp]
    exact (Grand.bdl_frob_and_ht_frob_eq (F.le_closure (F.field.incl_mem A)) b t).imp_right (·.trans_le k)
  have size := h (γ := F.flows (s - max s t) (t - max s t)) ⟨fun m => (Diagonal.flows_const _ _ m).symm ▸ m, Bool.rec (fun A => ⟨F.flow (t - max s t) A, by simp, small (by simp)⟩)
    fun A => ⟨F.flow (s - max s t) A, by simp, small (by simp)⟩⟩
  refine (Finset.sum_le_card_nsmul _ _ _ ((forall_sqSizes F).2 fun b => ?_)).trans (nsmul_eq_mul ..).le
  have m := (forall_sqSizes F).1 (fun _ => id) !b
  have p := div_nonneg z (max s t).exp_pos.le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ((Sizes.le_tilt _ m _ p).trans (size.le p)) (Real.exp_pos _).le)
  obtain ⟨N, A, rfl⟩ : ∃ N A, sys N A = X := ⟨X.source, X.kernel, by simp⟩
  have k (b) (A : F.Sq.Sub Unit) : tiltHt T (sight F b (F.flows s t A)) = (max s t).exp * tiltHt (T / (max s t).exp) (sight F b (F.flows (s - max s t) (t - max s t) A)) := by
    cases b <;> simp only [sight, cond, SitedFieldEmbedding.comp_apply] <;> rw [← F.tiltHt_sight_flows _ _ p] <;> simp [F.swap_flows, mul_div_cancel₀]
  rw [sysMap_sys, sysMap_sys, Height.tilt_sys _ trivial trivial, Height.tilt_sys _ trivial trivial, Emb.excess_hom_eq, Emb.excess_hom_eq, ← mul_div_assoc]
  specialize k (!b) (N ⊓ A)
  rw [← sight_swapped] at k; simp only [Hom.map_inf] at k; exact congrArg (· / _) k

namespace Closed.IsGeneric
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ)

include h in
theorem turn (s t) : IsGeneric k (σ.comp (turn F s t)) := ⟨h.rich, fun C => (congrArg (k <| σ ·) (turn_const (F.sqConst.range_self C))).mpr (h.const C), fun _ _ A _ x => by
  simp only [SitedFieldEmbedding.comp_apply, F.swap_flows, h.rk_eq _ _ _ x]⟩

variable [Products Ω] [Exact k] [IsCover F] {J : Type} [Countable J] (𝒮 : Ultrafilter J) [Unbounded (𝒮 : Filter J)]

theorem seqs_le {τ} (g : IsGeneric k τ) (e : ∀ A : F.Sq.Sub (Unit ⊕ Unit), σ (Summit.turn F s t A) = τ A) : g.seqs 𝒮 ≤ h.seqs 𝒮 := by
  have a := isBounded 𝒮 (fun _ => g) fun _ => one_pos
  have b := isBounded 𝒮 (fun _ => h) fun _ => one_pos
  refine Sum.le_of_unit Exact.packings a.const_le b.const_le fun X x => ((h.seqs 𝒮).closed _).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨X, -, rfl⟩ := exists_ultralimit_eq X
  obtain ⟨C, near⟩ := a.range x _ (half_pos p)
  obtain ⟨a, near⟩ := skolem.1 near
  refine ⟨ulim 𝒮 (a · |>.range), ?_, by rw [dist_comm]; exact (le_of_tendsto (tendsto_dist_ultralimit 𝒮 _ X) (near.mono fun _ => And.right)).trans_lt (half_lt_self p)⟩
  simp only [Op.range, ultralimit_map₂]
  refine (h.seqs 𝒮).map (b.mem fun δ q => ?_)
  obtain ⟨D, D0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop q).eventually_ge_atTop (F.sqSizes.card * ((max s t).exp * (C * 1))))).exists
  refine ⟨D, D0, near.mono fun i ⟨⟨Y, S, size, _, r, one, m⟩, _⟩ => ⟨_, _, (tilt_turn size.2 (by positivity)).trans (by simpa using big),
    rep_emb (σ := Summit.turn F s t) (fun m => (turn_const m).symm ▸ m) r, Finset.mem_image.2 ⟨1, one, map_one _⟩, a i, ?_, by simpa using q.le⟩⟩
  rw [Finset.coe_image, Set.image_image]
  exact Submodule.span_mono (Set.image_congr fun s _ => Op.graph_inj.1 (by simp only [graph_ofFEmb, e])).le (m 0)

theorem seqs_turn (s t) : (h.turn s t).seqs 𝒮 = h.seqs 𝒮 := (h.seqs_le 𝒮 _ fun _ => rfl).antisymm ((h.turn s t).seqs_le 𝒮 h fun A => congrArg (σ ·) (turn_turn A))

end FormsAsCovers.Summit.Closed.IsGeneric

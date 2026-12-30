import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Sources.SmallParts
import Gln.GaussianModel.SteinbergRankThree.Surface.Frames.Kernels

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology MeasureTheory Cuts

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

namespace Framing

variable (F : Framing K)

theorem excess_sub_eq {A B : F.label.Sub} (l : B ≤ A) : exc (F.source.sub A) (F.source.sub B) =
    realModuleDim₂ (F.label.sections (canonical F.w) ⊓ A) - realModuleDim₂ (F.label.sections (canonical F.w) ⊓ B) := by
  rw [F.source.excess_sub_eq_realModuleDim, ← rdim_map_mkQ_add_rdim_inf (dim_ne_top_of_le (F.label.dim_sections_ne_top _) (inf_le_left (b := A))) B, inf_assoc, inf_eq_right.2 l]
  ring

theorem excess_cellKer_le_integral_sub {ψ φ : Gt → ℝ} (a : IsSimple ψ) (b : IsSimple φ) (l : ψ ≤ φ) (x) :
    exc (F.source.sub (F.label.cellKer x ψ)) (F.source.sub (F.label.cellKer x φ)) ≤ F.label.cellUnit * ((∫ u, φ u ^ 2) - ∫ u, ψ u ^ 2) := by
  rw [F.excess_sub_eq (cellKer_anti l)]; linarith [F.label.realModuleDim_cellKer_le a b l F.w x]

@[simps] def frame : Frame K 𝔾 Point where
  space := F.source.space
  K x ψ := F.source.sub (F.label.cellKer x ψ)
  width := rate * F.w
  unit := F.label.cellUnit
  sites := F.source.sites
  width_pos := mul_pos rate_pos F.pos
  unit_pos := F.label.cellUnit_pos
  countable := F.source.countable
  on_space := F.source.on_space
  on_K x ψ := by
    let Q (A : F.label.Sub) := Full A ∧ On F.source.sites (F.source.sub A)
    have k {S} (h : ∀ A ∈ S, Q A) : Q (sInf S) := sInf_eq_iInf' S ▸
      ⟨.iInf fun A => (h _ A.2).1, F.source.on_sub_iInf (fun A => (h _ A.2).1) fun A => (h _ A.2).2⟩
    suffices Q _ from this.2
    iterate 6 refine k (Set.forall_mem_range.2 fun _ => ?_)
    exact k (Set.forall_mem_range.2 fun _ => ⟨.ker _, F.source.on_sub_ker_app ‹_› (isOper_taylorPoly (.expo _) _)⟩)
  rk_space := F.source.rk_canonical F.pos
  K_zero x := (congrArg _ (cellKer_zero x)).trans F.source.sub_top
  K_sup x ψ φ := (congrArg _ (cellKer_sup ψ.continuous.measurable x φ)).trans (F.source.sub_inf ..)
  K_smul g x ψ := by rw [cellKer_smul, ← funext (ψ.about_group_apply g)]
  exc_le x ψ φ l := ge_of_tendsto (((tendsto_above φ).sub (tendsto_below ψ)).const_mul _) <| eventually_mem_nhdsWithin.mono fun ε p => by
    grw [← F.excess_cellKer_le_integral_sub (isSimple_below p ψ) (isSimple_above p φ) (fun u => (below_le p ψ u).trans ((l u).trans (le_above p φ u))) x,
      cellKer_anti (le_above p φ), cellKer_anti (below_le p ψ)]

theorem tendsto_excess_steps (x) (ψ : Profile 𝔾) : Tendsto
    (fun ε => exc (F.source.sub (F.label.cellKer x (below ε ψ))) (F.source.sub (F.label.cellKer x (above ε ψ)))) (𝓝[>] 0) (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => exc_nonneg ..) (eventually_mem_nhdsWithin.mono fun _ p =>
    F.excess_cellKer_le_integral_sub (isSimple_below p ψ) (isSimple_above p ψ) (fun u => (below_le p ψ u).trans (le_above p ψ u)) x)
    (by simpa using ((tendsto_above ψ).sub (tendsto_below ψ)).const_mul F.label.cellUnit)

@[simps w] def copy (g : Equiv.Perm Site) : Framing K := ⟨F.label.copy g, F.w, F.pos, F.source.copy g⟩

theorem frame_copy (g) : (F.copy g).frame = F.frame.move g :=
  Frame.ext (F.source.space_copy g) (funext₂ fun x ψ => F.source.sub_copy g fun s _ => by
    change _ ∈ (F.label.copy g).cellKer x ψ ↔ _
    simp only [mem_cellKer, jetsOn_apply, F.label.app_copyFun g (isOper_taylorPoly (.expo _) _), Label.only_copyFun, EmbeddingLike.map_eq_zero_iff]) rfl rfl rfl

end Framing

theorem Label.exists_framing (L : Label K Hs Γ G) {w : ℝ} (p : 0 < w) : ∃ F : Framing K, F.w = w ∧ F.label.window = L.window :=
  let ⟨_, T, _⟩ := L.exists_shrink_source (canonical w) Set.countable_empty; ⟨⟨_, w, p, T⟩, rfl, rfl⟩

theorem Label.exists_framing_disjoint (L : Label K Hs Γ G) {w : ℝ} (p : 0 < w) {S : Set Site} (c : S.Countable) :
    ∃ F : Framing K, F.w = w ∧ F.label.window = L.window ∧ Disjoint S F.source.sites :=
  let ⟨F, a, b⟩ := L.exists_framing p
  let ⟨g, d⟩ := Site.exists_disjoint F.source.countable c; ⟨F.copy g, a, b, d⟩

variable (K) in
def frames : Set (Frame K 𝔾 Point) := {T | ∃ (F : Framing K) (g : 𝔾), F.frame.translate g = T}

variable {T : Frame K 𝔾 Point}

theorem Framing.frame_mem (F : Framing K) : F.frame ∈ frames K := ⟨F, 1, by simp⟩

theorem translate_mem_frames (h : T ∈ frames K) (g) : T.translate g ∈ frames K := let ⟨F, u, e⟩ := h; ⟨F, u * g, by simp [← e]⟩

theorem move_mem_frames (h : T ∈ frames K) (g) : T.move g ∈ frames K := let ⟨F, u, e⟩ := h; ⟨F.copy g, u, by rw [F.frame_copy, ← e]; rfl⟩

theorem Label.exists_frame (L : Label K Hs Γ G) {w : ℝ} (p : 0 < w) : ∃ T ∈ frames K, T.width = w :=
  let ⟨F, e, _⟩ := L.exists_framing (div_pos p rate_pos); ⟨_, F.frame_mem, by rw [F.frame_width, e, mul_div_cancel₀ _ rate_pos.ne']⟩

end SteinbergRankThree.Lam

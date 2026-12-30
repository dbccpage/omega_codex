import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellPieces
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.FrameRank
import Gln.GaussianModel.SteinbergForms.Variety.Frames.Kernels
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Sources.SmallParts

noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function Set
open SteinbergRankThree (AdicField)
open scoped NNReal Pointwise
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] 
open GaussianFoundations.Galois

namespace Framing
variable (T : Framing K)

theorem excess_sub_eq {A B : T.label.Sub} (l : B ≤ A) : exc (T.source.sub A) (T.source.sub B) =
    realModuleDim₂ (T.label.sections (canonical T.w) ⊓ A) - realModuleDim₂ (T.label.sections (canonical T.w) ⊓ B) := by
  rw [T.source.excess_sub_eq_realModuleDim, ← rdim_map_mkQ_add_rdim_inf (dim_ne_top_of_le (T.label.dim_sections_ne_top _) (inf_le_left (b := A))) B, inf_assoc, inf_eq_right.2 l]
  ring

def kerDim (x : Point) (ψ : Set (Gd × Width)) : ℝ := realModuleDim₂ (T.label.sections (canonical T.w) ⊓ cellKer T.label.toCuts x ψ)

theorem kerDim_le {ψ φ : Set (Gd × Width)} (h : ∀ u t, Width.Pos t → (u, t) ∈ ψ → (u, t) ∈ φ) (x) : T.kerDim x φ ≤ T.kerDim x ψ :=
  realModuleDim_mono₂ (dim_ne_top_of_le (T.label.dim_sections_ne_top _) inf_le_left) (inf_le_inf_left _ (cellKer_le h))

open SteinbergForms.Lam.Lists in
theorem kerDim_le_stair {ψ : Cell 𝔾} {φ} (b : IsStepFunctionCorners (G := 𝔾) φ) (l : ∀ u t, (u, t) ∈ ψ → ∃ t' ∈ φ u, t ≤ t') (x) :
    T.kerDim x ψ - T.kerDim x (belowCorners φ) ≤ cellUnit T.label.toCuts * (staircaseArea φ - ψ.area) := by
  refine ge_of_tendsto (((ψ.tendsto_area_lower.const_sub _).const_mul _).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_mem_nhdsWithin.mono fun δ p => ?_)
  obtain ⟨s, a, i, -, k, -⟩ := exists_stair (ψ.inside_lower p)
  have := cellUnit_pos T.label.toCuts
  grw [k, T.kerDim_le (ψ := belowCorners s) (φ := ψ) (fun u _ p ⟨t, h, l⟩ => Cell.mem_of_le (i u t h) p l), sub_le_iff_le_add']
  exact dim_cellKer_le _ a b (fun u t h => l u t (i u t h)) _ x

open SteinbergForms.Lam.Lists in
theorem kerDim_sub_le {ψ φ : Cell 𝔾} (l : ψ ≤ φ) (x) : T.kerDim x ψ - T.kerDim x φ ≤ cellUnit T.label.toCuts * (φ.area - ψ.area) := by
  have c := cellUnit_pos T.label.toCuts
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨χ, i, -, -, a⟩ := φ.exists_outside univ_mem (div_pos p c)
  obtain ⟨s, b, -, i, -, k⟩ := exists_stair i
  replace i (u t) (h : (u, t) ∈ φ) : ∃ t' ∈ s u, t ≤ t' := (mem_staircaseSet.1 (i u t h)).2.imp fun _ h => ⟨h.1, fun j => (h.2 j).le⟩
  grw [← T.kerDim_le (ψ := φ) (φ := belowCorners s) fun u t _ => i u t, T.kerDim_le_stair b fun u t h => i u t (l h), k, a]
  exact le_of_eq (by field_simp; ring)

@[simps space K unit sites, simps -fullyApplied width] def frame : Frame K 𝔾 Point where
  space := T.source.space
  K x ψ := T.source.sub (cellKer T.label.toCuts x ψ)
  width := rate • T.w
  unit := cellUnit T.label.toCuts
  sites := T.source.sites
  width_pos := T.pos.smul rate_pos
  unit_pos := cellUnit_pos _
  countable := T.source.countable
  on_space := T.source.on_space
  on_K x ψ := by
    let Q (A : T.label.Sub) := SteinbergRankThree.Lam.Full A ∧ On T.source.sites (T.source.sub A)
    have k {S} (h : ∀ A ∈ S, Q A) : Q (sInf S) := sInf_eq_iInf' S ▸
      ⟨.iInf fun A => (h _ A.2).1, T.source.on_sub_iInf (fun A => (h _ A.2).1) fun A => (h _ A.2).2⟩
    suffices Q _ from this.2
    iterate 7 refine k (Set.forall_mem_range.2 fun _ => ?_)
    rw [comap_pointIdeal ‹_›]; exact ⟨.ker _, T.source.on_sub_ker_app ‹_› (Cells.isOper_stair ..)⟩
  rk_space := T.rk_space
  K_zero x := (congrArg _ (cellKer_empty x)).trans T.source.sub_top
  K_sup x ψ φ := (congrArg _ (cellKer_union ψ.isOpen.measurableSet x φ)).trans (T.source.sub_inf ..)
  K_smul g x ψ := by rw [cellKer_smul]; congr 2; exact Set.ext fun _ => (Cell.mem_about (ψ := ψ)).symm
  exc_le x ψ φ l := (T.excess_sub_eq (cellKer_anti l)).trans_le (T.kerDim_sub_le l x)

@[simps -fullyApplied w] def copy (g : Equiv.Perm Site) : Framing K := ⟨T.label.copy g, T.w, T.pos, T.source.copy g⟩

theorem frame_copy (g) : (T.copy g).frame = T.frame.move g :=
  Frame.ext (T.source.space_copy g) (funext₂ fun x ψ => T.source.sub_copy g fun s _ => by
    change _ ∈ cellKer (T.label.copy g).toCuts x ψ ↔ _
    simp +contextual only [mem_cellKer, only_mem_pointIdeal, jetsOn_apply]
    simp only [T.label.app_copyFun g (Cells.isOper_stair _ _), Label.only_copyFun, EmbeddingLike.map_eq_zero_iff]) rfl rfl rfl
end Framing

variable (K) in
def frames : Set (Frame K 𝔾 Point) := {T | ∃ (A : Framing K) (g : 𝔾), A.frame.translate g = T}

variable {T : Frame K 𝔾 Point} {w : Width}

theorem exists_framing (L : Label K Hs₂ Γ LeafGroup) (p : w.Pos) : ∃ A : Framing K, A.w = w ∧ A.label.window = L.window :=
  let ⟨_, T, _⟩ := L.exists_shrink_source (canonical w) Set.countable_empty; ⟨⟨_, w, p, T⟩, rfl, rfl⟩

theorem exists_framing_disjoint (L : Label K Hs₂ Γ LeafGroup) (p : w.Pos) {S : Set Site} (c : S.Countable) :
    ∃ A : Framing K, A.w = w ∧ A.label.window = L.window ∧ Disjoint S A.source.sites :=
  let ⟨A, a, b⟩ := exists_framing L p
  let ⟨g, d⟩ := Site.exists_disjoint A.source.countable c; ⟨A.copy g, a, b, d⟩

theorem Framing.frame_mem (A : Framing K) : A.frame ∈ frames K := ⟨A, 1, by simp⟩
theorem translate_mem_frames (h : T ∈ frames K) (g) : T.translate g ∈ frames K := let ⟨A, u, e⟩ := h; ⟨A, u * g, by simp [← e]⟩
theorem move_mem_frames (h : T ∈ frames K) (g) : T.move g ∈ frames K := let ⟨A, u, e⟩ := h; ⟨A.copy g, u, by rw [A.frame_copy, ← e]; rfl⟩

theorem exists_frame (L : Label K Hs₂ Γ LeafGroup) (p : w.Pos) : ∃ T ∈ frames K, T.width = w :=
  let ⟨A, e, _⟩ := exists_framing L (p.smul (inv_pos.2 rate_pos)); ⟨_, A.frame_mem, by rw [A.frame_width, e, smul_inv_smul₀ rate_pos.ne']⟩

end SteinbergForms.Lam

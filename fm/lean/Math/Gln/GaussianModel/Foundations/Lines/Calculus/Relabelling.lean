import Gln.GaussianModel.Foundations.Lines.Calculus.FiniteRank

namespace GaussianFoundations.Lines
open Filter Topology ENNReal NNReal
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {ι : Sort*} {α : Type*} {R S T U : Set Λ} {i j : Λ}
  {X Y Z X' Y' V W C K C' K' : L}
include Λ

namespace Relabel
variable (e : Relabel Λ L)

theorem lies_iff : Lies (e.leg '' S) (e.map X) ↔ Lies S X :=
  e.leg.surjective.forall.trans (by simp [Lies, e.free_iff])
theorem lies (h : Lies S X) (l : e.leg '' S ⊆ T) : Lies T (e.map X) := (e.lies_iff.2 h).mono l

@[simps] def symm : Relabel Λ L where
  leg := e.leg.symm
  map := e.map.symm
  free_iff := by intros; rw [← e.free_iff]; simp
  excess_eq {S X Y} a b := by
    rw [← e.excess_eq (e.lies_iff.1 (by simpa using a)) (e.lies_iff.1 (by simpa using b))]; simp
  fixed h := e.map.symm_apply_eq.2 (e.fixed (h.mono fun _ m => (e.leg.symm_apply_eq.1 m).symm)).symm

theorem excess_map (h : e.leg '' S = T) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) :
    excess T (e.map X) (e.map Y) = excess S X Y := h ▸ e.excess_eq hX hY
theorem rank_map (h : e.leg '' S = T) (hX : Lies S X := by legs) : rank T (e.map X) = rank S X := by
  simpa using e.excess_map h hX lies_bot
theorem finRank (hX : FinRank S X) (h : e.leg '' S = T) : FinRank T (e.map X) :=
  ⟨e.lies hX.1 h.le, e.rank_map h hX.1 ▸ hX.2⟩
@[simp] theorem map_proj : e.map (proj C K X) = proj (e.map C) (e.map K) (e.map X) := by simp [proj]
@[simp] theorem map_total {u v : ℝ → L} {t} : e.map (total u v t) = total (fun s => e.map (u s)) (fun s => e.map (v s)) t := by
  simp [total]
theorem map_span : e.map (span S K X) = span (e.leg '' S) (e.map K) (e.map X) := by
  rw [span, span, e.map.map_sInf, sInf_eq_iInf, ← e.map.surjective.iInf_comp fun Z => ⨅ _ : Z ∈ _, Z]
  simp only [Set.mem_ofPred_eq, ← e.leg.image_compl, e.lies_iff, ← e.map.map_sup, e.map.le_iff_le]
theorem isFlag {u : ℝ → L} (h : IsFlag u) : IsFlag fun c => e.map (u c) :=
  ⟨e.map.monotone.comp_antitone h.anti, fun l => by simp [h.top l]⟩
theorem box_iff {D a b : ℝ → L} : Box (fun c => e.map (D c)) (fun c => e.map (a c)) (fun c => e.map (b c)) ↔ Box D a b := by
  simp only [Box, ← e.map.map_sup, e.map.le_iff_le]
theorem homogeneous_iff {u v : ℝ → L} :
    Homogeneous (fun t => e.map (u t)) (fun t => e.map (v t)) (e.map Y) ↔ Homogeneous u v Y := by
  simp only [Homogeneous, ← e.map.map_sup, ← e.map.map_inf, e.map.le_iff_le]

end Relabel
end GaussianFoundations.Lines

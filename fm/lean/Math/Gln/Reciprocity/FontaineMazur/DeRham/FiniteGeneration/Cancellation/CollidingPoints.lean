import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Product.Reduction
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Basic

noncomputable section

open Set MetricLattice RealFiltration
open scoped CatZeroCone

namespace FontaineMazurTheory.DeRham.Generation

open Bundle Bundle.Sub

variable {Λ : DepthSpace} {E W B : Bundle Λ} (t : Tensor E W B) {δ η : Λ}

theorem lengthMod_inf_le_sum {ι : Type*} [Fintype ι] [Nonempty ι] {U : ι → B.Sub} (zero : jointContact η U = 0)
    (hδ : 0 ≤ δ) (le : δ ≤ η) (X : B.Sub) : lengthMod δ X (Finset.univ.inf U) ≤ ∑ i, lengthMod δ X (U i) := by
  have eq : (Finset.univ.inf U).red η = Finset.univ.inf' Finset.univ_nonempty fun i => (U i).red η :=
    eq_of_le_of_val_le (Finset.le_inf' _ _ fun i hi => red_mono (Finset.inf_le hi) η) (sub_eq_zero.1 zero).le
  have shift (Y : B.Lat) (T : B.Sub) : Y ≤ T.red δ ↔ -(η - δ) +ᵥ Y ≤ T.red η ⊓ (-(η - δ) +ᵥ B.o) := by
    have := red_add_inf_vadd (sub_nonneg.2 le) hδ T
    rw [sub_add_cancel] at this
    rw [this]
    simp
  have key (Y : B.Lat) (h : ∀ i, Y ≤ (U i).red δ) : Y ≤ (Finset.univ.inf U).red δ := by
    simp only [shift, le_inf_iff, eq, Finset.le_inf'_iff] at h ⊢
    exact ⟨fun i _ => (h i).1, (h (Classical.arbitrary ι)).2⟩
  have sum (s : Finset ι) (ne : s.Nonempty) :
      relVal (X.red δ) (s.inf' ne fun i => (U i).red δ) ≤ ∑ i ∈ s, lengthMod δ X (U i) := by
    induction ne using Finset.Nonempty.cons_induction with
    | singleton i => simp [lengthMod]
    | cons i s _ ne ih => grw [Finset.inf'_cons ne, Finset.sum_cons, relVal_inf_le, ih, lengthMod]
  exact (relVal_mono le_rfl (key _ fun i => Finset.inf'_le _ (Finset.mem_univ i))).trans (sum _ Finset.univ_nonempty)

variable [W.IsNeutral]

theorem red_le_sup_inf (hδ : 0 < δ) {U : B.Sub} {C : E.Sub} {Y Z : W.Sub} (hY : Y.DegGE 0) (hZ : Z.DegGE 0)
    (h : U.red δ ≤ (t.left C ⊔ t.right Y).red δ) (k : U.red δ ≤ (t.left C ⊔ t.right Z).red δ) :
    U.red δ ≤ (t.left C ⊔ t.right (Y ⊓ Z)).red δ := by
  have sup (X : W.Sub) := (contact_eq_zero_iff_sup hδ.le).1 (t.contact_left_right (S := C) (T := X) hδ.le)
  rw [sup, t.red_right] at h k ⊢
  rw [(contact_eq_zero_iff_inf hδ.le).1 (contact_eq_zero_of_degGE hδ.le hY hZ), t.lat_inf]
  exact (le_inf h k).trans_eq (congrArg (·.lat) (t.distributes_reduce hδ (W.reduce hδ Y) (W.reduce hδ Z) C).sup_inf).symm

theorem red_le_sup_coneAdd (hδ : 0 < δ) {U : B.Sub} {C : E.Sub} {y y' : RealFiltration W.Sub} {τ θ : ℝ} (pos : 0 < θ)
    (hy : HtLE y 0) (hy' : HtLE y' 0) (le : y ≤ const 0) (le' : y' ≤ const 0)
    (h : ∀ σ, U.red δ ≤ (t.left C ⊔ t.right (y.step (-σ) ⊔ y'.step (σ - τ))).red δ) :
    U.red δ ≤ (t.left C ⊔ t.right ((y ∔ y').step (-τ - θ))).red δ := by
  rw [htLE_zero_iff_step] at hy hy'
  have flat (σ) : (y.step (-σ) ⊔ y'.step (σ - τ)).DegGE 0 := by simpa using (hy _).sup (hy' _)
  have main (n : ℕ) : ∃ Z : W.Sub, Z.DegGE 0 ∧ U.red δ ≤ (t.left C ⊔ t.right Z).red δ ∧
      Z ≤ y'.step (n * θ - 1 - τ) ⊔ (y ∔ y').step (-τ - θ) ⊓ y.step (-(n * θ - 1)) := by
    induction n with
    | zero => exact ⟨_, flat (-1), h _, by simp [le_const_iff.1 le 1 one_pos]⟩
    | succ n ih =>
      obtain ⟨Z, hZ, red, sub⟩ := ih
      rw [show ((n + 1 : ℕ) : ℝ) * θ - 1 = n * θ - 1 + θ by push_cast; ring]
      generalize n * θ - 1 = σ at sub ⊢
      refine ⟨_, by simpa using hZ.inf (flat (σ + θ)), red_le_sup_inf t hδ hZ (flat (σ + θ)) red (h _), ?_⟩
      have up : y.step (-σ) ≤ y.step (-(σ + θ)) := y.antitone_step (by linarith)
      have down : y'.step (σ + θ - τ) ≤ y'.step (σ - τ) := y'.antitone_step (by linarith)
      have meet := step_inf_step_le_step_coneAdd y y' (-(σ + θ)) (σ - τ)
      rw [show -(σ + θ) + (σ - τ) = -τ - θ by ring] at meet
      grw [sub, up, ← inf_sup_assoc_of_le _ (le_sup_of_le_left down), sup_comm (y'.step (σ - τ)),
        sup_inf_assoc_of_le _ inf_le_right]
      exact sup_le (le_sup_of_le_right (sup_le le_rfl (le_inf ((inf_comm ..).trans_le meet) inf_le_right))) le_sup_left
  obtain ⟨n, large⟩ := exists_nat_gt ((1 + τ) / θ)
  obtain ⟨Z, -, red, sub⟩ := main n
  rw [div_lt_iff₀ pos] at large
  rw [le_const_iff.1 le' _ (by linarith), bot_sup_eq] at sub
  exact red.trans (red_mono (sup_le_sup_left (OrderHomClass.mono t.right (sub.trans inf_le_left)) _) δ)

end FontaineMazurTheory.DeRham.Generation

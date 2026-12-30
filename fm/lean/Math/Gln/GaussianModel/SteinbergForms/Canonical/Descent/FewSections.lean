import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Frames
import Gln.GaussianModel.SteinbergForms.Canonical.MapHypotheses

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Cover.Lengths
open Filling.Divisor (std)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {θ e v e' v' : ℝ} {U : Set Site}

section
variable {ι κ m m' : Type} [Finite ι] [Finite κ] [Finite m] [Finite m']

theorem left_mem (f : K.Map ι κ) {X : K.Sub m} (x : On U X) (o : On Uᶜ f.graph) {z} (h : z ∈ X.right ι) : f.left m z ∈ X.right κ := by
  have e := congr(span $(act_product (U := U) f ⊤ (sub X) (by sites)))
  rw [span_act, span_product, span_product, span_sub] at e
  exact (e.le (Lin.Map.mem_image.2 ⟨z, by simpa [tens] using h, rfl⟩)).2

theorem left_right (f : K.Map ι κ) (g : K.Map m m') (x : On U g.graph) (o : On Uᶜ f.graph) (z) : g.right κ (f.left m z) = f.left m' (g.right ι z) := by
  have := left_mem f x o (z := fun p => Sum.elim (fun j => z (p.1, j)) (g fun j => z (p.1, j)) p.2) (mem_right.2 fun _ => Lin.Map.mem_graph.2 rfl)
  ext ⟨k, j⟩; simpa using congrFun (Lin.Map.mem_graph.1 (mem_right.1 this k)) j

theorem on_diag {P : GaussianFoundations.Class K} {f : K.Map Unit Unit} (o : P f.graph) : P (diag κ f).graph := Class.HasMap.comp (.ofMat _) (.comp (.right o) (.ofMat _))

theorem range_diag (f : K.Map Unit Unit) : (diag κ f).range = f.range.pow κ := by
  ext z; simp only [Lin.Map.mem_image, mem_top, true_and, mem_pow, funext_iff, diag_apply, Unique.forall_iff]
  exact ⟨fun ⟨_, h⟩ i => ⟨_, h i⟩, fun h => ⟨fun i => (h i).choose (), fun i => (h i).choose_spec⟩⟩

theorem preimage_diag (f : K.Map Unit Unit) {B : K.Sub κ} {A} (l : A ≤ f.range) (b : On U B) (o : On Uᶜ f.graph) (a : On Uᶜ A) :
    (diag κ f).preimage (B ⊔ A.pow κ) = B ⊔ (f.preimage A).pow κ := by
  refine (eq_of_le_of_rk_le (sup_le (fun x h => Lin.Map.mem_preimage.2 (le_sup_left (a := B) ?_)) fun x h =>
    Lin.Map.mem_preimage.2 (le_sup_right (a := B) (mem_pow.2 fun i => by simpa [diag_apply] using mem_pow.1 h i))) ?_).symm
  · convert mem_right.1 (left_mem f b o (z := (x ·.2)) (mem_right.2 fun _ => h)) (); simp [diag_apply]
  have e := excess_range₂ (diag κ f) (B ⊔ A.pow κ)
  have d := excess_range₂ f A
  rw [range_diag, exc, sup_left_comm, sup_eq_left.2 (pow_mono (κ := κ) l), rk_sup_pow (by sites), rk_sup_pow (by sites), excess_of_ge₂ le_top] at e
  rw [excess_of_ge₂ l, excess_of_ge₂ le_top] at d
  rw [rk_sup_pow (by sites)]; simp at d e; linear_combination e - (Nat.card κ - rk B) * d

end

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {ι κ : Type} [Fintype ι] [Fintype κ] {A A' : Y.Pt → K.Sub κ} {T X : K.Sub κ} {D : Filling.Divisor n}

theorem reads_preimage (a : Reads Y A X) (f : K.Map ι κ) (o : On Y.sitesᶜ f.graph := by sites) : Reads Y (fun y => f.preimage (A y)) (f.preimage X) :=
  ((a.comap _).inf (.const o)).map _

theorem reads_right (a : Reads Y A X) (ι) [Fintype ι] : Reads Y (fun y => (A y).right ι) (X.right ι) := .finsetInf (fun _ => a.comap _) _

namespace HasFewSections₂
variable (h : HasFewSections₂ Y T A D v e)
include h

theorem mono (l : ∀ y, A y ≤ A' y) (a : v ≤ v') (b : e ≤ e') : HasFewSections₂ Y T A' D v' e' :=
  let ⟨B, X, Γ, r, x, y, z⟩ := h
  ⟨B, X, Γ, r, (Y.gauss.mean.mono fun y => excess_mono₃ le_rfl (l y)).trans (x.trans b), y.trans a, z⟩

theorem preimage (f : K.Map ι κ) (l : f.range ≤ T) (o : On Y.sitesᶜ f.graph := by sites) : HasFewSections₂ Y ⊤ (fun y => f.preimage (A y)) D v e := by
  obtain ⟨B, X, Γ, r, x, y, z⟩ := h
  refine ⟨_, _, (f.left _).preimage Γ, reads_preimage r f, (Y.gauss.mean.mono fun y => f.excess_preimage_le₄ (B y) (A y)).trans x, ?_, fun E => Lin.Map.image_le_iff.2 fun v m => ?_⟩
  · refine le_trans (excess_mono₃ (fun v m => Lin.Map.mem_preimage.2 ?_) le_rfl) (((f.left _).excess_preimage_le₄ _ Γ).trans y)
    exact ⟨mem_left.2 fun _ => l (by simp), left_mem f (Y.on_frame D) o m.2⟩
  · have := z E (Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_preimage.1 m, rfl⟩)
    rw [left_right f _ (Y.gauss.on_jet D E) o] at this; simpa using this

theorem right (ι) [Fintype ι] : HasFewSections₂ Y (T.right ι) (fun y => (A y).right ι) D (Nat.card ι * v) (Nat.card ι * e) := by
  obtain ⟨B, X, Γ, r, x, y, z⟩ := h
  refine ⟨_, _, (Γ.right ι).reindex (Equiv.prodAssoc ..).symm, reads_right r ι, by simp; gcongr, ?_, fun E => Lin.Map.image_le_iff.2 fun v m => ?_⟩
  · rw [show (T.right ι).tens (Y.frame D) = ((T.tens (Y.frame D)).right ι).reindex (Equiv.prodAssoc ..).symm by ext; simp [tens, forall_and]; exact fun _ => forall_comm]
    simp; gcongr
  · refine Lin.Map.mem_preimage.2 (mem_left.2 fun j => mem_right.2 fun i => ?_)
    simpa using mem_left.1 (z E (Lin.Map.mem_image.2 ⟨_, mem_right.1 m i, rfl⟩)) j

omit h in
theorem len_le {u} (h : HasFewSections₂ Y ⊤ A (std n u) v e) (a : Reads Y A X) (p : 0 < θ) (E) :
    len ((lat (germs Y u E)).right κ) ((ball θ ⊔ sub X).left _) ≤ θ * (v + rk (Y.frame (std n E)) * e) := by
  obtain ⟨B, Z, Γ, r, x, y, z⟩ := h
  have m := Y.gauss.mean.mono (f := fun y => len (ball 0 ⊓ (ball θ ⊔ sub (B y))) (ball θ ⊔ sub (A y) ⊔ ball θ)) (g := fun y => θ * exc (B y) (A y))
    (fun y => by grw [sup_eq_left.2 le_sup_left, len_sub_le _ _ (A y) (B y) p.le (by grw [inf_le_left]; simp), len_of_le inf_le_right, zero_add]) (bdd_len θ)
  have := rk_nonneg (Y.frame (std n E))
  grw [(a.sees θ).len_le (r.sees θ) p (right_mono (lat_mono (germs_le Y))), m, Weight.const_mul, x, left_sup, ← Lax.map_left,
    len_sub_le _ _ _ ((germs Y u E).right κ) p.le (by grw [lat_le_ball]; simp), len_of_le (le_sup_of_le_right (by grw [lat_le_sub, Lax.map_right])), ← z (std n E),
    show (germs Y u E).right κ = ((Y.gauss.jet _ (std n E)).right κ).image (tens ⊤ (Y.frame (std n u))) by
      simpa [tens, germs] using congr(span $((act_right (m := κ) (Y.gauss.jet _ (std n E)) (sub (Y.frame (std n u)))).symm)), Lin.Map.excess_image_le₄, y]
  linarith

end HasFewSections₂
end SteinbergForms.Canonical

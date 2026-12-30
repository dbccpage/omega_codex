import Gln.GaussianModel.Foundations.Zeros.Crossings.SectionsOfSums
import Gln.GaussianModel.Foundations.Zeros.Square

noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules Square Sheaf
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {X : L.Sub Unit} {I J : L.Sheaf Unit} {w ε : ℝ} {S : Set Site}
  {A B₁ B₂ B' P' P : Z → ℝ}

theorem len_sup_sheaf (S : Set Site) (b : Bdl X) (s : sat I ≤ sat J) (i : Lies S I := by lies) (j : Lies S J := by lies) (o : On Sᶜ X := by member) :
    Sheaf.len I (J ⊔ sheaf X) = (1 - rk X) * Sheaf.len I J := by
  rw [Sheaf.len, Sheaf.len, ← sup_assoc, height_sup_sheaf (Lies.apart_compl j (lies_sheaf o)) b,
    height_sup_sheaf (Lies.apart_compl (Class.sup _ i j) (lies_sheaf o)) b, Hom.map_sup, sup_eq_right.2 s]; ring

theorem len_inf_sheaf (S : Set Site) (b : Bdl X) (s : sat I ≤ sat J) (i : Lies Sᶜ I := by lies) (j : Lies Sᶜ J := by lies) (o : On S X := by member) :
    Sheaf.len (I ⊓ sheaf X) J = rk X * Sheaf.len I J := by
  rw [len_eq, len_eq, inf_right_comm, height_inf_sheaf (Lies.apart_compl (lies_sheaf o) i).symm b,
    height_inf_sheaf (Lies.apart_compl (lies_sheaf o) (Class.inf _ i j)).symm b, Hom.map_inf, inf_eq_left.2 s]; ring

theorem len_sheaf (S : Set Site) (b : Bdl X) (s : sat J = ⊤) (j : Lies S J := by lies) (o : On Sᶜ X := by member) :
    Sheaf.len (sheaf X) J = rk X * height J := by
  simpa using len_inf_sheaf (I := ⊤) (J := J) Sᶜ b (by simp [s]) (Class.top _) (by rwa [compl_compl]) o

theorem sup_inf_sheaf (S : Set Site) (I J : L.Sheaf Unit) (X : L.Sub Unit) (i : Lies S I := by lies) (j : Lies S J := by lies) (o : On Sᶜ X := by member) :
    (I ⊔ J) ⊓ sheaf X = I ⊓ sheaf X ⊔ J ⊓ sheaf X := by
  have a := Lies.apart_compl i (lies_sheaf o); have b := Lies.apart_compl j (lies_sheaf o)
  rw [← mul_sheaf a, ← mul_sheaf b, ← mul_sheaf (a.sup_left b), a.sup_mul b]

variable (C) in
structure Crossing (A B₁ B₂ : Z → ℝ) : Prop where
  twist : C.Fin A
  left : C.Fin B₁
  right : C.Fin B₂
  disjoint : B₁ ⊓ B₂ = 0

abbrev cr (F : Factor C) (A B₁ B₂ : Z → ℝ) (w : ℝ) : L.Sheaf Unit := sheaf (F.K (A + B₁) ⊓ F.T w) ⊔ sheaf (F.K (A + B₂) ⊓ F.T w)

variable [C.Wide] [C.Subadditive] [C.Flat]

namespace Crossing
variable (h : Crossing C A B₁ B₂) (F : Factor C)
include h

theorem fin₁ : C.Fin (A + B₁) := fin_add h.1 h.2
theorem fin₂ : C.Fin (A + B₂) := fin_add h.1 h.3
theorem fin : C.Fin (A + B₁ + B₂) := fin_add h.fin₁ h.3

theorem sup_eq : (A + B₁) ⊔ (A + B₂) = A + B₁ + B₂ := funext fun z => by have := congrFun h.4 z; simp at this ⊢; grind
theorem inf_eq : (A + B₁) ⊓ (A + B₂) = A := by rw [← add_inf, h.4, add_zero]

theorem masses : 0 ≤ mass A ∧ mass A ≤ mass (A + B₁) ∧ mass A ≤ mass (A + B₂) ∧ mass (A + B₁ + B₂) + mass A = mass (A + B₁) + mass (A + B₂) := by
  rw [mass_add h.fin₁.profile h.3.profile, mass_add h.1.profile h.2.profile, mass_add h.1.profile h.3.profile]
  exact ⟨mass_nonneg h.1.profile, by linarith [mass_nonneg h.2.profile], by linarith [mass_nonneg h.3.profile], by ring⟩

theorem adj : Crossing C (Z.adj A) (Z.adj B₁) (Z.adj B₂) := ⟨h.1.adj, h.2.adj, h.3.adj, funext fun z => by
  have : min (B₁ z⁻¹) (B₂ z⁻¹) = 0 := congrFun h.4 z⁻¹
  simp [Flow.adj, ← mul_min_of_nonneg _ _ (inv_pos.2 (Z.exp_pos z)).le, this]⟩

theorem inf_K (w) : F.K (A + B₁) ⊓ F.T w ⊓ (F.K (A + B₂) ⊓ F.T w) = F.K (A + B₁ + B₂) ⊓ F.T w := by
  rw [← inf_inf_distrib_right, ← F.K_sup h.fin₁.profile h.fin₂.profile, h.sup_eq]

theorem sup_K (m : mass (A + B₁ + B₂) < w) (l : w ≤ F.width) : F.K (A + B₁) ⊓ F.T w ⊔ F.K (A + B₂) ⊓ F.T w = F.K A ⊓ F.T w := by
  refine F.eq_of_le (sup_le (inf_le_inf_right _ (F.K_anti h.1.profile h.fin₁.profile (le_add_of_nonneg_right h.2.1.1)))
    (inf_le_inf_right _ (F.K_anti h.1.profile h.fin₂.profile (le_add_of_nonneg_right h.3.1.1)))) ?_
  have e := congrArg (F.width * ·) (rk_sup_add_inf (F.K (A + B₁) ⊓ F.T w) (F.K (A + B₂) ⊓ F.T w))
  obtain ⟨-, _, _, _⟩ := h.masses
  simp only [h.inf_K, mul_add, F.rk_K_T h.fin.profile l, F.rk_K_T h.fin₁.profile l, F.rk_K_T h.fin₂.profile l, F.rk_K_T h.1.profile l] at e ⊢
  iterate 3 rw [max_eq_left (sub_nonneg.2 (by linarith))] at e
  rw [max_eq_left (sub_nonneg.2 (by linarith))]; linarith

theorem sup_K' (m : mass (A + B₁ + B₂) < F.width) : F.K (A + B₁) ⊔ F.K (A + B₂) = F.K A := by simpa [F.T_width] using h.sup_K F m le_rfl

theorem saturation_crossing (m : mass (A + B₁ + B₂) < w) (l : w ≤ F.width) : sat (cr F A B₁ B₂ w) = F.K A ⊓ F.T w := by
  rw [Hom.map_sup, sat_sheaf (F.bundle_kernel_inf_truncation h.fin₁ l).1, sat_sheaf (F.bundle_kernel_inf_truncation h.fin₂ l).1, h.sup_K F m l]

theorem length_crossing (m : mass (A + B₁ + B₂) < w) (l : w ≤ F.width) :
    F.width * Sheaf.len (sheaf (F.K A ⊓ F.T w)) (cr F A B₁ B₂ w) = C.cross A B₁ B₂ := by
  obtain ⟨-, _, _, _⟩ := h.masses
  rw [len_of_ge (le_sheaf (F.bundle_kernel_inf_truncation h.1 l).1 (h.saturation_crossing F m l).le), height_sheaf_sup (F.bundle_kernel_inf_truncation h.fin₁ l).1 (F.bundle_kernel_inf_truncation h.fin₂ l).1, h.inf_K,
    height_sheaf (F.bundle_kernel_inf_truncation h.1 l).1, mul_sub, mul_sub, mul_add, ht_K_T F h.fin m l, ht_K_T F h.fin₁ (by linarith) l,
    ht_K_T F h.fin₂ (by linarith) l, ht_K_T F h.1 (by linarith) l]
  simp only [cross, mass_add, comass_add, h.fin₁.profile, h.1.profile, h.2.profile, h.3.profile]; ring

theorem onto (m : mass (A + B₁ + B₂) < w) (l : w ≤ F.width) :
    sheaf (F.K A) ≤ sheaf (F.K A ⊓ F.T w) ⊔ (sheaf (F.K (A + B₁)) ⊔ sheaf (F.K (A + B₂))) := by
  obtain ⟨_, _, _, _⟩ := h.masses
  have s : sat (sheaf (F.K A)) ≤ sat (sheaf (F.K A ⊓ F.T w) ⊔ (sheaf (F.K (A + B₁)) ⊔ sheaf (F.K (A + B₂)))) := by
    simp [F.bundle_kernel_of_finite h.1, F.bundle_kernel_of_finite h.fin₁, F.bundle_kernel_of_finite h.fin₂, h.sup_K' F (m.trans_le l)]
  refine le_of_len_le s (nonpos_of_mul_nonpos_right ?_ F.width_pos)
  rw [← add_zero (0 : ℝ)]
  refine le_of_tendsto_of_tendsto (((Sec.of C (F.bundle_kernel_of_finite h.1)).len ((Sec.of C (F.bundle_kernel_inf_truncation h.1 l).1).sup
    ((Sec.of C (F.bundle_kernel_of_finite h.fin₁)).sup (Sec.of C (F.bundle_kernel_of_finite h.fin₂)))) s).const_mul _)
    ((tendsto_h1_adj (w := w) h.fin₁ (by linarith)).add (tendsto_h1_adj (w := w) h.fin₂ (by linarith))) ?_
  filter_upwards [wide_disjoint F.countable, wide_gt (mass (Z.adj A + Z.adj B₁ + Z.adj B₂))] with G d m'
  have := generate (w := w) F (G.bundle_kernel_of_finite h.adj.fin₁) (G.bundle_kernel_of_finite h.adj.fin₂) (by linarith) l
  rw [h.adj.sup_K' G m', ← adj_add, ← adj_add] at this
  rw [G.Γ_inf, G.Γ_eq (F.T w), Factor.symm d h.1.1, Factor.symm d h.fin₁.1, Factor.symm d h.fin₂.1]
  linarith [mul_le_mul_of_nonneg_left this G.width_pos.le]

variable (b' : C.Fin B') (p' : C.Fin P') (p : C.Fin P) (f₁ : Fits C.box P' B' B₁) (f₂ : Fits C.box P P' (Z.adj B₂))
include b' p' p f₁ f₂

theorem move (H : Factor C) (m : mass (A + B₁ + B₂) < w) (hε : 0 < ε) : ∀ᶠ F in wide C,
    F.width * Sheaf.len (sheaf (H.K P ⊓ (F.K A ⊓ F.T w))) (sheaf (F.K (A + B₁)) ⊔ sheaf (F.K (A + B₂)) ⊔ sheaf (H.K B')) ≤ ε := by
  obtain ⟨_, _, _, _⟩ := h.masses
  have small {P ψ w} (p : C.Fin P) (f : C.Fin ψ) (m : mass ψ < w) : ∀ᶠ v in atTop, w * h1 ⊥ (H.K P) (v / 2) + gap C ψ w (v / 2) ≤ ε / 3 :=
    ((((tendsto_h1 (isSubbundlePair_bot₂ (H.bundle_kernel_of_finite p))).const_mul w).add (tendsto_gap f m)).comp (tendsto_id.atTop_div_const two_pos)).eventually
      (ge_mem_nhds (by simpa))
  obtain ⟨v, lt, e₁, e₂⟩ := ((eventually_gt_atTop (comass (A + B₂))).and ((small (w := w) p h.fin₁ (by linarith)).and (small (w := w) p h.fin₂ (by linarith)))).exists
  filter_upwards [wide_disjoint H.countable, wide_gt w, tendsto_width.eventually (small (w := v) p' h.fin₂.adj (by simpa))] with F d l e₃
  have bd {A} (f : C.Fin A) : Bdl (H.K P ⊓ (F.K A ⊓ F.T w)) := Class.inf _ (H.bundle_kernel_of_finite p) (F.bundle_kernel_inf_truncation f l.le).1
  have bs := Class.sup _ (H.bundle_kernel_of_finite b') (F.bundle_kernel_of_finite h.fin₁)
  rw [sup_comm, ← sup_assoc, ← sheaf_sup_indep H.indep (H.bundle_kernel_of_finite b') (F.bundle_kernel_of_finite h.fin₁)]
  refine le_of_tendsto (((Sec.of C (bd h.1)).len ((Sec.of C bs).sup (Sec.of C (F.bundle_kernel_of_finite h.fin₂))) ?_).const_mul _) ?_
  · rw [Hom.map_sup, sat_sheaf (bd h.1), sat_sheaf bs, sat_sheaf (F.bundle_kernel_of_finite h.fin₂), sup_assoc, h.sup_K' F (m.trans l)]; order
  filter_upwards [wide_disjoint F.countable, wide_disjoint H.countable, wide_gt v] with G d₁ d₂ l'
  have g := generate G (bd h.fin₁) (bd h.fin₂) ((comass_nonneg h.fin₂.profile).trans lt.le) l'.le
  rw [← Indep.inf_sup H.indep H.indep, h.sup_K F m l.le] at g
  have t := turn d₁ d₂ d h.1 h.fin₂ h.3.profile p p' le_rfl f₂ lt l'.le
  have tri : F.Γ (H.K P') ⊓ G.Γ (F.K A) ≤ G.Γ (H.K B' ⊔ F.K (A + B₁)) := by
    rw [← G.Γ_eq (F.Γ (H.K P')), ← G.Γ_inf]
    exact G.Γ_mono (by simpa using Factor.triangle d p'.1 b'.profile h.2.profile f₁ .zero h.1.profile)
  have key {X T U a b D K Y₁ Y₂ : L.Sub Unit} (h₁ : X ≤ U) (h₂ : U ≤ K) (h₃ : a ≤ Y₁) (h₄ : b ≤ Y₂) (h₅ : Y₂ ≤ K) (h₆ : D ⊓ K ≤ Y₁) :
      exc X (Y₁ ⊔ Y₂) ≤ exc X (X ⊓ T ⊔ (a ⊔ b)) + exc (U ⊓ T) (D ⊔ Y₂) := by
    refine (excess_triangle₄ _ (X ⊓ T ⊔ (a ⊔ b)) _).trans (add_le_add le_rfl ?_)
    grw [excess_sup_le₂, excess_eq_zero₂.2 (sup_le_sup h₃ h₄), add_zero, h₁, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
    refine sub_le_sub_left (rk_mono (le_inf inf_le_left ?_)) _
    grw [inf_le_left (a := U), h₂, inf_comm, sup_comm, sup_inf_assoc_of_le _ h₅, h₆, sup_comm]
  have := F.width_pos; have := G.width_pos
  grw [key (T := G.T v) (U := G.Γ (H.K P ⊓ F.K A)) (a := G.Γ (H.K P ⊓ (F.K (A + B₁) ⊓ F.T w))) (b := G.Γ (H.K P ⊓ (F.K (A + B₂) ⊓ F.T w)))
    (X := G.Γ (H.K P ⊓ (F.K A ⊓ F.T w))) (Y₂ := G.Γ (F.K (A + B₂))) (G.Γ_mono (by order)) (G.Γ_mono inf_le_right) (G.Γ_mono (by order))
    (G.Γ_mono (by order)) (G.Γ_mono (le_sup_right.trans (h.sup_K' F (m.trans l)).le)) tri]
  linarith [mul_le_mul_of_nonneg_left g F.width_pos.le, h1_inf_K_T F h.fin₁ (by linarith) l.le (H.bundle_kernel_of_finite p) v, h1_inf_K_T F h.fin₂ (by linarith) l.le (H.bundle_kernel_of_finite p) v]

theorem le_len (H : Factor C) (m : mass (A + B₁ + B₂) < w) (hε : 0 < ε) : ∀ᶠ F in wide C, (1 - rk (H.K B')) * C.cross A B₁ B₂ ≤
    F.width * Sheaf.len (sheaf (F.K A ⊓ F.T w)) (cr F A B₁ B₂ w ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) + ε := by
  filter_upwards [h.move b' p' p f₁ f₂ H m hε, wide_disjoint H.countable, wide_gt w] with F e d l
  have bk := (F.bundle_kernel_inf_truncation h.1 l.le).1
  have c := h.length_crossing F (m.trans l) le_rfl; have s := h.saturation_crossing F (m.trans l) le_rfl
  simp only [cr, F.T_width, inf_top_eq] at c s
  rw [sheaf_inf (H.bundle_kernel_of_finite p) bk] at e
  have o := h.onto F m l.le
  have e₃ := len_sup_sheaf (I := sheaf (F.K A ⊓ F.T w)) F.sites (H.bundle_kernel_of_finite b') ((sat_sheaf_le _).trans (inf_le_left.trans s.ge))
  have dis := sup_inf_sheaf H.sites (sheaf (H.K B')) (sheaf (H.K P)) (F.K A ⊓ F.T w)
  have gk := le_sheaf bk (h.saturation_crossing F m l.le).le
  have gg : cr F A B₁ B₂ w ≤ sheaf (F.K (A + B₁)) ⊔ sheaf (F.K (A + B₂)) :=
    sup_le_sup (sheaf_mono (F.bundle_kernel_of_finite h.fin₁) inf_le_left) (sheaf_mono (F.bundle_kernel_of_finite h.fin₂) inf_le_left)
  have kk := sheaf_mono (F.bundle_kernel_of_finite h.1) (inf_le_left (b := F.T w))
  have sg := ((h.saturation_crossing F m l.le).trans (sat_sheaf bk).symm).ge
  generalize sheaf (F.K (A + B₁)) ⊔ sheaf (F.K (A + B₂)) = G, sheaf (F.K A ⊓ F.T w) = k, cr F A B₁ B₂ w = g,
    sheaf (H.K B') = b, sheaf (H.K P) = p at *
  have e₂ := len_sup_eq k (p ⊓ k) (G ⊔ b)
  rw [sup_eq_left.2 inf_le_right, e₃, ← len_sup_self, le_antisymm (sup_le_sup_right kk G) (sup_le o le_sup_right), len_sup_self] at e₂
  have e₁ : Sheaf.len k (p ⊓ k ⊔ (G ⊔ b)) ≤ Sheaf.len k (g ⊔ (b ⊔ p)) := by
    rw [← len_self_inf k (g ⊔ _), inf_comm k, sup_inf_assoc_of_le _ gk, dis]
    exact len_mono le_rfl (by order) (sg.trans (Lax.mono _ le_sup_left))
  rw [← c]; linarith [mul_le_mul_of_nonneg_left e₁ F.width_pos.le, congrArg (F.width * ·) e₂]

end GaussianFoundations.Cross.Crossing

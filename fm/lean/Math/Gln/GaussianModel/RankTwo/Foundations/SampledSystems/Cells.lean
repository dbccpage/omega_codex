import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Minimiser
import Gln.GaussianModel.RankTwo.Foundations.Weights.Cells

namespace RankTwoForms.Weight
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset

variable {K : Lin} [Ranked K] {P ι : Type} {α : Type*} [Finite ι] (w v : Weight P) (Λ : ℝ) (N : K.Sub ι) (A A' : P → K.Sub ι) (J : K.Sub ι) {c : ℝ}

@[simp] theorem zero_share : (0 : Weight P).share A J = 0 := rfl
@[simp] theorem share_add : (w + v).share A J = w.share A J + v.share A J := rfl
@[simp] theorem share_scale (h) : (w.scale c h).share A J = c * w.share A J := rfl
@[simp] theorem share_dirac (z : P) : (dirac z).share A J = exc J (A z) := rfl
@[simp] theorem share_sum (s : Finset α) (w : α → Weight P) : (∑ a ∈ s, w a).share A J = ∑ a ∈ s, (w a).share A J := sum_apply ..
theorem share_uniform [Fintype P] : (uniform P).share A J = (∑ z, exc J (A z)) / Fintype.card P := uniform_apply _

@[simp] theorem hull_scale (h) : (w.scale c h).hull Λ N A = w.hull (Λ * c) N A := by simp [hull, mul_assoc]
theorem hull_normalize : w.normalize.hull Λ N A = w.hull (Λ / w.mass) N A := hull_scale ..
theorem hull_cond (s : Set P) : (w.cond s).hull Λ N A = (w.restrict s).hull (Λ / w.prob s) N A := by rw [cond, hull_normalize, mass_restrict]
@[simp] theorem zero_hull : (0 : Weight P).hull Λ N A = 0 := by simpa [hull] using (0 : Weight P).hull_zero N A

theorem mean_hull_le_bind (u : Weight α) [u.IsMean] (v : α → Weight P) [∀ a, (v a).IsMean] (m) (l : 0 ≤ Λ := by positivity) :
    (u fun a => (v a).hull Λ N A) ≤ (u.bind v m).hull Λ N A := le_hull _ fun J =>
  have : Bdd fun a => (v a).share A J := bdd_apply' v (by fun_prop)
  (u.mono (fun a => (v a).hull_le Λ N A J) (.of_mem fun a => ⟨(v a).hull_nonneg N A, hull_le_rk ..⟩)).trans (by simp [share])

variable {w v Λ N A A' J}

theorem share_le_of_le (h : w ≤ v) (A : P → K.Sub ι) (J) : w.share A J ≤ v.share A J := apply_le h fun _ => exc_nonneg ..

theorem hull_le_of_le (h : w ≤ v) (N : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.hull Λ N A ≤ v.hull Λ N A :=
  w.hull_le_hull fun J _ => by grw [share_le_of_le h]

theorem deficit_le_of_le (h : w ≤ v) (N : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.deficit Λ N A ≤ v.deficit Λ N A := by
  obtain ⟨u, rfl⟩ := exists_add_of_le h
  have : (w + u).hull Λ N A ≤ w.hull Λ N A + Λ * u.share A N := hull_le_hull_add _ fun J i => by grw [share_add, mul_add, u.share_le_share A i]
  simp only [deficit, share_add]; linarith

theorem hull_le_add_mass (h : w ≤ v) (r : ∀ z, exc N (A z) ≤ c) (l : 0 ≤ Λ := by positivity) : v.hull Λ N A ≤ w.hull Λ N A + Λ * ((v.mass - w.mass) * c) :=
  v.hull_le_hull_add fun J i => by rw [← mul_add]; gcongr; exact apply_le_add h fun z => (excess_mono₃ i le_rfl).trans (r z)

theorem minimiser_le_of_le [Complete K] (h : w ≤ v) (N : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) : v.minimiser Λ N A ≤ w.minimiser Λ N A :=
  le_sup_left.trans ((w.isMinimiser Λ N A).sup_of_le (v.isMinimiser Λ N A) le_rfl (by grw [share_le_of_le h])).le_minimiser

variable (w v)

theorem hull_congr_ae (e : ∀ᶠ z in w.ae, N ⊓ A z = N ⊓ A' z) (l : 0 ≤ Λ := by positivity) : w.hull Λ N A = w.hull Λ N A' := by
  have := w.abs_hull_sub_le_inf N A A' l
  rw [w.congr_ae (e.mono fun _ => dist_eq_zero.2)] at this
  simpa [sub_eq_zero] using this

variable (N A)

theorem hull_restrict_le (s : Set P) (l : 0 ≤ Λ := by positivity) : (w.restrict s).hull Λ N A ≤ w.hull Λ N A := hull_le_of_le (w.restrict_le s) N A

theorem hull_add_le (l : 0 ≤ Λ := by positivity) : (w + v).hull Λ N A ≤ w.hull Λ N A + v.hull Λ N A :=
  sub_le_iff_le_add.1 <| w.le_hull fun J => sub_le_comm.1 <| v.le_hull fun J' => by
    grw [hull_le _ _ _ _ (J ⊓ J'), share_add, excess_inf_le₂, w.share_le_share A inf_le_left, v.share_le_share A (inf_le_right (a := J))]; linarith

theorem hull_sum_le (s : Finset α) (w : α → Weight P) (l : 0 ≤ Λ := by positivity) : (∑ a ∈ s, w a).hull Λ N A ≤ ∑ a ∈ s, (w a).hull Λ N A :=
  le_sum_of_subadditive (hull · Λ N A) (by simp) (hull_add_le · · N A) s w

theorem hull_le_sum_restrict {u : Finset α} {s : α → Set P} (h : ∀ z, ∃ a ∈ u, z ∈ s a) (l : 0 ≤ Λ := by positivity) :
    w.hull Λ N A ≤ ∑ a ∈ u, (w.restrict (s a)).hull Λ N A := (hull_le_of_le (w.le_sum_restrict h) N A).trans (hull_sum_le N A u _)

variable {N} in
theorem sum_hull_le_of_separate [DecidableEq α] {s : Finset α} {v : α → Weight P} {J : α → K.Sub ι} (h : ∀ a ∈ s, v a ≤ w) (i : ∀ a ∈ s, J a ≤ N)
    (l : 0 ≤ Λ := by positivity) : ∑ a ∈ s, (v a).hull Λ (J a) A ≤ w.hull Λ N A + Λ * ∑ a ∈ s, ∑ b ∈ s.erase a, (v a).share A (J b) := by
  grw [← w.hull_mono_left A le_rfl (Finset.sup_le i)]
  clear i
  induction s using Finset.cons_induction with
  | empty => simp [l]
  | cons a s n e =>
    rw [forall_mem_cons] at h
    have p := w.hull_add_quot (le_sup_right : s.sup J ≤ J a ⊔ s.sup J) A l
    have q := (v a).hull_le_quot_add (J a) (s.sup J) A l
    grw [share_finsetSup_le, hull_le_of_le h.1 _ (A · ⊔ _), w.hull_mono_left _ le_rfl (le_sup_left (b := s.sup J))] at q
    have r : ∑ c ∈ s, ∑ b ∈ s.erase c, (v c).share A (J b) ≤ ∑ c ∈ s, ∑ b ∈ (s.cons a n).erase c, (v c).share A (J b) :=
      sum_le_sum fun c _ => sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (subset_cons n)) (by simp)
    rw [sum_cons, sum_cons, sup_cons, erase_cons]
    nlinarith [e h.2]

end RankTwoForms.Weight

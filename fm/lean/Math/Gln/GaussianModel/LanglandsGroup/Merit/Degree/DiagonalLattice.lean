import Gln.GaussianModel.LanglandsGroup.Merit.Degree.LatticeModification
import Gln.GaussianModel.LanglandsGroup.Lattice.Defs
import Gln.GaussianModel.MaassForms.RichFields.Mixture
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Basic
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main

noncomputable section
namespace LanglandsGroupTheory.SubspaceFromEquations.Degree
open GaussianFoundations Maass Lin.Sub Finset

variable {L : Lin} [World L] {α β : Type} [Fintype α] [Fintype β] (Q : Partition L α) {X : L.Sub Unit} {Y : L.Sub α} {p : α → Prop} {V : L.Div}

def parts (X : L.Sub Unit) : L.Sub α := Sheaf.box Q ⊓ X.comap (.total α)

theorem parts_mem {P : Class L} (q : Q.In P) (x : P X) : P (parts Q X) := P.inf (P.inter fun a => P.comap (q a)) (P.comap x)

theorem eq_zero_of_total {x} (m : x ∈ Sheaf.box Q) (e : (Mat.total α).app x = 0) : x = 0 := funext fun a =>
  congrFun (Q.eq_zero_of_sum (y := fun a (_ : Unit) => x a) (by simpa using m) (by simpa [funext_iff] using e) a) ()

@[simp] theorem map_parts : (parts Q X).map (.total α) = X := by
  rw [parts, map_inf_comap, inf_eq_right]
  intro x _
  obtain ⟨y, m, rfl⟩ := Q.exists_sum x
  exact Lin.Sub.mem_map.2 ⟨fun a => y a (), by simpa using m, by simp [funext_iff]⟩

@[simp] theorem rk_parts : rk (parts Q X) = rk X := by
  rw [← rk_map_eq (X := parts Q X) fun _ m => eq_zero_of_total Q m.1, map_parts]

theorem rk_parts_inf [DecidablePred p] : rk (X ⊓ (univ.filter (¬p ·)).sup Q) ≤ rk (parts Q X ⊓ ker (mask p)) := by
  refine le_trans (rk_mono fun x m => ?_) (rk_map_le (.total α) _)
  obtain ⟨y, k, rfl⟩ := mem_finsetSup.1 m.2
  have : (Mat.total α).app (fun a => if ¬p a then y a () else 0) = ∑ a with ¬p a, y a := by
    funext _; simp [sum_filter, ite_apply]
  refine Lin.Sub.mem_map.2 ⟨_, ⟨⟨Sheaf.mem_box.2 fun a => ?_, mem_comap.2 (this ▸ m.1)⟩, mem_comap.2 (by simp +contextual [funext_iff])⟩, this⟩
  split_ifs
  exacts [fun_zero_mem _, k a]

theorem defect_parts_le {c : α → β} {B B' : β → L.Sub Unit} (l : ∀ j, B j ≤ B' j ∧ B' j ≤ Q.map c j) (low : univ.sup B ≤ X) (high : X ≤ univ.sup B') :
    defect c (parts Q X) ≤ ∑ j, (rk (B' j) - rk (B j)) := by
  classical
  refine sum_le_sum fun j _ => sub_le_sub ?_ ((rk_mono (le_inf ((le_sup (mem_univ j)).trans low) ?_)).trans (rk_parts_inf Q))
  · have : X ≤ B' j ⊔ (univ.filter (¬c · = j)).sup Q := high.trans <| Finset.sup_le fun k _ => by
      obtain rfl | n := eq_or_ne k j
      · exact le_sup_left
      · exact le_sup_of_le_right (((l k).2.trans_eq (Q.map_apply ..)).trans (Finset.sup_mono fun a => by simp +contextual [n]))
    have := (excess_mono₃ this le_rfl).trans (excess_sup_le₂ _ _ ((univ.filter (¬c · = j)).sup Q))
    rw [excess_self₃, excess_eq_rank_sub_rank_inf₂ X] at this
    unfold outer
    linarith [rk_parts_inf Q (X := X) (p := (c · = j)), (rk_exact (mask (c · = j)) (parts Q X)).trans (rk_parts Q),
      excess_le_rk₂ (B' j) ((univ.filter (¬c · = j)).sup Q)]
  · simpa [Q.map_apply] using (l j).1.trans (l j).2

theorem excessLength_le_lenAt (q : Q.In Neutral) (l : Y ≤ Sheaf.box Q) (h : ∀ a, ¬p a → Q a ≤ X) (v : 0 ≤ V) :
    excessLength V (Y.map (.total α)) X ≤ lenAt V (mask p) Y := by
  classical
  have k : red V Y ≤ (red V X).comap ((Mat.total α).comp (mask (¬p ·))) := (red V).le_comap fun x m => by
    simp only [mem_comap, Mat.comp_app, mask_app, Mat.total_app]
    refine fun_sum_mem fun a _ => ?_
    split_ifs with n
    exacts [fun_zero_mem _, h a n (Sheaf.mem_box.1 (l m) a)]
  have : red V (Y.map (.total α)) ≤ ((red V Y).map (mask p)).map (.total α) ⊔ red V X := by
    rw [red_map_of_le (N := Sheaf.box Q) (Neutral.inter fun a => Neutral.comap (q a))
      (fun x m => eq_zero_of_total Q m.1 m.2 ▸ zero_mem Y) l, map_le_iff]
    refine fun x m => mem_comap.2 (Lin.Sub.mem_sup.2 ⟨_, ⟨_, ⟨x, m, rfl⟩, rfl⟩, _, mem_comap.1 (k m), ?_⟩)
    simp [funext_iff, ← sum_add_distrib, ite_add_ite]
  rw [excessLength, ← mul_rk_map_red v, ← mul_rk_map_red v, ← mul_sub, Lax.map_prod, ← Lin.Sub.sup_eq_map]
  refine mul_le_mul_of_nonneg_left ?_ (divisor_degree_nonneg v)
  grw [sup_le this le_sup_right, rk_sup_le, rk_map_le]; simp

theorem lenAt_mask [DecidablePred p] (v : 0 ≤ V) : lenAt V (mask p) Y = -vol (fun a => -if p a then V else 0) Y := by
  refine neg_inj.2 (vol_map_eq (g := .of fun x a => if p a then x (.inr a) else x (.inl a)) ?_ (fun a x h => ?_) (by simp +contextual) Y)
  · rintro (a | a) x h <;> have := h a <;> by_cases k : p a <;> simp_all
  · have := h (.inl a); have := h (.inr a); by_cases k : p a <;> simp_all

theorem sum_lenAt_le {V : β → L.Div} (sep : Probe.Separate V) (p : β → α → Prop) [∀ k a, Decidable (p k a)] :
    ∑ k, lenAt (V k) (mask (p k)) Y ≤ -vol (fun a => -∑ k, if p k a then V k else 0) Y := by
  obtain ⟨U, d, h⟩ := sep.exists_le
  choose pos le eq using h
  have bd (k a) : (if p k a then U k else 0) ∈ Set.Icc 0 (U k) := by split_ifs <;> simp [pos]
  have (s : Finset β) : ∑ k ∈ s, lenAt (U k) (mask (p k)) Y = -vol (fun a => -∑ k ∈ s, if p k a then U k else 0) Y := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s n ih =>
      simp only [sum_cons, neg_add]
      rw [ih, lenAt_mask (pos k), ← neg_add, ← vol_add_of_disjoint (U := U k) (V := ∑ j ∈ s, U j)]
      · rfl
      · exact fun a => by rw [abs_neg, abs_of_nonneg (bd k a).1]; exact (bd k a).2
      · exact fun a => by rw [abs_neg, abs_of_nonneg (sum_nonneg fun k _ => (bd k a).1)]; exact sum_le_sum fun k _ => (bd k a).2
      · simpa using Probe.sum_inf_sum (s := {k}) (t := s) pos pos fun i m j m' => d (by rintro rfl; simp_all)
  refine (sum_le_sum fun k _ => ?_).trans ((this univ).trans_le (neg_le_neg (vol_mono (fun a => neg_le_neg (sum_le_sum fun k _ => ?_)) _)))
  · simpa [eq] using lenAt_sub_le (f := mask (p k)) (X := Y) (pos k) (le k)
  · split_ifs <;> simp [le]

end LanglandsGroupTheory.SubspaceFromEquations.Degree

import Gln.GaussianModel.SteinbergForms.Crossing.Depth.ModuleNumbers
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations Filter Asymptotics Finset
variable {Λ : Type} {l : Filter Λ} {u : Λ → ℝ} {K : Λ → Lin} [∀ j, Ranked (K j)] {σ τ : Λ → Type} [∀ j, Finite (σ j)] [∀ j, Finite (τ j)]
  {X X' Y Y' Z B : ∀ j, (K j).Sub (σ j)}

variable (l u) in
def Below (X Y : ∀ j, (K j).Sub (σ j)) : Prop := (fun j => exc (X j) (Y j)) =o[l] u

def img (f : ∀ j, (K j).Map (σ j) (τ j)) (X : ∀ j, (K j).Sub (σ j)) : ∀ j, (K j).Sub (τ j) := fun j => (f j).image (X j)

omit [∀ j, Ranked (K j)] in
theorem img_sup (f : ∀ j, (K j).Map (σ j) (τ j)) : img f (X ⊔ Y) = img f X ⊔ img f Y := funext fun _ => Lin.Map.image_sup ..

omit [∀ j, Ranked (K j)] in
theorem img_finsetSup {α : Type*} (f : ∀ j, (K j).Map (σ j) (τ j)) (s : Finset α) (X) : img f (s.sup X) = s.sup fun a => img f (X a) :=
  apply_sup_eq_sup_comp (img f) (fun _ _ => img_sup f) (funext fun _ => Lin.Map.image_bot _)

namespace Below
theorem below_of_excess_le {f : Λ → ℝ} (h : f =o[l] u) (le : ∀ j, exc (X j) (Y j) ≤ f j) : Below l u X Y :=
  h.of_abs_le fun j => (abs_of_nonneg (exc_nonneg ..)).trans_le (le j)
theorem of_le (h : X ≤ Y) : Below l u X Y := .below_of_excess_le (isLittleO_zero ..) fun j => (excess_eq_zero₂.2 (h j)).le
protected theorem rfl : Below l u X X := of_le le_rfl
protected theorem trans (h : Below l u X Y) (k : Below l u Y Z) : Below l u X Z := .below_of_excess_le (h.add k) fun _ => excess_triangle₄ ..
theorem mono (h : Below l u X Y) (a : X' ≤ X) (b : Y ≤ Y') : Below l u X' Y' := ((of_le a).trans h).trans (of_le b)
protected theorem sup (h : Below l u X Y) (k : Below l u X' Y') : Below l u (X ⊔ X') (Y ⊔ Y') := .below_of_excess_le (h.add k) fun _ => excess_sup_sup ..
protected theorem inf (h : Below l u X Y) (k : Below l u X' Y') : Below l u (X ⊓ X') (Y ⊓ Y') := .below_of_excess_le (h.add k) fun _ => excess_inf_inf ..
protected theorem sup_le (h : Below l u X Z) (k : Below l u Y Z) : Below l u (X ⊔ Y) Z := sup_idem Z ▸ h.sup k
protected theorem le_inf (h : Below l u X Y) (k : Below l u X Z) : Below l u X (Y ⊓ Z) := (h.inf k).mono (inf_idem X).ge le_rfl
theorem image (h : Below l u X Y) (f : ∀ j, (K j).Map (σ j) (τ j)) : Below l u (img f X) (img f Y) := .below_of_excess_le h fun _ => Lin.Map.excess_image_le₄ ..

theorem finsetSup_le {α : Type*} {s : Finset α} {X : α → _} (h : ∀ a ∈ s, Below l u (X a) Z) : Below l u (s.sup X) Z :=
  sup_induction (p := (Below l u · Z)) (of_le bot_le) (fun _ h _ k => h.sup_le k) h
theorem finsetSup {α : Type*} {s : Finset α} {X Y : α → ∀ j, (K j).Sub (σ j)} (h : ∀ a ∈ s, Below l u (X a) (Y a)) : Below l u (s.sup X) (s.sup Y) :=
  finsetSup_le fun a m => (h a m).mono le_rfl (le_sup m)

variable {f g : ∀ j, (K j).Map (σ j) (σ j)}
theorem image_add (h : Below l u (img f X) Z) (k : Below l u (img g X) Z) : Below l u (img (f + g) X) Z :=
  (h.sup_le k).mono (fun _ => Lin.Map.image_add_le ..) le_rfl
theorem image_sum {α : Type*} {s : Finset α} {f : α → ∀ j, (K j).Map (σ j) (σ j)} (h : ∀ a, Below l u (img (f a) X) Z) : Below l u (img (∑ a ∈ s, f a) X) Z :=
  sum_induction _ (fun f => Below l u (img f X) Z) (fun _ _ => image_add) (of_le fun _ => by simp [img]) fun a _ => h a
theorem image_compl (h : Below l u (img f X) Z) (le : X ≤ Z) : Below l u (img (1 - f) X) Z :=
  ((of_le le).sup_le h).mono (fun j => Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (show x - f j x ∈ X j ⊔ (f j).image (X j) from
    sub_mem (le_sup_left (a := X j) m) (le_sup_right (a := X j) (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)))) le_rfl

theorem step {P Q P' Q'} (h : Below l u X (B ⊔ Q ⊔ P)) (fixes : Below l u (img (1 - f) B) ⊥) (into : Below l u (img f P) B)
    (x : Below l u (img (1 - f) X) Q') (q : Below l u (img (1 - f) Q) Q') (p : Below l u (img (1 - f) P) P') : Below l u X (B ⊔ Q ⊔ Q' ⊓ P') := by
  have a : Below l u X (B ⊔ Q ⊔ P ⊓ (B ⊔ Q ⊔ X)) := (h.le_inf (of_le le_sup_right)).mono le_rfl fun j => (sup_inf_assoc_of_le (P j) (x := B j ⊔ Q j) le_sup_left).le
  have b : Below l u (img (1 - f) (B ⊔ Q ⊔ X)) Q' := by rw [img_sup, img_sup]; exact ((fixes.mono le_rfl bot_le).sup_le q).sup_le x
  have c : Below l u (img (f + (1 - f)) (P ⊓ (B ⊔ Q ⊔ X))) (B ⊔ Q ⊔ Q' ⊓ P') := image_add
    ((((of_le inf_le_left).image f).trans into).mono le_rfl (le_sup_left.trans le_sup_left))
    (((((of_le inf_le_right).image _).trans b).le_inf (((of_le inf_le_left).image _).trans p)).mono le_rfl le_sup_right)
  exact a.trans ((of_le le_sup_left).sup_le (c.mono (fun j => by simp only [add_sub_cancel, img, Pi.one_apply, Lin.Map.image_one, le_rfl]) le_rfl))
end Below

variable {ω κ : Type} [Fintype κ] {P : (ω → ℝ) → ∀ j, (K j).Sub (σ j)} {S : κ → Set ω} {m c : ω → ℝ} {π : κ → ∀ j, (K j).Map (σ j) (σ j)} {s : Finset (ω → ℝ)}

variable (l u P S m π B) in
structure Projects : Prop where
  nonneg : 0 ≤ m
  anti : Antitone P
  distrib {s : Finset (ω → ℝ)} {e} : (∀ f ∈ s, -m ≤ f) → -m ≤ e → s.sup P ⊓ P e ≤ s.sup fun f => P (f ⊔ e)
  poles (k) {e} : 0 ≤ e → Below l u (img (π k) (P e)) (P (e - (S k).indicator m))
  fixes (k) : Below l u (img (1 - π k) B) ⊥
  into (k) : Below l u (img (π k) (P ((S k).indicator m))) B

namespace Projects
variable (h : Projects l u B P S m π)
include h
open scoped Classical

omit [Fintype κ] in
theorem compl (k) (p : ∀ f ∈ s, 0 ≤ f) : Below l u (img (1 - π k) (s.sup P)) (s.sup fun f => P (f - (S k).indicator m)) := by
  rw [img_finsetSup]
  exact .finsetSup fun f i => (h.poles k (p f i)).image_compl (h.anti (sub_le_self _ (Set.indicator_nonneg fun w _ => h.nonneg w)))

omit [Fintype κ] in
theorem meet (k) {e} (p : ∀ f ∈ s, 0 ≤ f) (q : 0 ≤ e) :
    (s.sup fun f => P (f - (S k).indicator m)) ⊓ P (e - (S k).indicator m) ≤ s.sup fun f => P (f ⊔ e - (S k).indicator m) := by
  have le {f} (p : 0 ≤ f) : -m ≤ f - (S k).indicator m := zero_sub m ▸ sub_le_sub p (Set.indicator_le_self' fun w _ => h.nonneg w)
  simpa only [sup_image, Function.comp_def, ← sup_sub] using h.distrib (s := s.image (· - (S k).indicator m)) (forall_mem_image.2 fun f i => le (p f i)) (le q)

theorem saturated (pos : 0 ≤ c) (box : ∀ f ∈ s, f ∈ Set.Icc 0 c) (x : ∀ k, Below l u (img (1 - π k) X) (s.sup fun f => P (f - (S k).indicator m)))
    (deep : X ≤ univ.sup fun k => P ((S k).indicator (c + Fintype.card κ • m))) : Below l u X (B ⊔ s.sup P) := by
  suffices ∀ t : Finset κ, Below l u X (B ⊔ s.sup P ⊔ t.sup fun k => P ((S k).indicator (c + #t • m))) → Below l u X (B ⊔ s.sup P) from
    this univ (.of_le (deep.trans le_sup_right))
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert k t new ih =>
    rw [card_insert_of_notMem new, succ_nsmul, ← add_assoc, sup_insert]
    have big : c ≤ c + #t • m := le_add_of_nonneg_right (nsmul_nonneg h.nonneg _)
    generalize c + #t • m = C at *
    have nn (k) : 0 ≤ (S k).indicator (C + m) := Set.indicator_nonneg fun w _ => add_nonneg ((pos.trans big) w) (h.nonneg w)
    let r := s ∪ t.image fun k => (S k).indicator (C + m)
    have p : ∀ f ∈ r, 0 ≤ f := forall_mem_union.2 ⟨fun f i => (box f i).1, forall_mem_image.2 fun k _ => nn k⟩
    have fin {f g} (i : f ∈ r) (le : f ⊓ C ≤ g) : P g ≤ B ⊔ s.sup P ⊔ t.sup fun k => P ((S k).indicator C) := by
      obtain i | i := mem_union.1 i
      · exact le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le i (h.anti ((le_inf le_rfl ((box f i).2.trans big)).trans le))))
      · obtain ⟨k, mem, rfl⟩ := mem_image.1 i
        exact le_sup_of_le_right (le_sup_of_le mem (h.anti (le_trans (le_inf (fun w => Set.indicator_le_indicator (le_add_of_nonneg_right (h.nonneg w)))
          (Set.indicator_le_self' fun w _ => (pos.trans big) w)) le)))
    refine fun le => ih ((Below.step (Q := r.sup P) (P := P ((S k).indicator (C + m))) (le.mono le_rfl ?_) (h.fixes k)
      (((Below.of_le (h.anti fun w => Set.indicator_le_indicator (le_add_of_nonneg_left ((pos.trans big) w)))).image _).trans (h.into k))
      ((x k).mono le_rfl (sup_mono subset_union_left)) (h.compl k p) (by simpa only [sup_singleton] using h.compl (s := {_}) k (by simpa using nn k))).mono le_rfl
        (sup_le (sup_le (le_sup_left.trans le_sup_left) (Finset.sup_le fun f i => fin i inf_le_left)) ((h.meet k p (nn k)).trans (Finset.sup_le fun f i => fin i fun w => ?_))))
    · simp only [r, sup_union, sup_image, Function.comp_def]; apply le_of_eq; ac_rfl
    · by_cases i : w ∈ S k
      · simp only [Pi.inf_apply, Pi.sub_apply, Pi.sup_apply, Set.indicator_of_mem i, Pi.add_apply]; grind
      · simp [i]

theorem inf_le {e} (box : ∀ f ∈ s, f ∈ Set.Icc 0 c) (mem : e ∈ Set.Icc 0 c) (deep : P 0 ≤ univ.sup fun k => P ((S k).indicator (c + Fintype.card κ • m))) :
    Below l u ((B ⊔ s.sup P) ⊓ P e) (B ⊔ s.sup fun f => P (f ⊔ e)) := by
  have := h.saturated (X := (B ⊔ s.sup P) ⊓ P e) (s := s.image (· ⊔ e)) (mem.1.trans mem.2)
    (forall_mem_image.2 fun f i => ⟨mem.1.trans le_sup_right, sup_le (box f i).2 mem.2⟩) (fun k => ?_) (inf_le_right.trans ((h.anti mem.1).trans deep))
  · rwa [sup_image] at this
  rw [sup_image]
  refine (Below.le_inf (((Below.of_le inf_le_left).image _).trans ?_) (((Below.of_le inf_le_right).image _).trans ?_)).mono le_rfl (h.meet k (fun f i => (box f i).1) mem.1)
  · rw [img_sup]; exact ((h.fixes k).mono le_rfl bot_le).sup_le (h.compl k fun f i => (box f i).1)
  · simpa only [sup_singleton] using h.compl (s := {e}) k (by simpa using mem.1)

theorem generates (x : ∀ k, Below l u (img (1 - π k) X) ⊥) (deep : X ≤ univ.sup fun k => P ((S k).indicator (Fintype.card κ • m))) : Below l u X B := by
  simpa using h.saturated (s := ∅) le_rfl (by simp) x (by rwa [zero_add])

end Projects
end SteinbergForms.Sections

import Gln.GaussianModel.Foundations.Moduli.Germ.Tree.JointLaws
import Gln.GaussianModel.Foundations.Moduli.Germ.Tree.Division

noncomputable section
namespace GaussianFoundations.Moduli.Germ.Tree
open Set
variable {α β : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {X Y : α}
  {lies : Set (Fin 4) → α → Prop} {z : Fin 4 → α} {q : α → β} {s : Finset (Fin 4)}

structure IsQuot (lies : Set (Fin 4) → α → Prop) (z : Fin 4 → α) (q : α → β) : Prop where
  legs : IsLegs lies
  on (i) : lies {i} (z i)
  pos (i) : 0 < latticeCorank (z i)
  surjective : q.Surjective
  exc_eq (X Y : α) : exc (q X) (q Y) = exc X (Y ⊔ Finset.univ.sup z) / latticeCorank (Finset.univ.sup z)

theorem sup_compl (z : Fin 4 → α) (s : Finset (Fin 4)) : Finset.univ.sup z = s.sup z ⊔ sᶜ.sup z := by simp [← Finset.sup_union]

namespace IsQuot
variable (h : IsQuot lies z q)
include h

theorem lies_sup {S} (l : ↑s ⊆ S) : lies S (s.sup z) :=
  Finset.sup_induction (h.legs.lat _).bot (fun _ a _ => (h.legs.lat _).sup a) fun i m => h.legs.mono (h.on i) (by simpa using l m)

theorem corank_finset_sup (s : Finset (Fin 4)) : latticeCorank (s.sup z) = ∏ i ∈ s, latticeCorank (z i) := by
  induction s using Finset.cons_induction with
  | empty => simp [latticeCorank]
  | cons i s m ih => rw [Finset.sup_cons, Finset.prod_cons, latticeCorank_sup h.legs (h.on i) (h.lies_sup (by simpa)), ih]

theorem floor_pos (s : Finset (Fin 4)) : 0 < latticeCorank (s.sup z) := h.corank_finset_sup s ▸ Finset.prod_pos fun i _ => h.pos i

theorem le_iff : q X ≤ q Y ↔ X ≤ Y ⊔ Finset.univ.sup z := by rw [← excess_eq_zero₂, h.exc_eq]; simp [(h.floor_pos _).ne']
theorem mono : Monotone q := fun _ _ l => h.le_iff.2 (le_sup_of_le_left l)
theorem map_top : q ⊤ = ⊤ := let ⟨_, e⟩ := h.surjective ⊤; top_unique (e ▸ h.mono le_top)
theorem map_bot : q ⊥ = ⊥ := let ⟨_, e⟩ := h.surjective ⊥; bot_unique (e ▸ h.mono bot_le)

theorem map_sup (X Y) : q (X ⊔ Y) = q X ⊔ q Y := eq_of_forall_ge_iff (h.surjective.forall.2 fun _ => by simp [h.le_iff])

theorem latticeCorank_map (X) : latticeCorank (q X) = latticeCorank (X ⊔ Finset.univ.sup z) / latticeCorank (Finset.univ.sup z) := by
  rw [latticeCorank, ← excess_bot₂, ← h.map_bot, h.exc_eq, bot_sup_eq, one_sub_div (h.floor_pos _).ne']; simp [latticeCorank, exc]

theorem corank_quotient_eq_div (o : lies s X) : latticeCorank (q X) = latticeCorank (X ⊔ s.sup z) / latticeCorank (s.sup z) := by
  have a := h.lies_sup (s := s) le_rfl
  have b := h.lies_sup s.coe_compl.le
  rw [h.latticeCorank_map, sup_compl z s, ← sup_assoc, latticeCorank_sup h.legs a b, latticeCorank_sup h.legs ((h.legs.lat _).sup o a) b, mul_div_mul_right _ _ (h.floor_pos _).ne']

theorem map_inf (o : lies s X) (o' : lies s Y) : q ((X ⊔ s.sup z) ⊓ (Y ⊔ s.sup z)) = q X ⊓ q Y := by
  have a := h.lies_sup (s := s) le_rfl
  have l := h.legs.lat s
  have := Finset.sup_mono (f := z) s.subset_univ
  refine eq_of_le_of_rk_le (le_inf (h.le_iff.2 (by order)) (h.le_iff.2 (by order))) ?_
  suffices latticeCorank (q X ⊓ q Y) = latticeCorank (q ((X ⊔ s.sup z) ⊓ (Y ⊔ s.sup z))) by unfold latticeCorank at this; linarith
  have e := corank_modular₂ (q X) (q Y)
  rw [← h.map_sup, h.corank_quotient_eq_div o, h.corank_quotient_eq_div o', h.corank_quotient_eq_div (l.sup o o'), sup_sup_distrib_right] at e
  rw [h.corank_quotient_eq_div (l.inf (l.sup o a) (l.sup o' a)), sup_eq_left.2 (le_inf le_sup_right le_sup_right)]
  linear_combination e - corank_modular₂ (X ⊔ s.sup z) (Y ⊔ s.sup z) / latticeCorank (s.sup z)

theorem inf_le {i} (l : z i ≤ X ⊔ ({i}ᶜ : Finset _).sup z) (d : X ⊓ (Y ⊔ ({i}ᶜ : Finset _).sup z) = X ⊓ Y ⊔ X ⊓ ({i}ᶜ : Finset _).sup z) :
    q X ⊓ q Y ≤ q (X ⊓ Y) := by
  have := RankLattice.isModular (α := α)
  refine le_of_forall_le (h.surjective.forall.2 fun W => ?_)
  simp only [le_inf_iff, h.le_iff, sup_compl z {i}, Finset.sup_singleton]
  generalize ({i}ᶜ : Finset _).sup z = Z at *
  rintro ⟨a, b⟩
  calc W ≤ (z i ⊔ (Y ⊔ Z)) ⊓ (X ⊔ Z) := by order
    _ = z i ⊔ (Z ⊔ X ⊓ (Y ⊔ Z)) := by rw [sup_inf_assoc_of_le _ l, inf_comm, sup_comm X, sup_inf_assoc_of_le _ le_sup_right]
    _ ≤ _ := by order

theorem isLegs : IsLegs fun S Y => Y ∈ closure (q '' {X | lies S X}) where
  rk_top := by have := h.latticeCorank_map ⊤; simp [h.map_top, latticeCorank, h.legs.rk_top] at this; linarith
  closed _ := isClosed_closure
  mono m l := closure_mono (image_mono fun _ o => h.legs.mono o l) m
  lat S := by
    lift S to Finset (Fin 4) using S.toFinite
    have l := h.legs.lat S
    have a := h.lies_sup (s := S) le_rfl
    refine ⟨subset_closure ⟨_, l.bot, h.map_bot⟩, subset_closure ⟨_, l.top, h.map_top⟩,
      fun m m' => map_mem_closure₂ (f := (· ⊓ ·)) continuous_inf m m' ?_, fun m m' => map_mem_closure₂ (f := (· ⊔ ·)) continuous_sup m m' ?_⟩ <;>
      rintro _ ⟨X, o, rfl⟩ _ ⟨Y, o', rfl⟩
    exacts [⟨_, l.inf (l.sup o a) (l.sup o' a), h.map_inf o o'⟩, ⟨_, l.sup o o', h.map_sup ..⟩]
  indep {S T Y Z} m m' d := by
    lift S to Finset (Fin 4) using S.toFinite
    rw [← sub_eq_zero, ← mem_singleton_iff, ← closure_singleton]
    refine map_mem_closure₂ (f := fun Y Z : β => rk (Y ⊓ Z) - rk Y * rk Z) ((continuous_rk.comp continuous_inf).sub (by fun_prop)) m m' ?_
    rintro _ ⟨X, o, rfl⟩ _ ⟨Y, o', rfl⟩
    replace o' := h.legs.mono o' d.subset_compl_left
    have a := h.lies_sup (s := S) le_rfl
    have b := h.lies_sup S.coe_compl.le
    rw [mem_singleton_iff, sub_eq_zero, ← corank_sup_eq_mul_iff, h.corank_quotient_eq_div o, h.corank_quotient_eq_div (s := Sᶜ) (X := Y) (by simpa), ← h.map_sup, h.latticeCorank_map, sup_compl z S,
      sup_sup_sup_comm, latticeCorank_sup h.legs a b, latticeCorank_sup h.legs ((h.legs.lat _).sup o a) ((h.legs.lat _).sup o' b), mul_div_mul_comm]

end IsQuot
end GaussianFoundations.Moduli.Germ.Tree

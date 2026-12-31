import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Finset.Sups
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace SteinbergRankThree.Bundles.Exchange

open Finset Submodule

variable {R V κ : Type*} [Ring R] [AddCommGroup V] [Module R V] [DecidableEq κ] {M : Finset κ → Submodule R V} {S E : Finset κ} {e s : κ}
  {𝔉 : Finset (Finset κ)}

variable (M S E) in
def Spreads : Prop := M S ⊓ E.sup (M {·}) ≤ E.sup fun c => M (insert c S)

variable (M e s) in
def Coprime : Prop := ∀ S, M S ≤ M (insert e S) ⊔ M (insert s S) ∧ M (insert e S) ⊓ M (insert s S) ≤ M (insert s (insert e S))

theorem Coprime.symm (h : Coprime M e s) : Coprime M s e := fun S => by rw [sup_comm, inf_comm, insert_comm]; exact h S

variable (anti : Antitone M)
include anti

theorem Spreads.exchange (a : Spreads M S (insert e E)) (b : Spreads M (insert e S) (insert s E)) (c : Spreads M (insert s S) E) :
    Spreads M (insert s S) (insert e E) := by
  have l (S) : (E.sup fun c => M (insert c S)) ≤ E.sup (M {·}) := sup_mono_fun fun _ _ => anti (by simp)
  simp only [Spreads, sup_insert] at *
  rintro x ⟨m, n⟩
  obtain ⟨x, p, y, q, rfl⟩ := Submodule.mem_sup.1 (a ⟨anti (subset_insert ..) m, n⟩)
  obtain ⟨u, i, v, j, rfl⟩ := Submodule.mem_sup.1 (b ⟨p, by simpa using sub_mem_sup (anti (a := {s}) (by simp) m) (l _ q)⟩)
  rw [add_assoc] at m ⊢
  exact add_mem_sup (insert_comm s e S ▸ i)
    (c ⟨(add_mem_cancel_left (anti (insert_subset_insert _ (subset_insert ..)) i)).1 m, add_mem (l _ j) (l _ q)⟩)

theorem spreads_of_sorted {U} (ih : ∀ S E, Disjoint S E → S ∪ E ⊂ U → Spreads M S E) (r : κ → ℕ)
    (h : ∀ S E, Disjoint S E → S ∪ E = U → (∀ s ∈ S, ∀ e ∈ E, r s ≤ r e) → Spreads M S E) (d : Disjoint S E) (u : S ∪ E = U) : Spreads M S E := by
  induction k : ∑ s ∈ S, r s using Nat.strong_induction_on generalizing S E with | _ n next => ?_
  by_cases! o : ∀ s ∈ S, ∀ e ∈ E, r s ≤ r e
  · exact h S E d u o
  obtain ⟨s, a, e, b, l⟩ := o
  obtain ⟨S, i, rfl⟩ : ∃ T, s ∉ T ∧ insert s T = S := ⟨_, notMem_erase _ _, insert_erase a⟩
  obtain ⟨E, b, rfl⟩ : ∃ T, e ∉ T ∧ insert e T = E := ⟨_, notMem_erase _ _, insert_erase b⟩
  subst u k
  simp only [disjoint_insert_left, disjoint_insert_right, mem_insert, not_or] at d
  exact .exchange anti (ih _ _ (by simp [d]) ((ssubset_iff_of_subset (by grind)).2 ⟨s, by grind⟩))
    (next _ (by simpa [i, d] using l) (by simp [*, Ne.symm d.1.1]) (by grind) rfl) (ih _ _ (by simp [d]) ((ssubset_iff_of_subset (by grind)).2 ⟨e, by grind⟩))

theorem spreads (r : κ → ℕ) (h : ∀ S E, Disjoint S E → (∀ e ∈ S ∪ E, ∀ s ∈ S ∪ E, s ≠ e → ¬Coprime M e s) → (∀ s ∈ S, ∀ e ∈ E, r s ≤ r e) → Spreads M S E)
    (d : Disjoint S E) : Spreads M S E := by
  induction u : S ∪ E using Finset.strongInduction generalizing S E with | H U ih => ?_
  replace ih (S E) (d : Disjoint S E) (l : S ∪ E ⊂ U) := ih _ l d rfl
  by_cases! o : ∀ e ∈ U, ∀ s ∈ U, s ≠ e → ¬Coprime M e s
  · exact spreads_of_sorted anti ih r (fun S E d u => h S E d (u ▸ o)) d u
  obtain ⟨e, a, s, b, n, c⟩ := o
  have one {e s S E} (c : Coprime M e s) (d : Disjoint S E) (u : S ∪ E = U) (m : e ∈ S) (l : ∀ x ∈ E, x = e ∨ x = s) : Spreads M S E := by
    have n := disjoint_left.1 d m
    obtain rfl | rfl := subset_singleton_iff.1 (show E ⊆ {s} by grind)
    · simp [Spreads]
    have i := ih (S.erase e) _ (d.mono_left (erase_subset ..)) ((ssubset_iff_of_subset (by grind)).2 ⟨e, by grind⟩)
    replace c := (c (S.erase e)).2
    simp only [Spreads, sup_singleton, insert_erase m] at i c ⊢
    exact fun x k => c ⟨k.1, i ⟨anti (erase_subset ..) k.1, k.2⟩⟩
  refine spreads_of_sorted anti ih (fun x => if x = e ∨ x = s then 1 else 0) (fun S E d u l => ?_) d u
  obtain a | a := mem_union.1 (u ▸ a)
  · exact one c d u a fun x m => by have := l _ a x m; grind only
  obtain b | b := mem_union.1 (u ▸ b)
  · exact one c.symm d u b fun x m => by have := l _ b x m; grind only
  exact inf_le_of_left_le ((c S).1.trans (_root_.sup_le (le_sup_of_le a le_rfl) (le_sup_of_le b le_rfl)))

omit [DecidableEq κ] in
theorem sup_le_of_meets (m : ∀ F ∈ 𝔉, ∃ c ∈ F, c ∈ E) : 𝔉.sup M ≤ E.sup (M {·}) :=
  Finset.sup_le fun F k => let ⟨_, a, b⟩ := m F k; le_sup_of_le b (anti (singleton_subset_iff.2 a))

variable (h : ∀ S E, Disjoint S E → Spreads M S E)
include h

theorem mem_sup {x} (m : x ∈ M ∅) (k : ∀ E : Finset κ, (∀ F ∈ 𝔉, ∃ c ∈ F, c ∈ E) → x ∈ E.sup (M {·})) : x ∈ 𝔉.sup M := by
  obtain ⟨U, u⟩ := 𝔉.exists_le
  suffices ∀ 𝔊 : Finset (Finset κ), (∀ G ∈ 𝔊, G ⊆ U ∧ ∀ c ∈ U \ G, insert c G ∈ 𝔊) → x ∈ 𝔊.sup M ⊔ 𝔉.sup M → x ∈ 𝔉.sup M from
    this U.powerset (by simp +contextual [insert_subset_iff]) (mem_sup_left (le_sup (f := M) (empty_mem_powerset U) m))
  intro 𝔊
  induction 𝔊 using induction_on_min_value (fun G : Finset κ => #G) with
  | empty => simp
  | insert G 𝔊 n l ih => ?_
  intro up m
  have big (F) (m : F ∈ insert G 𝔊) (c) (k : c ∈ U \ F) : insert c F ∈ 𝔊 := (mem_insert.1 ((up F m).2 c k)).resolve_left fun e => by
    have := e ▸ card_insert_of_notMem (mem_sdiff.1 k).2
    grind
  rw [sup_insert, sup_assoc] at m
  obtain ⟨x, a, y, b, rfl⟩ := Submodule.mem_sup.1 m
  refine ih (fun F m => ⟨(up F (mem_insert_of_mem m)).1, big F (mem_insert_of_mem m)⟩) (add_mem ?_ b)
  by_cases! o : ∃ F ∈ 𝔉, F ⊆ G
  · exact let ⟨F, m, s⟩ := o; mem_sup_right (le_sup (f := M) m (anti s a))
  have meets {F} (s : F ⊆ U) (n : ¬F ⊆ G) : ∃ c ∈ F, c ∈ U \ G := (not_subset.1 n).imp fun _ m => ⟨m.1, mem_sdiff.2 ⟨s m.1, m.2⟩⟩
  have f (F m) := meets (u F m) (o F m)
  have g (F) (m : F ∈ 𝔊) := meets (up F (mem_insert_of_mem m)).1 fun s => n (eq_of_subset_of_card_le s (l F m) ▸ m)
  exact mem_sup_left ((h G _ disjoint_sdiff).trans (Finset.sup_le fun c m => le_sup (big G (by simp) c m))
    ⟨a, (add_mem_cancel_right (_root_.sup_le (sup_le_of_meets anti g) (sup_le_of_meets anti f) b)).1 (k _ f)⟩)

open scoped FinsetFamily in
theorem sup_inf (𝔉 𝔊 : Finset (Finset κ)) : 𝔉.sup M ⊓ 𝔊.sup M = (𝔉 ⊻ 𝔊).sup M := by
  refine le_antisymm (fun x m => mem_sup anti h (Finset.sup_le (fun F _ => anti F.empty_subset) m.1) fun E k => ?_)
    (Finset.sup_le (forall_sups_iff.2 fun F a G b => le_inf (le_sup_of_le a (anti le_sup_left)) (le_sup_of_le b (anti le_sup_right))))
  by_cases! o : ∀ F ∈ 𝔉, ∃ c ∈ F, c ∈ E
  · exact sup_le_of_meets anti o m.1
  obtain ⟨F, a, n⟩ := o
  exact sup_le_of_meets anti (fun G b => (k _ (sup_mem_sups a b)).imp fun c m => ⟨(mem_union.1 m.1).resolve_left (n c · m.2), m.2⟩) m.2

end SteinbergRankThree.Bundles.Exchange

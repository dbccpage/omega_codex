import Gln.GaussianModel.SteinbergForms.Unitary.BalancedForms.Defs

namespace SteinbergForms.Unitary
open Minors

variable {A T C E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {V : Set C → Submodule ℝ E} {W : Set C → Submodule ℝ F}
  {z w : List C → E} {l : List C} {n : ℕ}

theorem delta_mem {U : Submodule ℝ E} (h : ∀ k ⊆ l, k.length + 1 = l.length → z k ∈ U) : delta z l ∈ U := by
  induction l generalizing z with
  | nil => simp
  | cons t l i => exact delta_cons z t l ▸ sub_mem (h l (by simp) rfl) (i fun k s e => h _ (List.cons_subset_cons _ s) (by simp [e]))

theorem delta_comm (z : List A → List C → E) (k l) : delta (fun k => delta (z k) l) k = delta (fun l => delta (z · l) k) l := by
  simpa [← delta_apply] using (map_delta (LinearMap.proj l ∘ₗ delta) z k).symm

namespace IsChain

theorem zero : IsChain V 0 := ⟨rfl, by simp⟩

theorem sub (h : IsChain V z) (k : IsChain V w) : IsChain V (z - w) := ⟨by simp [h.1, k.1], fun l => sub_mem (h.2 l) (k.2 l)⟩

theorem map (h : IsChain V z) (L : E →ₗ[ℝ] F) (k : ∀ S, ∀ x ∈ V S, L x ∈ W S) : IsChain W (L <| z ·) := ⟨by simp [h.1], fun l => k _ _ (h.2 l)⟩

protected theorem delta (h : IsChain V z) (m : Monotone V) : IsChain V (delta z) := ⟨delta_nil, fun _ => delta_mem fun k s _ => m s (h.2 k)⟩

theorem lift {z} (h : IsChain W z) {L : E →ₗ[ℝ] F} (onto : ∀ S, S.Nonempty → W S ≤ (V S).map L) : ∃ w, IsChain V w ∧ (L <| w ·) = z := by
  have k (l) : ∃ x ∈ V {v | v ∈ l}, L x = z l ∧ (l = [] → x = 0) := by
    obtain _ | ⟨t, l⟩ := l
    · exact ⟨0, by simp [h.1]⟩
    simpa using onto _ ⟨t, by simp⟩ (h.2 (t :: l))
  choose w a b c using k
  exact ⟨w, ⟨c _ rfl, a⟩, funext b⟩

end IsChain

def ExactAt (V : Set C → Submodule ℝ E) (n : ℕ) : Prop :=
  ∀ z, IsChain V z → (∀ l, l.length = n + 1 → delta z l = 0) → ∃ w, IsChain V w ∧ ∀ l, l.length = n → delta w l = z l

theorem Acyclic.exactAt (h : Acyclic V) : ExactAt V n := fun z c d => by
  obtain ⟨w, a, e⟩ := h (fun l => if l.length = n then z l else 0) ⟨by simp [c.1], fun l => by dsimp only; split <;> simp [c.2]⟩ (funext fun l => by
    by_cases e : l.length = n + 1
    · exact (delta_congr fun k t => ite_eq_left (by omega)).trans (d l e)
    exact (delta_congr (w := 0) fun k t => ite_eq_right (by omega)).trans (by simp))
  exact ⟨w, a, by simp +contextual [e]⟩

namespace ExactAt

theorem zero : ExactAt V 0 := fun _ c _ => ⟨0, .zero, by simp [c.1]⟩

theorem congr {V'} (h : ExactAt V n) (e : ∀ S x, x ∈ V S ↔ x ∈ V' S) : ExactAt (E := E) V' n := funext (Submodule.ext <| e ·) ▸ h

section
variable (L : E →ₗ[ℝ] F) (into : ∀ S, ∀ x ∈ V S, L x ∈ W S) (onto : ∀ S, S.Nonempty → W S ≤ (V S).map L)
include into onto

theorem ker (h : ExactAt V (n + 1)) (k : ExactAt W n) (m : Monotone V) : ExactAt (V · ⊓ LinearMap.ker L) (n + 1) := fun z c d => by
  obtain ⟨w, a, e⟩ := h z ⟨c.1, (c.2 · |>.1)⟩ d
  obtain ⟨u, b, f⟩ := k _ (a.map L into) fun l t => by rw [← map_delta, e l t]; exact (c.2 l).2
  obtain ⟨u, o, rfl⟩ := b.lift onto
  have s := a.sub (o.delta m)
  refine ⟨fun l => if l.length = n then (w - delta u) l else 0, ⟨by simp [a.1], fun l => ?_⟩, fun l t => ?_⟩
  · dsimp only; split
    exacts [⟨s.2 l, by simp [map_delta, f l ‹_›]⟩, zero_mem _]
  exact (delta_congr (w := w - delta u) fun k t => ite_eq_left (by omega)).trans (by simp [e l t])

theorem comap (h : ExactAt W n) (m : Monotone V) (inj : ∀ S, ∀ x ∈ V S, L x = 0 → x = 0) : ExactAt V n := fun z c d => by
  obtain ⟨u, b, f⟩ := h _ (c.map L into) fun l t => by rw [← map_delta, d l t, map_zero]
  obtain ⟨u, o, rfl⟩ := b.lift onto
  exact ⟨u, o, fun l t => sub_eq_zero.1 (inj _ _ (((o.delta m).sub c).2 l) (by simp [map_delta, f l t]))⟩

theorem map (h : ExactAt V n) (inj : Function.Injective L) : ExactAt W n := fun z c d => by
  obtain ⟨z, o, rfl⟩ := c.lift onto
  obtain ⟨w, a, e⟩ := h z o fun l t => inj (by simp [map_delta, d l t])
  exact ⟨_, a.map L into, fun l t => by rw [← map_delta, e l t]⟩

end

theorem of_sum {U : A → Set C → Submodule ℝ E} (s : Finset A) (π : A → Module.End ℝ E) (σ : Module.End ℝ E) (h : ∀ a ∈ s, ExactAt (U a) n)
    (into : ∀ a S, ∀ x ∈ U a S, σ x ∈ V S) (sum : ∀ S, ∀ x ∈ V S, σ (∑ a ∈ s, π a x) = x ∧ ∀ a ∈ s, π a x ∈ U a S) : ExactAt V n := fun z c d => by
  choose! w b e using fun a m => h a m _ (c.map (π a) fun S x k => (sum S x k).2 a m) fun l t => by rw [← map_delta, d l t, map_zero]
  have b (a m) := (b a m).map σ (into a)
  refine ⟨∑ a ∈ s, (σ <| w a ·), ⟨by simpa using Finset.sum_eq_zero (b · · |>.1), fun l => by simpa using sum_mem fun a m => (b a m).2 l⟩, fun l t => ?_⟩
  rw [← (sum _ _ (c.2 l)).1, map_sum, map_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun a m => by rw [← map_delta, e a m l t]

end ExactAt

def prism (r : C → C) : List C → (List C → E) →ₗ[ℝ] E
  | [] => 0
  | t :: l => .proj (t :: r t :: l.map r) - (prism r l).comp (.funLeft ℝ E (t :: ·))

theorem prism_cons (r) (z : List C → E) (t l) : prism r (t :: l) z = z (t :: r t :: l.map r) - prism r l fun l => z (t :: l) := rfl

theorem prism_mem {r} {U : Submodule ℝ E} (h : ∀ k ⊆ l ++ l.map r, k.length = l.length + 1 → z k ∈ U) : prism r l z ∈ U := by
  induction l generalizing z with
  | nil => exact zero_mem _
  | cons t l i => exact prism_cons r z t l ▸ sub_mem (h _ (by grind) (by simp)) (i fun k s e => h _ (by grind) (by simp [e]))

theorem delta_prism (r) (z : List C → E) (l) : delta (prism r · z) l = z (l.map r) - z l - prism r l (delta z) := by
  induction l generalizing z with
  | nil => simp [prism]
  | cons t l i =>
    have a (z w : List C → E) : delta (fun l => z l - w l) l = delta z l - delta w l := congrFun (map_sub delta z w) l
    have b (z w : List C → E) : prism r l (fun l => z l - w l) = prism r l z - prism r l w := map_sub _ z w
    simp only [delta_cons, prism_cons, a, b, i, delta_map, List.map_cons]; abel

variable {f : C → A} {g : C → T} (pair : A → T → C) (fst : ∀ a t, f (pair a t) = a) (snd : ∀ a t, g (pair a t) = t) {V : Set A → Set T → Submodule ℝ E}
  (mono : ∀ {S S' U U'}, S ⊆ S' → U ⊆ U' → V S U ≤ V S' U')
include fst snd mono

theorem ExactAt.fibre {σ a} (h : ExactAt (V σ) n) (m : a ∈ σ) : ExactAt (fun S => V (σ ∪ f '' S) (g '' S)) n := fun z c d => by
  obtain ⟨w, b, e⟩ := h (fun l => z (l.map (pair a))) ⟨c.1, fun l => mono (by grind) (by grind) (c.2 _)⟩ fun l t => (delta_map ..).symm.trans (d _ (by simpa))
  refine ⟨(fun l => w (l.map g)) - (prism (pair a ∘ g) · z), .sub ⟨b.1, fun l => mono (by simp) (by grind) (b.2 _)⟩
    ⟨rfl, fun l => prism_mem fun k s _ => mono (by grind) (by grind) (c.2 k)⟩, fun l t => ?_⟩
  have : prism (pair a ∘ g) l (delta z) = 0 := prism_mem (U := ⊥) fun k _ e => d k (t ▸ e)
  rw [map_sub, Pi.sub_apply, delta_prism, this, ← delta_map, e _ (by simpa)]; simp

theorem ExactAt.prod (h : ∀ σ : Set A, σ.Nonempty → ∀ k ≤ n, ExactAt (V σ) k) : ExactAt (fun S => V (f '' S) (g '' S)) n := by
  let W (k : List A) (S) := V ({a | a ∈ k} ∪ f '' S) (g '' S)
  suffices ∀ i (z : List A → List C → E), (∀ k, k.length = i + 1 → IsChain (W k) (z k) ∧ ∀ l, l.length = n + 1 → delta (z k) l = 0) →
      (∀ k l, k.length = i + 2 → l.length = n → delta (z · l) k = 0) → ∃ w : List A → _,
      (∀ k, k.length = i + 1 → IsChain (W k) (w k) ∧ ∀ l, l.length = n → delta (w k) l = z k l) ∧ ∀ k l, k.length = i + 2 → l.length + 1 = n → delta (w · l) k = 0 by
    intro z c d
    obtain ⟨w, a, b⟩ := this 0 (fun _ => z) (fun _ _ => ⟨⟨c.1, fun l => mono (by simp) le_rfl (c.2 l)⟩, d⟩) fun | [_, _], _, _, _ => by simp [delta_cons]
    refine ⟨fun | [] => 0 | c :: l => w [f c] (c :: l), ⟨rfl, fun | [] => zero_mem _ | c :: l => mono (by grind) le_rfl ((a _ rfl).1.2 _)⟩, ?_⟩
    rintro (_ | ⟨t, l⟩) e
    · simp [c.1]
    refine .trans (delta_congr ?_) ((a [f t] rfl).2 _ e)
    rintro (_ | ⟨c, k⟩) s
    exacts [(a _ rfl).1.1.symm, by simpa [delta_cons, sub_eq_zero] using b [f t, f c] _ rfl (s.trans e)]
  induction n with
  | zero => exact fun i z c _ => ⟨0, fun k e => ⟨.zero, by simp [(c k e).1.1]⟩, by simp⟩
  | succ n ih =>
    intro i z c d
    choose! u a e using fun k t => let ⟨x, m⟩ := List.exists_mem_of_length_eq_add_one t
      (h {a | a ∈ k} ⟨x, m⟩ _ le_rfl).fibre pair fst snd mono m _ (c k t).1 (c k t).2
    obtain ⟨w, b, p⟩ := ih (fun σ s k l => h σ s k (by omega)) (i + 1) (fun k l => delta (u · l) k) (fun k t =>
      ⟨⟨delta_mem (U := ⊥) fun j _ s => (a j (by omega)).1, fun l => delta_mem fun j o s => mono (Set.union_subset_union_left _ o) le_rfl ((a j (by omega)).2 l)⟩,
        fun l s => by rw [← delta_comm, ← d k l t s]; exact delta_congr fun j o => e j (by omega) l s⟩) fun k l _ _ => congrFun (delta_delta _) k
    let y (k) : List C → E := fun | [] => 0 | c :: l => w (f c :: k) (c :: l)
    refine ⟨fun k => u k - delta (y k), fun k t => ⟨(a k t).sub (.delta ⟨rfl, ?_⟩ fun _ _ s => mono (by gcongr) (by gcongr)), by simpa using e k t⟩, fun k l t s => ?_⟩
    · rintro (_ | ⟨c, l⟩)
      exacts [zero_mem _, mono (by grind) le_rfl ((b (f c :: k) (by simpa)).1.2 _)]
    refine (congrFun (map_sub delta (u · l) fun k => delta (y k) l) k).trans (sub_eq_zero.2 ?_)
    rw [delta_comm, ← (b k t).2 l (by omega)]
    refine delta_congr ?_
    rintro (_ | ⟨c, j⟩) o
    · exact (b k t).1.1.trans (congrFun (map_zero delta) k).symm
    simpa [delta_cons, sub_eq_zero] using p (f c :: k) (c :: j) (by simpa) (by omega)

end SteinbergForms.Unitary

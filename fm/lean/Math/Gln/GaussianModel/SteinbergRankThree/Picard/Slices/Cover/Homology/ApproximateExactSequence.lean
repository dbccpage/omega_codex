import Gln.GaussianModel.Foundations.Classes.GraphMaps

noncomputable section

namespace SteinbergRankThree.Picard.Homology
open GaussianFoundations Lin.Sub Lin.Map

variable {L : Lin} {α β γ : Type} [Finite α] [Finite β] [Finite γ]

structure Cx (L : Lin) (α : Type) where
  (top bot : L.Sub α)
  D : L.Map α α

namespace Cx

variable (X : Cx L α) (Y : Cx L β) (Z : Cx L γ) (f : L.Map α β) (g : L.Map β γ)

structure Good : Prop where
  top {x} : x ∈ X.top → X.D x ∈ X.top
  bot {x} : x ∈ X.bot → X.D x ∈ X.bot
  sq {x} : x ∈ X.top → X.D (X.D x) = 0

def cycles := X.top ⊓ X.D.preimage X.bot

def bounds := X.D.image X.top ⊔ X.bot

structure IsHom : Prop where
  top {x} : x ∈ X.top → f x ∈ Y.top
  bot {x} : x ∈ X.bot → f x ∈ Y.bot
  comm {x} : x ∈ X.top → f (X.D x) = Y.D (f x)

@[simps] def twice : Cx L (α ⊕ α) := ⟨X.top.prod X.top, X.bot.prod X.bot, X.D.prod X.D⟩

structure LeftExact : Prop where
  fst : IsHom X Y f
  snd : IsHom Y Z g
  zero {x} : x ∈ X.top → g (f x) = 0
  inj {x} : x ∈ X.top → f x ∈ Y.bot → x ∈ X.bot
  mid {y} : y ∈ Y.top → g y ∈ Z.bot → ∃ x ∈ X.top, y - f x ∈ Y.bot

variable {X Y Z f g}

theorem _root_.SteinbergRankThree.Picard.Homology.mem_image_sup {A B y} : y ∈ f.image A ⊔ B ↔ ∃ x ∈ A, y - f x ∈ B := by
  simp [Lin.Sub.mem_sup, ← eq_sub_iff_add_eq']

theorem mem_cycles {x} : x ∈ X.cycles ↔ x ∈ X.top ∧ X.D x ∈ X.bot := by simp [cycles]

theorem mem_bounds {y} : y ∈ X.bounds ↔ ∃ x ∈ X.top, y - X.D x ∈ X.bot := mem_image_sup

theorem Good.twice (h : X.Good) : X.twice.Good := by
  constructor <;> simp +contextual [h.top, h.bot, h.sq]

theorem IsHom.cycles (h : IsHom X Y f) {x} (m : x ∈ X.cycles) : f x ∈ Y.cycles := by
  rw [mem_cycles] at *; exact ⟨h.top m.1, h.comm m.1 ▸ h.bot m.2⟩

variable [Ranked L]

theorem excess_connecting_preimage_le (T : L.Sub α) (f : L.Map α β) (Y : Cx L β) (A B) :
    exc (T ⊓ f.preimage (Y.D.image A ⊔ Y.bot)) (T ⊓ f.preimage (Y.D.image B ⊔ Y.bot)) ≤ exc A B := by
  simp only [inf_comm T]
  exact (excess_inf_right_le ..).trans <| (excess_preimage_le₄ ..).trans <| (excess_sup_right_le ..).trans (excess_image_le₄ ..)

theorem LeftExact.excess_middle₂ (h : LeftExact X Y Z f g) (y : Y.Good) (z : Z.Good) {O} (e : O = g.image Y.top ⊔ Z.bot) :
    exc (Y.top ⊓ g.preimage Z.bounds) (f.image X.top ⊔ Y.bounds) ≤ exc { Z with bot := O }.cycles { Z with bot := O }.bounds := by
  subst e
  refine (excess_mono₃ (le_inf inf_le_left ?_) ?_).trans (excess_connecting_preimage_le Y.top g Z _ _) <;> intro x m <;>
    simp only [mem_inf, mem_preimage, mem_image_sup, mem_bounds, mem_cycles] at m ⊢
  · obtain ⟨m, v, t, e⟩ := m
    exact ⟨v, ⟨t, x, m, sub_mem_comm_iff.1 e⟩, e⟩
  · obtain ⟨m, v, ⟨u, k, s, l, o⟩, e⟩ := m
    obtain ⟨a, t, e⟩ := h.mid (sub_mem m (y.top l)) (by simpa [z.sq k, h.snd.comm l] using add_mem e (z.bot o))
    exact ⟨a, t, s, l, by rwa [sub_right_comm]⟩

theorem LeftExact.excess_left₄ (h : LeftExact X Y Z f g) (x : X.Good) (y : Y.Good) {C} (l : C ≤ Y.top) :
    exc (X.top ⊓ f.preimage (Y.D.image C ⊔ Y.bot)) X.bounds ≤
      exc (g.image C ⊓ Z.cycles) Z.bounds + exc (Y.top ⊓ g.preimage Z.bounds) (f.image X.top ⊔ Y.bounds) := by
  trans exc (Y.top ⊓ g.preimage (g.image C ⊓ Z.cycles)) (f.image X.top ⊔ Y.bounds)
  · refine (excess_mono₃ (le_inf inf_le_left ?_) ?_).trans (excess_connecting_preimage_le X.top f Y _ _) <;> intro a m <;>
      simp only [mem_inf, mem_preimage, mem_image_sup, mem_bounds, mem_cycles] at m ⊢
    · obtain ⟨m, v, t, e⟩ := m
      exact ⟨v, ⟨l t, mem_image.2 ⟨v, t, rfl⟩, h.snd.top (l t), by simpa [h.zero m, h.snd.comm (l t)] using h.snd.bot e⟩, e⟩
    · obtain ⟨m, v, ⟨u, k, s, l, o⟩, e⟩ := m
      exact ⟨u, k, h.inj (sub_mem m (x.top k)) (by simpa [y.sq l, h.fst.comm k] using add_mem e (y.bot o))⟩
  · refine (excess_triangle₄ _ (Y.top ⊓ g.preimage Z.bounds) _).trans (add_le_add ?_ le_rfl)
    simp only [inf_comm Y.top]
    exact (excess_inf_right_le ..).trans (excess_preimage_le₄ ..)

end Cx

end SteinbergRankThree.Picard.Homology

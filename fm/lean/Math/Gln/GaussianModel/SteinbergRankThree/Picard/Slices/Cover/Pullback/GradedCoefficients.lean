import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.GradedPolynomialRing
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Pullback.DirectSums

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Nets.Cover
open GaussianFoundations Finset

variable {κ S : Type} [DecidableEq κ] [CommRing S] {N : Nets κ S} (X : N.Cover) {L : Lin} {D a b : κ → ℕ} {k l : X.ι → ℕ}
  {μ ν : X.ι × Fin 2 →₀ ℕ} {Z Z' : (κ → ℕ) → L.Sub Unit}

def Mon (D : κ → ℕ) := {μ : X.ι × Fin 2 →₀ ℕ // pencilDegree μ ≤ D ∘ X.π}

instance : Nonempty (X.Mon D) := ⟨0, fun _ => Nat.zero_le _⟩

instance : Fintype (X.Mon D) := Set.Finite.fintype (s := {μ | pencilDegree μ ≤ D ∘ X.π}) <|
  ((Set.finite_Iic fun v : X.ι × Fin 2 => D (X.π v.1)).preimage DFunLike.coe_injective.injOn).subset fun μ h ⟨i, c⟩ => by
    have : μ (i, 0) + μ (i, 1) ≤ D (X.π i) := h i
    fin_cases c <;> simp <;> omega

def rest (k : X.ι → ℕ) (μ : X.ι × Fin 2 →₀ ℕ) (j : κ) : ℕ := (k - pencilDegree μ) (X.exists_zero j).choose

def slot {α : Type} [Bot α] (Z : (κ → ℕ) → α) (k : X.ι → ℕ) (μ : X.ι × Fin 2 →₀ ℕ) : α :=
  if X.rest k μ ∘ X.π + pencilDegree μ = k then Z (X.rest k μ) else ⊥

def spread (D) (Z : (κ → ℕ) → L.Sub Unit) (k : X.ι → ℕ) : (Power.lin L (X.Mon D)).Sub Unit := Power.sum fun μ => X.slot Z k μ.1

open Classical in
def coef (μ : X.ι × Fin 2 →₀ ℕ) : (Unit → X.Mon D → L.M) →+ (Unit → L.M) :=
  if h : pencilDegree μ ≤ D ∘ X.π then .mk' (fun x i => x i ⟨μ, h⟩) fun _ _ => rfl else 0

def term (D) (μ : X.ι × Fin 2 →₀ ℕ) : (Unit → L.M) →+ (Unit → X.Mon D → L.M) :=
  .mk' (fun x i ν => if ν.1 = μ then x i else 0) fun _ _ => by ext i ν; by_cases h : ν.1 = μ <;> simp [h]

variable {X} {x y : Unit → X.Mon D → L.M} {v : Unit → L.M}

theorem le_of_comp (h : a ∘ X.π ≤ b ∘ X.π) : a ≤ b := fun j => by obtain ⟨i, rfl, _⟩ := X.exists_zero j; exact h i

theorem le_window (e : a ∘ X.π + pencilDegree μ = k) (l : k ≤ D ∘ X.π) : a ≤ D ∧ pencilDegree μ ≤ D ∘ X.π :=
  ⟨le_of_comp (le_self_add.trans (e.trans_le l)), le_add_self.trans (e.trans_le l)⟩

theorem rest_eq (e : a ∘ X.π + pencilDegree μ = k) : X.rest k μ = a := by
  subst e; ext j; simp [rest, (X.exists_zero j).choose_spec.1]

theorem slot_eq {α : Type} [Bot α] {Z : _ → α} (e : a ∘ X.π + pencilDegree μ = k) : X.slot Z k μ = Z a := by simp [slot, rest_eq e, e]

theorem slot_eq_bot {α : Type} [Bot α] {Z : _ → α} (e : ¬∃ a : κ → ℕ, a ∘ X.π + pencilDegree μ = k) : X.slot Z k μ = ⊥ :=
  ite_eq_right fun h => e ⟨_, h⟩

theorem slot_add {α : Type} [Bot α] {Z : _ → α} (e : k + pencilDegree ν = l) : X.slot Z l (μ + ν) = X.slot Z k μ := by
  have i (a : κ → ℕ) : a ∘ X.π + pencilDegree (μ + ν) = l ↔ a ∘ X.π + pencilDegree μ = k := by simp [← e, ← add_assoc]
  by_cases h : ∃ a : κ → ℕ, a ∘ X.π + pencilDegree μ = k
  · obtain ⟨a, h⟩ := h; rw [slot_eq h, slot_eq ((i a).2 h)]
  · rw [slot_eq_bot h, slot_eq_bot (by simpa only [i] using h)]

theorem coef_val (μ : X.Mon D) : X.coef μ.1 x = (x · μ) := by rw [coef, dite_eq_left μ.2]; rfl

theorem coef_eq_zero (h : ¬pencilDegree μ ≤ D ∘ X.π) : X.coef μ x = 0 := by rw [coef, dite_eq_right h]; rfl

theorem coef_ext (h : ∀ μ, X.coef μ x = X.coef μ y) : x = y := by
  ext i μ; exact congrFun ((coef_val μ).symm.trans ((h μ.1).trans (coef_val μ))) i

theorem coef_term (h : pencilDegree μ ≤ D ∘ X.π) : X.coef ν (X.term D μ v) = if ν = μ then v else 0 := by
  by_cases l : pencilDegree ν ≤ D ∘ X.π
  · refine (coef_val ⟨ν, l⟩).trans (funext fun i => ?_); exact (ite_apply (ν = μ) v 0 i).symm
  · rw [coef_eq_zero l, ite_eq_right (by rintro rfl; exact l h)]

theorem mem_spread : x ∈ X.spread D Z k ↔ ∀ μ, X.coef μ x ∈ X.slot Z k μ := by
  refine Power.mem_sum.trans ⟨fun h μ => ?_, fun h μ => coef_val (x := x) μ ▸ h μ.1⟩
  by_cases l : pencilDegree μ ≤ D ∘ X.π
  · exact coef_val (x := x) ⟨μ, l⟩ ▸ h ⟨μ, l⟩
  · rw [coef_eq_zero l]; exact zero_mem _

theorem spread_mono (h : Z ≤ Z') : X.spread D Z k ≤ X.spread D Z' k := fun x m => mem_spread.2 fun μ =>
  (show X.slot Z k μ ≤ X.slot Z' k μ by unfold slot; split_ifs; exacts [h _, le_rfl]) (mem_spread.1 m μ)

theorem term_mem (e : a ∘ X.π + pencilDegree μ = k) (l : k ≤ D ∘ X.π) (m : v ∈ Z a) : X.term D μ v ∈ X.spread D Z k := mem_spread.2 fun ν => by
  rw [coef_term (le_window e l).2]
  split_ifs with h
  · rwa [h, slot_eq e]
  · exact zero_mem _

theorem exists_coef (l : k ≤ D ∘ X.π) {f : (X.ι × Fin 2 →₀ ℕ) → Unit → L.M} (h : ∀ μ, f μ ∈ X.slot Z k μ) : ∃ x ∈ X.spread D Z k, ∀ μ, X.coef μ x = f μ := by
  refine ⟨fun i μ => f μ.1 i, Power.mem_sum.2 fun μ => h μ.1, fun μ => ?_⟩
  by_cases u : pencilDegree μ ≤ D ∘ X.π
  · exact coef_val ⟨μ, u⟩
  · rw [coef_eq_zero u, eq_comm, ← Lin.Sub.mem_bot, ← slot_eq_bot (Z := Z) fun ⟨a, e⟩ => u (le_window e l).2]; exact h μ

theorem sum_term (x : Unit → X.Mon D → L.M) : ∑ μ : X.Mon D, X.term D μ.1 (X.coef μ.1 x) = x := by
  ext i ν
  rw [Finset.sum_apply, Finset.sum_apply, Fintype.sum_eq_single ν, coef_val]
  exacts [ite_eq_left rfl, fun μ n => ite_eq_right fun e => n (Subtype.ext e.symm)]

@[elab_as_elim] theorem spread_induction {P : ∀ x, x ∈ X.spread D Z k → Prop} (zero : P 0 (zero_mem _))
    (add : ∀ x y m n, P x m → P y n → P (x + y) (add_mem m n))
    (term : ∀ a μ v m, a ∘ X.π + pencilDegree μ = k → v ∈ Z a → P (X.term D μ v) m) {x} (m : x ∈ X.spread D Z k) : P x m := by
  suffices ∃ m, P x m from this.2
  rw [← sum_term x]
  refine sum_induction _ (fun x => ∃ m, P x m) (fun x y h k => ⟨_, add x y _ _ h.2 k.2⟩) ⟨_, zero⟩ fun μ _ => ?_
  have m := mem_spread.1 m μ.1
  by_cases h : ∃ a : κ → ℕ, a ∘ X.π + pencilDegree μ.1 = k
  · obtain ⟨a, e⟩ := h
    refine ⟨mem_spread.2 fun ν => ?_, term a _ _ _ e (slot_eq (Z := Z) e ▸ m)⟩
    rw [coef_term μ.2]; split_ifs with h; exacts [h ▸ m, zero_mem _]
  · rw [slot_eq_bot h, Lin.Sub.mem_bot] at m
    rw [m, map_zero]; exact ⟨_, zero⟩

end SteinbergRankThree.Picard.Slices.Nets.Cover

import Mathlib.Algebra.Group.Subgroup.Basic

open scoped Classical

noncomputable section
namespace DeRhamReciprocity.F
namespace InducedCosetCombinatorics

variable {Γ : Type} [Group Γ] {I : Type}

structure Ctx (GL GM : Subgroup Γ) (σ : I → Γ) (c : Γ) : Prop where
  le : GM ≤ GL
  mem : ∀ i, σ i ∈ GL
  uniq : ∀ g ∈ GL, ∃! i, (σ i)⁻¹ * g ∈ GM
  cc : c * c = 1
  cL : ∀ g ∈ GL, c * g * c ∈ GL
  cM : ∀ h ∈ GM, c * h * c ∈ GM

def pick (P : I → Prop) (d : I) : I := if h : ∃ j, P j then h.choose else d

theorem pick_spec {P : I → Prop} (d : I) (h : ∃ j, P j) : P (pick P d) := by
  unfold pick; rw [dif_pos h]; exact h.choose_spec

def act (GM : Subgroup Γ) (σ : I → Γ) (x : Γ) (i : I) : I := pick (fun j => (σ j)⁻¹ * x * σ i ∈ GM) i

def tau (GM : Subgroup Γ) (σ : I → Γ) (c : Γ) (i : I) : I := pick (fun j => (σ j)⁻¹ * (c * σ i * c) ∈ GM) i

variable {GL GM : Subgroup Γ} {σ : I → Γ} {c : Γ}

theorem act_spec (h : Ctx GL GM σ c) {x : Γ} (hx : x ∈ GL) (i : I) : (σ (act GM σ x i))⁻¹ * x * σ i ∈ GM := by
  obtain ⟨j, hj, -⟩ := h.uniq _ (GL.mul_mem hx (h.mem i))
  exact pick_spec (P := fun j => (σ j)⁻¹ * x * σ i ∈ GM) i ⟨j, by rw [mul_assoc]; exact hj⟩

theorem act_eq (h : Ctx GL GM σ c) {x : Γ} (hx : x ∈ GL) {i j : I} (hj : (σ j)⁻¹ * x * σ i ∈ GM) :
    act GM σ x i = j := by
  have h1 := act_spec h hx i
  rw [mul_assoc] at h1 hj
  exact (h.uniq _ (GL.mul_mem hx (h.mem i))).unique h1 hj

theorem act_inv (h : Ctx GL GM σ c) {x : Γ} (hx : x ∈ GL) (j : I) : act GM σ x (act GM σ x⁻¹ j) = j := by
  apply act_eq h hx
  have := GM.inv_mem (act_spec h (GL.inv_mem hx) j)
  simpa [mul_assoc] using this

theorem act_inv' (h : Ctx GL GM σ c) {x : Γ} (hx : x ∈ GL) (i : I) : act GM σ x⁻¹ (act GM σ x i) = i := by
  have := act_inv h (GL.inv_mem hx) i
  rwa [inv_inv] at this

theorem tau_spec (h : Ctx GL GM σ c) (i : I) : (σ (tau GM σ c i))⁻¹ * (c * σ i * c) ∈ GM := by
  obtain ⟨j, hj, -⟩ := h.uniq _ (h.cL _ (h.mem i))
  exact pick_spec (P := fun j => (σ j)⁻¹ * (c * σ i * c) ∈ GM) i ⟨j, hj⟩

theorem tau_eq (h : Ctx GL GM σ c) {i j : I} (hj : (σ j)⁻¹ * (c * σ i * c) ∈ GM) : tau GM σ c i = j :=
  (h.uniq _ (h.cL _ (h.mem i))).unique (tau_spec h i) hj

theorem c_inv (h : Ctx GL GM σ c) : c⁻¹ = c := inv_eq_of_mul_eq_one_right h.cc

theorem c_cancel (h : Ctx GL GM σ c) (y : Γ) : c * (c * y) = y := by
  rw [← mul_assoc, h.cc, one_mul]

theorem word (h : Ctx GL GM σ c) (a b s t g : Γ) :
    a⁻¹ * (c * g * c) * b = (a⁻¹ * (c * s * c)) * (c * (s⁻¹ * g * t) * c) * (b⁻¹ * (c * t * c))⁻¹ := by
  simp only [mul_inv_rev, inv_inv, mul_assoc, c_inv h, c_cancel h, mul_inv_cancel_left, inv_mul_cancel_left]

theorem tau_tau (h : Ctx GL GM σ c) (i : I) : tau GM σ c (tau GM σ c i) = i := by
  apply tau_eq h
  have := GM.inv_mem (h.cM _ (tau_spec h i))
  convert this using 1
  simp only [mul_inv_rev, inv_inv, mul_assoc, c_inv h, c_cancel h, mul_inv_cancel_left, inv_mul_cancel_left]

theorem tau_act (h : Ctx GL GM σ c) {g : Γ} (hg : g ∈ GL) (i : I) :
    act GM σ (c * g * c)⁻¹ (tau GM σ c (act GM σ g i)) = tau GM σ c i := by
  have hx : c * g * c ∈ GL := h.cL g hg
  apply act_eq h (GL.inv_mem hx)
  have h1 : (σ (tau GM σ c (act GM σ g i)))⁻¹ * (c * g * c) * σ (tau GM σ c i) ∈ GM := by
    rw [word h _ _ (σ (act GM σ g i)) (σ i) g]
    exact GM.mul_mem (GM.mul_mem (tau_spec h _) (h.cM _ (act_spec h hg i))) (GM.inv_mem (tau_spec h i))
  have := GM.inv_mem h1
  simpa [mul_assoc] using this

end InducedCosetCombinatorics
end DeRhamReciprocity.F

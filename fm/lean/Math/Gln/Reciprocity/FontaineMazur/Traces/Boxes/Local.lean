import Gln.Reciprocity.FontaineMazur.Traces.Boxes.ShearOrder

noncomputable section

open CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Traces.Points.Pairing

open Boxes

variable {P : Points} {V : Type} [AddCommGroup V] [Finite V] {θ θ' : ℝ} {T T' : V → V}
  {x y y' : P.Point V} {β : P.Pairing}

theorem Below.mono (h : β.Below θ T x y) (le : θ ≤ θ') : β.Below θ' T x y := fun z =>
  (h z).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le
    (EuclideanCone.norm_nonneg _)) (EuclideanCone.norm_nonneg _))

private theorem pair_relabel_right (e : Equiv.Perm (V × V)) (z w : P.Point (V × V)) :
    β.pair z (P.relabel e w) = β.pair (P.relabel e.symm z) w := by
  rw [← Boxes.pair_relabel β e.symm, Boxes.relabel_symm_relabel]

theorem below_zero : β.Below 0 0 x y := fun z => by
  have : shear (0 : V → V) = .refl _ := by ext <;> simp
  simp [this, Boxes.relabel_refl]

theorem Below.add (h : β.Below θ T x y) (h' : β.Below θ' T' x y) :
    β.Below (θ + θ') (T + T') x y := fun z => by
  have e : shear (T + T') = (shear T).trans (shear T') := by ext <;> simp [add_assoc]
  have := h (P.relabel (shear T').symm z)
  rw [← pair_relabel_right, ← pair_relabel_right, P.relabel_relabel, ← e, Boxes.norm_relabel] at this
  exact (abs_sub_le _ _ _).trans ((add_le_add this (h' z)).trans_eq (by ring))

theorem Below.finset_sum {ι : Type} (s : Finset ι) {θ : ι → ℝ} {T : ι → V → V}
    (h : ∀ i ∈ s, β.Below (θ i) (T i) x y) : β.Below (∑ i ∈ s, θ i) (∑ i ∈ s, T i) x y := by
  induction s using Finset.cons_induction with
  | empty => exact below_zero
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

theorem Below.of_relabel {g : Equiv.Perm V} (h : β.Below θ T x (P.relabel g y)) :
    β.Below θ (T ∘ g) x y := fun z => by
  have e : P.sum x (P.relabel g y) = P.relabel ((Equiv.refl V).prodCongr g) (P.sum x y) := by
    rw [P.relabel_prodCongr, Boxes.relabel_refl]
  have := h (P.relabel ((Equiv.refl V).prodCongr g) z)
  rwa [e, Boxes.relabel_comm (e := (Equiv.refl V).prodCongr g) (f := shear T) (e' := shear (T ∘ g))
    (f' := (Equiv.refl V).prodCongr g) fun _ => rfl, Boxes.pair_relabel, Boxes.pair_relabel,
    Boxes.norm_relabel] at this

theorem Below.relabel {g : Equiv.Perm V} (h : β.Below θ g x y) : β.Below θ id x (P.relabel g y) := by
  rw [← Boxes.relabel_symm_relabel g y] at h
  simpa using h.of_relabel

theorem Below.below_of_disagreement_le (h : β.Below θ T x y)
    (near : β.dis y y' ≤ θ' * ‖P.whole V‖ ∨ β.dis y' y ≤ θ' * ‖P.whole V‖) :
    β.Below (θ + 2 * θ') T x y' := fun z => by
  have dis_eq (a b : P.Point V) : β.dis (P.sum x a) (P.sum x b) = β.dis a b := by
    simp only [dis, Boxes.norm_sum_sq, Boxes.pair_sum, Boxes.pair_self]
    ring_nf
  have key (z) : |β.pair z (P.sum x y) - β.pair z (P.sum x y')| ≤ ‖z‖ * (θ' * ‖P.whole V‖) := by
    have := EuclideanCone.norm_nonneg z
    obtain near | near := near
    · grw [Boxes.abs_pair_sub_le_norm_mul_pairingDist, dis_eq, near]
    · grw [abs_sub_comm, Boxes.abs_pair_sub_le_norm_mul_pairingDist, dis_eq, near]
  have h₁ := key (P.relabel (shear T).symm z)
  rw [← pair_relabel_right, ← pair_relabel_right, Boxes.norm_relabel] at h₁
  have h₂ := key z
  have h₃ := h z
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

theorem rel_le_of_relation (β : P.Pairing) [β.KeepsMass] {r : ℕ} {F : ℕ → Equiv.Perm V}
    {c : ℕ → V → V} {y : ℕ → P.Point V} {y₀ : P.Point V} (pos : 0 < ‖P.whole V‖)
    (relation : ∀ v, F r v = ∑ i ∈ Finset.range r, c i (F i v)) (hx : P.IsBox θ x)
    (hy : P.IsBox θ (y r)) (below : ∀ i < r, P.Below θ (c i) x (y i)) :
    β.rel x (y r) ≤ 22 * (r + 1) * θ * ‖P.whole V‖ ^ 2 +
      44 * ‖P.whole V‖ * ∑ i ∈ Finset.range (r + 1), β.dis (y i) (P.relabel (F i) y₀) := by
  let d (i) := β.dis (y i) (P.relabel (F i) y₀) / ‖P.whole V‖
  have near (i) : β.dis (y i) (P.relabel (F i) y₀) = d i * ‖P.whole V‖ :=
    (div_mul_cancel₀ _ pos.ne').symm
  have nonneg (i) : 0 ≤ d i := div_nonneg (Real.sqrt_nonneg _) pos.le
  have sum := Below.finset_sum (Finset.range r) fun i hi =>
    (((below i (Finset.mem_range.1 hi)).atPlace β).below_of_disagreement_le (.inl (near i).le)).of_relabel
  rw [show ∑ i ∈ Finset.range r, c i ∘ F i = F r from funext fun v => by simp [relation]] at sum
  have := hx.nonneg
  have le : θ ≤ ∑ i ∈ Finset.range (r + 1), (θ + 2 * d i) := by
    rw [Finset.sum_range_succ]
    linarith [nonneg r, Finset.sum_nonneg (s := .range r) (f := fun i => θ + 2 * d i)
      fun i _ => by linarith [nonneg i]]
  refine (β.rel_le_of_below (hx.mono le) (hy.mono le)
    ((sum.relabel.below_of_disagreement_le (.inr (near r).le)).mono ?_)).trans_eq ?_
  · rw [Finset.sum_range_succ]
    linarith
  · simp only [near, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

end FontaineMazurTheory.Traces.Points.Pairing

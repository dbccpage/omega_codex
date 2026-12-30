import Mathlib

noncomputable section

namespace GaussianVarieties.Young
open Equiv Finset

variable {α β ι M : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [AddCommGroup M] [Module ℝ M] (w : ι → ℕ)

open scoped Classical in
def sign (f : α → ι) (σ : Perm α) : ℝ :=
  if h : ∀ k, f (σ k) = f k then (Perm.sign (σ.subtypePerm (p := fun k => Odd (w (f k))) fun k => by rw [h]) : ℤ) else 0

def Obeys (f : α → ι) (u : Perm α → M) : Prop := ∀ σ k l, k ≠ l → f k = f l → u (σ * swap k l) = (-1 : ℝ) ^ w (f k) • u σ

variable {w} {f : α → ι} {σ τ : Perm α}

theorem sign_eq_zero (h : ¬∀ k, f (σ k) = f k) : sign w f σ = 0 := dite_eq_right h

@[simp] theorem sign_one : sign w f 1 = 1 := by simp [sign]; exact Perm.sign_one

theorem sign_const (i : ι) : sign w (fun _ : α => i) σ = (σ.sign : ℤ) ^ w i := by
  rw [sign, dite_eq_left fun _ => rfl]
  rcases (w i).even_or_odd with h | h
  · rw [show Perm.subtypePerm _ _ = 1 from Equiv.ext fun x => absurd x.2 (by simpa), Perm.sign_one]
    rcases Int.units_eq_one_or σ.sign with e | e <;> simp [e, h]
  · rw [Perm.sign_subtypePerm _ _ fun _ _ => h]
    rcases Int.units_eq_one_or σ.sign with e | e <;> simp [e, h]

theorem sign_mul (h : ∀ k, f (τ k) = f k) : sign w f (σ * τ) = sign w f σ * sign w f τ := by
  have e : (∀ k, f ((σ * τ) k) = f k) ↔ ∀ k, f (σ k) = f k := by rw [← τ.forall_congr_right (q := fun k => f (σ k) = f k)]; simp [h]
  by_cases s : ∀ k, f (σ k) = f k
  · rw [sign, sign, sign, dite_eq_left (e.2 s), dite_eq_left s, dite_eq_left h, ← Int.cast_mul, ← Units.val_mul, ← map_mul]; rfl
  · rw [sign_eq_zero s, sign_eq_zero (mt e.1 s), zero_mul]

theorem sign_permCongr (e : α ≃ β) (f : β → ι) : sign w f (e.permCongr σ) = sign w (f ∘ e) σ := by
  classical
  unfold sign
  refine dite_congr (by rw [← e.forall_congr_right]; simp) (fun h => ?_) fun _ => rfl
  congr 2
  exact (Perm.sign_eq_sign_of_equiv _ _ (e.subtypeEquiv fun _ => .rfl) fun x => by simp).symm

theorem sign_conj : sign w f (τ * σ * τ⁻¹) = sign w (f ∘ τ) σ := sign_permCongr τ f

theorem sign_comm (h : ∀ k, f (τ k) = f k) : sign w f (τ * σ) = sign w f (σ * τ) := by
  simpa [Function.comp_def, h, mul_assoc] using sign_conj (w := w) (f := f) (τ := τ) (σ := σ * τ)

theorem sign_sumCongr (g : β → ι) (τ : Perm β) : sign w (Sum.elim f g) (σ.sumCongr τ) = sign w f σ * sign w g τ := by
  by_cases s : ∀ k, f (σ k) = f k
  on_goal 2 => rw [sign_eq_zero s, sign_eq_zero fun h => s fun k => h (.inl k), zero_mul]
  by_cases t : ∀ k, g (τ k) = g k
  on_goal 2 => rw [sign_eq_zero t, sign_eq_zero fun h => t fun k => h (.inr k), mul_zero]
  rw [sign, sign, sign, dite_eq_left s, dite_eq_left t, dite_eq_left (by simp [s, t]), ← Int.cast_mul, ← Units.val_mul, ← Perm.sign_sumCongr]
  congr 2
  exact Perm.sign_eq_sign_of_equiv _ _ subtypeSum (by rintro ⟨_ | _, _⟩ <;> rfl)

theorem obeys_sign : Obeys w f (sign w f) := fun σ k l n e => by
  rw [sign_mul (apply_swap_eq_self e), mul_comm, sign, dite_eq_left (apply_swap_eq_self e), smul_eq_mul]
  congr 1
  rcases (w (f k)).even_or_odd with h | h
  · rw [show Perm.subtypePerm _ _ = 1 from Equiv.ext fun x => Subtype.ext (swap_apply_of_ne_of_ne (by grind) (by grind))]
    simp [h]
  · rw [show Perm.subtypePerm _ _ = swap ⟨k, h⟩ ⟨l, e ▸ h⟩ from Equiv.ext fun x => Subtype.ext (by rw [Subtype.val_injective.map_swap]; rfl)]
    simp [h, n]

theorem Obeys.mul {u : Perm α → M} (o : Obeys w f u) (h : ∀ k, f (τ k) = f k) : u (σ * τ) = sign w f τ • u σ := by
  induction n : #τ.support using Nat.strong_induction_on generalizing σ τ with | _ m ih
  obtain rfl | e := eq_or_ne τ 1
  · simp
  obtain ⟨k, e⟩ : ∃ k, τ k ≠ k := DFunLike.ne_iff.1 e
  have s := apply_swap_eq_self (h k).symm
  have := ih _ (n ▸ Perm.card_support_swap_mul e) (σ := σ * swap k (τ k)) (by simp [s, h]) rfl
  rw [mul_assoc, swap_mul_self_mul, sign_comm s, obeys_sign _ _ _ (Ne.symm e) (h k).symm, o _ _ _ (Ne.symm e) (h k).symm] at this
  rw [this, smul_smul, smul_eq_mul, mul_right_comm, ← mul_pow]; simp

variable (w) in
def Kills (c : Perm α → ℝ) (f : α → ι) : Prop := ∀ σ, ∑ π, c π * sign w f (σ * π) = 0

variable {c : Perm α → ℝ}

theorem Kills.sum (h : Kills w c f) {u : Perm α → M} (o : Obeys w f u) : ∑ π, c π • u π = 0 := by
  classical
  have (π : Perm α) : (#{τ : Perm α | ∀ k, f (τ k) = f k} : ℝ) • u π = ∑ σ, sign w f (σ * π) • u σ⁻¹ := by
    rw [Nat.cast_smul_eq_nsmul, ← sum_const, sum_filter, ← Equiv.sum_comp (.mulRight π)]
    refine sum_congr rfl fun σ _ => ?_
    split_ifs with h
    exacts [by simpa using o.mul h (σ := σ⁻¹), by simp [sign_eq_zero (σ := σ * π) h]]
  rw [← smul_eq_zero_iff_right (Nat.cast_ne_zero (R := ℝ).2 (card_ne_zero_of_mem (s := {τ : Perm α | ∀ k, f (τ k) = f k}) (a := 1) (by simp))), smul_sum]
  simp only [smul_comm (_ : ℝ) (c _), this, smul_sum]
  exact sum_comm.trans (by simp [smul_smul, ← sum_smul, h _])

variable {A : Type*} [CommRing A] [Algebra ℝ A]

variable (w) in
def RankOne (t : ι → α → α → A) : Prop := ∀ a i j k l, t a i j * t a k l = (-1 : ℝ) ^ w a • (t a i l * t a k j)

theorem RankOne.obeys {t : ι → α → α → A} (r : RankOne w t) (f : α → ι) : Obeys w f fun σ => ∏ k, t (f k) k (σ k) := fun σ k l n h => by
  simp only [← prod_mul_prod_compl {k, l}, prod_pair n, ← smul_mul_assoc]
  exact congr($(by simpa [h] using r ..) * $(prod_congr rfl (by simp +contextual [swap_apply_of_ne_of_ne])))

open scoped Classical in
theorem RankOne.immanant [Fintype ι] {t : ι → α → α → A} (r : RankOne w t) (h : ∀ f, Kills w c f) : ∑ σ, c σ • ∏ k, ∑ a, t a k (σ k) = 0 := by
  simp only [Fintype.prod_sum, smul_sum]
  exact sum_comm.trans (sum_eq_zero fun f _ => (h f).sum (r.obeys f))

end GaussianVarieties.Young

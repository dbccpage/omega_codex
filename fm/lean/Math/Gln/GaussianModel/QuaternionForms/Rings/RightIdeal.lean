import Gln.GaussianModel.QuaternionForms.Foundations.Ring

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function MulOpposite
open scoped Pointwise

variable {A B C : Type} [Ring A] [Ring B] [Ring C] {a b c : A}

abbrev RIdeal (A : Type) [Ring A] := Submodule Aᵐᵒᵖ A

def img (a : A) : RIdeal A := Submodule.span Aᵐᵒᵖ {a}

variable {I J : RIdeal A}

theorem RIdeal.mul_mem (h : a ∈ I) (b : A) : a * b ∈ I := I.smul_mem (op b) h
theorem RIdeal.mem_of_dvd (h : a ∈ I) (d : a ∣ b) : b ∈ I := by obtain ⟨c, rfl⟩ := d; exact RIdeal.mul_mem h c
theorem RIdeal.eq_top_iff : I = ⊤ ↔ 1 ∈ I := ⟨by simp +contextual, fun h => _root_.eq_top_iff.2 fun a _ => by simpa using RIdeal.mul_mem h a⟩

def RIdeal.mk' (s : Set A) (zero : 0 ∈ s) (add : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s) (mul : ∀ a ∈ s, ∀ b, a * b ∈ s) : RIdeal A :=
  ⟨⟨⟨s, fun h k => add _ h _ k⟩, zero⟩, fun _ _ h => mul _ h _⟩

@[simp] theorem RIdeal.mem_mk' {s : Set A} {h k l} : a ∈ RIdeal.mk' s h k l ↔ a ∈ s := .rfl

theorem mem_img : b ∈ img a ↔ a ∣ b := by simp [img, Submodule.mem_span_singleton, Dvd.dvd, eq_comm]
@[simp] theorem self_mem_img (a : A) : a ∈ img a := mem_img.2 dvd_rfl
@[simp] theorem mul_mem_img (a b : A) : a * b ∈ img a := mem_img.2 (dvd_mul_right a b)
@[simp] theorem img_le : img a ≤ I ↔ a ∈ I := Submodule.span_singleton_le_iff_mem ..
theorem img_le_img : img b ≤ img a ↔ a ∣ b := img_le.trans mem_img
theorem img_eq_img : img a = img b ↔ b ∣ a ∧ a ∣ b := by simp only [le_antisymm_iff, img_le_img]
@[simp] theorem img_zero : img (0 : A) = ⊥ := by simp [img]
@[simp] theorem img_one : img (1 : A) = ⊤ := RIdeal.eq_top_iff.2 (self_mem_img 1)
@[simp] theorem img_neg : img (-a) = img a := by simp [img_eq_img]
@[simp] theorem img_eq_bot : img a = ⊥ ↔ a = 0 := by simp [img]
theorem img_mul_unit (u : IsUnit b) : img (a * b) = img a := by simp [img_eq_img, u.mul_right_dvd]
theorem img_unit (u : IsUnit a) : img a = ⊤ := RIdeal.eq_top_iff.2 (mem_img.2 u.dvd)
theorem mem_img_idem (e : a * a = a) : b ∈ img a ↔ a * b = b := mem_img.trans ⟨fun ⟨c, h⟩ => by rw [h, ← mul_assoc, e], fun h => ⟨b, h.symm⟩⟩

theorem mem_img_sup : c ∈ img a ⊔ I ↔ ∃ x, c - a * x ∈ I := by
  simp only [Submodule.mem_sup, mem_img]
  exact ⟨by rintro ⟨_, ⟨x, rfl⟩, y, h, rfl⟩; exact ⟨x, by simpa⟩, fun ⟨x, h⟩ => ⟨_, ⟨x, rfl⟩, _, h, by simp⟩⟩

theorem mem_img_sup_img : c ∈ img a ⊔ img b ↔ ∃ x y, c = a * x + b * y := by simp [mem_img_sup, mem_img, Dvd.dvd, sub_eq_iff_eq_add']

theorem mem_iSup_img {ι : Type*} [Fintype ι] {a : ι → A} : c ∈ ⨆ i, img (a i) ↔ ∃ x : ι → A, c = ∑ i, a i * x i := by
  simp only [img, ← Submodule.span_range_eq_iSup, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨x, h⟩ => ⟨fun i => (x i).unop, h.symm⟩, fun ⟨x, h⟩ => ⟨fun i => op (x i), h.symm⟩⟩

theorem RIdeal.mem_smul : b ∈ a • I ↔ ∃ c ∈ I, a * c = b := .rfl
theorem RIdeal.mul_mem_smul (a : A) (h : b ∈ I) : a * b ∈ a • I := ⟨b, h, rfl⟩
theorem RIdeal.smul_le : a • I ≤ J ↔ ∀ b ∈ I, a * b ∈ J := by simp [SetLike.le_def, RIdeal.mem_smul]
@[simp] theorem smul_img (a b : A) : a • img b = img (a * b) := by simp [img, Submodule.smul_span]

def RIdeal.colon (I : RIdeal A) (a : A) : RIdeal A :=
  .mk' {b | a * b ∈ I} (by simp) (fun _ h _ k => by simpa [mul_add] using add_mem h k) fun _ h b => by simpa [mul_assoc] using RIdeal.mul_mem h b

@[simp] theorem RIdeal.mem_colon : b ∈ RIdeal.colon I a ↔ a * b ∈ I := .rfl

def RIdeal.stab (I : RIdeal A) : Subring A where
  carrier := {a | ∀ b ∈ I, a * b ∈ I}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' h k b m := by simpa [add_mul] using add_mem (h b m) (k b m)
  mul_mem' h k b m := by simpa [mul_assoc] using h _ (k b m)
  neg_mem' := by simp

theorem RIdeal.mem_stab : a ∈ RIdeal.stab I ↔ ∀ b ∈ I, a * b ∈ I := .rfl
theorem RIdeal.mem_stab_iff_le : a ∈ RIdeal.stab I ↔ I ≤ RIdeal.colon I a := .rfl
theorem RIdeal.mem_stab_img : a ∈ RIdeal.stab (img b) ↔ b ∣ a * b := by rw [mem_stab_iff_le, img_le, mem_colon, mem_img]
theorem _root_.Commute.mem_stab (h : Commute a b) : a ∈ RIdeal.stab (img b) := RIdeal.mem_stab_img.2 ⟨a, h⟩
@[simp] theorem RIdeal.mem_stab_top : a ∈ RIdeal.stab ⊤ := by simp [mem_stab]
@[simp] theorem RIdeal.mem_stab_bot : a ∈ RIdeal.stab ⊥ := by simp [mem_stab]
theorem RIdeal.mem_stab_inf (h : a ∈ stab I) (k : a ∈ stab J) : a ∈ stab (I ⊓ J) := fun b m => ⟨h b m.1, k b m.2⟩

theorem RIdeal.mem_stab_sup (h : a ∈ stab I) (k : a ∈ stab J) : a ∈ stab (I ⊔ J) :=
  mem_stab_iff_le.2 (sup_le (fun b m => Submodule.mem_sup_left (h b m)) fun b m => Submodule.mem_sup_right (k b m))

theorem RIdeal.mem_stab_iSup {ι : Sort*} {I : ι → RIdeal A} (h : ∀ i, a ∈ stab (I i)) : a ∈ stab (⨆ i, I i) :=
  mem_stab_iff_le.2 (iSup_le fun i b m => Submodule.mem_iSup_of_mem i (h i b m))

section
variable {F G : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] [FunLike G B C] [NonUnitalRingHomClass G B C] (φ : F) {K : RIdeal B}

def RIdeal.push (φ : F) (I : RIdeal A) : RIdeal B := Submodule.span Bᵐᵒᵖ (φ '' I)

def RIdeal.pull (φ : F) (K : RIdeal B) : RIdeal A :=
  .mk' (φ ⁻¹' K) (by simp) (fun _ h _ k => by simpa using K.add_mem h k) fun _ h b => by simpa using RIdeal.mul_mem (I := K) h (φ b)

namespace RIdeal

@[simp] theorem mem_pull : a ∈ pull φ K ↔ φ a ∈ K := .rfl
theorem gc : GaloisConnection (push φ) (pull φ) := fun _ _ => Submodule.span_le.trans image_subset_iff
theorem push_le : push φ I ≤ K ↔ ∀ a ∈ I, φ a ∈ K := gc φ I K
theorem mem_push (h : a ∈ I) : φ a ∈ push φ I := (gc φ).le_u_l I h
@[gcongr] theorem push_mono (h : I ≤ J) : push φ I ≤ push φ J := (gc φ).monotone_l h
@[simp] theorem push_sup : push φ (I ⊔ J) = push φ I ⊔ push φ J := (gc φ).l_sup
@[simp] theorem push_iSup {ι : Sort*} (I : ι → RIdeal A) : push φ (⨆ i, I i) = ⨆ i, push φ (I i) := (gc φ).l_iSup
@[simp] theorem push_bot : push φ ⊥ = ⊥ := (gc φ).l_bot
@[simp] theorem push_img : push φ (img a) = img (φ a) := eq_of_forall_ge_iff fun K => by simp [gc φ _ K]
@[simp] theorem push_top : push φ ⊤ = img (φ 1) := by rw [← img_one, push_img]

theorem push_push {H : Type*} [FunLike H A C] [NonUnitalRingHomClass H A C] (ψ : G) (χ : H) (e : ∀ a, ψ (φ a) = χ a) :
    push ψ (push φ I) = push χ I :=
  eq_of_forall_ge_iff fun K => by rw [gc ψ _ K, push_le, push_le]; simp [e]

end RIdeal
end

variable [MulSemiringAction 𝔖 A] {g : 𝔖} {γ : Type*} [MulAction 𝔖 γ] {z : γ}

instance RIdeal.copies : MulAction 𝔖 (RIdeal A) where
  smul g I := RIdeal.pull (MulSemiringAction.toRingHom 𝔖 A g⁻¹) I
  one_smul I := by ext a; change (1 : 𝔖)⁻¹ • a ∈ I ↔ _; simp
  mul_smul g h I := by ext a; change (g * h)⁻¹ • a ∈ I ↔ h⁻¹ • g⁻¹ • a ∈ I; simp [mul_smul]

namespace RIdeal

theorem mem_copy : a ∈ g • I ↔ g⁻¹ • a ∈ I := .rfl
@[simp] theorem smul_mem_copy : g • a ∈ g • I ↔ a ∈ I := by simp [mem_copy]
theorem copy_le : g • I ≤ J ↔ ∀ a ∈ I, g • a ∈ J := by rw [SetLike.le_def, (MulAction.surjective g).forall]; simp
@[simp] theorem copy_le_copy : g • I ≤ g • J ↔ I ≤ J := by rw [copy_le]; simp [SetLike.le_def]
theorem copy_eq_push : g • I = push (MulSemiringAction.toRingHom 𝔖 A g) I := eq_of_forall_ge_iff fun K => by simp [copy_le, push_le]
@[simp] theorem copy_img : g • img a = img (g • a) := by simp [copy_eq_push]
@[simp] theorem copy_sup : g • (I ⊔ J) = g • I ⊔ g • J := by simp [copy_eq_push]
@[simp] theorem copy_iSup {ι : Sort*} (I : ι → RIdeal A) : g • ⨆ i, I i = ⨆ i, g • I i := by simp [copy_eq_push]
@[simp] theorem copy_inf : g • (I ⊓ J) = g • I ⊓ g • J := rfl
@[simp] theorem copy_top : g • (⊤ : RIdeal A) = ⊤ := rfl
@[simp] theorem copy_bot : g • (⊥ : RIdeal A) = ⊥ := by simp [copy_eq_push]
theorem sup_apart (h : I ⫫ z) (k : J ⫫ z) : I ⊔ J ⫫ z := h.of₂ k (by simp +contextual)
theorem inf_apart (h : I ⫫ z) (k : J ⫫ z) : I ⊓ J ⫫ z := h.of₂ k (by simp +contextual)

end RIdeal

theorem img_apart (h : a ⫫ z) : img a ⫫ z := h.of (by simp +contextual)

theorem exists_img_apart [Nominal A] (h : img a ⫫ z) : ∃ g : 𝔖, img (g • a) = img a ∧ g • a ⫫ z := by simpa using h.exists_copy a

theorem mem_stab_of_apart {R : Type} [NRing R] {a b : R} (h : img b ⫫ a) : a ∈ RIdeal.stab (img b) :=
  let ⟨_, e, k⟩ := exists_img_apart h; e ▸ (NRing.commute k.symm).mem_stab

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first | apply img_apart | apply RIdeal.sup_apart | apply RIdeal.inf_apart)

end QuaternionForms

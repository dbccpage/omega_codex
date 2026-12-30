import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GradedSubmodules

noncomputable section

namespace FormsAsCovers.Summit.Products

open GaussianFoundations.Laurent QuaternionForms

variable {K V U V' U' : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup U] [Module Kᵐᵒᵖ U]
  [AddCommGroup V'] [Module Kᵐᵒᵖ V'] [AddCommGroup U'] [Module Kᵐᵒᵖ U'] {A A' B B' C : Submodule Kᵐᵒᵖ V}

def xs (A B : Submodule Kᵐᵒᵖ V) : ℝ := (Rk A B).toReal

theorem relLength_nonneg (A B : Submodule Kᵐᵒᵖ V) : 0 ≤ xs A B := ENNReal.toReal_nonneg

theorem relLength_eq_zero_of_le (h : A ≤ B) : xs A B = 0 := congrArg ENNReal.toReal (Rk.eq_zero h)

theorem relLength_map_left (f : V →ₗ[Kᵐᵒᵖ] U) (A B) : xs (Submodule.map f A) B = xs A (B.comap f) := congrArg _ (Rk.map_left ..)

@[simp] theorem relLength_sup_self (A B : Submodule Kᵐᵒᵖ V) : xs (A ⊔ B) B = xs A B := congrArg _ (Rk.sup_self ..)

@[simp] theorem relLength_self_inf (A B : Submodule Kᵐᵒᵖ V) : xs A (A ⊓ B) = xs A B := congrArg ENNReal.toReal (Rk.self_inf ..)

variable [Module.Finite Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ U] [Module.Finite Kᵐᵒᵖ V']

theorem Rk_finite (A B : Submodule Kᵐᵒᵖ V) : Rk A B ≠ ⊤ := ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top B) (Rk.mono_left le_top)

theorem relLength_mono₂ (a : A ≤ A') (b : B' ≤ B) : xs A B ≤ xs A' B' := ENNReal.toReal_mono (Rk_finite _ _) (Rk.mono a b)

theorem relLength_sup₂ (A A' B : Submodule Kᵐᵒᵖ V) : xs (A ⊔ A') B = xs A B + xs A' (A ⊔ B) :=
  (congrArg _ (Rk.sup_left ..)).trans (ENNReal.toReal_add (Rk_finite _ _) (Rk_finite _ _))

theorem excess_eq_sup_bot_sub_bot (A B : Submodule Kᵐᵒᵖ V) : xs A B = xs (A ⊔ B) ⊥ - xs B ⊥ := by rw [sup_comm, relLength_sup₂]; simp

theorem relLength_of_le₂ (h : B ≤ A) : xs A B = xs A ⊥ - xs B ⊥ := by rw [excess_eq_sup_bot_sub_bot, sup_of_le_left h]

theorem relLength_eq_sub_inf (A B : Submodule Kᵐᵒᵖ V) : xs A B = xs A ⊥ - xs (A ⊓ B) ⊥ := by rw [← relLength_of_le₂ inf_le_left, relLength_self_inf]

theorem relLength_sup_le₂ (A A' B : Submodule Kᵐᵒᵖ V) : xs (A ⊔ A') B ≤ xs A B + xs A' B := by
  rw [relLength_sup₂]; linarith [relLength_mono₂ (le_refl A') (le_sup_right (a := A) (b := B))]

theorem relLength_triangle₂ (A B C : Submodule Kᵐᵒᵖ V) : xs A C ≤ xs A B + xs B C := by
  linarith [relLength_sup₂ B A C, relLength_mono₂ (le_sup_right (a := B) (b := A)) (le_refl C), relLength_mono₂ (le_refl A) (le_sup_left (a := B) (b := C))]

theorem relLength_inf_le₂ (A B B' : Submodule Kᵐᵒᵖ V) : xs A (B ⊓ B') ≤ xs A B + xs A B' :=
  ENNReal.toReal_le_add (Rk.inf_le_add ..) (Rk_finite _ _) (Rk_finite _ _)

omit [Module.Finite Kᵐᵒᵖ U] in
theorem relLength_map_le₂ (f : V →ₗ[Kᵐᵒᵖ] U) (A B) : xs (Submodule.map f A) (.map f B) ≤ xs A B := ENNReal.toReal_mono (Rk_finite _ _) (Rk.map_le ..)

omit [Module.Finite Kᵐᵒᵖ U] in
theorem relLength_comap_le₂ (f : U →ₗ[Kᵐᵒᵖ] V) (A B) : xs (Submodule.comap f A) (.comap f B) ≤ xs A B := ENNReal.toReal_mono (Rk_finite _ _) (Rk.comap_le ..)

theorem relLength_iSup_le_sum {κ : Type*} [Fintype κ] (A : κ → Submodule Kᵐᵒᵖ V) (B) : xs (⨆ i, A i) B ≤ ∑ i, xs (A i) B :=
  (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => Rk_finite (A i) B) (Rk.iSup_le_sum A B)).trans_eq (ENNReal.toReal_sum fun i _ => Rk_finite (A i) B)

theorem relLength_pi₂ {κ : Type} [Fintype κ] {V : κ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module Kᵐᵒᵖ (V i)] [∀ i, Module.Finite Kᵐᵒᵖ (V i)]
    (A B : ∀ i, Submodule Kᵐᵒᵖ (V i)) : xs (.pi .univ A) (.pi .univ B) = ∑ i, xs (A i) (B i) :=
  (congrArg _ (Rk.pi ..)).trans (ENNReal.toReal_sum fun _ _ => Rk_finite _ _)

theorem relLength_index (f : V →ₗ[Kᵐᵒᵖ] U) : xs f.ker ⊥ + xs (⊤ : Submodule Kᵐᵒᵖ U) ⊥ = xs ⊤ f.range + xs (⊤ : Submodule Kᵐᵒᵖ V) ⊥ := by
  have := relLength_map_left f ⊤ ⊥
  rw [Submodule.map_top, Submodule.comap_bot] at this
  linarith [relLength_of_le₂ (le_top (a := f.ker)), relLength_of_le₂ (le_top (a := f.range))]

theorem relLength_map_inf_comap_le {f : V →ₗ[Kᵐᵒᵖ] U} {f' : V' →ₗ[Kᵐᵒᵖ] U'} {z : V →ₗ[Kᵐᵒᵖ] V'} {z' : U →ₗ[Kᵐᵒᵖ] U'} (h : f' ∘ₗ z = z' ∘ₗ f) (A A' B B') :
    xs (A' ⊓ .comap f' B') (.map z (A ⊓ .comap f B)) ≤ xs A' (.map z A) + xs (.comap z' B') B := by
  refine (relLength_triangle₂ _ (.map z A ⊓ .comap f' B') _).trans (add_le_add ?_ ?_)
  · linarith [relLength_inf_le₂ (A' ⊓ .comap f' B') (.map z A) (.comap f' B'), relLength_eq_zero_of_le (inf_le_right (a := A') (b := .comap f' B')),
      relLength_mono₂ (inf_le_left (a := A') (b := .comap f' B')) (le_refl (.map z A))]
  · rw [Submodule.map_inf_eq_map_inf_comap, ← Submodule.comap_comp, h, Submodule.comap_comp]
    refine (relLength_map_le₂ ..).trans ((relLength_inf_le₂ ..).trans ?_)
    rw [relLength_eq_zero_of_le inf_le_left, zero_add]
    exact (relLength_mono₂ inf_le_right le_rfl).trans (relLength_comap_le₂ ..)

end FormsAsCovers.Summit.Products

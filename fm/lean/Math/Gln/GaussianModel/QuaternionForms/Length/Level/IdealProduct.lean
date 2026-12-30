import Gln.GaussianModel.QuaternionForms.Length.Rank.Theorems
import Gln.GaussianModel.QuaternionForms.ValuedField.Row.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MulOpposite Filter Topology Submodule
open scoped ENNReal Pointwise

variable {E M N ι : Type} [VField E] [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [AddCommGroup N] [Module (𝒪 E)ᵐᵒᵖ N]
  {X X' Y Y' Z : Submodule (𝒪 E)ᵐᵒᵖ M} {x : M} {a b c e : 𝒪 E} {s t : ℝ} {α : Type*} (f : M →ₗ[(𝒪 E)ᵐᵒᵖ] N)

namespace Levels

def gen (x : M) : 𝒪 E →ₗ[(𝒪 E)ᵐᵒᵖ] M := ⟨⟨(op · • x), by simp [add_smul]⟩, by simp [mul_smul]⟩

@[simp] theorem gen_apply : gen x a = op a • x := rfl
theorem map_gen_img : (img a).map (gen x) = (𝒪 E)ᵐᵒᵖ ∙ op a • x := by simp [img, map_span]
theorem map_gen_top : (⊤ : RIdeal (𝒪 E)).map (gen x) = (𝒪 E)ᵐᵒᵖ ∙ x := by rw [← img_one, map_gen_img, op_one, one_smul]

theorem comap_map_sup (X : Submodule (𝒪 E)ᵐᵒᵖ M) (Y) : (X.map f ⊔ Y).comap f = X ⊔ Y.comap f := by
  ext; simp only [Submodule.mem_comap, Submodule.mem_sup, Submodule.mem_map, exists_exists_and_eq_and, ← eq_sub_iff_add_eq']; simp

theorem exists_column (a b : 𝒪 E) : ∃ γ x y, a = x * (a + γ * b) ∧ b = y * (a + γ * b) := by
  obtain ⟨γ, -, -, x, y, p, q, h, k⟩ := exists_column_apart (a := (a : E)) (b := b) (z := (1 : E)) one_apart.symm one_apart.symm
  exact ⟨𝒪.ofConst E γ, .mk x p, .mk y q, 𝒪.ext h, 𝒪.ext k⟩

def times (J : Ideal (𝒪 E)) (X : Submodule (𝒪 E)ᵐᵒᵖ M) : Submodule (𝒪 E)ᵐᵒᵖ M := span _ {y | ∃ c ∈ J, ∃ x ∈ X, op c • x = y}

variable {J J' : Ideal (𝒪 E)}

theorem smul_mem_times (h : c ∈ J) (m : x ∈ X) : op c • x ∈ times J X := subset_span ⟨c, h, x, m, rfl⟩

theorem times_le_iff : times J X ≤ Y ↔ ∀ x ∈ X, ∀ c ∈ J, op c • x ∈ Y :=
  ⟨fun h _ m _ k => h (smul_mem_times k m), fun h => span_le.2 fun _ ⟨c, k, x, m, e⟩ => e ▸ h x m c k⟩

theorem times_le : times J X ≤ X := times_le_iff.2 fun _ m _ _ => X.smul_mem _ m
theorem times_mono (l : J ≤ J') (h : X ≤ Y) : times J X ≤ times J' Y := times_le_iff.2 fun _ m _ k => smul_mem_times (l k) (h m)

theorem map_times : (times J X).map f = times J (X.map f) :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 <| times_le_iff.2 fun x m c k => by simpa using smul_mem_times k (mem_map_of_mem m))
    (times_le_iff.2 fun _ ⟨x, m, e⟩ c k => ⟨_, smul_mem_times k m, by simp [e]⟩)

variable [J.IsTwoSided]

theorem mem_times : x ∈ times J X ↔ ∃ c ∈ J, ∃ y ∈ X, op c • y = x := by
  refine ⟨fun m => ?_, fun h => subset_span h⟩
  induction m using span_induction with
  | mem _ h => exact h
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨⟨a, ma, x, mx, rfl⟩, b, mb, y, my, rfl⟩ := And.intro h k
    obtain ⟨γ, p, q, h, k⟩ := exists_column a b
    exact ⟨_, add_mem ma (J.mul_mem_left γ mb), _, add_mem (X.smul_mem (op p) mx) (X.smul_mem (op q) my), by
      simp only [smul_add, smul_smul, ← op_mul, ← h, ← k]⟩
  | smul d _ _ h => obtain ⟨a, ma, x, mx, rfl⟩ := h; exact ⟨_, J.mul_mem_right d.unop ma, x, mx, mul_smul ..⟩

theorem times_iSup {α : Sort*} (X : α → Submodule (𝒪 E)ᵐᵒᵖ M) : times J (⨆ i, X i) = ⨆ i, times J (X i) := by
  refine le_antisymm (times_le_iff.2 fun x m c k => ?_) (iSup_le fun i => times_mono le_rfl (le_iSup X i))
  exact iSup_induction X (motive := (op c • · ∈ _)) m (fun i x m => mem_iSup_of_mem i (smul_mem_times k m)) (by simp) (by simp +contextual [add_mem])

theorem times_sup : times J (X ⊔ Y) = times J X ⊔ times J Y := by simp [sup_eq_iSup X, times_iSup, iSup_bool_eq (f := fun _ => times ..)]

theorem mem_times_top : a ∈ times J (⊤ : RIdeal (𝒪 E)) ↔ a ∈ J :=
  mem_times.trans ⟨fun ⟨_, m, y, _, e⟩ => e ▸ J.mul_mem_left y m, fun m => ⟨a, m, 1, trivial, one_mul a⟩⟩

theorem apply_mem {x : ι → 𝒪 E} (m : x ∈ times J ⊤) (i) : x i ∈ J := by
  obtain ⟨c, k, y, -, rfl⟩ := mem_times.1 m; exact J.mul_mem_left _ k

theorem mem_times_pi [Finite ι] {x : ι → 𝒪 E} : x ∈ times J ⊤ ↔ ∀ i, x i ∈ J := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨apply_mem, fun h => Finset.univ_sum_single x ▸ sum_mem fun i _ => ?_⟩
  exact times_mono le_rfl le_top ((map_times (.single _ (fun _ : ι => 𝒪 E) i)).le (mem_map_of_mem (mem_times_top.2 (h i))))

theorem inf_times (h : Saturated Y) : Y ⊓ times J X = times J (Y ⊓ X) := by
  refine le_antisymm (fun x ⟨k, m⟩ => ?_) (le_inf (times_le.trans inf_le_left) (times_mono le_rfl inf_le_right))
  obtain ⟨c, mc, y, my, rfl⟩ := mem_times.1 m
  obtain ⟨e, i, q⟩ := saturated_iff_img.1 (h.comap (gen y))
  rw [← (mem_img_idem i).1 (q.le k), op_mul, mul_smul]
  exact smul_mem_times mc ⟨q.ge (self_mem_img e), X.smul_mem _ my⟩

variable (E) in
def above (s : ℝ) : Ideal (𝒪 E) where
  carrier := {c | rks s (c : E) = 0}
  zero_mem' := by simp
  add_mem' h k := (rks_add_of_rks_eq_zero k _).trans h
  smul_mem' c a h := le_antisymm ((rks_int_mul_le c.2 s a).trans_eq h) (rks_nonneg ..)

instance : (above E s).IsTwoSided := ⟨fun {a} c h => le_antisymm ((rks_mul_int_le c.2 s a).trans_eq h) (rks_nonneg ..)⟩

end Levels
open Levels

theorem mem_rad : x ∈ rad X ↔ ∃ c : 𝒪 E, rks 0 (c : E) = 0 ∧ ∃ y ∈ X, op c • y = x := mem_times (J := above E 0)
theorem rad_le (X : Submodule (𝒪 E)ᵐᵒᵖ M) : rad X ≤ X := times_le (J := above E 0)
@[gcongr] theorem rad_mono (h : X ≤ Y) : rad X ≤ rad Y := times_mono (J := above E 0) (J' := above E 0) le_rfl h
theorem rad_sup : rad (X ⊔ Y) = rad X ⊔ rad Y := times_sup (J := above E 0)
theorem map_rad : (rad X).map f = rad (X.map f) := map_times (J := above E 0) f
@[simp] theorem mem_rad_top : a ∈ rad (⊤ : RIdeal (𝒪 E)) ↔ rks 0 (a : E) = 0 := mem_times_top (J := above E 0)

@[simp] theorem mem_rad_top_pi [Finite ι] {x : ι → 𝒪 E} : x ∈ rad (⊤ : Submodule (𝒪 E)ᵐᵒᵖ _) ↔ ∀ i, rks 0 (x i : E) = 0 :=
  mem_times_pi (J := above E 0)

theorem Saturated.inf_rad (h : Saturated Y) : Y ⊓ rad X = rad (Y ⊓ X) := inf_times (J := above E 0) h

theorem nakayama (g : X.FG) (h : X ≤ rad X ⊔ Y) : X ≤ Y := by
  induction X, g using fg_induction generalizing Y with
  | singleton x =>
    rw [← map_gen_top, ← map_rad, Submodule.map_le_iff_le_comap, comap_map_sup] at h
    obtain ⟨a, ma, b, mb, e⟩ := Submodule.mem_sup.1 (h (Submodule.mem_top (x := 1)))
    have u : IsUnit b := by
      rw [← 𝒪.len_eq_zero, len_eq_zero_iff, ← rks_add_of_rks_eq_zero (mem_rad_top.1 ma), add_comm, ← 𝒪.coe_add, e]; simp [rks_one]
    rwa [← map_gen_top, Submodule.map_le_iff_le_comap, ← img_unit u, img_le]
  | sup X X' _ _ a b =>
    rw [rad_sup, sup_assoc, sup_le_iff] at h
    have := b (h.2.trans (sup_le ((rad_le X).trans (a h.1)) le_rfl))
    exact sup_le ((a h.1).trans (sup_le ((rad_le _).trans this) le_rfl)) this

end QuaternionForms

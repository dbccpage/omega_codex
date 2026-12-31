import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.LatticeIdeals
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

namespace FormsAsCovers.Summit.Products.Spans
open Filter Topology Products.Union Order

class Sized (L : Type*) [Lattice L] where
  size : L → ℝ
  mono : Monotone size
  mod (x y : L) : size (x ⊔ y) + size (x ⊓ y) = size x + size y

open Sized (size)
variable {L L' : Type*} [Lattice L] [Sized L] [Lattice L'] [Sized L'] {x y z x' y' : L}

def ex (x y : L) : ℝ := size (x ⊔ y) - size y

theorem ex_eq (x y : L) : ex x y = size x - size (x ⊓ y) := by unfold ex; linarith [Sized.mod x y]
theorem ex_nonneg (x y : L) : 0 ≤ ex x y := sub_nonneg.2 (Sized.mono le_sup_right)
theorem ex_of_le (h : y ≤ x) : ex x y = size x - size y := by simp [ex, h]
theorem ex_eq_zero (h : x ≤ y) : ex x y = 0 := by simp [ex, h]
theorem ex_mono (h : x ≤ x') (k : y' ≤ y) : ex x y ≤ ex x' y' :=
  (sub_le_sub_right (Sized.mono (sup_le_sup_right h y)) _).trans ((ex_eq x' y).trans_le (ex_eq x' y' ▸ sub_le_sub_left (Sized.mono (inf_le_inf_left _ k)) _))
theorem ex_sup (x y z : L) : ex (x ⊔ y) z = ex x (y ⊔ z) + ex y z := by simp [ex, sup_assoc]
theorem ex_inf (x y z : L) : ex x (y ⊓ z) = ex x y + ex (x ⊓ y) z := by simp [ex_eq, inf_assoc]
theorem ex_le_sup (x y z : L) : ex x z ≤ ex x (y ⊔ z) + ex y z := ex_sup x y z ▸ ex_mono le_sup_left le_rfl
theorem ex_triangle (x y z : L) : ex x z ≤ ex x y + ex y z := (ex_le_sup x y z).trans (add_le_add (ex_mono le_rfl le_sup_left) le_rfl)
theorem ex_sup_le (x y z : L) : ex (x ⊔ y) z ≤ ex x z + ex y z := ex_sup x y z ▸ add_le_add (ex_mono le_rfl le_sup_right) le_rfl
theorem ex_sup_sup (x x' y y' : L) : ex (x ⊔ x') (y ⊔ y') ≤ ex x y + ex x' y' := (ex_sup_le ..).trans (add_le_add (ex_mono le_rfl le_sup_left) (ex_mono le_rfl le_sup_right))
theorem ex_inf_le (x y z : L) : ex x (y ⊓ z) ≤ ex x y + ex x z := ex_inf x y z ▸ add_le_add le_rfl (ex_mono inf_le_left le_rfl)
theorem ex_near (x x' y y' : L) : ex x y ≤ ex x' y' + ex x x' + ex y' y := by linarith [ex_triangle x x' y, ex_triangle x' y' y]
theorem size_le (x y : L) : size x ≤ size y + ex x y := by simpa [ex] using Sized.mono le_sup_left

def Within (x y : L) : Prop := ex x y ≤ 0
scoped infix:50 " ≲ " => Within
def Alike (x y : L) : Prop := x ≲ y ∧ y ≲ x
scoped infix:50 " ≋ " => Alike

namespace Within
theorem eq (h : x ≲ y) : ex x y = 0 := le_antisymm h (ex_nonneg ..)
theorem of_le (h : x ≤ y) : x ≲ y := (ex_eq_zero h).le
theorem rfl : x ≲ x := of_le le_rfl
theorem trans (h : x ≲ y) (k : y ≲ z) : x ≲ z := (ex_triangle x y z).trans (add_nonpos h k)
theorem mono (h : x ≲ y) (a : x' ≤ x) (b : y ≤ y') : x' ≲ y' := (ex_mono a b).trans h
theorem sup_le (h : x ≲ z) (k : y ≲ z) : x ⊔ y ≲ z := (ex_sup_le ..).trans (add_nonpos h k)
theorem le_inf (h : x ≲ y) (k : x ≲ z) : x ≲ y ⊓ z := (ex_inf_le ..).trans (add_nonpos h k)
theorem sup (h : x ≲ y) (k : x' ≲ y') : x ⊔ x' ≲ y ⊔ y' := (h.mono le_rfl le_sup_left).sup_le (k.mono le_rfl le_sup_right)
theorem inf (h : x ≲ y) (k : x' ≲ y') : x ⊓ x' ≲ y ⊓ y' := (h.mono inf_le_left le_rfl).le_inf (k.mono inf_le_right le_rfl)
theorem ex_le (h : x ≲ x') (k : y' ≲ y) : ex x y ≤ ex x' y' := by linarith [ex_near x x' y y', h.eq, k.eq]
theorem ex_eq (h : y ≲ x) : ex x y = size x - size y := by have := h.eq; rw [ex, sup_comm] at this; unfold ex; linarith
theorem size_le (h : x ≲ y) : size x ≤ size y := sub_nonneg.1 (h.ex_eq ▸ ex_nonneg y x)
end Within

namespace Alike
theorem rfl : x ≋ x := ⟨.rfl, .rfl⟩
theorem symm (h : x ≋ y) : y ≋ x := And.symm h
theorem trans (h : x ≋ y) (k : y ≋ z) : x ≋ z := ⟨h.1.trans k.1, k.2.trans h.2⟩
theorem sup (h : x ≋ y) (k : x' ≋ y') : x ⊔ x' ≋ y ⊔ y' := ⟨h.1.sup k.1, h.2.sup k.2⟩
theorem inf (h : x ≋ y) (k : x' ≋ y') : x ⊓ x' ≋ y ⊓ y' := ⟨h.1.inf k.1, h.2.inf k.2⟩
theorem ex_eq (h : x ≋ x') (k : y ≋ y') : ex x y = ex x' y' := (h.1.ex_le k.2).antisymm (h.2.ex_le k.1)
theorem size_eq (h : x ≋ y) : size x = size y := h.1.size_le.antisymm h.2.size_le
end Alike

def Shrinks (f : L → L') : Prop := ∀ x y, ex (f x) (f y) ≤ ex x y
theorem Shrinks.within {f : L → L'} (h : Shrinks f) (k : x ≲ y) : f x ≲ f y := (h x y).trans k
theorem Shrinks.alike {f : L → L'} (h : Shrinks f) (k : x ≋ y) : f x ≋ f y := ⟨h.within k.1, h.within k.2⟩

variable [BoundedOrder L] [BoundedOrder L'] {I J : Order.Ideal L} {α : Type*} {l : Filter α} {f g : α → L} {η : ℝ}

noncomputable instance : Sized (Order.Ideal L) where
  size := value size
  mono := value_mono Sized.mono
  mod I J := have t {f I} (h : Tendsto f (large _ ×ˢ large _) (large I)) := (tendsto_value (Sized.mono (L := L)) I).comp h
    tendsto_nhds_unique (l := large I ×ˢ large J) ((t (tendsto_sup tendsto_fst tendsto_snd)).add (t (Union.tendsto_inf tendsto_fst tendsto_snd)))
      (((t tendsto_fst).add (t tendsto_snd)).congr fun _ => (Sized.mod ..).symm)

theorem large_size (h : Tendsto f l (large I)) : Tendsto (fun a => size (f a)) l (𝓝 (size I)) := (tendsto_value Sized.mono I).comp h
theorem large_ex (h : Tendsto f l (large I)) (k : Tendsto g l (large J)) : Tendsto (fun a => ex (f a) (g a)) l (𝓝 (ex I J)) := (large_size (tendsto_sup h k)).sub (large_size k)
omit [Sized L] in
theorem large_const (x : L) : Tendsto (fun _ => x) l (large (.principal x)) := by simp [large_principal]
@[simp] theorem size_principal (x : L) : size (Ideal.principal x) = size x := value_principal Sized.mono x
@[simp] theorem ex_principal (x y : L) : ex (Ideal.principal x) (.principal y) = ex x y :=
  tendsto_nhds_unique (large_ex (l := pure ()) (large_const x) (large_const y)) tendsto_const_nhds
omit [Sized L] in
theorem principal_sup (x y : L) : Ideal.principal (x ⊔ y) = .principal x ⊔ .principal y := eq_of_forall_ge_iff fun I => by simp
theorem within_principal : Ideal.principal x ≲ .principal y ↔ x ≲ y := by simp [Within]
theorem Alike.principal (h : x ≋ y) : Ideal.principal x ≋ .principal y := ⟨within_principal.2 h.1, within_principal.2 h.2⟩

theorem eventually_ex_le (I : Order.Ideal L) (p : 0 < η) : ∀ᶠ x in large I, ex I (.principal x) ≤ η := by
  filter_upwards [eventually_mem I, (large_size (I := I) tendsto_id).eventually_const_le (sub_lt_self _ p)] with x m l
  rw [ex_of_le (Ideal.principal_le_iff.2 m), size_principal]; exact sub_le_comm.1 l

theorem Within.of_frequently (h : ∃ᶠ x in large I, .principal x ≲ J) : I ≲ J := le_of_forall_pos_le_add fun _ p =>
  let ⟨x, a, b⟩ := (h.and_eventually (eventually_ex_le I p)).exists; by linarith [ex_triangle I (.principal x) J, a.eq]

theorem Within.iSup_le {κ : Sort*} {I : κ → Order.Ideal L} (h : ∀ k, I k ≲ J) : ⨆ k, I k ≲ J := by
  obtain _ | _ := isEmpty_or_nonempty κ; exact .of_le (_root_.iSup_le isEmptyElim)
  exact .of_frequently (frequently_iSup (fun {x y} a b => principal_sup x y ▸ a.sup_le b) fun k =>
    ((eventually_mem _).mono fun _ m => (h k).mono (Ideal.principal_le_iff.2 m) le_rfl).frequently)

theorem Shrinks.image {f : L → L'} (h : Shrinks f) (m : Monotone f) : Shrinks (image m) := fun I J =>
  le_of_tendsto_of_tendsto' (large_ex ((tendsto_image m I).comp tendsto_fst) ((tendsto_image m J).comp tendsto_snd)) (large_ex tendsto_fst tendsto_snd) fun _ => h ..

omit [Sized L] [Sized L'] in
theorem frequently₂ {L'' : Type*} {F : Filter L''} {J : Order.Ideal L'} {f : L → L' → L''} (t : Tendsto (fun x => f x.1 x.2) (large I ×ˢ large J) F) {p : L → Prop} {q : L' → Prop} {r : L'' → Prop}
    (h : ∃ᶠ x in large I, p x) (k : ∃ᶠ y in large J, q y) (both : ∀ {x y}, p x → q y → r (f x y)) : ∃ᶠ z in F, r z :=
  t.frequently ((frequently_prod_and.2 ⟨h, k⟩).mono fun _ h => both h.1 h.2)

end FormsAsCovers.Summit.Products.Spans

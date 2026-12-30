import Gln.GaussianModel.QuaternionForms.Length.Gauge

noncomputable section
namespace FormsAsCovers.Blur.Rigid
open QuaternionForms Finset
open scoped ENNReal Pointwise

structure Size (R : Type) [Ring R] where
  of : R → ℝ≥0∞
  zero : of 0 = 0
  add_le (a b) : of (a + b) ≤ of a + of b
  mul_le_left (a b) : of (a * b) ≤ of a
  mul_le_right (a b) : of (a * b) ≤ of b

variable {R Λ M ι : Type} [Ring R] [Ring Λ] [AddCommGroup M] [Module Λ M] [Module R M] [SMulCommClass R Λ M]

namespace Size
instance : CoeFun (Size R) fun _ => R → ℝ≥0∞ := ⟨of⟩
attribute [simp] zero
variable (r : Size R)

theorem mid_le (a b c : R) : r (a * b * c) ≤ r b := (r.mul_le_left ..).trans (r.mul_le_right ..)

theorem sub_le (a b : R) : r (a - b) ≤ r a + r b := by
  grw [sub_eq_add_neg, r.add_le, neg_eq_neg_one_mul, r.mul_le_right]

theorem sum_le (s : Finset ι) (f : ι → R) : r (∑ i ∈ s, f i) ≤ ∑ i ∈ s, r (f i) := le_sum_of_subadditive _ r.zero.le r.add_le ..

def sum (s : Finset ι) (r : ι → Size R) : Size R where
  of a := ∑ i ∈ s, r i a
  zero := by simp
  add_le _ _ := (sum_le_sum fun i _ => (r i).add_le ..).trans_eq sum_add_distrib
  mul_le_left _ _ := sum_le_sum fun i _ => (r i).mul_le_left ..
  mul_le_right _ _ := sum_le_sum fun i _ => (r i).mul_le_right ..

@[simp] theorem sum_of (s : Finset ι) (r : ι → Size R) (a) : sum s r a = ∑ i ∈ s, r i a := rfl

end Size

variable (G : Gauge Λ) {V V' : Submodule Λ M}

variable (R) in
def Stable (V : Submodule Λ M) : Prop := ∀ a : R, a • V ≤ V

theorem Stable.inf (h : Stable R V) (k : Stable R V') : Stable R (V ⊓ V') := fun a =>
  le_inf ((Submodule.map_mono inf_le_left).trans (h a)) ((Submodule.map_mono inf_le_right).trans (k a))

theorem Stable.sup (h : Stable R V) (k : Stable R V') : Stable R (V ⊔ V') := fun a => (Submodule.smul_sup' ..).trans_le (sup_le_sup (h a) (k a))

def Size.quot (h : Stable R V) (k : Stable R V') : Size R where
  of a := G (a • V) V'
  zero := G.eq_zero (by rintro _ ⟨m, -, rfl⟩; simp)
  add_le a b := (G.mono_left <| by
    rintro _ ⟨m, h, rfl⟩; exact Submodule.mem_sup.2 ⟨a • m, ⟨m, h, rfl⟩, b • m, ⟨m, h, rfl⟩, (add_smul ..).symm⟩).trans (G.sup_le_add (a • V) (b • V) V')
  mul_le_left a b := G.mono_left ((mul_smul ..).trans_le (Submodule.map_mono (h b)))
  mul_le_right a b := (G.mono (mul_smul ..).le (k a)).trans (G.map_le ..)

@[simp] theorem Size.quot_of (h : Stable R V) (k : Stable R V') (a) : Size.quot G h k a = G (a • V) V' := rfl

def Size.image (M : Type) [AddCommGroup M] [Module Λ M] [Module R M] [SMulCommClass R Λ M] : Size R :=
  .quot G (V := (⊤ : Submodule Λ M)) (V' := ⊥) (fun _ => le_top) fun _ => by simp

theorem Size.image_of (a : R) : Size.image G M a = G (a • ⊤ : Submodule Λ M) ⊥ := rfl

theorem Size.image_idem {e : R} (i : e * e = e) : Size.image G M e + Size.image G M (1 - e) ≤ G (⊤ : Submodule Λ M) ⊥ := by
  rw [← G.map_add_ker (DistribSMul.toLinearMap Λ M e) ⊤]
  refine add_le_add le_rfl (G.mono_left ?_)
  rintro _ ⟨m, -, rfl⟩; simp [smul_smul, mul_sub, i]

variable (R Λ M) in
structure Flag where
  m : ℕ
  V : ℕ → Submodule Λ M
  anti : Antitone V
  top : V 0 = ⊤
  bot : V m = ⊥
  stable (l) : Stable R (V l)

namespace Flag
variable (A B : Flag R Λ M) (a : R)

def size : Size R := .sum (range A.m) fun l => .quot G (A.stable l) (A.stable (l + 1))

def both : Size R := .sum (range A.m) fun l => .sum (range B.m) fun k =>
  .quot G ((A.stable l).inf (B.stable k)) (((A.stable (l + 1)).inf (B.stable k)).sup ((A.stable l).inf (B.stable (k + 1))))

theorem size_of : A.size G a = ∑ l ∈ range A.m, G (a • A.V l) (A.V (l + 1)) := rfl

theorem size_one : A.size G 1 = G (⊤ : Submodule Λ M) ⊥ := by simp [size_of, G.sum_chain A.anti, A.top, A.bot]

theorem sum_inf (X Y : Submodule Λ M) : ∑ k ∈ range B.m, G (X ⊓ B.V k) (Y ⊓ B.V k ⊔ X ⊓ B.V (k + 1)) = G X Y := by
  have : ∑ k ∈ range B.m, G (X ⊓ B.V k ⊔ Y) (X ⊓ B.V (k + 1) ⊔ Y) = G X Y := by
    rw [G.sum_chain (X := fun k => X ⊓ B.V k ⊔ Y) fun _ _ l => sup_le_sup_right (inf_le_inf_left _ (B.anti l)) _]; simp [B.top, B.bot]
  rw [← this]
  refine sum_congr rfl fun k _ => ?_
  have : X ⊓ B.V (k + 1) ≤ B.V k := inf_le_of_right_le (B.anti k.le_succ)
  rw [G.sup_left, G.eq_zero (X := Y) (le_sup_of_le_right le_sup_right), sup_comm, ← sup_inf_assoc_of_le Y this, G.inf_right,
    G.eq_zero (Y := B.V k) (inf_le_of_left_le inf_le_right)]

theorem both_one : A.both G B 1 = G (⊤ : Submodule Λ M) ⊥ := by simp [← A.size_one G, size_of, both, sum_inf]

theorem both_le_left : A.both G B a ≤ A.size G a := by
  simp only [both, size, Size.sum_of, Size.quot_of]
  exact sum_le_sum fun l _ => .trans_eq (sum_le_sum fun k _ =>
    G.mono (le_inf (Submodule.map_mono inf_le_left) ((Submodule.map_mono inf_le_right).trans (B.stable k a)))
    (sup_le_sup_left (inf_le_inf_right _ (A.stable l a)) _)) (B.sum_inf G (a • A.V l) (A.V (l + 1)))

theorem both_le_right : A.both G B a ≤ B.size G a := by
  refine le_trans (le_of_eq ?_) (B.both_le_left G A a)
  simp only [both, Size.sum_of, Size.quot_of]
  rw [sum_comm]; simp only [inf_comm, sup_comm]

theorem size_le : A.size G a ≤ Size.image G M a := by
  have := G.sum_chain (X := fun l => a • A.V l) (fun _ _ l => Submodule.map_mono (A.anti l)) A.m
  simp only [A.top, A.bot, Submodule.smul_bot'] at this
  exact (sum_le_sum fun l _ => G.anti_right (A.stable _ a)).trans_eq this

variable {G} (fin : G (⊤ : Submodule Λ M) ⊥ ≠ ∞)
include fin

theorem le_both {e : R} (i : e * e = e) : Size.image G M e ≤ A.both G B e := by
  refine ENNReal.le_of_add_le_add_right (a := Size.image G M (1 - e)) (ne_top_of_le_ne_top fin (G.mono_left le_top)) ?_
  have := (A.both G B).add_le e (1 - e)
  rw [add_sub_cancel, both_one] at this
  grw [Size.image_idem G i, this, both_le_left G A B (1 - e), size_le]

theorem le_both_add : G (⊤ : Submodule Λ M) ⊥ ≤ A.m * (B.m * G ⊤ (a • ⊤ : Submodule Λ M)) + A.both G B a := by
  have key {V : Submodule Λ M} (h : Stable R V) (V') : G ((1 : R) • V) V' ≤ G ⊤ (a • ⊤ : Submodule Λ M) + G (a • V) V' := by
    have := le_of_add_le_left (G.add_le_top_comp (DistribSMul.toLinearMap Λ M a) .id (h a) fin)
    rw [LinearMap.range_eq_map] at this
    rw [one_smul]; exact (G.triangle _ (a • V) _).trans (add_le_add this le_rfl)
  rw [← A.both_one G B]
  simp only [both, Size.sum_of, Size.quot_of]
  refine (sum_le_sum fun l _ => sum_le_sum fun k _ => key ((A.stable l).inf (B.stable k)) _).trans ?_
  simp [sum_add_distrib]

end Flag
end FormsAsCovers.Blur.Rigid

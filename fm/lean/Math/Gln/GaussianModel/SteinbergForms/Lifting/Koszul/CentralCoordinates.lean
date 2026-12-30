import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.HomologyLength
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Order.Pi

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Finset Degrees

variable {B J κ : Type} [Ring B] [Algebra ℚ B] {n r : ℕ} [Fintype κ] [DecidableEq κ] {C : Type*} [Category* C] [Abelian C] [SemiLength C]

def linearCombinations₂ (x : Fin n → B) (V : Submodule ℚ B) : Submodule ℚ B where
  carrier := {s | ∃ t : Fin n → B, (∀ i, t i ∈ V) ∧ s = ∑ i, x i * t i}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨s, p, rfl⟩ ⟨t, q, rfl⟩; exact ⟨s + t, fun i => add_mem (p i) (q i), by simp [mul_add, sum_add_distrib]⟩
  smul_mem' := by rintro c _ ⟨s, p, rfl⟩; exact ⟨c • s, fun i => V.smul_mem c (p i), by simp [smul_sum]⟩

structure Degrees.Grid (A : Degrees B J) (κ : Type) [DecidableEq κ] (n : ℕ) where
  add : J → (κ → ℕ) → J
  add_zero (a) : add a 0 = a
  add_add (a d e) : add (add a d) e = add a (d + e)
  hom_le {a b} (d) : A.hom a b ≤ A.hom (add a d) (add b d)
  x : κ → Fin n → B
  x_mem (a k i) : x k i ∈ A.hom a (add a (Pi.single k 1))
  x_comm (k i s) : Commute (x k i) s

abbrev Forms.grid {G : Type} [AddCancelCommMonoid G] (A : Forms G) (w : (κ → ℕ) →+ G) (x : κ → Fin n → A.B)
    (mem : ∀ k i, x k i ∈ A.sec (w (Pi.single k 1))) (comm : ∀ k i s, Commute (x k i) s) : A.degrees.Grid κ n where
  add a d := a + w d
  add_zero := by simp
  add_add := by simp [add_assoc]
  hom_le _ _ m := by obtain rfl | ⟨_, rfl, h⟩ := hom_cases m; exacts [zero_mem _, mem_hom h]
  x := x
  x_mem _ k i := mem_hom (mem k i)
  x_comm := comm

abbrev Nets.grid (A : Nets κ n) : A.degrees.Grid κ n := { A.toForms.grid (.id _) A.x A.x_mem A.x_comm with add := (· + ·) }

namespace Degrees.Grid
variable {A : Degrees B J} (g : A.Grid κ n)

def defect (W : ℕ) (N : A.Mod C) (a : J) : ℝ := ∑ d ∈ Nets.window κ W, ∑ k, N.homology (fun j => g.add a (d + Pi.single k j)) (g.x k)

omit [Fintype κ] in
theorem shift {a b d e f s} (m : s ∈ A.hom a (g.add b d)) (h : e + d = f) : s ∈ A.hom (g.add a e) (g.add b f) := by
  simpa only [g.add_add, add_comm d, h] using g.hom_le e m

omit [Fintype κ] in
theorem isChain (a) (d : κ → ℕ) (k : κ) : A.IsChain (fun j => g.add a (d + Pi.single k j)) (g.x k) :=
  ⟨fun i _ => g.shift (g.x_mem a k i) (by rw [Pi.single_add, add_assoc]), fun _ _ => g.x_comm ..⟩

theorem defect_nonneg (W) (N : A.Mod C) (a) : 0 ≤ g.defect W N a := sum_nonneg fun _ _ => sum_nonneg fun _ _ => N.homology_nonneg (g.isChain ..)

theorem defect_mono (N : A.Mod C) (a) : Monotone (g.defect · N a) := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.2 fun _ => h) fun _ _ _ => sum_nonneg fun _ _ => N.homology_nonneg (g.isChain ..)

def mono (e : κ → Fin n → ℕ) : B :=
  (∏ k, ∏ i, ⟨g.x k i, Subalgebra.mem_center_iff.2 fun s => (g.x_comm k i s).symm⟩ ^ e k i : Subalgebra.center ℚ B)

def deg : (κ → Fin n → ℕ) →+ κ → ℕ := ⟨⟨fun e k => ∑ i, e k i, by ext; simp⟩, fun _ _ => by ext; simp [sum_add_distrib]⟩

omit [Fintype κ] [DecidableEq κ] in
theorem deg_apply (e : κ → Fin n → ℕ) (k) : deg e k = ∑ i, e k i := rfl

omit [Fintype κ] in
@[simp] theorem deg_single (k : κ) (i : Fin n) (m) : deg (Pi.single k (Pi.single i m)) = Pi.single k m := by
  ext l; by_cases h : l = k <;> simp [deg_apply, h]

@[simp] theorem mono_zero : g.mono 0 = 1 := by simp [mono]

theorem mono_add (e f) : g.mono (e + f) = g.mono e * g.mono f := by simp only [mono, Pi.add_apply, pow_add, prod_mul_distrib]; rfl

@[simp] theorem mono_single (k i m) : g.mono (Pi.single k (Pi.single i m)) = g.x k i ^ m := by
  rw [mono, Fintype.prod_eq_single k fun _ h => by simp [h], Fintype.prod_eq_single i fun _ h => by simp [h]]; simp

theorem mono_comm (e s) : Commute (g.mono e) s := (Subalgebra.mem_center_iff.1 (Subtype.property _) s).symm

@[elab_as_elim] theorem induction {p : (κ → Fin n → ℕ) → Prop} (e) (zero : p 0) (step : ∀ e k i, p e → p (e + Pi.single k (Pi.single i 1))) : p e := by
  suffices ∀ f, p f → p (f + e) by simpa using this 0 zero
  induction e using Pi.single_induction with
  | zero => simp
  | add _ _ a b => exact fun f h => add_assoc f .. ▸ b _ (a _ h)
  | single k e =>
    induction e using Pi.single_induction with
    | zero => simp
    | add _ _ a b => exact fun f h => by simpa only [Pi.single_add, add_assoc] using b _ (a _ h)
    | single i m =>
      induction m with
      | zero => simp
      | succ m a => exact fun f h => by simpa only [Pi.single_add, add_assoc] using step _ k i (a f h)

theorem mono_mem (a e) : g.mono e ∈ A.hom a (g.add a (deg e)) := by
  induction e using induction with
  | zero => simp [g.add_zero, A.one_mem]
  | step e k i h => simpa [mono_add, g.add_add, (g.x_comm k i _).eq] using A.mul_mem (g.x_mem _ k i) h

def pure (m : ℕ) (i : κ → Fin n) : B := g.mono fun k => Pi.single (i k) m

theorem pure_mem (a m i) : g.pure m i ∈ A.hom a (g.add a fun _ => m) := by
  convert g.mono_mem a fun k => Pi.single (i k) m <;> simp [deg_apply, pure]

theorem pure_two (g : A.Grid (Fin 2) n) (m i) : g.pure m i = (g.x 0 (i 0) * g.x 1 (i 1)) ^ m := by
  rw [(g.x_comm ..).mul_pow, ← mono_single, ← mono_single, ← mono_add, pure]
  congr 1; funext k; fin_cases k <;> simp

theorem pure_one [Unique κ] (m i) : g.pure m i = g.x default (i default) ^ m := by
  rw [← mono_single, pure]; congr 1; funext k; simp [Unique.eq_default k]

structure IsNet (m : ℕ) (a : ℕ → J) (y : Fin r → B) : Prop extends A.IsChain a y where
  generates (i) : ∃ c : Fin r → B, g.pure m i = ∑ k, y k * c k ∧ (∀ k l, Commute (c k) (y l)) ∧
    ∀ k, ∀ j < r, c k ∈ A.hom (a (j + 1)) (g.add (a j) fun _ => m)

theorem isNet_of_pure {m} {y : Fin r → B} (a) (mem : ∀ k, y k ∈ A.hom a (g.add a fun _ => m)) (comm : ∀ k l, Commute (y k) (y l))
    (all : ∀ i, ∃ k, y k = g.pure m i) {d : ℕ → κ → ℕ} (h : ∀ j, d j + (fun _ => m) = d (j + 1)) : g.IsNet m (fun j => g.add a (d j)) y := by
  refine ⟨⟨fun k _ => g.shift (mem k) (h _), comm⟩, fun i => ?_⟩
  obtain ⟨k, e⟩ := all i
  refine ⟨Pi.single k 1, by simp [Pi.single_apply, e], fun l _ => ?_, fun l _ _ => ?_⟩ <;> by_cases e : l = k <;> simp [e, g.add_add, h, A.one_mem]

end Degrees.Grid

namespace Nets
variable (A : Nets κ n) {D : Type*} [Category* D] [Abelian D] [SemiLength D] (W : ℕ) (N : A.Mod C)

theorem mem_window {W} {a : κ → ℕ} : a ∈ window κ W ↔ ∀ k, a k ≤ W := mem_Iic

theorem exists_window (a : κ → ℕ) : ∃ W, a ∈ window κ W := ⟨univ.sup a, mem_window.2 fun k => le_sup (mem_univ k)⟩

omit [Fintype κ] in
theorem isChain (a : κ → ℕ) (k : κ) : A.degrees.IsChain (fun j => a + Pi.single k j) (A.x k) := by simpa using A.grid.isChain 0 a k

open Grid in
theorem grid_isNet {a : ℕ → κ → ℕ} (k) (h : ∀ j < n, a j + Pi.single k 1 = a (j + 1)) : A.grid.IsNet 1 a (A.x k) := by
  refine ⟨⟨fun i l => Forms.mem_hom (A.x_mem k i) (h _ l), fun _ _ => A.x_comm ..⟩, fun t => ?_⟩
  let f : κ → Fin n → ℕ := fun l => if l = k then 0 else Pi.single (t l) 1
  have e : Pi.single k (Pi.single (t k) 1) + f = fun l => Pi.single (t l) 1 := funext fun l => by by_cases z : l = k <;> simp [f, z]
  refine ⟨Pi.single (t k) (A.grid.mono f), by simp [Grid.pure, ← e, mono_add, Pi.single_apply], fun i _ => ?_, fun i j l => ?_⟩ <;>
    rw [Pi.single_apply] <;> split_ifs
  exacts [mono_comm .., .zero_left _, by
    convert A.grid.mono_mem (a (j + 1)) f using 2
    ext i; by_cases z : i = k <;> simp [← h j l, deg_apply, f, z], zero_mem _]

theorem grid_defect : A.grid.defect W N 0 = A.defect W N := by simp [Grid.defect, defect]

theorem defect_nonneg : 0 ≤ A.defect W N := A.grid_defect W N ▸ A.grid.defect_nonneg ..

theorem defect_mono : Monotone (A.defect · N) := by simpa only [grid_defect] using A.grid.defect_mono N 0

theorem size_nonneg : 0 ≤ A.size W N := sum_nonneg fun _ _ => len_nonneg _

theorem size_mono : Monotone (A.size · N) := fun _ _ h => sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.2 fun _ => h) fun _ _ _ => len_nonneg _

variable {W} in
theorem len_le_size {a} (h : a ∈ window κ W) : len (N.obj a) ≤ A.size W N := single_le_sum (fun a _ => len_nonneg (N.obj a)) h

variable {W} in
theorem homology_le_defect {a} (h : a ∈ window κ W) (k) : N.homology (fun j => a + Pi.single k j) (A.x k) ≤ A.defect W N :=
  (single_le_sum (fun k _ => N.homology_nonneg (A.isChain a k)) (mem_univ k)).trans
    (single_le_sum (fun a _ => sum_nonneg fun k _ => N.homology_nonneg (A.isChain a k)) h)

theorem grid_defect_le {a V} (h : a ∈ window κ V) : A.grid.defect W N a ≤ A.defect (V + W) N := by
  refine le_of_eq_of_le ?_ (sum_le_sum_of_subset_of_nonneg (s := (window κ W).map (addLeftEmbedding a)) ?_
    fun _ _ _ => sum_nonneg fun _ _ => N.homology_nonneg (A.isChain ..))
  · rw [sum_map]; simp [Grid.defect, add_assoc]
  · exact forall_mem_map.2 fun _ m => mem_Iic.2 (add_le_add (mem_Iic.1 h) (mem_Iic.1 m))

theorem defect_map (F : C ⥤ D) [F.Additive] [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] {c} [Scales F c] :
    A.defect W (N.map F) = c * A.defect W N := by simp only [defect, N.homology_map F, mul_sum]

theorem size_map (F : C ⥤ D) [F.Additive] {c} [Scales F c] : A.size W (N.map F) = c * A.size W N := by simp only [size, len_obj F, mul_sum]

variable {N} {M P : A.Mod C} {u : M ⟶ N} {v : N ⟶ P}

theorem size_short (h : Mod.IsShort u v) : A.size W N = A.size W M + A.size W P := by simp only [size, h.len_eq, sum_add_distrib]

theorem defect_short (h : Mod.IsShort u v) : A.defect W M ≤ A.defect W N + A.defect W P ∧ A.defect W N ≤ A.defect W M + A.defect W P ∧
    A.defect W P ≤ A.defect W M + A.defect W N := by
  simp only [defect, ← sum_add_distrib]
  refine ⟨?_, ?_, ?_⟩ <;> exact sum_le_sum fun a _ => sum_le_sum fun k _ => by linarith [h.homology (A.isChain a k)]

variable (N) in
theorem defect_le_size : A.defect W N ≤ #(window κ W) * Fintype.card κ * 2 ^ n * A.size (W + n) N := by
  refine (sum_le_sum fun a m => sum_le_sum fun k _ => (N.homology_le_sum ..).trans
    (sum_le_sum fun I _ => A.len_le_size (W := W + n) N (mem_window.2 fun l => add_le_add (mem_window.1 m l) ?_))).trans (by simp [mul_assoc])
  by_cases h : l = k <;> simp [h, card_finset_fin_le]

end SteinbergForms.Lifting.Nets

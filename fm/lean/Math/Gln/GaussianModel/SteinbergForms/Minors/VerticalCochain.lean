import Gln.GaussianModel.SteinbergForms.Minors.PiecewisePolynomials.LocalDegree
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.CohomologyGrowth.SimplexHomotopy
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace SteinbergForms.Minors
open Finset

variable {C J T E F A α : Type} [Fintype T] [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [Ring A] [Algebra ℝ A]

section Delta
variable {z w : List C → E} {l : List C}

def deltaAt : List C → (List C → E) →ₗ[ℝ] E
  | [] => 0
  | t :: l => .proj l - (deltaAt l).comp (.funLeft ℝ E (t :: ·))

def delta : Module.End ℝ (List C → E) := .pi deltaAt

@[simp] theorem delta_nil : delta z [] = 0 := rfl

theorem delta_cons (z : List C → E) (t l) : delta z (t :: l) = z l - delta (fun l => z (t :: l)) l := rfl

@[simp] theorem delta_delta (z : List C → E) : delta (delta z) = 0 := by
  ext l; induction l generalizing z with
  | nil => rfl
  | cons t l h => rw [delta_cons, show (fun l => delta z (t :: l)) = z - delta fun l => z (t :: l) from rfl]; simp [h]

theorem map_delta (L : E →ₗ[ℝ] F) (z : List C → E) (l) : L (delta z l) = delta (fun l => L (z l)) l := by
  induction l generalizing z <;> simp [delta_cons, *]

theorem delta_apply (z : List C → α → E) (l a) : delta z l a = delta (z · a) l := map_delta (.proj a) z l

theorem delta_map (z : List C → E) (f : α → C) (l : List α) : delta z (l.map f) = delta (fun l => z (l.map f)) l := by
  induction l generalizing z <;> simp [delta_cons, *]

theorem delta_congr (h : ∀ k : List C, k.length + 1 = l.length → z k = w k) : delta z l = delta w l := by
  induction l generalizing z w with
  | nil => rfl
  | cons t l i => rw [delta_cons, delta_cons, h l rfl, i fun k e => h _ (by simp [e])]

theorem delta_ofFn {n} (z : List C → E) (v : Fin (n + 1) → C) :
    delta z (.ofFn v) = ∑ j : Fin (n + 1), (-1 : ℝ) ^ j.1 • z (.ofFn (v ∘ j.succAbove)) := by
  induction n generalizing z with
  | zero => simp [delta_cons]
  | succ n h => rw [List.ofFn_succ, delta_cons, h, Fin.sum_univ_succ (n := n + 1)]; simp [pow_succ, sub_eq_add_neg, Function.comp_def]

def cup (z w : List C → A) : List C → A
  | [] => 0
  | t :: l => z [t] * w (t :: l) + cup (fun l => z (t :: l)) w l

omit [Algebra ℝ A] in
theorem cup_sub (y z w : List C → A) (l) : cup (fun l => y l - z l) w l = cup y w l - cup z w l := by
  induction l generalizing y z <;> simp [cup, sub_mul, sub_add_sub_comm, *]

theorem cup_mem {z w : List C → A} {V : Submodule ℝ A} (h : ∀ a t b, l = a ++ t :: b → z (a ++ [t]) * w (t :: b) ∈ V) : cup z w l ∈ V := by
  induction l generalizing z with
  | nil => exact zero_mem _
  | cons t l i => exact add_mem (h [] t l rfl) (i fun a s b e => h (t :: a) s b (by simp [e]))

theorem delta_cup (z : List C → A) {w : List C → A} (n : w [] = 0) (l) :
    delta (cup z w) l = cup (delta z) w l - z [] * w l - cup (fun l => (-1 : ℝ) ^ l.length • z l) (delta w) l := by
  induction l generalizing z with
  | nil => simp [cup, n]
  | cons t l h =>
    have a := map_delta (.mulLeft ℝ (z [t])) (fun l => w (t :: l)) l
    have b := cup_sub 0 (fun l => (-1 : ℝ) ^ l.length • z (t :: l)) (delta w) l
    have c := cup_sub 0 0 (delta w) l
    rw [delta_cons, show (fun l => cup z w (t :: l)) = (fun l => z [t] * w (t :: l)) + cup (fun l => z (t :: l)) w from rfl]
    simp only [LinearMap.mulLeft_apply, Pi.zero_def, sub_self] at a b c
    simp only [c, zero_sub] at b
    simp [cup, h, delta_cons, cup_sub, ← a, pow_succ, b, mul_sub]; abel

end Delta

def hull (l : List (J → T)) : Set (J × T) := {s | ∃ v ∈ l, v s.1 = s.2}

omit [Fintype T] in
theorem hull_mono {k l : List (J → T)} (h : k ⊆ l) : hull k ⊆ hull l := fun _ => .imp fun _ => .imp_left (@h _)

variable (M : Mesh J T) (V : Set (J × T) → Submodule ℝ E) (D : Pos J T → Module.End ℝ E)

def Mesh.sections (a : ℤ) (S : Set (J × T)) : Submodule ℝ (Pos J T → E) := M.poly E a ⊓ .pi .univ fun p => V (p.face ∪ S)

variable {M V} in
theorem Mesh.mem_sections {a S f} : f ∈ M.sections V a S ↔ f ∈ M.poly E a ∧ ∀ p, f p ∈ V (p.face ∪ S) := by simp [sections]

structure IsCocycle (d : ℕ) (z : List (J → T) → Pos J T → E) : Prop where
  mem (l) : z l ∈ M.sections V (d + 1 - l.length) (hull l)
  eq (l p) : D p (z l p) = delta z l p

structure IsContraction : Prop where
  mono : Monotone V
  sq (p x) : D p (D p x) = 0
  mem {p : Pos J T} {S x} : p.face ⊆ S → x ∈ V S → D p x ∈ V S
  poly {a f} : f ∈ M.poly E a → (fun p => D p (f p)) ∈ M.poly E (a + 1)

variable {M V D} {d k a : ℕ} {z : List (J → T) → Pos J T → E}

theorem exists_primitive (mono : Monotone V) (h : ∀ l, l.length = k + 1 → z l ∈ M.sections V (a + 1) (hull l))
    (c : ∀ l, l.length = k + 2 → delta z l = 0) :
    ∃ w : List _ → _, (∀ l, l.length = k → w l ∈ M.sections V (a + 1) (hull l)) ∧ ∀ l, l.length = k + 1 → delta w l = z l := by
  choose v n using fun (x : Fin (a + 1) → M.V) j => (M.pt (x 0) j).exists_ne_zero
  let L (x : Fin (a + 1) → M.V) : Module.End ℝ (Pos J T → E) := .pi fun p => M.monomial x p • ryserPolarForm (M.pt ∘ x)
  refine ⟨∑ x, fun l => L x (z (v x :: l)), fun l e => Mesh.mem_sections.2 ⟨?_, fun p => ?_⟩, fun l e => funext fun p => ?_⟩
  · convert! Mesh.sum_monomial_mem fun x => ryserPolarForm (M.pt ∘ x) (z (v x :: l)) using 2; simp [L]
  · simp only [Finset.sum_apply]
    refine sum_mem fun x _ => ?_
    by_cases z : M.monomial x p = 0
    · simp [L, z]
    have f (i) := Mesh.face_pt (Mesh.monomial_ne_zero.1 z i)
    refine Submodule.smul_mem _ _ (ryserPolarForm_mem fun q s => mono ?_ ((h (v x :: l) (by simp [e])).2 q trivial))
    rintro ⟨j, t⟩ (m | ⟨u, m, rfl : u j = t⟩)
    · exact .inl (Set.iUnion_subset f (s m))
    · obtain rfl | m := List.mem_cons.1 m
      exacts [.inl (f 0 (n x j)), .inr ⟨u, m, rfl⟩]
  · have this (x) := sub_eq_zero.1 ((delta_cons ..).symm.trans (c (v x :: l) (by simp [e])))
    simp only [map_sum, Finset.sum_apply, ← map_delta, ← this]
    exact Mesh.sum_ryserPolarForm (h l e).1 p

theorem IsCocycle.descend (h : IsCocycle M V D d z) (c : IsContraction M V D)
    (top : ∃ w : List _ → _, (∀ l, l.length = d → w l ∈ M.sections V 0 (hull l)) ∧ ∀ l, l.length = d + 1 → delta w l = z l) (e : k + a = d) :
    ∃ w y : List _ → _, (∀ l, l.length = k → w l ∈ M.sections V a (hull l)) ∧
      ∀ l, l.length = k + 1 → y l ∈ M.sections V (a - 1) (hull l) ∧ ∀ p, z l p = delta w l p + D p (y l p) := by
  induction a generalizing k with
  | zero => subst e; obtain ⟨w, m, e⟩ := top; exact ⟨w, 0, m, fun l n => by simp [e l n]⟩
  | succ a i =>
    obtain ⟨w, y, m, k⟩ := @i (k + 1) (by omega)
    obtain ⟨u, n, e⟩ := exists_primitive (M := M) (k := ‹_›) (a := a) (z := z - fun l p => D p (w l p)) c.mono
      (fun l n => sub_mem (by convert h.mem l using 2; omega)
        (Mesh.mem_sections.2 ⟨c.poly (m l n).1, fun p => c.mem Set.subset_union_left ((m l n).2 p trivial)⟩))
      fun l n => funext fun p => by
        rw [map_sub, Pi.sub_apply, Pi.sub_apply, ← h.eq, (k l n).2, map_add, c.sq, delta_apply, delta_apply, map_delta]; simp
    exact ⟨u, w, n, fun l n => ⟨by simpa using m l n, by simp [e l n]⟩⟩

variable [Fintype J] [Fintype α]

theorem exists_vertical {z : α → List (J → T) → Pos J T → E} (h : ∀ a, IsCocycle M V D d (z a)) (c : IsContraction M V D) (o : Pos J T)
    {W : Submodule ℝ E} [FiniteDimensional ℝ W] (le : ∀ S, V S ≤ W) (many : 3 ^ Fintype.card (J × T) * Module.finrank ℝ W < Fintype.card α) :
    ∃ c : α → ℝ, c ≠ 0 ∧ ∃ f ∈ M.sections V d ∅, ∀ v, ∃ w ∈ M.sections V (d - 1) (hull [v]), ∀ p, ∑ a, c a • z a [v] p = f p + D p (w p) := by
  classical
  obtain ⟨Φ, H, card, near, hom⟩ := SteinbergRankThree.Picard.Minors.Count.exists_homotopy (fun s : J × T => {v : J → T | v s.1 ≠ s.2}) d
  let x (a) (φ : Φ) : W := ∑ t, φ.1 t • ⟨z a (.ofFn t) o, le _ (((h a).mem _).2 o trivial)⟩
  obtain ⟨b, zero, n⟩ := (Fintype.not_linearIndependent_iff (R := ℝ) (v := x)).1 fun i => i.fintype_card_le_finrank.not_gt <| by
    simpa [Module.finrank_pi_fintype] using (Nat.mul_le_mul_right _ card).trans_lt many
  obtain ⟨y, e⟩ : ∃ y, y = ∑ a, b a • z a := ⟨_, rfl⟩
  have k : IsCocycle M V D d y := ⟨fun l => by simpa [e] using sum_mem fun a _ => Submodule.smul_mem _ _ ((h a).mem l), by simp [e, (h _).eq]⟩
  have const (t : Fin (d + 1) → J → T) : y (.ofFn t) ∈ M.poly E 0 := Mesh.poly_mono (k.mem _).1 (by simp)
  have ex := List.ofFn_injective.extend_apply (fun s => ∑ t, H s t • y (.ofFn t)) 0
  generalize Function.extend List.ofFn (fun s => ∑ t, H s t • y (.ofFn t)) 0 = w at ex
  obtain ⟨f, w, m, eq⟩ := k.descend c ⟨w, fun l n => by
    obtain ⟨s, rfl⟩ : ∃ s : Fin d → _, List.ofFn s = l := n ▸ ⟨_, l.ofFn_get⟩
    refine ex s ▸ sum_mem fun t _ => ?_
    by_cases n : H s t = 0
    · simp [n]
    refine Submodule.smul_mem _ _ (Mesh.mem_sections.2 ⟨const t, fun p => ?_⟩)
    rw [Mesh.eq_const (const t) le_rfl p fun j => .vertex (t 0 j)]
    refine c.mono (fun u m => .inr ?_) ((k.mem _).2 _ trivial)
    have := near s t n u
    simp only [hull, Pos.face, Set.mem_union, Set.mem_ofPred_eq, List.mem_ofFn, exists_exists_eq_and, Simplex.vertex_val] at this m ⊢
    clear * - this m; grind, fun l n => by
    obtain ⟨v, rfl⟩ : ∃ s : Fin (d + 1) → _, List.ofFn s = l := n ▸ ⟨_, l.ofFn_get⟩
    refine funext fun p => Module.eval_apply_injective ℝ (LinearMap.ext fun L => ?_)
    have := hom (fun t => L (y (.ofFn t) p)) (fun v => by
      have := congrArg L (k.eq (.ofFn v) p).symm
      rw [Mesh.eq_zero (k.mem _).1 (by simp), delta_ofFn] at this
      simpa [-List.ofFn_succ] using this) (fun φ m => by
      simp only [Mesh.eq_const (const _) le_rfl p o]
      simpa [x, e, -List.ofFn_succ, mul_sum, mul_left_comm (φ _), sum_comm (γ := α)] using congr(L $(congrFun zero ⟨φ, m⟩).1)) v
    simpa [delta_ofFn, ex, -List.ofFn_succ] using this.symm⟩ (zero_add d)
  exact ⟨b, Function.ne_iff.2 n, f [], by simpa [hull] using m [] rfl, fun v => ⟨_, (eq [v] rfl).1, by simpa [e, delta_cons] using (eq [v] rfl).2⟩⟩

end SteinbergForms.Minors

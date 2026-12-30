import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace RamanujanBound.Descent

open CategoryTheory Polynomial

variable {K C D : Type*} [Field K] [Category C] [Preadditive C] [Linear K C] [Category D] [Preadditive D] [Linear K D] {A B A' B' T : C}
  {p : K[X]} {x y : A ⟶ B}

theorem aeval_comm {a : End A} {b : End B} {f : A ⟶ B} (h : f ≫ b = a ≫ f) (p : K[X]) : f ≫ aeval b p = aeval a p ≫ f := by
  induction p using Polynomial.induction_on with
  | C c => simp only [aeval_C, Algebra.algebraMap_eq_smul_one]; exact (by simp : f ≫ (c • 𝟙 B) = (c • 𝟙 A) ≫ f)
  | add p q hp hq => rw [map_add, map_add]; exact (Preadditive.comp_add ..).trans (congr($hp + $hq).trans (Preadditive.add_comp ..).symm)
  | monomial n c k =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, End.mul_def, End.mul_def, reassoc_of% h, k, Category.assoc]

theorem map_aeval (F : C ⥤ D) [F.Additive] [F.Linear K] (a : End A) (p : K[X]) :
    aeval (A := End (F.obj A)) (F.map a) p = F.map (aeval a p) :=
  aeval_algHom_apply (AlgHom.ofLinearMap (A := End A) (B := End (F.obj A)) (F.mapLinearMap K) (F.map_id A) fun _ _ => F.map_comp ..) a p

structure Ratio (p : K[X]) (x y : A ⟶ B) : Prop where
  isIso : IsIso x
  root : ∃ τ : End A, τ ≫ x = y ∧ aeval τ p = 0

theorem ratio_iff [IsIso x] : Ratio p x y ↔ aeval (A := End A) (y ≫ inv x) p = 0 :=
  ⟨fun ⟨_, τ, e, z⟩ => by simpa [← e] using z, fun z => ⟨‹_›, _, by simp, z⟩⟩

theorem Ratio.map (h : Ratio p x y) (F : C ⥤ D) [F.Additive] [F.Linear K] : Ratio p (F.map x) (F.map y) :=
  have ⟨_, τ, e, z⟩ := h; ⟨inferInstance, F.map τ, by rw [← F.map_comp, e], by rw [map_aeval, z]; exact F.map_zero ..⟩

theorem Ratio.comp (h : Ratio p x y) (e : B ⟶ B') [IsIso e] {x' y' : A ⟶ B'} (hx : x ≫ e = x') (hy : y ≫ e = y') : Ratio p x' y' :=
  have ⟨_, τ, k, z⟩ := h; ⟨hx ▸ inferInstance, τ, by rw [← hx, reassoc_of% k, hy], z⟩

variable (C) in
structure Pencil where
  up : C ⥤ C
  (x y : ∀ E, E ⟶ up.obj E)
  comm_x {A B : C} (f : A ⟶ B) : f ≫ x B = x A ≫ up.map f
  comm_y {A B : C} (f : A ⟶ B) : f ≫ y B = y A ≫ up.map f

namespace Pencil

variable (P : Pencil C)

def Kills : List (K × K) → ∀ {E : C}, (T ⟶ E) → Prop
  | [], _, e => e = 0
  | a :: l, E, e => Kills l (e ≫ (a.1 • P.x E + a.2 • P.y E))

variable {P} {l : List (K × K)} {e f : T ⟶ A}

theorem Kills.comp (h : P.Kills l e) (f : A ⟶ B) : P.Kills l (e ≫ f) := by
  induction l generalizing A B with
  | nil => rw [Kills] at h ⊢; simp [h]
  | cons a l ih => rw [Kills] at h ⊢; simpa [P.comm_x f, P.comm_y f] using ih h (P.up.map f)

theorem Kills.zero : P.Kills l (0 : T ⟶ A) := by
  induction l generalizing A <;> simp [Kills, *]

theorem Kills.smul_sub (h : P.Kills l e) (k : P.Kills l f) (c : K) : P.Kills l (c • (e - f)) := by
  induction l generalizing A with
  | nil => rw [Kills] at h k ⊢; simp [h, k]
  | cons a l ih => rw [Kills] at h k ⊢; rw [Linear.smul_comp, Preadditive.sub_comp]; exact ih h k

theorem kills_of_ratio {l : List K} (h : Ratio (l.map (X - .C ·)).prod (P.x A) (P.y A)) (e : T ⟶ A) : P.Kills (l.map fun a => (-a, (1 : K))) e := by
  obtain ⟨-, τ, y, z⟩ := h
  replace z : e ≫ aeval τ (l.map (X - Polynomial.C ·)).prod = 0 := by rw [z]; exact Limits.comp_zero
  induction l generalizing e with
  | nil => simpa [Kills] using z
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, mul_comm, map_mul, End.mul_def, ← Category.assoc] at z
    have k : aeval τ (X - Polynomial.C a) = End.asHom τ - a • 𝟙 A := by rw [map_sub, aeval_X, aeval_C]; rfl
    have := (ih _ z).comp (P.x A)
    rw [k] at this
    simpa [Kills, y, sub_eq_neg_add] using this

theorem Kills.coprime {l m : List K} (d : l.Disjoint m) (h : P.Kills (l.map fun a => (-a, (1 : K))) e) (k : P.Kills (m.map fun a => (-a, (1 : K))) e)
    {n : ℕ} (le : l.length + m.length ≤ n) : P.Kills (.replicate n ((1, 0) : K × K)) e := by
  induction n generalizing l m A with
  | zero => obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega); exact h
  | succ n ih =>
    obtain _ | ⟨a, l⟩ := l
    · exact (show e = 0 from h) ▸ .zero
    obtain _ | ⟨b, m⟩ := m
    · exact (show e = 0 from k) ▸ .zero
    have ne : b - a ≠ 0 := sub_ne_zero.2 fun e => d List.mem_cons_self (e ▸ List.mem_cons_self)
    have := (ih (l := l) (e := e ≫ (-a • P.x A + (1 : K) • P.y A)) (List.disjoint_of_disjoint_cons_left d) h (k.comp _) (by grind)).smul_sub
      (ih (m := m) (e := e ≫ (-b • P.x A + (1 : K) • P.y A)) (List.disjoint_of_disjoint_cons_right d) (h.comp _) k (by grind)) (b - a)⁻¹
    rw [← Preadditive.comp_sub, ← Linear.comp_smul] at this
    rw [List.replicate_succ, Kills]
    convert this using 2
    match_scalars <;> field_simp <;> ring

theorem kills_of_disjoint {S S' : Finset K} (d : Disjoint S S') {n : ℕ} (le : S.card + S'.card ≤ n)
    (h : Ratio (∏ a ∈ S, (X - .C a)) (P.x A) (P.y A)) (h' : Ratio (∏ a ∈ S', (X - .C a)) (P.x A') (P.y A'))
    {a : T ⟶ A} {u : A ⟶ B} {b : T ⟶ A'} {v : A' ⟶ B} (e : a ≫ u = b ≫ v) : P.Kills (.replicate n ((1, 0) : K × K)) (a ≫ u) := by
  rw [← Finset.prod_map_toList] at h h'
  exact ((kills_of_ratio h a).comp u).coprime (m := S'.toList) (by simpa [List.Disjoint, Finset.disjoint_left] using d)
    (e ▸ (kills_of_ratio h' b).comp v) (by simpa)

end Pencil

end RamanujanBound.Descent

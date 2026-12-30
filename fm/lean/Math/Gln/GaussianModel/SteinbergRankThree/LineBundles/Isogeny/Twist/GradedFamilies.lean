import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.KoszulComplexes
import Mathlib.LinearAlgebra.Matrix.Notation
namespace SteinbergRankThree.Isogeny
open Lam
open scoped Pointwise
variable {E R V G S ι J : Type*} [Ring E] [Ring R] [AddCommGroup V] [Module E V] [Module R V] [SMulCommClass E R V] [AddCommMonoid G]
  [SetLike S V] [LinearOrder ι]

def adj (M : Matrix (Fin 2) (Fin 2) E) : Matrix (Fin 2) (Fin 2) E := !![M 1 1, -M 0 1; -M 1 0, M 0 0]

def HasDeg (T : G → S) (f : E) (d : G) : Prop := ∀ ⦃a⦄, ∀ ⦃s⦄, s ∈ T a → f • s ∈ T (a + d)

structure IsNet (T : G → S) (q : ι → E) (d : G) : Prop where
  commute (i k) : Commute (q i) (q k)
  deg (i) : HasDeg T (q i) d
  exact (a) : KosExact (fun i => DistribSMul.toLinearMap ℤ V (q i)) fun s => T (a + s.card • d)

theorem kosExact_end {q : ι → Module.End R V} {M : Finset ι → S} :
    KosExact (fun i => DistribSMul.toLinearMap ℤ V (q i)) M ↔ KosExact q M := .rfl

def spread (z : J → Fin 2 → E) (N : Submodule R V) (c : J →₀ ℕ) : Submodule R V :=
  ⨆ (l : List (J × Fin 2)) (_ : (l.map fun e => Finsupp.single e.1 1).sum = c), (l.map fun e => z e.1 e.2).prod • N

variable {z : J → Fin 2 → E} {N M : Submodule R V} {c : J →₀ ℕ} {s : V}

theorem spread_le {U : (J →₀ ℕ) → Submodule R V} (b : N ≤ U 0) (h : ∀ c j k, ∀ s ∈ U c, z j k • s ∈ U (c + .single j 1)) (c) :
    spread z N c ≤ U c := by
  refine iSup₂_le ?_
  rintro l rfl _ ⟨s, m, rfl⟩
  induction l with
  | nil => simpa using b m
  | cons e l i => simpa [mul_smul, add_comm] using h _ e.1 e.2 _ i

@[simp] theorem spread_zero : spread z N 0 = N := le_antisymm
  (iSup₂_le fun l e => by cases l <;> simp_all) (le_iSup₂_of_le [] rfl (by simp))

theorem spread_mono (l : N ≤ M) : spread z N c ≤ spread z M c := iSup₂_mono fun _ _ => Submodule.map_mono l

theorem smul_mem_spread (m : s ∈ spread z N c) (j k) : z j k • s ∈ spread z N (c + .single j 1) := by
  refine (iSup₂_le ?_ : spread z N c ≤ (spread z N (c + .single j 1)).comap (DistribSMul.toLinearMap R V (z j k))) m
  rintro l rfl _ ⟨s, m, rfl⟩
  exact Submodule.mem_iSup_of_mem ((j, k) :: l) (Submodule.mem_iSup_of_mem (by simp [add_comm]) ⟨s, m, by simp [mul_smul]⟩)

theorem mem_spread_succ (h : ∀ j k j' k', Commute (z j k) (z j' k')) {j} :
    s ∈ spread z N (c + .single j 1) ↔ ∃ u ∈ spread z N c, ∃ v ∈ spread z N c, z j 0 • u + z j 1 • v = s := by
  refine ⟨fun m => ?_, fun ⟨u, a, v, b, e⟩ => e ▸ add_mem (smul_mem_spread a j 0) (smul_mem_spread b j 1)⟩
  have e (c s) : s ∈ z j 0 • spread z N c ⊔ z j 1 • spread z N c ↔ ∃ u ∈ spread z N c, ∃ v ∈ spread z N c, z j 0 • u + z j 1 • v = s := by
    simp [Submodule.mem_sup, Submodule.mem_smul_pointwise_iff_exists]
  have := spread_le (U := fun b => spread z N b ⊓ ⨅ (c) (_ : b = c + .single j 1), z j 0 • spread z N c ⊔ z j 1 • spread z N c)
    (by simp [eq_comm]) ?_ _ m
  all_goals simp only [Submodule.mem_inf, Submodule.mem_iInf, e] at *
  · exact this.2 c rfl
  clear m e
  rintro b i k x ⟨m, p⟩
  refine ⟨smul_mem_spread m i k, fun c e => ?_⟩
  obtain rfl | n := eq_or_ne i j
  · obtain rfl := add_right_cancel e
    fin_cases k
    exacts [⟨x, m, 0, zero_mem _, by simp⟩, ⟨0, zero_mem _, x, m, by simp⟩]
  obtain ⟨a, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 (by have := congr($e j); simp [n] at this; omega) : .single j 1 ≤ b)
  obtain ⟨u, r, v, q, rfl⟩ := p a (add_comm ..)
  obtain rfl : a + .single i 1 = c := add_right_cancel (b := .single j 1) (by rw [← e]; abel)
  exact ⟨_, smul_mem_spread r i k, _, smul_mem_spread q i k, by simp only [smul_add, ← mul_smul, (h j _ i k).eq]⟩

end SteinbergRankThree.Isogeny

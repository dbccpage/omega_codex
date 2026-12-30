import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.Pencils
namespace SteinbergRankThree.Isogeny
variable {A V : Type} {R G B : Type*} [CommRing A] [Ring R] [AddCommGroup V] [Module A V] [Module R V] [SMulCommClass A R V] [AddCommMonoid G]
  {T : G → Submodule R V} {x : B → Fin 2 → A} {η Θ : B → A} {d : B → G}

variable (T x η Θ d) in
structure AreRoots : Prop where
  net (b) : IsNet T (x b) (d b)
  deg_η (b) : HasDeg T (η b) (2 • d b)
  deg_Θ (b) : HasDeg T (Θ b) (2 • d b)
  sq (b) : Θ b ^ 2 = η b ^ 2
  deriv (b k) : ∃ D : V →+ V, (∀ a, ∀ s ∈ T a, D s ∈ T (a + 3 • d b)) ∧ ∀ s, (∀ c, η c • D s = D (η c • s)) ∧
    (∀ c ≠ b, Θ c • D s = D (Θ c • s)) ∧ Θ b • D s + D (Θ b • s) = x b k ^ 5 • s

variable (T η Θ d) in
def solved (S : Finset B) (a : G) : Submodule R V := T (a + ∑ b ∈ S, 2 • d b) ⊓ ⨅ b ∈ S, LinearMap.ker (DistribSMul.toLinearMap R V (η b - Θ b))

theorem mem_solved {S a s} : s ∈ solved T η Θ d S a ↔ s ∈ T (a + ∑ b ∈ S, 2 • d b) ∧ ∀ b ∈ S, (η b - Θ b) • s = 0 := by simp [solved]

theorem mem_solved_cons {b S n a s} : s ∈ solved T η Θ d (.cons b S n) a ↔ s ∈ solved T η Θ d S (a + 2 • d b) ∧ (η b - Θ b) • s = 0 := by
  simp only [mem_solved, Finset.sum_cons, Finset.forall_mem_cons, add_assoc]; tauto

namespace AreRoots
variable (h : AreRoots T x η Θ d)
include h

theorem exact {S b} (i : Inherits A T (solved T η Θ d S)) (n : b ∉ S) (f a s) :
    s ∈ solved T η Θ d S (a + 2 • d b + 2 • d b) ∧ (bif !f then η b - Θ b else η b + Θ b) • s = 0 ↔
    ∃ r ∈ solved T η Θ d S (a + 2 • d b), (bif f then η b - Θ b else η b + Θ b) • r = s := by
  let φ (f : Bool) := DistribSMul.toLinearMap A V (bif f then η b - Θ b else η b + Θ b)
  have P : IsPeriodic (solved T η Θ d S) φ (2 • d b) :=
    ⟨Bool.forall_bool.2 ⟨i.deg ((h.deg_η b).add (h.deg_Θ b)), i.deg ((h.deg_η b).sub (h.deg_Θ b))⟩,
      fun f s => by cases f <;> simp [φ] <;> linear_combination (norm := module) -(h.sq b • s)⟩
  have K (k) : KillsHomology (solved T η Θ d S) φ (2 • d b) (x b k ^ 5) (5 • d b) := fun f a s m z => by
    obtain ⟨D, l, e⟩ := h.deriv b k
    obtain ⟨p, q, e⟩ := e s
    rw [mem_solved] at m
    have o : D s ∈ solved T η Θ d S (a + 5 • d b) := mem_solved.2 ⟨regrade (l _ _ m.1), fun c o => by
      simpa [sub_smul, p, q c (ne_of_mem_of_not_mem o n)] using congr(D $(m.2 c o))⟩
    cases f
    · exact ⟨_, o, by simp [φ, sub_smul, sub_eq_zero] at z; simp [φ, add_smul, p, z, ← e, add_comm]⟩
    · exact ⟨_, neg_mem o, by simp [φ, add_smul, add_eq_zero_iff_eq_neg] at z; simp [φ, sub_smul, p, z, ← e, add_comm]⟩
  exact P.exact ((i.net (h.net b)).isPencil.pow 5) (K 0) (K 1) f a s

theorem inherits (S) : Inherits A T (solved T η Θ d S) := by
  induction S using Finset.cons_induction with
  | empty => unfold solved; simpa using .refl
  | cons b S n i =>
    exact ⟨fun a => ⟨_, inf_le_left⟩, fun f a s m => by rw [mem_solved_cons] at m ⊢; exact ⟨(i.deg f).mem m.1, by simp [smul_comm (_ : A), m.2]⟩, fun q =>
      ((i.net q).shift (2 • d b)).ker (fun f => DistribSMul.toAddMonoidHom V (bif f then η b - Θ b else η b + Θ b))
        (fun _ _ _ => smul_comm (_ : A) ..) (h.exact i n) true fun _ _ => mem_solved_cons⟩

end AreRoots
end SteinbergRankThree.Isogeny

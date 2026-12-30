import Gln.GaussianModel.LanglandsGroup.LowPoint.Defs
import Gln.GaussianModel.LanglandsGroup.Profiles.Energy

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Integers

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {φ ψ : Z → ℝ}

namespace Low

theorem bump_zero : IsBump (0 : Z → ℝ) := ⟨le_rfl, continuous_const, .zero⟩

theorem bump_add (h : IsBump φ) (k : IsBump ψ) : IsBump (φ + ψ) :=
  ⟨add_nonneg h.nonneg k.nonneg, h.continuous.add k.continuous, h.compact.add k.compact⟩

theorem bump_sub (h : IsBump φ) (k : IsBump ψ) (l : φ ≤ ψ) : IsBump (ψ - φ) :=
  ⟨sub_nonneg.2 l, k.continuous.sub h.continuous, k.compact.sub h.compact⟩

theorem bump_sup (h : IsBump φ) (k : IsBump ψ) : IsBump (φ ⊔ ψ) :=
  ⟨le_sup_of_le_left h.nonneg, h.continuous.sup k.continuous, h.compact.sup k.compact⟩

theorem bump_inf (h : IsBump φ) (k : IsBump ψ) : IsBump (φ ⊓ ψ) :=
  ⟨le_inf h.nonneg k.nonneg, h.continuous.inf k.continuous, h.compact.inf k.compact⟩

theorem bump_pullback (h : IsBump ψ) (u : Z) : IsBump (Z.pullback u ψ) :=
  IsBump.smul ⟨fun z => h.nonneg (u * z), h.continuous.comp (continuous_const_mul u), h.compact.comp_homeomorph (.mulLeft u)⟩ (Z.exp_pos u).le

variable {M : Cover Θ Z} (S : Low M)

@[simp] theorem J_zero : S.J 0 = 0 := by simpa using S.J_smul bump_zero le_rfl

theorem J_mono (h : IsBump φ) (k : IsBump ψ) (l : φ ≤ ψ) : S.J φ ≤ S.J ψ := by
  rw [← sup_eq_right, ← S.J_sup h k, sup_eq_right.2 l]

theorem J_nonneg (h : IsBump ψ) : 0 ≤ S.J ψ := S.J_zero ▸ S.J_mono bump_zero h h.nonneg

theorem J_inf (h : IsBump φ) (k : IsBump ψ) : S.J (φ ⊓ ψ) = S.J φ ⊓ S.J ψ := by
  refine add_right_cancel (b := S.J (φ ⊔ ψ)) ?_
  rw [← S.J_add (bump_inf h k) (bump_sup h k), inf_add_sup, S.J_add h k, S.J_sup h k, inf_add_sup]

theorem J_sum {ι : Type*} (s : Finset ι) {ψ : ι → Z → ℝ} (h : ∀ i, IsBump (ψ i)) : S.J (∑ i ∈ s, ψ i) = ∑ i ∈ s, S.J (ψ i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n e => rw [Finset.sum_cons, Finset.sum_cons, S.J_add (h a) (.sum s h), e]

end Low
end LanglandsGroupTheory

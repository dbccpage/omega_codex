import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GradedSubmodules

noncomputable section

namespace FormsAsCovers.Summit.Products

open CategoryTheory RamanujanBound

variable {G B S R α β : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
  {M : GrMod 𝒜 (ModuleCat.{0} R)} [Fintype α]

variable (M α β) in
structure System where
  a : α → G
  b : β → G
  u (j i) : Shifted M (b j - a i)

namespace System

variable (s : System α β M) (N : α → GradedSubmodules M) (A : β → GradedSubmodules M)

def Solves (g : G) (w : ∀ i, M.obj (g + s.a i)) : Prop := (∀ i, w i ∈ (N i).1 _) ∧ ∀ j, ∑ i, (s.u j i).app _ (g + s.b j) (w i) ∈ (A j).1 _

def solutions (g : G) : Submodule R (∀ i, M.obj (g + s.a i)) where
  carrier := {w | s.Solves N A g w}
  zero_mem' := by simp [Solves]
  add_mem' h k := ⟨fun i => add_mem (h.1 i) (k.1 i), fun j => by simpa [Finset.sum_add_distrib] using add_mem (h.2 j) (k.2 j)⟩
  smul_mem' c _ h := ⟨fun i => Submodule.smul_mem _ c (h.1 i), fun j => by simpa [Finset.smul_sum] using Submodule.smul_mem _ c (h.2 j)⟩

def solve (i : α) : GradedSubmodules M := ⟨fun g => (s.solutions N A g).map ((M.act (g + s.a i) g 1).hom ∘ₗ .proj (φ := fun i => M.obj (g + s.a i)) i), by
  rintro g g' x _ ⟨w, h, rfl⟩
  refine ⟨fun i => M.act _ _ x (w i), ⟨fun i => GradedSubmodules.act_mem _ (h.1 i) _ x, fun j => ?_⟩, ?_⟩
  · have k := GradedSubmodules.act_mem _ (h.2 j) (g' + s.b j) x
    rwa [map_sum, ← Finset.sum_congr rfl fun i _ => (s.u j i).comm (a := g + s.a i) (b := g' + s.a i) (a' := g + s.b j) (b' := g' + s.b j) (by abel) (by abel) x (w i)] at k
  · by_cases z : s.a i = 0
    · exact (Shifted.central M 0 1).comm (by simp [z]) (by simp [z]) x _
    · have k (g) : M.act (g + s.a i) g 1 = 0 := M.act_of_ne (SetLike.one_mem_graded 𝒜) (by simpa)
      simp [k]⟩

end System

end FormsAsCovers.Summit.Products

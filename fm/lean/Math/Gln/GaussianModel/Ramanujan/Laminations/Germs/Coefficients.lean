import Gln.GaussianModel.Ramanujan.Laminations.Germs.Basic

noncomputable section

namespace RamanujanBound.Variety

open TensorProduct Module

variable {k : Type} [Field k] (X : Variety k) (V : Type) [AddCommGroup V] [Module k V]

def constBasis : Basis (Basis.ofVectorSpaceIndex k V) X.A (X.A ⊗[k] V) := (Basis.ofVectorSpace k V).baseChange X.A

variable {X V} {g : X.G} {m : X.A ⊗[k] V}

theorem coord_mem (i) (h : m ∈ X.constDeg V g) : (X.constBasis V).coord i m ∈ X.deg g :=
  constDeg_induction h (fun a ha v => by simpa [constBasis] using Submodule.smul_mem _ _ ha) fun _ _ a b => by rw [map_add]; exact add_mem a b

theorem smul_constBasis_mem {a} (h : a ∈ X.deg g) (i) : a • X.constBasis V i ∈ X.constDeg V g := by
  simpa [constBasis, smul_tmul'] using tmul_mem_constDeg h _

theorem mem_smul_of_coord {J : Ideal X.A} (h : ∀ i, (X.constBasis V).coord i m ∈ J) : m ∈ (J • ⊤ : Submodule X.A _) :=
  (X.constBasis V).linearCombination_repr m ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h i) Submodule.mem_top

variable {ι M : Type} [AddCommGroup M] [Module X.A M] (B : Basis ι X.A M) {R : Type} [CommRing R] [Algebra X.A R]

theorem lTensor_coord_eq_zero (z : R ⊗[X.A] M) (i) : (B.coord i).lTensor R z = 0 ↔ (B.baseChange R).repr z i = 0 := by
  rw [← (TensorProduct.rid X.A R).map_eq_zero_iff]
  refine iff_of_eq (congrArg (· = 0) ?_)
  induction z <;> simp [*]

end RamanujanBound.Variety

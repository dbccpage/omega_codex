import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryOperator
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.ColumnModules

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Half Filter Matrix

class Blocks {σ : Scale} (ι n : σ → Type) (α : outParam Type) where
  equiv (i) : α × ι i ≃ n i

section
variable {σ : Scale} {ι m n : σ → Type} {α β : Type}

instance Blocks.self : Blocks ι ι Unit := ⟨fun _ => .punitProd _⟩

instance Blocks.prod : Blocks ι (fun i => α × ι i) α := ⟨fun _ => .refl _⟩

instance Blocks.sum [a : Blocks ι m α] [b : Blocks ι n β] : Blocks ι (fun i => m i ⊕ n i) (α ⊕ β) :=
  ⟨fun i => (Equiv.sumProdDistrib ..).trans ((a.equiv i).sumCongr (b.equiv i))⟩

end

variable [Datum]

variable {𝕜 : Coef} {σ : Scale} {ι m n : σ → Type} {α β : Type} [Fintype α] [Fintype β] {K : Lin} [Tensor K] [ValuedField K]

structure IsOrdLat (Y : ∀ i, Submodule 𝕜.int (n i → Cl)) : Prop where
  bounded : ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ v ∈ Y i, ∀ u, ‖v u‖ ≤ Real.exp (C * σ.N i)
  coef : ∀ᶠ i in σ.𝒰, ∀ v ∈ Y i, ∀ u, v u ∈ 𝕜

def IsFull (Z : ∀ i, Submodule 𝕜.int (n i → Cl)) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ v : n i → Cl, (∀ u, v u ∈ 𝕜) → (∀ u, ‖v u‖ ≤ Real.exp (C * σ.N i)) → v ∈ Z i

def DiscreteMod (Y Z : ∀ i, Submodule 𝕜.int (n i → Cl)) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ v ∈ Y i ⊔ Z i, (∀ u, ‖v u‖ ≤ Real.exp (C * σ.N i)) → v ∈ Z i

def Bop.toMap (a : Matrix α β (Bop K)) : K.Map β α :=
  (Lin.Map.ofMat (.pull (·, ()))).comp ((Lin.Map.matrix fun x y => Bop.val (a x y)).comp (.ofMat (.pull Prod.fst)))

variable (K) [AdicField σ K] (R : Chart ι) [A : Blocks ι m α] [B : Blocks ι n β]

def ordBlocks (a : ∀ i, Matrix (m i) (n i) Cl) : Matrix α β (Bop K) :=
  .of fun x y => ordOp K R fun i => (a i).submatrix (fun u => A.equiv i (x, u)) fun v => B.equiv i (y, v)

def blockMap (a : ∀ i, Matrix (m i) (n i) Cl) : K.Map β α := Bop.toMap (ordBlocks K R a)

def ordLat (Y : ∀ i, Submodule 𝕜.int (m i → Cl)) : K.Mod α :=
  (blockMap K R fun i => Classical.epsilon fun a : Matrix (m i) (m i) Cl => 𝕜.columns a = Y i).act (ball 0)

end SteinbergRankThree

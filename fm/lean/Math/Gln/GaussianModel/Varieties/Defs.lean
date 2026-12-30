import Gln.GaussianModel.Cohomology.Field.Defs
import Gln.GaussianModel.Cohomology.Rank.Defs
import Gln.GaussianModel.Cohomology.Weil.Statement
import Gln.GaussianModel.Ramanujan.Variety.Constructions
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Complex

noncomputable section
namespace GaussianVarieties
open Filter Topology MvPolynomial GaussianCohomology GaussianFoundations.Laurent TensorProduct
open RamanujanBound (Variety)

abbrev Qbar := AlgebraicClosure ℚ

structure Factor where
  (d c : ℕ)
  eqs : Set (MvPolynomial (Fin (d + c + 1)) ℤ)
  finite : eqs.Finite
  smooth : Weil.SmoothEquations (MvPolynomial.map (Int.castRingHom ℚ) '' eqs) c
  regular (j f) : X j * f ∈ Ideal.span (MvPolynomial.map (Int.castRingHom ℚ) '' eqs) → f ∈ Ideal.span (MvPolynomial.map (Int.castRingHom ℚ) '' eqs)

abbrev Factor.Var (X : Factor) := Fin (X.d + X.c + 1)

theorem Factor.homogeneous (X : Factor) {f} (h : f ∈ X.eqs) : ∃ n, f.IsHomogeneous n :=
  (X.smooth.homogeneous _ ⟨f, h, rfl⟩).imp fun _ e => e.of_map Int.cast_injective

structure Blocks where
  {ι : Type}
  [fintype : Fintype ι]
  [dec : DecidableEq ι]
  factor : ι → Factor
  moving : ι → Bool

attribute [instance] Blocks.fintype Blocks.dec

abbrev Factor.blocks (X : Factor) (moving := true) : Blocks := ⟨fun _ : Unit => X, fun _ => moving⟩

namespace Blocks
variable (S T : Blocks) (A : Type) [CommRing A]

abbrev prod : Blocks := ⟨Sum.elim S.factor T.factor, Sum.elim S.moving T.moving⟩

abbrev Var := Σ i, (S.factor i).Var
abbrev Poly := MvPolynomial S.Var A

def dim : ℕ := ∑ i, (S.factor i).d

def vol (u : S.ι → ℝ) : ℝ := ∏ i, u i ^ (S.factor i).d

def units {N : Type} [One N] (n : N) (i : S.ι) : N := if S.moving i then n else 1

abbrev forms (g : S.ι → ℤ) : Submodule A (S.Poly A) := weightedHomogeneousSubmodule A (fun s => Pi.single s.1 1) g

def ideal : Ideal (S.Poly A) := .span (⋃ i, aeval (fun j => (X ⟨i, j⟩ : S.Poly A)) '' (S.factor i).eqs)

def width : ℕ := Fintype.card (∀ i, (S.factor i).Var)

instance : NeZero S.width := ⟨Fintype.card_ne_zero⟩

def axis (j : Fin (S.width + 1)) : ∀ i, (S.factor i).Var := Fin.cases 0 (Fintype.equivFin _).symm j

theorem axis_surjective : Function.Surjective S.axis := fun x => ⟨Fin.succ (Fintype.equivFin _ x), Equiv.symm_apply_apply ..⟩

def axes (u : S.ι → ℕ) (j : Fin (S.width + 1)) : S.Poly A := ∏ i, X ⟨i, S.axis j i⟩ ^ u i

def Ring := S.Poly Qbar ⧸ S.ideal Qbar deriving CommRing, Algebra Qbar

def reduce : S.Poly Qbar →ₐ[Qbar] S.Ring := Ideal.Quotient.mkₐ _ _

end Blocks

class Embedded {A : Type} [CommRing A] (X : Variety A) (S : outParam Blocks) where
  degree : (S.ι → ℤ) ≃+ X.G
  reduce : S.Poly A →ₐ[A] X.A
  reduce_eq_zero {f} : reduce f = 0 ↔ f ∈ S.ideal A
  deg_eq (g) : X.deg (degree g) = (S.forms A g).map reduce.toLinearMap
  irr_eq : X.irr = ∏ i, .span (.range fun j => reduce (.X ⟨i, j⟩))

def saturate {σ A : Type} [CommRing A] (I : Ideal (MvPolynomial σ A)) : Ideal (MvPolynomial σ A) where
  carrier := {f | ∀ j, ∃ k : ℕ, X j ^ k * f ∈ I}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' h h' j := let ⟨k, h⟩ := h j; let ⟨l, h'⟩ := h' j
    ⟨k + l, by convert add_mem (I.mul_mem_left (X j ^ l) h) (I.mul_mem_left (X j ^ k) h') using 1; ring⟩
  smul_mem' c _ h j := (h j).imp fun _ m => by rw [smul_eq_mul, mul_left_comm]; exact I.mul_mem_left c m

abbrev Factor.Mark (X : Factor) := List (Set (MvPolynomial X.Var Qbar) × ℝ)

def Factor.Mark.product {X : Factor} (m : X.Mark) (u : ℕ) : Ideal (MvPolynomial X.Var Qbar) :=
  (m.map fun p : _ × ℝ => Ideal.span {f ∈ p.1 | ∃ n, IsHomogeneous f n} ^ ⌈p.2 * u⌉₊).prod

def Factor.Mark.ideal {X : Factor} (m : X.Mark) (u : ℕ) : Ideal (MvPolynomial X.Var Qbar) :=
  saturate (m.product u ⊔ .span (MvPolynomial.map (Int.castRingHom Qbar) '' X.eqs))

theorem Factor.Mark.mem_ideal {X : Factor} {m : X.Mark} {u} {f : MvPolynomial X.Var Qbar} :
    f ∈ m.ideal u ↔ ∀ j, ∃ k : ℕ, MvPolynomial.X j ^ k * f ∈ m.product u ⊔ .span (MvPolynomial.map (Int.castRingHom Qbar) '' X.eqs) := .rfl

abbrev Blocks.Mark (S : Blocks) := ∀ i, (S.factor i).Mark

variable {S : Blocks} {F F' R α β : Type}

namespace Blocks.Mark

def ideal (m : S.Mark) (u : S.ι → ℕ) : Ideal (S.Poly Qbar) := ⨆ i, ((m i).ideal (u i)).map (rename (R := Qbar) (⟨i, ·⟩))

def zero : S.Mark := fun _ => [(∅, 1)]

def move (σ : Qbar →+* Qbar) (t : ℝ) (m : S.Mark) : S.Mark := fun i => if S.moving i then (m i).map fun p => (map σ '' p.1, t * p.2) else m i

end Blocks.Mark

abbrev Problem (S : Blocks) (F α : Type) := Set (S.Mark × (α → F))

namespace Problem

def map (φ : F → F') (W : Problem S F α) : Problem S F' α := Prod.map id (φ ∘ ·) '' W

def move (σ : Qbar →+* Qbar) (t : ℝ) (φ : F → F) (W : Problem S F α) : Problem S F α := Prod.map (.move σ t) (φ ∘ ·) '' W

def comap [Ring F] [Fintype β] (g : Matrix α β F) (W : Problem S F β) : Problem S F α := Prod.map id g.mulVec '' W

def ker (g : Matrix α β F) : Problem S F α := .range fun b => (.zero, (g · b))

variable [Ring R] [Algebra Qbar R] [Fintype α] (W : Problem S R α) (u : S.ι → ℕ) (g : S.ι → ℤ)

def sol : Submodule R (α → R ⊗[Qbar] S.Ring) :=
  .pi .univ (fun _ => ((S.forms Qbar g).map S.reduce.toLinearMap).baseChange R) ⊓
    ⨅ c ∈ W, ((((c.1.ideal u).map S.reduce).restrictScalars Qbar).baseChange R).comap (∑ a, LinearMap.mulRight R (c.2 a ⊗ₜ 1) ∘ₗ .proj a)

def chains : Submodule R (Finset (Fin (S.width + 1)) → α → R ⊗[Qbar] S.Ring) := .pi .univ fun T => W.sol u fun i => g i + T.card * u i

variable (S R α) in
def koszul : Module.End R (Finset (Fin (S.width + 1)) → α → R ⊗[Qbar] S.Ring) :=
  .pi fun U => .pi fun a => ∑ T, LinearMap.mulRight R ((1 : R) ⊗ₜ S.reduce (RamanujanBound.Koszul.coef (S.axes Qbar u) U T)) ∘ₗ .proj a ∘ₗ .proj T

def homology [Norm R] [Neumann R] : ℝ := rdim R (W.chains u g) - 2 * rdim R ((W.chains u g).map (koszul S R α u))

end Problem

structure Germs (F R : Type) [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] where
  filter : Ultrafilter ℕ
  n : ℕ → ℕ
  pos (i) : 0 < n i
  tendsto : Tendsto n filter atTop
  emb : F →ₒ[Qbar] UltraPower R filter
  const : R →ₒ[Qbar] F
  emb_const : emb.comp const = toUltraPower Qbar R filter

namespace Germs
variable [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] (γ : Germs F R) [Fintype α] [Fintype β]

def lift (x : F) : ℕ → R := Function.invFun (ultraMk Qbar R γ.filter) (γ.emb x)

def limit (f : Problem S R α → (S.ι → ℕ) → ℝ) (W : Problem S F α) : ℝ := limUnder atTop fun s : Finset W =>
  limUnder γ.filter fun i => f (Problem.map (γ.lift · i) (Subtype.val '' (s : Set W))) (S.units (γ.n i)) / S.vol (S.units (γ.n i))

def dim (W : Problem S F α) (a : S.ι → ℝ) : ℝ := γ.limit (fun W u => rdim R (W.sol u fun i => ⌈a i * u i⌉)) W

def defect (W : Problem S F α) (a : S.ι → ℝ) : ℝ := γ.limit (fun W u => W.homology u fun i => ⌈a i * u i⌉) W

def IsCycle (W : Problem S F α) : Prop := ∀ᶠ a in atTop, γ.defect W a = 0

def gap (W : Problem S F α) (g : Matrix α β F) (W' : Problem S F β) (a : S.ι → ℝ) : ℝ :=
  γ.dim W a + γ.dim W' a + γ.dim (W ∪ .ker g) a - 2 * γ.dim (W ∪ W'.comap g) a

structure IsTest (μ : ∀ ⦃α : Type⦄ [Fintype α], Problem S F α → ℝ) (grid : Finset (S.ι → ℝ)) (C : ℝ) : Prop where
  bounded {α : Type} [Fintype α] {W : Problem S F α} : W.Finite → |μ W| ≤ C * ∑ a ∈ grid, γ.dim W a
  additive {α β : Type} [Fintype α] [Fintype β] {W : Problem S F α} {W' : Problem S F β} (g : Matrix α β F) : W.Finite → W'.Finite →
    |μ W - μ (W ∪ .ker g) - μ W'| ≤ C * ∑ a ∈ grid, (γ.defect W a + γ.defect (W ∪ .ker g) a + γ.defect W' a + γ.gap W g W' a)

structure IsSymmetry (σ : Qbar ≃+* Qbar) (t : ℝ) (φ : F →ₒ[Qbar] F) : Prop where
  pos : 0 < t
  dim_move {S : Blocks} {α : Type} [Fintype α] (W : Problem S F α) (a : S.ι → ℝ) : (∀ i, 0 < a i) →
    γ.dim (W.move σ t φ) (S.units t * a) = S.vol (S.units t) * γ.dim W a

end Germs
end GaussianVarieties

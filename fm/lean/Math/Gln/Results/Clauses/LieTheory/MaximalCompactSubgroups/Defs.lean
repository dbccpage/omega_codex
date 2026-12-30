import Mathlib

set_option autoImplicit false

noncomputable section

open Matrix Filter Topology NormedSpace
open scoped ComplexOrder Kronecker

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

section Words

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def zariskiClosureGL (D : Set (GL n ℂ)) : Set (GL n ℂ) :=
  {g | ∀ f : MvPolynomial (n × n) ℂ, (∀ x ∈ D, f.eval (fun p => x.val p.1 p.2) = 0) → f.eval (fun p => g.val p.1 p.2) = 0}

theorem subset_zariskiClosureGL (D : Set (GL n ℂ)) : D ⊆ zariskiClosureGL D := fun g hg _ h => h g hg

theorem zariskiClosure_subset_of_subset {D E : Set (GL n ℂ)} (h : D ⊆ zariskiClosureGL E) : zariskiClosureGL D ⊆ zariskiClosureGL E := fun _ hg f hf => hg f fun _ hx => h hx f hf

def IsAlg (H : Subgroup (GL n ℂ)) : Prop := zariskiClosureGL (H : Set (GL n ℂ)) ⊆ H

variable (n) in
def regularFunctionsGL : Subalgebra ℂ (GL n ℂ → ℂ) :=
  Algebra.adjoin ℂ ({f | ∃ i j, f = fun g : GL n ℂ => g.val i j} ∪ {f | ∃ i j, f = fun g : GL n ℂ => g⁻¹.val i j})

def IsReg {H : Subgroup (GL n ℂ)} (T : H →* Matrix m m ℂ) : Prop := ∀ i j, ∃ f ∈ regularFunctionsGL n, ∀ g : H, T g i j = f g

def IsPart (ψ : ℂ → ℂ) (M s : Matrix n n ℂ) : Prop :=
  ∀ (α : ℂ) (k : ℕ) (v : n → ℂ), (M - α • 1) ^ k *ᵥ v = 0 → s *ᵥ v = ψ α • v

def IsMult (ψ : ℂ → ℂ) : Prop := ψ 1 = 1 ∧ ∀ α ≠ 0, ∀ β ≠ 0, ψ (α * β) = ψ α * ψ β

def conj (g : GL n ℂ) (H : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) := H.map (MulAut.conj g).toMonoidHom

def subgroupMatrices (H : Subgroup (GL n ℂ)) : Set (Matrix n n ℂ) := Units.val '' (H : Set (GL n ℂ))

def Stable (S : Set (Matrix n n ℂ)) (U : Submodule ℂ (n → ℂ)) : Prop := ∀ x ∈ S, ∀ v ∈ U, x *ᵥ v ∈ U

def IsSemisimple (S : Set (Matrix n n ℂ)) : Prop := ∀ U, Stable S U → ∃ U', IsCompl U U' ∧ Stable S U'

structure IsBlocks (S : Set (Matrix n n ℂ)) {ι : Type} [Fintype ι] {d : ι → ℕ} (Q : ∀ i, Matrix (Fin (d i + 1)) n ℂ)
    (J : ∀ i, Matrix n (Fin (d i + 1)) ℂ) : Prop where
  same (i) : Q i * J i = 1
  other (i j) : i ≠ j → Q i * J j = 0
  total : ∑ i, J i * Q i = 1
  comm (i) : ∀ x ∈ S, J i * Q i * x = x * (J i * Q i)
  full (i) : Submodule.span ℂ ((fun x => Q i * x * J i) '' S) = ⊤

def matrixTensorPower (a : ℕ) (M : Matrix n n ℂ) : Matrix (Fin a → n) (Fin a → n) ℂ := Matrix.of fun i j => ∏ s, M (i s) (j s)

def tens (a b : ℕ) (g : GL n ℂ) : Matrix ((Fin a → n) × (Fin b → n)) ((Fin a → n) × (Fin b → n)) ℂ :=
  matrixTensorPower a g.val ⊗ₖ matrixTensorPower b g⁻¹.valᵀ

def IsHarmonic {ι : Type} [Fintype ι] (h h' : ι → Matrix n n ℂ) : Prop :=
  (∀ i, h i * h' i = 1) ∧ ∃ X Y : ι → Matrix n n ℂ,
    (∀ i, (X i).IsHermitian ∧ (Y i).IsHermitian ∧ (h i)ᴴ * h i = exp (X i) ∧ (h' i)ᴴ * h' i = exp (Y i)) ∧ ∑ i, (X i + Y i) = 0

def IsSelfAdj (H : Subgroup (GL n ℂ)) : Prop := ∀ h ∈ H, ∃ h' ∈ H, h'.val = h.valᴴ

def diag (e x : Matrix n n ℂ) : Matrix n n ℂ := e * x * e + (1 - e) * x * (1 - e)

def IsUpper (e : Matrix n n ℂ) (H : Subgroup (GL n ℂ)) : Prop := e * e = e ∧ ∀ h ∈ H, (1 - e) * h.val * e = 0

structure IsGood (H K : Subgroup (GL n ℂ)) : Prop where
  le : K ≤ H
  compact : IsCompact (K : Set (GL n ℂ))
  into : ∀ C ≤ H, IsCompact (C : Set (GL n ℂ)) → ∃ h ∈ H, ∀ c ∈ C, h * c * h⁻¹ ∈ K
  max : ∀ C ≤ H, IsCompact (C : Set (GL n ℂ)) → K ≤ C → C ≤ K
  fusion : ∀ k ∈ K, ∀ h ∈ H, h * k * h⁻¹ ∈ K → ∃ u ∈ K, h * k * h⁻¹ = u * k * u⁻¹
  levi : ∃ σ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, (∀ h ∈ H, ∃ l ∈ zariskiClosureGL (K : Set (GL n ℂ)), σ h.val = l.val) ∧
    (∀ h ∈ H, ∀ h' ∈ H, σ (h.val * h'.val) = σ h.val * σ h'.val) ∧ (∀ k ∈ K, σ k.val = k.val) ∧ ∀ h ∈ H, (σ h.val).trace = h.val.trace

end Words

structure St_Zar : Prop where
  clear {n : Type} [Fintype n] [DecidableEq n] : ∀ f ∈ regularFunctionsGL n, ∃ (N : ℕ) (p : MvPolynomial (n × n) ℂ),
    ∀ g : GL n ℂ, g.val.det ^ N * f g = p.eval fun q => g.val q.1 q.2
  poly {n : Type} [Fintype n] [DecidableEq n] (p : MvPolynomial (n × n) ℂ) : (fun g : GL n ℂ => p.eval fun q => g.val q.1 q.2) ∈ regularFunctionsGL n
  vanish {n : Type} [Fintype n] [DecidableEq n] (D : Set (GL n ℂ)) : ∀ f ∈ regularFunctionsGL n, (∀ x ∈ D, f x = 0) → ∀ g ∈ zariskiClosureGL D, f g = 0
  span {n m p : Type} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] (D : Set (GL n ℂ)) (T : GL n ℂ → Matrix m p ℂ) :
    (∀ i j, (fun g => T g i j) ∈ regularFunctionsGL n) → ∀ g ∈ zariskiClosureGL D, T g ∈ Submodule.span ℂ (T '' D)
  move {n : Type} [Fintype n] [DecidableEq n] (a b : GL n ℂ) : ∀ f ∈ regularFunctionsGL n, (fun g => f (a * g * b)) ∈ regularFunctionsGL n
  inv {n : Type} [Fintype n] [DecidableEq n] : ∀ f ∈ regularFunctionsGL n, (fun g => f g⁻¹) ∈ regularFunctionsGL n
  continuous {n : Type} [Fintype n] [DecidableEq n] : ∀ f ∈ regularFunctionsGL n, Continuous f
  group {n : Type} [Fintype n] [DecidableEq n] (D : Subgroup (GL n ℂ)) : ∃ G : Subgroup (GL n ℂ), (G : Set (GL n ℂ)) = zariskiClosureGL (D : Set (GL n ℂ))
  isClosed {n : Type} [Fintype n] [DecidableEq n] (D : Set (GL n ℂ)) : IsClosed (zariskiClosureGL D)
  mem_conj {n : Type} [Fintype n] [DecidableEq n] (g : GL n ℂ) (K : Subgroup (GL n ℂ)) :
    ∀ x ∈ zariskiClosureGL (K : Set (GL n ℂ)), g * x * g⁻¹ ∈ zariskiClosureGL (conj g K : Set (GL n ℂ))
  alg_conj {n : Type} [Fintype n] [DecidableEq n] (g : GL n ℂ) (H : Subgroup (GL n ℂ)) : IsAlg H → IsAlg (conj g H)
  compact {n : Type} [Fintype n] [DecidableEq n] (D : Set (GL n ℂ)) (B : ℝ) : IsClosed D →
    (∀ g ∈ D, ∀ i j, ‖g.val i j‖ ≤ B ∧ ‖g⁻¹.val i j‖ ≤ B) → IsCompact D
  line {n : Type} [Fintype n] [DecidableEq n] (H : Subgroup (GL n ℂ)) (g g' : GL n ℂ) (t : ℂ) : IsAlg H → g ∈ H →
    (g.val - 1) * (g.val - 1) = 0 → g'.val - 1 = t • (g.val - 1) → g' ∈ H

structure St_Tens : Prop where
  tensorPowerOne {n : Type} [Fintype n] [DecidableEq n] (a : ℕ) : matrixTensorPower a (1 : Matrix n n ℂ) = 1
  tensorPowerMul {n : Type} [Fintype n] [DecidableEq n] (a : ℕ) (x y : Matrix n n ℂ) : matrixTensorPower a (x * y) = matrixTensorPower a x * matrixTensorPower a y
  one {n : Type} [Fintype n] [DecidableEq n] (a b : ℕ) : tens a b (1 : GL n ℂ) = 1
  mul {n : Type} [Fintype n] [DecidableEq n] (a b : ℕ) (g h : GL n ℂ) : tens a b (g * h) = tens a b g * tens a b h
  trace {n : Type} [Fintype n] [DecidableEq n] (a b : ℕ) (g : GL n ℂ) : (tens a b g).trace = g.val.trace ^ a * g⁻¹.val.trace ^ b
  mem {n : Type} [Fintype n] [DecidableEq n] (a b : ℕ) (i j) : (fun g : GL n ℂ => tens a b g i j) ∈ regularFunctionsGL n
  span {n : Type} [Fintype n] [DecidableEq n] : ∀ f ∈ regularFunctionsGL n,
    f ∈ Submodule.span ℂ {f : GL n ℂ → ℂ | ∃ a b i j, f = fun g => tens a b g i j}
  faithful {n : Type} [Fintype n] [DecidableEq n] : Function.Injective (tens 1 0 : GL n ℂ → _)

structure St_Part : Prop where
  existsUnique {n : Type} [Fintype n] [DecidableEq n] (ψ : ℂ → ℂ) (M : Matrix n n ℂ) : ∃! s, IsPart ψ M s
  mul {n : Type} [Fintype n] [DecidableEq n] {ψ ψ' : ℂ → ℂ} {M s s' : Matrix n n ℂ} : IsPart ψ M s → IsPart ψ' M s' → IsPart (ψ * ψ') M (s * s')
  congr {n : Type} [Fintype n] [DecidableEq n] {ψ ψ' : ℂ → ℂ} {M s : Matrix n n ℂ} :
    (∀ α ∈ M.charpoly.roots, ψ α = ψ' α) → IsPart ψ M s → IsPart ψ' M s
  conj {n : Type} [Fintype n] [DecidableEq n] {ψ : ℂ → ℂ} {M s : Matrix n n ℂ} (g : GL n ℂ) :
    IsPart ψ M s → IsPart ψ (g.val * M * g⁻¹.val) (g.val * s * g⁻¹.val)
  comm {n : Type} [Fintype n] [DecidableEq n] {ψ : ℂ → ℂ} {M s x : Matrix n n ℂ} : IsPart ψ M s → Commute x M → Commute x s
  trace {n : Type} [Fintype n] [DecidableEq n] {ψ : ℂ → ℂ} {M s : Matrix n n ℂ} : IsPart ψ M s → s.trace = (M.charpoly.roots.map ψ).sum
  unit {n : Type} [Fintype n] [DecidableEq n] {ψ : ℂ → ℂ} (g : GL n ℂ) : (∀ α ≠ 0, ψ α ≠ 0) → ∃ s : GL n ℂ, IsPart ψ g.val s.val
  compact {n : Type} [Fintype n] [DecidableEq n] {ψ : ℂ → ℂ} (g s : GL n ℂ) : (∀ α ≠ 0, ‖ψ α‖ = 1) → IsPart ψ g.val s.val →
    IsCompact ((Subgroup.zpowers s).topologicalClosure : Set (GL n ℂ))
  diagonal {n : Type} [Fintype n] [DecidableEq n] (ψ : ℂ → ℂ) (d : n → ℂ) : IsPart ψ (diagonal d) (diagonal (ψ ∘ d))
  blocks {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {ψ : ℂ → ℂ} {M s : Matrix n n ℂ} {M' s' : Matrix m m ℂ} :
    IsPart ψ M s → IsPart ψ M' s' → IsPart ψ (fromBlocks M 0 0 M') (fromBlocks s 0 0 s')

structure St_Jordan : Prop where
  mem {n : Type} [Fintype n] [DecidableEq n] {ψ : ℂ → ℂ} (g s : GL n ℂ) : IsMult ψ → IsPart ψ g.val s.val → s ∈ zariskiClosureGL (Set.range fun k : ℕ => g ^ k)
  map {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {ψ : ℂ → ℂ} {H : Subgroup (GL n ℂ)} (T : H →* Matrix m m ℂ) (g s : H) :
    IsReg T → IsMult ψ → IsPart ψ g.val.val s.val.val → IsPart ψ (T g) (T s)

structure St_Compact : Prop where
  mean {C E : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E] (f : C → E) : Continuous f →
    ∃ y : E, (∀ W : Submodule ℂ E, (∀ c, f c ∈ W) → y ∈ W) ∧
      ∀ (c : C) (L : E →ₗ[ℂ] E) (v : E), (∀ x, f (c * x) = L (f x) + v) → y = L y + v
  form {C m : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] [Fintype m] [DecidableEq m]
    (T : C →* Matrix m m ℂ) : Continuous T → ∃ q : Matrix m m ℂ, q.PosDef ∧ ∀ c, (T c)ᴴ * q * T c = q
  semisimple {C m : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] [Fintype m] [DecidableEq m]
    (T : C →* Matrix m m ℂ) : Continuous T → IsSemisimple (Set.range T)
  dense {C m : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] [Fintype m] [DecidableEq m]
    (j : C →* GL m ℂ) (f : C → ℂ) : Continuous j → Function.Injective j → Continuous f → ∀ ε > 0, ∃ p ∈ regularFunctionsGL m, ∀ c, ‖f c - p (j c)‖ ≤ ε

def St_Blocks : Prop :=
  ∀ (A m : Type) [Group A] [Fintype m] [DecidableEq m] (S : A →* Matrix m m ℂ), IsSemisimple (Set.range S) →
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (Q : ∀ i, Matrix (Fin (d i + 1)) m ℂ) (J : ∀ i, Matrix m (Fin (d i + 1)) ℂ), IsBlocks (Set.range S) Q J

structure St_Klein : Prop where
  log {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : A.PosDef → ∃ X : Matrix n n ℂ, X.IsHermitian ∧ A = exp X
  le {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : X.IsHermitian → ∃ C : ℝ, ∀ Y : Matrix n n ℂ, Y.IsHermitian →
    (Y * Y).trace.re ≤ (X * X).trace.re + 2 * (X * exp (-X) * (exp Y - exp X)).trace.re +
      C * ((exp (-X) * exp Y).trace.re + (exp X * exp (-Y)).trace.re - 2 * Fintype.card n)

def St_Harmonic : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (h : ι → GL (Fin (d + 1)) ℂ), Submodule.span ℂ (Set.range fun i => (h i).val) = ⊤ →
    ∃ g : GL (Fin (d + 1)) ℂ, IsHarmonic (fun i => (g * h i * g⁻¹).val) fun i => (g * h i * g⁻¹)⁻¹.val

def St_Adjoint : Prop :=
  ∀ (ι n : Type) [Fintype ι] [Fintype n] [DecidableEq n] (h h' : ι → Matrix n n ℂ) (U : Submodule ℂ (n → ℂ)), IsHarmonic h h' →
    Stable (Set.range h) U → Stable (Set.range fun i => (h i)ᴴ) U

structure St_Ops : Prop where
  one (ι n : Type) [Fintype ι] [Fintype n] [DecidableEq n] : IsHarmonic (fun _ : ι => (1 : Matrix n n ℂ)) fun _ => 1
  kron {ι n m : Type} [Fintype ι] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {h h' : ι → Matrix n n ℂ} {k k' : ι → Matrix m m ℂ} :
    IsHarmonic h h' → IsHarmonic k k' → IsHarmonic (fun i => h i ⊗ₖ k i) fun i => h' i ⊗ₖ k' i
  sum {ι n m : Type} [Fintype ι] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {h h' : ι → Matrix n n ℂ} {k k' : ι → Matrix m m ℂ} :
    IsHarmonic h h' → IsHarmonic k k' → IsHarmonic (fun i => fromBlocks (h i) 0 0 (k i)) fun i => fromBlocks (h' i) 0 0 (k' i)
  pow {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {h h' : ι → Matrix n n ℂ} (a : ℕ) :
    IsHarmonic h h' → IsHarmonic (fun i => matrixTensorPower a (h i)) fun i => matrixTensorPower a (h' i)

def St_HarmonicSum : Prop :=
  ∀ (κ ι n : Type) [Fintype κ] [Fintype ι] [Fintype n] [DecidableEq n] (h : κ → GL n ℂ) (d : ι → ℕ) (Q : ∀ i, Matrix (Fin (d i + 1)) n ℂ)
    (J : ∀ i, Matrix n (Fin (d i + 1)) ℂ), IsBlocks (Set.range fun i => (h i).val) Q J →
    ∃ g : GL n ℂ, IsHarmonic (fun i => (g * h i * g⁻¹).val) fun i => (g * h i * g⁻¹)⁻¹.val

def MostowSelfAdjoint : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (H : Subgroup (GL n ℂ)), IsAlg H → IsSemisimple (subgroupMatrices H) → ∃ g, IsSelfAdj (conj g H)

def St_Sqrt : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (H : Subgroup (GL n ℂ)), IsAlg H → ∀ p ∈ H, p.val.PosDef →
    ∃ s ∈ H, s.val.PosDef ∧ s * s = p ∧ (∀ x, Commute x p.val → Commute x s.val) ∧ s ∈ zariskiClosureGL {u | u ∈ H ∧ u.valᴴ * u.val = 1}

def St_Cartan : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (H C : Subgroup (GL n ℂ)), IsAlg H → IsSelfAdj H → C ≤ H → IsCompact (C : Set (GL n ℂ)) →
    ∃ h ∈ H, ∀ c ∈ C, (h * c * h⁻¹).valᴴ * (h * c * h⁻¹).val = 1

def St_SelfAdj : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (H : Subgroup (GL n ℂ)), IsAlg H → IsSelfAdj H → ∃ K, IsGood H K

def St_Split : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (H : Subgroup (GL n ℂ)), ¬IsSemisimple (subgroupMatrices H) → ∃ e, IsUpper e H ∧
    Module.finrank ℂ (Submodule.span ℂ (diag e '' subgroupMatrices H)) < Module.finrank ℂ (Submodule.span ℂ (subgroupMatrices H))

def St_Image : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (H H' : Subgroup (GL n ℂ)) (π : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ), IsAlg H →
    (∀ g, g ∈ H' ↔ ∃ h ∈ H, g.val = π h.val) → (∀ h ∈ H, (π h.val).det = h.val.det) → IsAlg H'

def St_Lift : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (H C : Subgroup (GL n ℂ)) (e : Matrix n n ℂ), IsAlg H → IsUpper e H →
    IsCompact (C : Set (GL n ℂ)) → (∀ c ∈ C, ∃ h ∈ H, c.val = diag e h.val) →
    ∃ a : GL n ℂ, e * (a.val - 1) * (1 - e) = a.val - 1 ∧ ∀ c ∈ C, a * c * a⁻¹ ∈ H

def St_Step : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (H H' K' : Subgroup (GL n ℂ)) (e : Matrix n n ℂ), IsAlg H → IsUpper e H →
    (∀ g, g ∈ H' ↔ ∃ h ∈ H, g.val = diag e h.val) → IsGood H' K' → ∃ K, IsGood H K

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

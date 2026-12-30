import Gln.GaussianModel.SteinbergForms.FilledFibre.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Defs

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub Finset
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {n : ℕ}

def Divisor.Primitive (D : Divisor n) : Prop := ∀ l ∈ D.support, ‖l.form‖ = 1

def Frames.matrix {K : Lin} [Tensor K] [ValuedField K] (Y : Frames n K) {ι κ : Type} [Fintype ι] [Fintype κ] (D : κ → Divisor n) (E : ι → Divisor n)
    (a : Matrix ι κ (Y.Pt → Bop K)) : K.Map (Σ j, Fin (Y.dim (D j))) (Σ i, Fin (Y.dim (E i))) :=
  ∑ i, ∑ j, (Lin.Map.ofMat (.extend fun u => ⟨i, u⟩)).comp ((Y.act (D j) (E i) (a i j)).comp (.ofMat (.pull fun u => ⟨j, u⟩)))

variable (n) in
structure Stokes.Ring where
  B : Type
  [ring : _root_.Ring B]
  [algebra : Algebra ℚ B]
  sec : Divisor n → Submodule ℚ B
  one_mem : 1 ∈ sec 0
  mul_mem {D E a b} : a ∈ sec D → b ∈ sec E → a * b ∈ sec (D + E)
  sec_mono : Monotone sec
  pw : ℝ → B
  power_mem_aux {t} : 0 ≤ t → pw t ∈ sec 0

namespace Stokes.Ring
attribute [instance] ring algebra
variable (A : Stokes.Ring n)

structure Matrix where
  (ι κ : Type)
  [rows : Fintype ι]
  [cols : Fintype κ]
  source : κ → Divisor n
  target : ι → Divisor n
  entry : _root_.Matrix ι κ A.B
  source_primitive (j) : (source j).Primitive
  target_primitive (i) : (target i).Primitive
  mem (i j) : entry i j ∈ A.sec (target i - source j)

attribute [instance] Matrix.rows Matrix.cols

structure Module where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  value : A.B →+* Bop K
  value_power (t) : value (A.pw t) = (Bop.power K t).1
  steps : ℕ
  step : Fin 2 → ℕ → Divisor n → K.Mod Unit
  antitone (p) : Antitone (step p)
  top : step 0 0 = step 1 0
  bot : step 0 steps = step 1 steps
  bounded (p k D) : step p k D ≲ ball 0
  act_le {D E a} (p k) : a ∈ A.sec (E - D) → (Bop.val (value a)).act (step p k D) ≤ step p k E

namespace Module
attribute [instance] tensor valued
variable {A} (Q : A.Module)

def len (a : A.Matrix) (p : Fin 2) (k l : ℕ) : ℝ :=
  ValuedField.len ((Bop.toMap (a.entry.map Q.value)).act (inter fun j => (Q.step p k (a.source j)).comap (.pull fun _ => j)))
    (inter fun i => (Q.step p l (a.target i)).comap (.pull fun _ => i))

end Module
end Stokes.Ring

variable {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]

structure Annulus (Y : ∀ i, Fibre n (K i)) extends Stokes.Ring n where
  res (i) : B → (Y i).Pt → Bop (K i)
  res_one (i) : res i 1 =ᶠ[(Y i).large] 1
  res_add (i a b) : res i (a + b) =ᶠ[(Y i).large] res i a + res i b
  res_mul (i a b) : res i (a * b) =ᶠ[(Y i).large] res i a * res i b
  res_power (i t) : res i (pw t) =ᶠ[(Y i).large] fun _ => (Bop.power (K i) t).1
  res_mem (i) {D a} : Divisor.Primitive D → a ∈ sec D → (Y i).Integral D (res i a)
  off_res (i a) : Off (Y i).sites (res i a)

namespace Annulus
variable {Y : ∀ i, Fibre n (K i)} (A : Annulus Y)

def map (a : A.Matrix) (i : Fin 2) := (Y i).matrix a.source a.target (a.entry.map (A.res i))

def len (a : A.Matrix) (i : Fin 2) (θ : ℝ) : ℝ := ValuedField.len ((A.map a i).act (ball 0)) (ball θ) / (Y i).unit

structure Layers (Q : A.Module) (m θ δ : ℝ) (s : Set A.Matrix) : Prop where
  mass_pos : 0 < m
  steps_pos : 0 < Q.steps
  twist_le (p k D) : twist θ (Q.step p k D) ≤ Q.step p (k + 1) D
  near (p) : ∀ k < Q.steps, ∀ a ∈ s, |Q.len a p k (k + 1) - m * A.len a p θ| ≤ δ * m

def Stokes : Prop := ∀ r : Set A.Matrix, r.Finite → ∀ ε > (0 : ℝ), ∀ᶠ θ : ℝ in atTop, ∀ s : Set A.Matrix, s.Finite → ∀ δ > 0, ∃ Q m,
  A.Layers Q m θ δ s ∧ ∀ p, ∀ a ∈ r, Q.len a p 0 Q.steps ≤ ∑ k ∈ range Q.steps, Q.len a p k (k + 1) + ε * θ * (Q.steps * m)

end Annulus
end SteinbergForms.Filling

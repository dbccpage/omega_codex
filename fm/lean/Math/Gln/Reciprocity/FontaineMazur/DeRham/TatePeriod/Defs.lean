import Gln.Reciprocity.FontaineMazur.Registers.Model
import Gln.Reciprocity.FontaineMazur.Traces.Boxes.Defs

noncomputable section

open Function Real Set FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point

namespace FontaineMazurTheory.DeRham.Tate

def Near {L : Type*} [CompleteMetricLattice L] (x y : RealFiltration L) (s : ℝ) : Prop :=
  ∀ R > (0 : ℝ), ∃ z : RealFiltration L, z.IsInterleaved y (R * s) ∧ dist x z ≤ s / R

variable {V Z ι : Type} [AddCommGroup V] [Fintype ι] {M q : ℕ}

variable (V) in
open Classical in
def scale (q : ℕ) : Equiv.Perm V := if h : Bijective fun v : V => q • v then .ofBijective _ h else 1

theorem scale_apply (h : Bijective fun v : V => q • v) (v : V) : scale V q v = q • v := by
  rw [scale, dif_pos h]; rfl

@[simps] def slide (f : Z → V) : Equiv.Perm (V × Z) where
  toFun v := (v.1 + f v.2, v.2)
  invFun v := (v.1 - f v.2, v.2)
  left_inv v := by simp
  right_inv v := by simp

def seed (ξ : ι → V) (e : ι → ZMod M) : V := ∑ i, (e i).val • ξ i

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] [Finite V] [Finite Z] [Nonempty Z] [NeZero M]

def lift (f : Z → V) (y : Point G Z) : Point G (V × Z) := relabel (slide f).symm (sum (block G V 1) y)

abbrev times (q : ℕ) (y : Point G V) : Point G V := relabel (scale V q) y

structure IsTate (P : PrimeDepths Λ) (w : ℕ) (C n D : ℝ) (I : Set ℝ) (Y : ℝ → Point G (ι → ZMod M)) : Prop where
  le_log : D ≤ log M
  log_le : log M ≤ D + C * n
  coprime : ∀ q : ℕ, q.Prime → 3 < q → q.Coprime M
  dependsOnVar : ∀ μ ∈ I, ModP.DependsOnVar (Y μ).filt (Placement.std (ι → ZMod M) 0).get
  norm_le : ∀ μ ∈ I, ‖Y μ‖ ≤ C * √n
  near : ∀ μ ∈ I, Near (Y μ).filt 0 (C * √n)
  htLE : ∀ μ ∈ I, HtLE (Y μ).filt (C * D * μ)
  shear : ∀ μ ∈ I, dist (relabel (slide id) (sum (Y μ) (Y μ))) (sum (Y μ) (Y μ)) ≤ C
  congruent : ∀ μ ∈ I, ∀ q : ℕ, q.Prime → 3 < q →
    defect (μ • P q) (Y (q * μ)).filt (times (q ^ w) (Y μ)).filt ≤ μ * log q
  times_lift : ∀ μ ∈ I, ∀ {V : Type} [AddCommGroup V] [Finite V] (ξ : ι → V) (q : ℕ),
    log (Nat.card V) ≤ exp n → (∀ p : ℕ, p.Prime → p ∣ Nat.card V → p ≤ exp n) → q ≤ exp n →
    q.Coprime (Nat.card V) → q.Coprime M →
    dist (times (q ^ w) (lift (seed ξ) (Y μ))) (lift (seed ξ) (times (q ^ w) (Y μ))) ≤ 1

def cyclotomicMarks (w N : ℕ) [NeZero N] (y : Point G (ι → ZMod M)) (κ : (ZMod (N * M))ˣ) :
    RealFiltration G.Sub :=
  (times (κ.1.val ^ w) (lift (fun (e : ι → ZMod M) i => ((e i).val : ZMod N)) y)).filt

def HasTate (P : PrimeDepths Λ) (ℓ : ℕ) [Fact ℓ.Prime]
    (loss : ∀ k : ℕ, ((ZMod k)ˣ → RealFiltration G.Sub) → ℝ) (ι : Type) [Fintype ι] (w : ℕ) (C : ℝ) : Prop :=
  ∀ ⦃n D μ₀ : ℝ⦄, C ≤ n → n ≤ D → D ≤ exp n → 0 < μ₀ →
    ∃ (M : ℕ) (_ : NeZero M) (Y : ℝ → Point G (ι → ZMod M)), ℓ.Coprime M ∧
      IsTate P w C n D (Icc μ₀ (exp n * μ₀)) Y ∧ ∀ μ ∈ Icc μ₀ (exp n * μ₀), ∀ a : ℕ, 0 < a → a ≤ exp n →
        loss (ℓ ^ a * M) (μ.toNNReal • cyclotomicMarks w (ℓ ^ a) (Y μ)) ≤ μ ^ 2

end FontaineMazurTheory.DeRham.Tate

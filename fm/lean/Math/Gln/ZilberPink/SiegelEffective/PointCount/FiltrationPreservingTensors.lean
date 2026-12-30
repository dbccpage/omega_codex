import Gln.ZilberPink.Siegel.PointCounting.ThetaConstants
import Gln.ZilberPink.Siegel.AxSchanuel.Assembly.SymmetricCoordinates

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.C
open SiegelZilberPink SiegelZilberPink.AxSchanuelOnArc SiegelZilberPink.Count SiegelZilberPink.Count.IdempotentFiltration Matrix MvPolynomial Filter Topology
variable {g : ℕ}

def EntriesPolynomialDegreeLe (n : ℕ) (A : SymmetricCoordinateSpace g → Matrix (I2 g) (I2 g) ℂ) : Prop :=
  ∀ i j, ∃ P : MvPolynomial (UpperTriangleIndex g) ℂ, P.totalDegree ≤ n ∧ ∀ z, A z i j = eval z P

theorem EntriesPolynomialDegreeLe.cst (n : ℕ) (A : Matrix (I2 g) (I2 g) ℂ) : EntriesPolynomialDegreeLe n fun _ : SymmetricCoordinateSpace g => A := fun i j => ⟨C (A i j), by simp, by simp⟩

theorem EntriesPolynomialDegreeLe.sub {n : ℕ} {A B : SymmetricCoordinateSpace g → Matrix (I2 g) (I2 g) ℂ} (h : EntriesPolynomialDegreeLe n A) (h' : EntriesPolynomialDegreeLe n B) : EntriesPolynomialDegreeLe n fun z => A z - B z :=
  fun i j => by
    obtain ⟨P, a, b⟩ := h i j
    obtain ⟨Q, c, d⟩ := h' i j
    exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le a c), fun z => by simp [b, d]⟩

theorem EntriesPolynomialDegreeLe.mul {n m : ℕ} {A B : SymmetricCoordinateSpace g → Matrix (I2 g) (I2 g) ℂ} (h : EntriesPolynomialDegreeLe n A) (h' : EntriesPolynomialDegreeLe m B) :
    EntriesPolynomialDegreeLe (n + m) fun z => A z * B z := fun i j => by
  choose P a b using h i
  choose Q c d using fun k => h' k j
  exact ⟨∑ k, P k * Q k, totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (add_le_add (a k) (c k)),
    fun z => by simp [Matrix.mul_apply, b, d]⟩

theorem dg_one_uu_sym : EntriesPolynomialDegreeLe 1 fun z : SymmetricCoordinateSpace g => PeriodIdempotent (sym z) := by
  rintro (i | i) (j | j)
  exacts [⟨C ((1 : Pt g) i j), by simp, by simp [PeriodIdempotent]⟩, ⟨-X (idx i j), by simp, by simp [PeriodIdempotent, sym_apply]⟩,
    ⟨0, by simp, by simp [PeriodIdempotent]⟩, ⟨0, by simp, by simp [PeriodIdempotent]⟩]

theorem EntriesPolynomialDegreeLe.three {A Y B : SymmetricCoordinateSpace g → Matrix (I2 g) (I2 g) ℂ} (h1 : EntriesPolynomialDegreeLe 1 A) (h2 : EntriesPolynomialDegreeLe 2 Y) (h3 : EntriesPolynomialDegreeLe 1 B) (k : I2 g × I2 g) :
    ∃ c : I8 g → MvPolynomial (UpperTriangleIndex g) ℂ, (∀ e, (c e).totalDegree ≤ 4) ∧
      ∀ d z, (A z * tensorToMatrixLinearMap d (Y z) * B z) k.1 k.2 = ∑ e, d e * eval z (c e) := by
  choose P a b using h1
  choose Q c d using h2
  choose R e f using h3
  refine ⟨fun u => P k.1 u.1.1 * Q u.2.1 u.2.2 * R u.1.2 k.2, fun u => (totalDegree_mul _ _).trans (add_le_add
    ((totalDegree_mul _ _).trans (add_le_add (a _ _) (c _ _))) (e _ _)), fun w z => ?_⟩
  have : ∀ i j, tensorToMatrixLinearMap w (Y z) i j = ∑ q : I2 g × I2 g, w ((i, j), q) * Y z q.1 q.2 := fun _ _ => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [Matrix.mul_apply, this, Finset.mul_sum, Finset.sum_mul, map_mul, ← b, ← d, ← f]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem keep : ∃ c : I8 g ⊕ I8 g ⊕ I8 g → I8 g → MvPolynomial (UpperTriangleIndex g) ℂ, (∀ l e, (c l e).totalDegree ≤ 4) ∧
    ∀ d z, (∀ l, ∑ e, d e * eval z (c l e) = 0) ↔ PreservesIdempotentFiltration (tensorToMatrixLinearMap d) (PeriodIdempotent (sym z)) := by
  have a1 := dg_one_uu_sym (g := g)
  have a2 := (EntriesPolynomialDegreeLe.cst 1 1).sub a1
  choose R0 d0 h0 using fun k : I8 g => a1.three ((EntriesPolynomialDegreeLe.cst 2 (single k.1.1 k.1.2 1)).sub
    ((a1.mul (EntriesPolynomialDegreeLe.cst 0 (single k.1.1 k.1.2 1))).mul a2)) a2 k.2
  choose R1 d1 h1 using fun k : I8 g => a1.three ((a2.mul (EntriesPolynomialDegreeLe.cst 0 (single k.1.1 k.1.2 1))).mul a1) (EntriesPolynomialDegreeLe.cst 1 1) k.2
  choose R2 d2 h2 using fun k : I8 g => (EntriesPolynomialDegreeLe.cst 1 1).three ((a2.mul (EntriesPolynomialDegreeLe.cst 0 (single k.1.1 k.1.2 1))).mul a1) a2 k.2
  refine ⟨Sum.elim R0 (Sum.elim R1 R2), by rintro (l | l | l); exacts [d0 l, d1 l, d2 l], fun d z => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, ← h0, ← h1, ← h2, Matrix.mul_one, Matrix.one_mul]
  rw [preservesIdempotentFiltration_iff _ _ (UU_mul_UU _ _)]
  generalize PeriodIdempotent (sym z) = U
  refine ⟨fun h => of_basis _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q =>
    ⟨Matrix.ext fun i j => h.1 (q, i, j), Matrix.ext fun i j => h.2.1 (q, i, j), Matrix.ext fun i j => h.2.2 (q, i, j)⟩,
    fun h => ⟨fun k => congrFun₂ (h _).1 _ _, fun k => congrFun₂ (h _).2.1 _ _, fun k => congrFun₂ (h _).2.2 _ _⟩⟩
  · rw [show Y + Y' - U * (Y + Y') * (1 - U) = (Y - U * Y * (1 - U)) + (Y' - U * Y' * (1 - U)) by noncomm_ring]
    simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
  · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero, and_self]

end SiegelEffective.C

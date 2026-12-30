import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section

namespace SteinbergRankThree
open Half Matrix

variable [Datum] {l m n : Type*}

def Entries {T : Type*} [SetLike T Cl] (S : T) (a : Matrix m n Cl) : Prop := ∀ u v, a u v ∈ S

namespace Entries
variable {T : Type*} [SetLike T Cl] [SubringClass T Cl] {S : T} {a b : Matrix m n Cl} {𝕜 : Coef}

theorem zero : Entries S (0 : Matrix m n Cl) := fun _ _ => zero_mem S
theorem add (h : Entries S a) (k : Entries S b) : Entries S (a + b) := fun u v => add_mem (h u v) (k u v)
theorem sub (h : Entries S a) (k : Entries S b) : Entries S (a - b) := fun u v => sub_mem (h u v) (k u v)
theorem smul {c : Cl} (h : Entries S a) (k : c ∈ S) : Entries S (c • a) := fun u v => mul_mem k (h u v)
theorem mul [Fintype n] {b : Matrix n l Cl} (h : Entries S a) (k : Entries S b) : Entries S (a * b) := fun u v =>
  sum_mem fun w _ => mul_mem (h u w) (k w v)
theorem mulVec [Fintype n] {x : n → Cl} (h : Entries S a) (k : ∀ u, x u ∈ S) (u) : (a *ᵥ x) u ∈ S := sum_mem fun w _ => mul_mem (h u w) (k w)
theorem diagonal [DecidableEq n] {d : n → Cl} (h : ∀ u, d u ∈ S) : Entries S (diagonal d) := fun u v => by
  rw [diagonal_apply]; split_ifs <;> simp [h]
theorem one [DecidableEq n] : Entries S (1 : Matrix n n Cl) := diagonal fun _ => one_mem S
omit [SubringClass T Cl] in
theorem transpose (h : Entries S a) : Entries S aᵀ := fun u v => h v u
theorem coef (h : Entries 𝕜.int a) : Entries 𝕜 a := fun u v => (h u v).1
theorem norm_le (h : Entries 𝕜.int a) (u v) : ‖a u v‖ ≤ 1 := (h u v).2

end Entries

namespace Half.Coef
variable (𝕜 : Coef)

def columns (a : Matrix m n Cl) : Submodule 𝕜.int (m → Cl) := .span _ (.range a.col)

def lin [Fintype n] (a : Matrix m n Cl) : (n → Cl) →ₗ[𝕜.int] m → Cl := a.mulVecLin.restrictScalars _

@[simp] theorem lin_apply [Fintype n] (a : Matrix m n Cl) (v) : 𝕜.lin a v = a *ᵥ v := rfl

variable (n) in
def cube (c : Cl) : Submodule 𝕜.int (n → Cl) where
  carrier := {v | ∀ u, v u ∈ 𝕜 ∧ ‖v u‖ ≤ ‖c‖}
  zero_mem' := by simp
  add_mem' h k u := ⟨add_mem (h u).1 (k u).1, (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h u).2 (k u).2)⟩
  smul_mem' r v h u := ⟨mul_mem r.2.1 (h u).1, (norm_mul r.1 (v u)).trans_le ((mul_le_of_le_one_left (norm_nonneg _) r.2.2).trans (h u).2)⟩

def residues : ℕ := (Ideal.span {(ℓ : 𝕜.int)}).toAddSubgroup.index

variable {𝕜} {a : Matrix m n Cl} {M : Submodule 𝕜.int (m → Cl)} {c c' : Cl} {v : m → Cl}

theorem mem_int' : c ∈ 𝕜.int ↔ c ∈ 𝕜 ∧ ‖c‖ ≤ 1 := .rfl

theorem mem_cube : v ∈ 𝕜.cube m c ↔ ∀ u, v u ∈ 𝕜 ∧ ‖v u‖ ≤ ‖c‖ := .rfl

theorem cube_mono (h : ‖c‖ ≤ ‖c'‖) : 𝕜.cube m c ≤ 𝕜.cube m c' := fun _ k u => ⟨(k u).1, (k u).2.trans h⟩

theorem inv_mul_mem_int (h : c ∈ 𝕜) (z : c ≠ 0) : c⁻¹ * c' ∈ 𝕜.int ↔ c' ∈ 𝕜 ∧ ‖c'‖ ≤ ‖c‖ :=
  mem_int'.trans <| and_congr ⟨fun k => by simpa [z] using mul_mem h k, mul_mem (inv_mem h)⟩ <| by
    rw [norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 z)]

theorem columns_le : 𝕜.columns a ≤ M ↔ ∀ w, a.col w ∈ M := Submodule.span_le.trans Set.range_subset_iff

theorem col_mem (a : Matrix m n Cl) (w) : a.col w ∈ 𝕜.columns a := columns_le.1 le_rfl w

theorem columns_le_cube : 𝕜.columns a ≤ 𝕜.cube m c ↔ ∀ u v, a u v ∈ 𝕜 ∧ ‖a u v‖ ≤ ‖c‖ := columns_le.trans forall_comm

theorem columns_le_cube' (h : c ∈ 𝕜) (z : c ≠ 0) : 𝕜.columns a ≤ 𝕜.cube m c ↔ Entries 𝕜.int (c⁻¹ • a) := by
  simp [columns_le_cube, Entries, inv_mul_mem_int h z]

@[simp] theorem columns_zero : 𝕜.columns (0 : Matrix m n Cl) = ⊥ := bot_unique (columns_le.2 fun _ => rfl)

theorem columns_fromCols (a : Matrix m n Cl) (b : Matrix m l Cl) : 𝕜.columns (fromCols a b) = 𝕜.columns a ⊔ 𝕜.columns b := by
  rw [columns, columns, columns, ← Submodule.span_union, Sum.range_eq]; rfl

theorem exists_add_of_columns_le {M'} (h : 𝕜.columns a ≤ M ⊔ M') : ∃ b b', 𝕜.columns b ≤ M ∧ 𝕜.columns b' ≤ M' ∧ b + b' = a := by
  choose b hb b' hb' e using fun w => Submodule.mem_sup.1 (columns_le.1 h w)
  exact ⟨(of b)ᵀ, (of b')ᵀ, columns_le.2 hb, columns_le.2 hb', Matrix.ext fun u v => congrFun (e v) u⟩

variable [Fintype n]

theorem sum_smul_col (a : Matrix m n Cl) (x : n → 𝕜.int) : ∑ w, x w • a.col w = a *ᵥ fun w => x w := by
  ext u; simp [mulVec, dotProduct, Subring.smul_def, mul_comm]

theorem mem_columns : v ∈ 𝕜.columns a ↔ ∃ x : n → Cl, (∀ u, x u ∈ 𝕜.int) ∧ a *ᵥ x = v := by
  simp only [columns, Submodule.mem_span_range_iff_exists_fun, sum_smul_col]
  exact ⟨fun ⟨x, e⟩ => ⟨_, fun u => (x u).2, e⟩, fun ⟨x, h, e⟩ => ⟨fun u => ⟨_, h u⟩, e⟩⟩

theorem columns_mul_le {b : Matrix n l Cl} (h : Entries 𝕜.int b) : 𝕜.columns (a * b) ≤ 𝕜.columns a :=
  columns_le.2 fun w => mem_columns.2 ⟨b.col w, (h · w), rfl⟩

theorem columns_le_columns {b : Matrix m l Cl} : 𝕜.columns b ≤ 𝕜.columns a ↔ ∃ c : Matrix n l Cl, Entries 𝕜.int c ∧ a * c = b := by
  refine ⟨fun h => ?_, fun ⟨c, h, e⟩ => e ▸ columns_mul_le h⟩
  choose x k e using fun w => mem_columns.1 (columns_le.1 h w)
  exact ⟨(of x)ᵀ, fun u v => k v u, Matrix.ext fun u v => congrFun (e v) u⟩

@[simp] theorem map_columns (a : Matrix m n Cl) (b : Matrix n l Cl) : (𝕜.columns b).map (𝕜.lin a) = 𝕜.columns (a * b) := by
  rw [columns, Submodule.map_span, ← Set.range_comp]; rfl

theorem mem_columns_diagonal [DecidableEq n] {d v : n → Cl} (h : ∀ u, d u ∈ 𝕜) : v ∈ 𝕜.columns (diagonal d) ↔ ∀ u, v u ∈ 𝕜 ∧ ‖v u‖ ≤ ‖d u‖ := by
  simp only [mem_columns, funext_iff, mulVec_diagonal, mem_int']
  refine ⟨fun ⟨x, k, e⟩ u => e u ▸ ⟨mul_mem (h u) (k u).1, ?_⟩, fun k => ⟨v / d, fun u => ⟨div_mem (k u).1 (h u), ?_⟩, fun u => ?_⟩⟩
  · grw [norm_mul, (k u).2, mul_one]
  · simpa using div_le_one_of_le₀ (k u).2 (norm_nonneg _)
  · exact mul_div_cancel_of_imp' fun e => by simpa [e] using (k u).2

theorem columns_smul_one [DecidableEq n] (h : c ∈ 𝕜) : 𝕜.columns (c • 1 : Matrix n n Cl) = 𝕜.cube n c := by
  ext; rw [smul_one_eq_diagonal]; exact mem_columns_diagonal fun _ => h

@[simp] theorem columns_one [DecidableEq n] : 𝕜.columns (1 : Matrix n n Cl) = 𝕜.cube n 1 := by simpa using columns_smul_one (n := n) (one_mem 𝕜)

end Half.Coef

def ordLen {𝕜 : Coef} {V : Type*} [AddCommGroup V] [Module 𝕜.int V] (Y Z : Submodule 𝕜.int V) : ℝ :=
  Real.logb 𝕜.residues (Z.toAddSubgroup.relIndex Y.toAddSubgroup)

end SteinbergRankThree

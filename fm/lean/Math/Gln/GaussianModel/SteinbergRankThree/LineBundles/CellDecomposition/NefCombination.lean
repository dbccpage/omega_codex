import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.CochainClass
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Defs

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set Filter MeasureTheory

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {V : Type} [MulAction Γ V] (M : Mesh P Γ V) (p : Polarisation P Γ)

structure Mesh.IsKernel (K : H → V → V → V → ℝ) : Prop where
  cochains (g : H) : ∃ f e, M.IsCochain f ∧ M.IsCochain e ∧ ∀ u a b, K g u a b = f u a b * e u a b
  smul (γ : Γ) (g u a b) : K (γ • g) (γ • u) (γ • a) (γ • b) = K g u a b
  continuous (u a b) : Continuous (K · u a b)

structure Design (K : H → V → V → V → ℝ) where
  isKernel : M.IsKernel K
  T : Tiling Γ H V
  T' : Tiling Γ H V
  colouring : T.IsColouring M
  colouring' : T'.IsColouring M
  refines : T.Refines M p T'
  ample : Line P Γ H
  ample_mem : ample ∈ powers H p
  nef (c) : (ample + vert Γ (T.hat M c)).Nef
  big : ℝ
  big_pos : 0 < big
  le_big (g v) : ∑ a ∈ M.star v, ∑ b ∈ M.star v, |K g v a b| ≤ big

theorem Mesh.sum_star_smul (γ : Γ) (v) (F : V → ℝ) : ∑ a ∈ M.star (γ • v), F a = ∑ a ∈ M.star v, F (γ • a) :=
  (Finset.sum_equiv (MulAction.toPerm γ) (by simp) (by simp)).symm

variable {M} {K : H → V → V → V → ℝ}

theorem Mesh.IsKernel.nonempty_design [IsLamination P Γ H] (k : M.IsKernel K) : Nonempty (Design M p K) := by
  obtain ⟨T, c, -⟩ := M.exists_colouring (H := H) fun _ => eventually_true _
  obtain ⟨T', c', r⟩ := c.exists_refines p
  obtain ⟨ν, m, n⟩ := exists_nef_add fun c => tame_vert p (T.hat M c)
  obtain ⟨C, R, o, cover⟩ := exists_bounded P Γ H
  have := k.continuous
  choose b l using fun v => o.bddAbove_image (f := fun g => ∑ a ∈ M.star v, ∑ b ∈ M.star v, |K g v a b|) (by fun_prop)
  obtain ⟨B, pos, le⟩ := ((eventually_gt_atTop 0).and ((M.verts R).eventually_all.2 fun v _ => eventually_ge_atTop (b v))).exists
  refine ⟨k, T, T', c, c', r, ν, m, n, B, pos, fun g v => ?_⟩
  obtain ⟨z, p⟩ := M.exists_pos v
  obtain ⟨γ, x, y⟩ := cover g z
  simpa only [M.sum_star_smul, k.smul] using (l (γ • v) ⟨_, x, rfl⟩).trans (le _ (M.mem_verts.2 ⟨_, y, by simpa⟩))

variable (Γ H V) in
@[instance_reducible] def cells : MeasurableSpace (H × V) where
  MeasurableSet' U := (∀ v, MeasurableSet {g | (g, v) ∈ U}) ∧ ∀ (γ : Γ) g v, (γ • g, γ • v) ∈ U ↔ (g, v) ∈ U
  measurableSet_empty := by simp
  measurableSet_compl _ h := ⟨fun v => (h.1 v).compl, by simp [h.2]⟩
  measurableSet_iUnion _ h := ⟨fun v => by simpa only [mem_iUnion, ofPred_exists] using MeasurableSet.iUnion fun n => (h n).1 v, by simp [(h _).2]⟩

omit [Datum] [TopologicalSpace H] in
theorem measurable_cells {α : Type*} [MeasurableSpace α] {F : H × V → α} (m : ∀ v, Measurable fun g => F (g, v))
    (i : ∀ (γ : Γ) g v, F (γ • g, γ • v) = F (g, v)) : Measurable[cells Γ H V] F := fun _ s => ⟨fun v => m v s, by simp [i]⟩

namespace Mesh

variable (M) {U U' : Set (H × V)} {g : H} {z : P}

def bump (U : Set (H × V)) (g : H) : P → ℝ := M.interp fun v => U.indicator 1 (g, v)

theorem isVertical_bump (m : MeasurableSet[cells Γ H V] U) : IsVertical Γ (M.bump U) := by
  classical
  unfold bump; simpa [indicator_apply] using M.isVertical (n := fun g v => if (g, v) ∈ U then 1 else 0) (by simp [m.2]) fun v =>
    (isStep_mem (m.1 v)).mono (by simp +contextual)

theorem bump_col (T : Tiling Γ H V) (j) : M.bump ((fun x => T.col x.1 x.2) ⁻¹' {j}) = T.hat M j :=
  funext fun _ => congrArg M.interp (funext fun _ => by classical simp [indicator])

omit [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]

theorem bump_nonneg (U : Set (H × V)) (g z) : 0 ≤ M.bump U g z := M.interp_nonneg (fun _ => indicator_nonneg (by simp) _) z

theorem bump_pos : 0 < M.bump U g z ↔ ∃ v, (g, v) ∈ U ∧ 0 < M.hat v z := by
  classical
  rw [bump, M.interp_pos fun _ => indicator_nonneg (by simp) _]; simp [indicator_apply, apply_ite]

theorem bump_union (d : Disjoint U U') (g z) : M.bump (U ∪ U') g z = M.bump U g z + M.bump U' g z := by
  rw [bump, indicator_union_of_disjoint d]; exact congrFun (M.interp.map_add _ _) z

@[simp] theorem bump_univ (g : H) (z) : M.bump univ g z = M.depth := by simp [bump]

end Mesh

namespace Design

variable {p} (D : Design M p K)

def hat (c : Fin D.T.n) : Line.tame H p := ⟨vert Γ (D.T.hat M c), tame_vert ..⟩

def line (t : Option (Fin D.T.n)) : Line.tame H p := ⟨D.ample, tame_of_mem_powers D.ample_mem⟩ + t.elim 0 D.hat

theorem line_mem : ∀ t, (D.line t).1 ∈ powers H p
  | none => by simpa [line] using D.ample_mem
  | some c => ⟨D.nef c, by simpa [line, hat] using D.ample_mem.2⟩

def sign (c : Fin D.T.n) (t : Option (Fin D.T.n)) : ℝ := t.elim (-1) fun d => if d = c then 1 else 0

theorem sum_sign (B : Line.tame H p →+ ℝ) (c) : ∑ t, D.sign c t * B (D.line t) = B (D.hat c) := by simp [sign, line]

def raw (x : H × V) (t : Option (Fin D.T.n) × Option (Fin D.T.n)) : ℝ :=
  ∑ a ∈ M.star x.2, ∑ b ∈ M.star x.2, K x.1 x.2 a b * (D.sign (D.T.col x.1 a) t.1 * D.sign (D.T.col x.1 b) t.2)

theorem abs_raw_le_big (x t) : |D.raw x t| ≤ D.big := by
  have l c t : |D.sign c t| ≤ 1 := by cases t <;> simp [sign, apply_ite abs, apply_ite (· ≤ (1 : ℝ))]
  refine le_trans ?_ (D.le_big x.1 x.2)
  simp only [raw, ← Finset.sum_product']
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun _ _ => by grw [abs_mul, abs_mul, l, l]; simp)

variable [IsLamination P Γ H]

@[reducible] def coefficients : Curves.Coefficients :=
  have m (T : Tiling Γ H V) v : Measurable (T.col · v) := by lamination_instances P Γ H; exact fun s _ => (T.step v).measurableSet s
  letI := cells Γ H V
  { X := H × V
    m := D.T'.n
    colour x := D.T'.col x.1 x.2
    measurable_colour := measurable_cells (m _) D.T'.col_smul
    T := Option (Fin D.T.n) × Option (Fin D.T.n)
    coef x t := D.raw x t + D.big
    nonneg x t := by linarith [neg_le_of_abs_le (D.abs_raw_le_big x t)]
    bounded := ⟨_, fun x t => add_le_add_left (le_of_abs_le (D.abs_raw_le_big x t)) _⟩
    measurable t := measurable_cells (fun v => by
      lamination_instances P Γ H
      have := D.isKernel.continuous
      have s t a : Measurable fun g => D.sign (D.T.col g a) t := (measurable_of_finite (D.sign · t)).comp (m ..)
      simp only [raw]; fun_prop) (by simp [raw, M.sum_star_smul, D.isKernel.smul]) }

theorem sum_coef (B : Line.tame H p →+ Line.tame H p →+ ℝ) (x : H × V) : ∑ t, D.coefficients.coef x t * B (D.line t.1) (D.line t.2) =
    ∑ a ∈ M.star x.2, ∑ b ∈ M.star x.2, K x.1 x.2 a b * B (D.hat (D.T.col x.1 a)) (D.hat (D.T.col x.1 b)) + D.big * B (∑ t, D.line t) (∑ t, D.line t) := by
  simp only [add_mul, Finset.sum_add_distrib, raw, Finset.sum_mul]
  congr 1
  · refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => ?_))
    rw [← B.flip_apply, ← D.sum_sign]; simp only [B.flip_apply, ← D.sum_sign, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  · simp only [map_sum, AddMonoidHom.finsetSum_apply, Finset.mul_sum, Fintype.sum_prod_type_right]

end Design

end SteinbergRankThree.Bundles

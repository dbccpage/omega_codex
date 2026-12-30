import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.ChartCell
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.BlockMatrices

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField ordOp)
open SteinbergRankThree.Bop
open scoped Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {α β : Type} [Fintype α] [Fintype β] {θ : ℝ}

private theorem preact_comp {γ : Type} [Finite γ] (f : K.Map β γ) (g : K.Map α β) (M) : (f.comp g).submodulePreimage M = g.submodulePreimage (f.submodulePreimage M) := by
  ext; simp [mem_preact]

theorem preact_le_mul (a : Matrix α Unit (Bop K)) (b : Matrix β Unit (Bop K)) (m : Matrix β α (Bop K)) (h : ∀ i j, Deep 0 (m i j))
    (e : ∀ i, b i () = ∑ j, m i j * a j ()) : (toMap a).submodulePreimage (ball θ) ≤ (toMap b).submodulePreimage (ball θ) := by
  rw [show b = m * a from Matrix.ext fun i _ => e i, toMap_mul, preact_comp]
  exact preact_mono _ (act_le_iff.1 (by rw [act_ball]; simpa using (twist θ).mono (act_toMap_le h)))

variable [AdicField σ K] {n k : ℕ} [NeZero n] {Γ G X : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G}
  {P : CellParameters G} {S : Shape} {D : Discs S} {T R : Set Site} {μ : ℝ} {x : X → G × Pt n} {φ : L.Fun}

theorem presented (c : ∀ j, Cell L P D T μ (x j)) (h : ∀ j, (c j).Packed L k) (l : L.level ≤ k) (w : ∀ j, (x j).1 ∈ L.window) (i : R.Infinite)
    (d : Disjoint L.sites R) (int : ∀ j, Deep 0 ((c j).read φ)) : Stage.Presented R θ (2 * n * P.err * μ) fun j => (c j).read φ := by
  obtain ⟨_, _⟩ := And.intro L.topGroup L.borel
  obtain ⟨t, -, cov⟩ := L.isCompact_window.elim_nhds_subcover (· • P.leaves.step) fun g _ => by simpa using P.leaves.step_mem
  obtain ⟨J, _, f, y, F, E⟩ := mem_span_iff.1 (mem_span_univ (s := (⊥, k)) φ l)
  obtain ⟨p, -, o⟩ := SteinbergRankThree.Near.exists_perm_into (T := R) countable_empty L.countable (by simpa)
  replace o : ↑(L.chart.move p).sites ⊆ R := by simpa using (image_mono subset_union_right).trans o
  have one := SteinbergRankThree.ordOp_eq_one.1 L.chart_one
  obtain ⟨s, -, s₀, s₁, sw⟩ := SteinbergRankThree.exists_swap_charts one (SteinbergRankThree.chart_one_move one p) (Finset.disjoint_coe.1 (d.mono subset_union_right o))
  rw [← deep_zero_iff] at s₀
  refine ⟨t, J, inferInstance, inferInstance, fun g => toMap (.of fun j _ => s * (L.cut k (g.1 • (P.leaves.step * P.leaves.core)) * y j)), fun j => ?_⟩
  obtain ⟨g, m, u, i, e⟩ := mem_iUnion₂.1 (cov (subset_closure (w j)))
  obtain ⟨𝕜, r, _, C, q, -, test, rd⟩ := (h j).out
  set W := g • (P.leaves.step * P.leaves.core)
  have mW : MeasurableSet W := (P.leaves.isOpen_step.mul_right.smul g).measurableSet
  have mY := (P.leaves.isOpen_supp.smul (x j).1).measurableSet
  have sub : W ⊆ (x j).1 • P.leaves.supp := by
    rintro _ ⟨_, ⟨a, y, b, z, rfl⟩, rfl⟩
    exact ⟨_, P.leaves.subset (mul_mem_mul (mul_mem_mul (P.leaves.inv_step.le (inv_mem_inv.2 i)) y) (mul_mem_mul z P.leaves.one_mem_step)), by simp [← e, mul_assoc]⟩
  let M : Matrix (Fin r) J (Bop K) := .of fun b j => ordOp K (L.chart.move p) fun i => .of fun u v => q i (f j i v) (b, u)
  let N : Matrix J Unit (Bop K) := .of fun j _ => s * (L.cut k W * y j)
  have MN (b) : (M * N) b () = s * (L.cut k W * L.read (𝕜, k) (fun i f u => q i f (b, u)) φ) := by
    simp only [E, map_sum, map_smul, Matrix.mul_apply, Finset.mul_sum]; refine Fintype.sum_congr _ _ fun j => ?_
    rw [ofRow_eq (s := (⊥, k)) (t := (𝕜, k)) rfl, read_ofRow (isTest_comp test _)
      ⟨(F j).1.mem.mono fun _ m u => Stage.functions_mono (s := (⊥, k)) ⟨bot_le, le_rfl⟩ (m u), (F j).1.bdd⟩, op_smul_eq_mul, mul_assoc, (commute_cut _).left_comm,
      ← mul_assoc (L.cut ..), ← cut_inter mW .univ, inter_univ, ← mul_assoc s, sw, mul_assoc]; rfl
  have A : (c j).read (L.only W φ) = ∑ b, C.v b * (L.cut k W * L.read (𝕜, k) (fun i f u => q i f (b, u)) φ) := by simp only [rd, Pack.read_apply, read_only mW]
  have B : (c j).read (L.only W φ) = C.blow (L.cut k W) * (c j).read φ := by
    simp only [A]; simp only [rd, Pack.read_apply, C.blow_apply, Finset.sum_mul, mul_assoc, Pack.w_mul (s := (𝕜, k))]
    simp only [← mul_assoc (L.cut ..), ← cut_inter mW mY, inter_eq_left.2 sub]
  have z := C.deep_blow (isProj_cut (L := L) mW k).deep
  refine ⟨⟨g, m⟩, (toMap M).submodulePreimage (ball θ), (c j).read (L.only W φ), ?_, Lies.lies_submodulePreimage (by sites) ⟨_, o, Finset.countable_toSet _, fun g h => by
      rw [Hom.map_graph, perm_toMap, show M.map (g • ·) = M from Matrix.ext fun _ _ => (SteinbergRankThree.on_ordOp ..).fixed h]⟩,
    B ▸ z.mul (int j), ⟨1, .one, small_of_rank (le_of_eq_of_le (congrArg _ ?_) ((rank_mul_le_left _ ((c j).read (φ - L.only W φ))).trans (c j).rank_margin))⟩,
    _, z, by rw [← B, sub_self]; exact Deep.zero.small ((rank_nonneg _).trans (c j).rank_margin)⟩
  · rw [← preact_comp, ← toMap_mul]
    refine ((preact_le_mul (M * N) (.of fun _ _ => (c j).read (L.only W φ)) (.of fun _ b => C.v b * s) (fun _ b => (C.deep_v b).mul s₀) ?_).antisymm
      (preact_le_mul _ _ (.of fun b _ => s * C.w b) (fun b _ => s₀.mul (C.deep_w b)) ?_)).trans (by rw [toMap_unit]; rfl)
    · simp [MN, A, mul_assoc, ← mul_assoc s s, s₁]
    · simp [MN, A, mul_assoc, Pack.w_mul (s := (𝕜, k)), ← mul_assoc (L.cut ..) (L.cut ..), ← cut_inter mY mW, inter_eq_right.2 sub]
  rw [sub_mul, (c j).jets_read, map_sub, mul_sub, (h j).core_only φ mW (by rw [← e, smul_assoc]; exact smul_set_mono (smul_set_subset_mul i))]; simp

end SteinbergForms.Filling.Cells

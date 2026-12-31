import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.NefCombination
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Weights

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set MeasureTheory

variable [Datum] {P Γ H P' Γ' H' I V : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  [Leaf P'] [Group Γ'] [MulAction Γ' P'] [TopologicalSpace H'] [MeasureSpace H'] [MulAction Γ' H'] [LeafAction P Γ] [MulAction Γ V]
  (F : Fibred P' Γ' H' P Γ H I) (i : I)

variable (H) in
@[simps!] def vertLine (p : Polarisation P Γ) : verticalFunctions P Γ H →+ Line.tame H p :=
  .mk' (fun δ => ⟨vert Γ δ.1, tame_vert ..⟩) fun δ ε => Subtype.ext (vert_add δ.2 ε.2)

namespace Fibred

@[simps!] def lift : verticalFunctions P Γ H →+ verticalFunctions P' Γ' H' := .mk' (fun δ => ⟨_, (F.map i).isVertical δ.2⟩) fun _ _ => rfl

variable {δ ε : verticalFunctions P Γ H}

theorem isUnitOn_one (h : 0 ≤ δ) : IsUnitOn (1 : Scalars H' F.p I) ((F.map i).line (vertLine H F.p' δ)) {x | (F.lift i δ).1 x.1 x.2 = 0} := by
  rw [vertLine_apply_coe, (F.map i).line_vert δ.2]; exact .one (F.lift i δ).2 fun _ _ => h ..

variable [IsLamination P' Γ' H'] [Finite I]

theorem wt_lift (δ) : F.weights.wt (F.lift i δ) = F.pull i (vertLine H F.p' δ) := Prod.ext (Subtype.ext ((F.map i).line_vert δ.2).symm) rfl

variable [IsLamination P Γ H]

theorem generates_pair (a : 0 ≤ δ) (b : 0 ≤ ε) (e : F.lift i δ ⊓ F.lift i ε = 0) :
    F.weights.Generates (F.cone i) {(1, F.pull i (vertLine H F.p' δ)), (1, F.pull i (vertLine H F.p' ε))} := by
  convert F.generates_cone i (fun k => F.isUnitOn_one i (δ := ![δ, ε] k) (by fin_cases k <;> assumption)) fun z => ?_
  · simp only [Fin.range_fin_succ, range_eq_empty, insert_empty_eq]; rfl
  · exact Fin.exists_fin_two.2 ((min_eq_iff.1 congr(($e).1 z.1 z.2)).imp And.left And.left)

variable {F i} {B : LinePencilWeight H' F.p I →+ LinePencilWeight H' F.p I →+ LinePencilWeight H' F.p I →+ ℝ}
  (h : F.weights.IsForm (F.cone i) {(1, F.weights.wt (F.lift i δ)), (1, F.weights.wt (F.lift i ε))} B) (a : 0 ≤ δ) (b : 0 ≤ ε)
include h a b

theorem form_eq_zero {μ : Line.tame H F.p'} (t : μ.1.TrivialOn F.p' {x | 0 < δ.1 x.1 x.2 ∧ 0 < ε.1 x.1 x.2}) : B (F.pull i μ) = 0 := by
  have zero {s : Sect P Γ H} (t : s.line.Tame F.p') (u : {x | 0 < δ.1 x.1 x.2 ∧ 0 < ε.1 x.1 x.2} ⊆ s.supp) : B (F.pull i ⟨_, t⟩) = 0 := by
    obtain ⟨x, k⟩ := ((F.map i).sect s).exists_isUnitOn I (F.pull i ⟨_, t⟩).1.2
    refine h.unit (s := x) (F.pull_mem_closure i _) ?_
    convert F.generates_cone i (x := ![x, 1, 1]) (μ := ![⟨_, t⟩, vertLine H F.p' δ, vertLine H F.p' ε])
      (A := ![((F.map i).sect s).supp, {x | (F.lift i δ).1 x.1 x.2 = 0}, {x | (F.lift i ε).1 x.1 x.2 = 0}])
      (fun c => by fin_cases c; exacts [k, F.isUnitOn_one i a, F.isUnitOn_one i b]) fun z => ?_
    · rw [wt_lift, wt_lift]; simp only [Fin.range_fin_succ, range_eq_empty, insert_empty_eq]; rfl
    · by_contra! n; exact n 0 (@u ((F.map i).pt z) ⟨(a ..).lt_of_ne' (n 1), (b ..).lt_of_ne' (n 2)⟩)
  obtain ⟨s, t, x, y, e, u, v⟩ := t
  rw [show μ = ⟨_, x⟩ - ⟨_, y⟩ from Subtype.ext (by simp [e]), map_sub, map_sub, zero x u, zero y v, sub_zero]

theorem form_apart {x y : verticalFunctions P Γ H} (t : (vert Γ (x ⊓ y).1).TrivialOn F.p' {x | 0 < δ.1 x.1 x.2 ∧ 0 < ε.1 x.1 x.2}) :
    B (F.pull i (vertLine H F.p' x)) (F.pull i (vertLine H F.p' y)) = 0 := by
  have z := form_eq_zero h a b (μ := vertLine H F.p' (x ⊓ y)) t
  have := h.apart (F.pull_mem_closure i _) (F.pull_mem_closure i _) (F.generates_pair i (sub_nonneg.2 (inf_le_left (a := x) (b := y)))
    (sub_nonneg.2 (inf_le_right (a := x) (b := y))) (congrArg (F.lift i) ((inf_sub x y _).symm.trans (sub_self _))))
  simpa only [map_sub, z, sub_zero, h.swap _ (F.pull i (vertLine H F.p' (x ⊓ y))), AddMonoidHom.zero_apply] using this

end Fibred

namespace Mesh

variable (M : Mesh P Γ V) {U : Set (H × V)}
omit [LeafAction P Γ]

open Classical in
def cell (U : Set (H × V)) : verticalFunctions P Γ H := if m : MeasurableSet[cells Γ H V] U then ⟨_, M.isVertical_bump m⟩ else 0

theorem cell_val (m : MeasurableSet[cells Γ H V] U) : (M.cell U).1 = M.bump U := by simp [cell, m]

theorem cell_nonneg (U : Set (H × V)) : 0 ≤ M.cell U := by unfold cell; split; exacts [M.bump_nonneg U, le_rfl]

end Mesh

namespace Design

variable {F} {M : Mesh P Γ V} {K : H → V → V → V → ℝ} [IsLamination P Γ H]

omit [LeafAction P Γ] in
theorem exists_base {p} (D : Design M p K) : ∃ ν : Line.tame H p, ν.1 ∈ powers H p ∧
    ∀ j s t, (ν - vertLine H p (M.cell (D.coefficients.colour ⁻¹' Iio j)) - (D.line s + D.line t)).1.Nef := by
  obtain ⟨ν, m, n⟩ := exists_nef_add fun c : Fin D.T'.n × Option (Fin D.T.n) × Option (Fin D.T.n) =>
    Line.Tame.neg (vertLine H p (M.cell (D.coefficients.colour ⁻¹' Iio c.1)) + (D.line c.2.1 + D.line c.2.2)).2
  exact ⟨⟨ν, tame_of_mem_powers m⟩, m, fun j s t => by rw [sub_sub]; exact n (j, s, t)⟩

def base {p} (D : Design M p K) : Line.tame H p := D.exists_base.choose + (∑ t, D.line t + ∑ t, D.line t)

section
omit [LeafAction P Γ]
variable {p : Polarisation P Γ} (D : Design M p K)

theorem add_sum_mem (A B) : (D.exists_base.choose + (∑ t ∈ A, D.line t + ∑ t ∈ B, D.line t)).1 ∈ powers H p :=
  have h A : (∑ t ∈ A, D.line t).1 ∈ powers H p := by simpa using sum_mem fun t (_ : t ∈ A) => D.line_mem t
  (powers H p).add_mem D.exists_base.choose_spec.1 ((powers H p).add_mem (h A) (h B))

theorem base_mem : D.base.1 ∈ powers H p := D.add_sum_mem _ _

theorem base_sub_mem (s t) : (D.base - (D.line s + D.line t)).1 ∈ powers H p := by
  convert D.add_sum_mem (Finset.univ.erase s) (Finset.univ.erase t) using 2
  simp only [base, Finset.sum_erase_eq_sub (Finset.mem_univ _)]; abel

theorem nef_base_sub (j s t) : (D.base - vertLine H p (M.cell (D.coefficients.colour ⁻¹' Iio j)) - (D.line s + D.line t)).1.Nef := by
  have h : (∑ t, D.line t).1.Nef := by rw [AddSubmonoidClass.coe_finsetSum]; exact .sum fun t _ => (D.line_mem t).1
  rw [base, add_sub_right_comm, add_sub_right_comm]; exact (D.exists_base.choose_spec.2 j s t).add (h.add h)

end

variable [IsLamination P' Γ' H'] [Finite I] (D : Design M F.p' K) (d : M.depth = F.depth)

omit [IsLamination P Γ H] [IsLamination P' Γ' H'] [Finite I] in
theorem exists_adj {U U'} (m : MeasurableSet[cells Γ H V] U) (m' : MeasurableSet[cells Γ H V] U') (n : F.lift i (M.cell U) ⊓ F.lift i (M.cell U') ≠ 0) :
    ∃ g u v, (g, u) ∈ U ∧ (g, v) ∈ U' ∧ M.Adj u v := by
  contrapose! n
  refine congrArg (F.lift i) (le_antisymm (fun g z => not_lt.1 fun p => ?_) (le_inf (M.cell_nonneg U) (M.cell_nonneg U')))
  obtain ⟨⟨u, a, p⟩, v, b, q⟩ := by simpa [M.cell_val m, M.cell_val m', M.bump_pos] using p
  exact n g u v a b ⟨z, p, q⟩

@[simps] def factor : Curves.Factor F.weights D.coefficients where
  cone := F.cone i
  cone_mem := ⟨i, rfl⟩
  bump U := F.lift i (M.cell U)
  bump_nonneg _ _ _ := M.cell_nonneg ..
  bump_union m m' d := by ext; simp [M.cell_val, m, m', m.union m', M.bump_union d]
  bump_univ := by ext; simp [M.cell_val, d]
  bump_mem _ := F.wt_lift i _ ▸ F.pull_mem_closure i _
  bump_inf m m' d s := by_contra fun n => by
    obtain ⟨g, u, v, a, b, c⟩ := exists_adj i m m' n
    exact d.ne_of_mem a b (congrArg _ (D.colouring' g u (by simp) (by simpa) ((s (.inl a)).trans (s (.inr b)).symm)))
  coprime {U U'} n _ _ e := by
    simp only [← map_nsmul (F.lift i), F.wt_lift]
    refine F.generates_pair i (nsmul_nonneg (M.cell_nonneg _) n) (nsmul_nonneg (M.cell_nonneg _) n) ?_
    ext g z; simpa [mul_min_of_nonneg] using congr(n * ($e).1 g z)
  principal := ⟨.X (.inl (.inr F.depth)), by
    let δ : verticalFunctions P Γ H := ⟨_, .natCast F.depth⟩
    convert F.generates_cone i (ι := Unit) (x := fun _ => .X (.inl (.inr F.depth))) (μ := fun _ => vertLine H F.p' δ) (A := fun _ => univ) (fun _ => ?_) (by simp)
    · rw [range_const, ← F.wt_lift]; rfl
    · rw [vertLine_apply_coe, (F.map i).line_vert δ.2]; exact .const _⟩
  curve t := ![F.pull i (D.line t.1), F.pull i (D.line t.2), .pencil i]
  curve_mem t k := by fin_cases k; exacts [F.pull_mem i (D.line_mem _).1, F.pull_mem i (D.line_mem _).1, F.pencil_mem i]
  base := F.pull i D.base + .pencil i
  base_mem := add_mem (F.pull_mem i D.base_mem.1) (F.pencil_mem i)
  le_base j t := by
    convert F.pull_mem i (D.nef_base_sub j t.1 t.2) using 1
    simp only [F.wt_lift, Fin.sum_univ_three, Matrix.cons_val, map_sub, map_add]; abel
  agree {U U' j j'} m m' s s' _ n := by
    obtain ⟨g, u, v, a, b, c⟩ := exists_adj i m m' n
    refine ⟨_, a, _, b, fun B h => ?_⟩
    have col j := (M.cell_val (D.coefficients.measurable_colour (.singleton j))).trans (M.bump_col D.T' j)
    have triv := D.refines g u v c
    rw [show D.T'.col g u = j from s a, show D.T'.col g v = j' from s' b, ← col, ← col] at triv
    let B' := ((B.comp (F.pull i)).compl₂ (F.pull i)).compr₂ (.eval (.pencil i))
    have symm x y : B' x y = B' y x := congr($(h.swap (F.pull i x) (F.pull i y)) (.pencil i))
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    refine (D.sum_coef B' (g, u)).trans (.trans (congrArg (· + _) ?_) (D.sum_coef B' (g, v)).symm)
    obtain ⟨f, e, x, y, k⟩ := D.isKernel.cochains g
    simp only [k]
    have o := D.T.isVertical M
    refine D.colouring.sum_eq x y (β := fun a b => B' (D.hat a) (D.hat b)) (fun _ _ => symm ..) (fun N n l m e a => ?_) fun a b e => ?_
    · have w b (_ : b ∈ N) := (o (D.T.col g b)).int_mul (n b)
      have : B' (∑ b ∈ N, n b • D.hat (D.T.col g b)) (D.hat a) = 0 := congr($(Fibred.form_eq_zero h (M.cell_nonneg _) (M.cell_nonneg _)
        (μ := ∑ b ∈ N, n b • D.hat (D.T.col g b))
        (by simpa [hat, vert_sum w, vert_int_mul (o _)] using triv (fun x => ∑ b ∈ N, n b * x (D.T.col g b)) (.sum w) l m e)) (F.pull i (D.hat a)) (.pencil i))
      rw [symm] at this; simpa only [map_sum, map_zsmul, zsmul_eq_mul] using this
    · exact congr($(Fibred.form_apart h (M.cell_nonneg _) (M.cell_nonneg _) (x := ⟨_, o a⟩) (y := ⟨_, o b⟩)
        (triv (fun x => x a ⊓ x b) ((o a).inf (o b)) 0 (zero_mem _) e)) (.pencil i))

end Design

end SteinbergRankThree.Bundles

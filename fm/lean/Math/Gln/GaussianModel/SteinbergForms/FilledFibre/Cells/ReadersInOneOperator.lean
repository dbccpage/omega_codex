import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.OperatorProducts
import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Defs

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField ordOp Ordinary)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n r : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {s : Leaf.Stage} {Y Y' Z : Set G} {S : Set Site}

section
variable {ι κ : σ → Type} {q : ∀ i, (Pt n → Cl) → ι i → Cl} {f : ∀ i, κ i → Pt n → Cl}

theorem isRow_comp (h : IsRow s f) (e : ∀ i, ι i → κ i) : IsRow s fun i u => f i (e i u) :=
  ⟨h.mem.mono fun _ k _ => k _, h.bdd.imp fun _ k => k.mono fun _ k _ => k _⟩

theorem isTest_comp (h : IsTest s q) (e : ∀ i, κ i → ι i) : IsTest s fun i f u => q i f (e i u) :=
  ⟨h.add.mono fun _ k f a g b => funext fun _ => congrFun (k f a g b) _, h.smul.mono fun _ k c a f b => funext fun _ => congrFun (k c a f b) _,
    h.mem.mono fun _ k f a _ => k f a _, h.bdd.imp fun _ k => k.mono fun _ k f a b _ => k f a b _⟩

theorem isRow_indicator (h : IsRow s f) (A : ∀ i, Set (κ i)) : IsRow s fun i => (A i).indicator (f i) :=
  ⟨h.mem.mono fun i k u => by by_cases m : u ∈ A i <;> simp [m, k], h.bdd.imp fun _ k => k.mono fun i k u z => by by_cases m : u ∈ A i <;> simp [m, k]⟩

theorem isTest_indicator (h : IsTest s q) (A : ∀ i, Set (ι i)) : IsTest s fun i f => (A i).indicator (q i f) :=
  ⟨h.add.mono fun _ k f a g b => by rw [k f a g b, indicator_add'], h.smul.mono fun _ k c a f b => by rw [k c a f b]; exact indicator_const_smul _ c (q _ f),
    h.mem.mono fun i k f a u => by by_cases m : u ∈ A i <;> simp [m, k f a],
    h.bdd.imp fun _ k => k.mono fun i k f a b u => by by_cases m : u ∈ A i <;> simp [m, k f a b]⟩

theorem ordinary_test (h : IsTest s q) (k : IsRow s f) : Ordinary fun i => .of fun u v => q i (f i v) u := by
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro h.bdd k.bdd
  obtain ⟨j, l⟩ := pow_unbounded_of_one_lt (B : ℝ) ell_gt
  obtain ⟨c, m, e⟩ : ∃ c ∈ s.1, ‖c‖ = ((ℓ : ℝ) ^ j)⁻¹ := ⟨ℓ ^ j, pow_mem (natCast_mem ..) _, by rw [norm_pow, ← map_natCast (algebraMap ℚ_[ℓ] Cl), norm_algebraMap']; simp⟩
  have := ell_gt_zero
  refine .of_le (r := ℓ ^ j * A) s.1 ?_
  filter_upwards [a, b, h.smul, h.mem, k.mem] with i a b x y z u v
  have o : f i v ∈ s.bdd n := ⟨z v, _, b v⟩
  replace a := a (c ^ σ.N i • f i v) ((s.fns n).smul_mem (z v) ⟨_, pow_mem m _⟩) (fun w => by
    simpa [← NNReal.coe_le_coe, e] using inv_mul_le_one_of_le₀ ((NNReal.coe_le_coe.2 (b v w)).trans (pow_le_pow_left₀ B.2 l.le _)) (by positivity)) u
  rw [x _ (pow_mem m _) _ o, ← NNReal.coe_le_coe] at a
  exact ⟨y _ o u, by rw [mul_pow, ← inv_mul_le_iff₀ (by positivity)]; simpa [e] using a⟩

end

theorem ext_rows {M : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] {a b : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] M} (l : L.level ≤ s.2)
    (h : ∀ f, IsRow s f → a (L.ofRow s f) = b (L.ofRow s f)) (φ) : a φ = b φ := by
  obtain ⟨J, _, f, x, k, rfl⟩ := mem_span_iff.1 (mem_span_univ φ l)
  simp only [map_sum, map_smul, fun j => h _ (k j).1]

theorem isProj_cut (m : MeasurableSet Z) (k) : IsProj (L.cut k Z) := ⟨deep_zero_iff.2 norm_cut, by rw [← cut_inter m m, inter_self]⟩

variable (L) in
def mask (A : ∀ i, Set (L.Idx i)) : Bop K := ordOp K L.chart fun i => .diagonal ((A i).indicator 1)

theorem ordinary_mask (A : ∀ i, Set (L.Idx i)) : Ordinary fun i => .diagonal ((A i).indicator 1) := .of_int ⊥ fun i u v => by
  classical simp only [Matrix.diagonal_apply, indicator_apply]; split_ifs; exacts [one_mem _, zero_mem _, zero_mem _]

theorem mask_mul (A B : ∀ i, Set (L.Idx i)) : mask L A * mask L B = mask L fun i => A i ∩ B i := by
  simp [mask, ← SteinbergRankThree.ordOp_mul _ (ordinary_mask A) (ordinary_mask B), inter_indicator_one, Pi.mul_def]

theorem deep_mask (A) : Deep 0 (mask L A) := deep_zero_iff.2 <| SteinbergRankThree.norm_ordOp_le_one (C := 1) _ <| .of_forall fun i u v => by
  classical simp only [Matrix.diagonal_apply, indicator_apply]; split_ifs <;> simp

theorem tendsto_mask (A : ∀ i, Set (L.Idx i)) : Tendsto (fun i : σ => ((A i).ncard / σ.N i ^ (2 * n - 1) : ℝ)) σ.𝒰 (𝓝 (mask L A).rank) := by
  classical
  rw [mask, SteinbergRankThree.rank_ordOp_of_one (SteinbergRankThree.ordOp_eq_one.1 L.chart_one) (ordinary_mask A)]
  refine (SteinbergRankThree.tendsto_ordRank_of_regular (.of_forall fun i => Fintype.card_pos_iff.1 ?_) (by simp +contextual [indicator_apply]) (ordinary_mask A)
    (ordinary_mask A)).congr fun i => by simp [Matrix.rank_diagonal, L.card_idx, ← ncard_coe_finset]
  exact L.card_idx i ▸ pow_pos ((σ.base_pos i).trans_le (σ.base_le i)) _

theorem mask_read {q} (l : L.level ≤ s.2) (h : IsTest s q) (A φ) : mask L A * L.read s q φ = L.read s (fun i f => (A i).indicator (q i f)) φ :=
  ext_rows (a := mask L A • L.read s q) l (φ := φ) fun f k => by
    rw [LinearMap.smul_apply, smul_eq_mul, read_ofRow h k, read_ofRow (isTest_indicator h A) k, ← mul_assoc, mask,
      ← SteinbergRankThree.ordOp_mul _ (ordinary_mask A) (ordinary_test h k)]
    congr 2; ext i u v; by_cases m : u ∈ A i <;> simp [m]

namespace Pack
variable {e : Bop K} (C : Copies r (L.cut s.2 Z) e) (q : ∀ i, (Pt n → Cl) → Fin r × L.Idx i → Cl) (f : ∀ i, Fin r × L.Idx i → Pt n → Cl)
  (A B : ∀ i, Set (Fin r × L.Idx i))

def read : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K := ∑ b, C.v b • L.read s fun i f u => q i f (b, u)
def row : L.Fun := ∑ b, op (C.w b) • L.ofRow s fun i u => f i (b, u)
def proj (Y : Set G) : Bop K := ∑ b, C.v b * (L.cut s.2 Y * mask L fun i => Prod.mk b ⁻¹' A i) * C.w b

theorem read_apply (φ) : read C q φ = ∑ b, C.v b * L.read s (fun i f u => q i f (b, u)) φ := by simp [read]

theorem w_mul (x : Fin r → Bop K) (b) : C.w b * ∑ a, C.v a * x a = L.cut s.2 Z * x b := by simp [Finset.mul_sum, ← mul_assoc, C.w_mul_v]

theorem deep_proj (Y) : Deep 0 (proj C A Y) :=
  .sum fun b _ => ((C.deep_v b).mul (θ := 0) ((deep_zero_iff.2 norm_cut).mul (θ := 0) (deep_mask _))).mul (C.deep_w b)

theorem on_proj (h : C.On S) (l : L.sites ⊆ S) (Y) : (proj C A Y).On S := by
  have := fun b => ((h b).1.mul (((on_cut (k := s.2) (Z := Y)).mono (subset_union_left.trans l)).mul
    ((SteinbergRankThree.on_ordOp (K := K) L.chart fun i => .diagonal ((Prod.mk b ⁻¹' A i).indicator 1)).mono (subset_union_right.trans l)))).mul (h b).2
  exact Bop.On.sum fun b _ => this b

theorem on_read {φ : L.Fun} (h : C.On S) (l : L.sites ⊆ S) (o : φ.On S) : (read C q φ).On S :=
  read_apply C q φ ▸ Bop.On.sum fun b _ => (h b).1.mul ((o.read ..).mono (union_subset .rfl l))

theorem on_row (h : C.On S) : (row C f).On S := .sum fun b _ => Fun.on_ofRow.smul ((h b).2.mono subset_union_left)

theorem read_left {c : Bop K} (h : C.On S) (l : L.sites ⊆ S) (o : c.On Sᶜ) (φ) : read C q (L.left c φ) = c * read C q φ := by
  simp only [read_apply, Setting.read_left (o.mono (compl_subset_compl.2 l)), Finset.mul_sum, ((h _).1.commute o disjoint_compl_right).left_comm]

variable {q f} (m : MeasurableSet Z)
include m

theorem read_only (φ) : read C q (L.only Z φ) = read C q φ := by simp only [read_apply, Setting.read_only m, ← mul_assoc, C.v_mul]

theorem proj_mul (y : MeasurableSet Y) (x : Fin r → Bop K) :
    proj C A Y * ∑ b, C.v b * x b = ∑ b, C.v b * (L.cut s.2 Y * ((mask L fun i => Prod.mk b ⁻¹' A i) * x b)) := by
  simp only [proj, Finset.sum_mul, mul_assoc, w_mul]; refine Fintype.sum_congr _ _ fun b => ?_
  rw [mask, ← (commute_cut _).left_comm, ← mul_assoc (L.cut ..), ← cut_inter y m, inter_comm, cut_inter m y, mul_assoc, ← mul_assoc, C.v_mul]

theorem proj_mul_proj (y : MeasurableSet Y) (y' : MeasurableSet Y') : proj C A Y * proj C B Y' = proj C (A ⊓ B) (Y ∩ Y') := by
  rw [proj.eq_1 C B]; simp only [mul_assoc (C.v _), proj_mul C A m y]; refine Fintype.sum_congr _ _ fun b => ?_
  simp only [cut_inter y y', Pi.inf_apply, inf_eq_inter, preimage_inter, ← mask_mul, mul_assoc]; rw [mask, (commute_cut _).left_comm (a := L.cut s.2 Y')]

theorem isProj_proj (y : MeasurableSet Y) : IsProj (proj C A Y) := ⟨deep_proj .., by simp [proj_mul_proj C A A m y y]⟩

theorem proj_read (y : MeasurableSet Y) (l : L.level ≤ s.2) (h : IsTest s q) (φ) :
    proj C A Y * read C q φ = read C (fun i f => (A i).indicator (q i f)) (L.only Y φ) := by
  simp only [read_apply, proj_mul C A m y, Setting.read_only y, fun b => mask_read l (isTest_comp h fun _ u => (b, u))]; rfl

omit m in
theorem smul_row (x : Fin r → Bop K) : op (∑ b, C.v b * x b) • row C f = ∑ b, op (L.cut s.2 Z * x b) • L.ofRow s fun i u => f i (b, u) := by
  simp only [row, Finset.smul_sum, smul_smul, ← op_mul, w_mul]

omit m in
theorem proj_smul_row (h : IsRow s f) : op (proj C A Y) • row C f =
    ∑ b, op (L.cut s.2 Z * (L.cut s.2 Y * C.w b)) • L.ofRow s fun i u => (A i).indicator (f i) (b, u) := by
  simp only [proj, mul_assoc, smul_row, mask, (commute_cut _).left_comm]; refine Fintype.sum_congr _ _ fun b => ?_
  rw [op_mul, mul_smul, ← ofRow_mul (isRow_comp h fun _ u => (b, u)) (ordinary_mask _)]
  congr 2; funext i u; by_cases m : (b, u) ∈ A i <;> simp [Matrix.diagonal_apply, m]

theorem read_smul_row (h : IsTest s q) (k : IsRow s f) {g} (a : IsRow s g) :
    op (read C q (L.ofRow s g)) • row C f = L.only Z (∑ b, L.ofRow s fun i v => ∑ u, q i (g i v) (b, u) • f i (b, u)) := by
  simp only [read_apply, smul_row, map_sum, only_ofRow m]; refine Fintype.sum_congr _ _ fun b => ?_
  replace h := isTest_comp h fun _ u => (b, u)
  rw [read_ofRow h a, (commute_cut _).left_comm, ← cut_inter m .univ, inter_univ, op_mul, mul_smul, ← ofRow_mul (isRow_comp k fun _ u => (b, u)) (ordinary_test h a)]; rfl

open Classical in
theorem read_row (h : IsTest s q) (k : IsRow s f) (d : ∀ᶠ i in σ.𝒰, ∀ x y, q i (f i y) x = if x = y ∧ x ∈ A i then 1 else 0) :
    read C q (row C f) = proj C A Z := by
  simp only [row, map_sum, map_smul, op_smul_eq_mul, read_apply, fun a b => read_ofRow (isTest_comp h fun _ u => (a, u)) (isRow_comp k fun _ u => (b, u))]
  refine Fintype.sum_congr _ _ fun b => ?_
  rw [Fintype.sum_eq_single b fun a e => by rw [SteinbergRankThree.ordOp_congr (b := fun _ => 0) _ (d.mono fun i d => by ext; simp [d, e])]; simp]
  rw [← commute_cut, ← C.v_mul, mul_assoc _ (L.cut ..), ← mul_assoc (L.cut ..), ← cut_inter m .univ, inter_univ, C.v_mul]
  congr 3; exact SteinbergRankThree.ordOp_congr _ (d.mono fun i d => by ext; simp [d, Matrix.diagonal_apply, indicator_apply, ite_and])

theorem tendsto_proj (y : MeasurableSet Y) (l : Y ⊆ Z) :
    Tendsto (fun i : σ => (L.cut s.2 Y).rank * ((A i).ncard / σ.N i ^ (2 * n - 1))) σ.𝒰 (𝓝 (proj C A Y).rank) := by
  let x (b) := L.cut s.2 Y * mask L fun i => Prod.mk b ⁻¹' A i
  have a (b) : L.cut s.2 Z * x b = x b := by rw [← mul_assoc, ← cut_inter m y, inter_eq_right.2 l]
  have c (b) {W} (w : MeasurableSet W) (l : Y ⊆ W) : x b * L.cut s.2 W = x b := by
    simp only [x]; rw [mul_assoc, mask, ← commute_cut, ← mul_assoc, ← cut_inter y w, inter_eq_left.2 l]
  have M (i j) : C.v i * x i * C.w i * (C.v j * x j * C.w j) = C.v i * (x i * (C.w i * C.v j) * x j) * C.w j := by simp only [mul_assoc]
  have o : Orth fun b => C.v b * x b * C.w b := by
    refine ⟨fun b => ⟨((C.deep_v b).mul (θ := 0) ((deep_zero_iff.2 norm_cut).mul (θ := 0) (deep_mask _))).mul (C.deep_w b), ?_⟩,
      fun i j e => by simp [M, C.w_mul_v, e]⟩
    rw [M, C.w_mul_v, ite_eq_left rfl, c b m l, ← mul_assoc (x b), c b y .rfl, mul_assoc (L.cut ..), mask_mul]; simp only [inter_self, x]
  have R (b) : (C.v b * x b * C.w b).rank = (L.cut s.2 Y).rank * (mask L fun i => Prod.mk b ⁻¹' A i).rank := by
    rw [mask, ← on_cut.rank_mul (SteinbergRankThree.on_ordOp ..) L.disjoint]
    refine ((rank_mul_le_left ..).trans (rank_mul_le_right ..)).antisymm (le_of_eq_of_le ?_ ((rank_mul_le_left _ (C.v b)).trans (rank_mul_le_right (C.w b) _)))
    rw [show C.w b * (C.v b * x b * C.w b) * C.v b = C.w b * C.v b * x b * (C.w b * C.v b) by simp only [mul_assoc], C.w_mul_v, ite_eq_left rfl, a, c b m l]
  have := o.len_sum (fun b => (o.proj b).idem) (fun b => (o.proj b).idem) 1
  simp only [o.proj_sum.len zero_le_one, fun b => (o.proj b).len zero_le_one, one_mul, R, ← Finset.mul_sum] at this
  rw [proj, this]
  refine ((tendsto_finsetSum _ fun b _ => tendsto_mask _).congr fun i => ?_).const_mul _
  classical
  rw [← Finset.sum_div, ← Nat.cast_sum]; congr 2
  simp only [ncard_eq_toFinset_card', toFinset_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]; rfl

end Pack
end SteinbergForms.Filling.Cells

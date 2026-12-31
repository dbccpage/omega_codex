import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.BoundedLattices
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Sources.Operators
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Completeness

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms ValuedField Lam MulOpposite Filter

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Fintype ι]

theorem norm_le_of_denominators {x : Bop K} (h : ∀ᶠ a in denominators K, ‖a‖ ≤ 1 → ‖x * a‖ ≤ 1) : ‖x‖ ≤ 1 := by
  choose e i d r l using fun n : ℕ => denominators.exists_proj h (sub_lt_self 1 (Nat.one_div_pos_of_nat (n := n)))
  refine norm_le_of_rank_le (fun n => l n (by simpa using Bop.norm_le_iff.2 (d n))) tendsto_one_div_add_atTop_nhds_zero_nat fun n => ?_
  grw [← mul_one_sub, Bop.rank_mul_le_right, Bop.rank_one_sub (i n)]; linarith [r n]

theorem exists_dual_cols {M : K.Mod ι} {X : K.Sub ι} {B} (w : M ≲ ball 0) (lo : sub X ⊓ ball B ≤ M) (hi : M ≤ sub X) :
    ∃ u b : ι → ι → Bop K, (∀ k, u k ∈ cols M) ∧ ∀ c ∈ cols M, (∀ k, ‖colMap b c k‖ ≤ 1) ∧ colMap u (colMap b c) = c := by
  have sp : X = ValuedField.span M := le_antisymm (by simpa using ValuedField.span.mono lo) (ValuedField.span_le_iff.2 hi)
  obtain ⟨⟨a, i, h⟩, e, -, f, k⟩ := And.intro (exists_act_lat (A := X) (core_eq_bot w) (by rw [← sp])) (exists_proj_act (ball 0) X)
  have top : (a.comp e).act (ball 0) = M := by rwa [act_comp, k, inf_comm]
  obtain ⟨u, -, U⟩ := exists_matMap (S := ∅) (top ▸ w) (show On _ _ by sites)
  have col {v} (m : v ∈ columnsOf X) : column (colMap u v) = a.comp (column v) := by
    rw [column_colMap, U]; ext1 x; exact congrArg a (f _ (m (by simp)))
  have onto {c} (m : c ∈ cols M) : ∃ v ∈ columnsOf X, (∀ k, ‖v k‖ ≤ 1) ∧ colMap u v = c := by
    rw [← top, ← U, ← map_cols u] at m
    obtain ⟨y, m, rfl⟩ := m
    have l : (e.comp (column y)).act (ball 0) ≤ ball 0 ⊓ sub X := by rw [act_comp, ← k]; exact act_mono _ m
    obtain ⟨v, E⟩ := exists_column (within_ball_iff.2 ⟨_, l.trans inf_le_left⟩)
    rw [← E, le_inf_iff] at l
    exact ⟨v, mem_cols_sub.1 l.2, mem_cols_zero.1 l.1, column_injective (by rw [col (mem_cols_sub.1 l.2), E, column_colMap, U]; rfl)⟩
  obtain ⟨p, -, n, r, fix⟩ := exists_proj_matrix (X := X) Set.countable_empty (by sites)
  have (j : ι) : ∃ b ∈ columnsOf X, combine K u b = p j := by
    obtain ⟨v, m, -, E : combine K u v = _⟩ := onto (c := op (Bop.power K B).1 • p j) <| cols_mono lo <| (cols_inf ..).ge
      ⟨mem_cols_sub.2 ((columnsOf X).smul_mem _ (r j)), mem_cols_ball.2 fun k => (norm_mul_le_of_le (n j k) le_rfl).trans (by simp)⟩
    exact ⟨_, Submodule.smul_mem _ (op (Bop.power K B)⁻¹.1) m, by rw [map_smul, E, smul_smul, ← op_mul]; simp⟩
  choose b m E using this
  refine ⟨u, b, matMap_le.1 (U ▸ top.le), fun c o => ?_⟩
  have E : colMap u (colMap b c) = c := by
    refine .trans ?_ (fix c (mem_cols_sub.1 (cols_mono hi o)))
    change combine K u (∑ j, _) = ∑ j, _
    simp only [map_sum, map_smul, E]
  obtain ⟨v, x, l, V⟩ := onto o
  have := congrArg column (E.trans V.symm)
  rw [col x, col (v := colMap b c) (sum_mem fun j _ => Submodule.smul_mem _ _ (m j))] at this
  obtain rfl : colMap b c = v := column_injective (by ext1 x; exact i.1 congr($this x))
  exact ⟨l, E⟩

theorem exists_dual {α : Type*} {U : Submodule (Bop K)ᵐᵒᵖ (ι → Bop K)} (f : Full U) (φ : α → (ι → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] Bop K) {r B : ℝ}
    (bdd : ∀ c ∈ U, (∀ a, ‖φ a c‖ ≤ 1) → ∀ k, ‖c k‖ ≤ (ℓ : ℝ) ^ (-r))
    (sat : ∀ c ∈ U, ∀ t, (∀ a, ‖φ a c‖ ≤ t) → (∀ k, ‖c k‖ ≤ (ℓ : ℝ) ^ (-B)) → ∀ a, ‖φ a c‖ ≤ 1) :
    ∃ u b : ι → ι → Bop K, (∀ k, u k ∈ U ∧ ∀ a, ‖φ a (u k)‖ ≤ 1) ∧
      ∀ c ∈ U, (∀ a, ‖φ a c‖ ≤ 1) → (∀ k, ‖colMap b c k‖ ≤ 1) ∧ colMap u (colMap b c) = c := by
  let A : Submodule (Bop K)ᵐᵒᵖ (ι → Bop K) :=
    { carrier := {c | ∃ t, ∀ a, ‖φ a c‖ ≤ t}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨_, x⟩ ⟨_, y⟩ => ⟨_, fun a => map_add (φ a) .. ▸ norm_add_le_of_le (x a) (y a)⟩
      smul_mem' := fun c _ ⟨t, x⟩ => ⟨t * ‖c.unop‖, fun a => by rw [map_smul]; exact norm_mul_le_of_le (x a) le_rfl⟩ }
  obtain ⟨X, x⟩ : ∃ X, ∀ c, c ∈ cols (sub X) ↔ ∀ᶠ a in denominators K, op a • c ∈ U ⊓ A := ⟨_, fun _ => mem_cols_sub.trans le_colSpan_iff⟩
  have (a : α) : ∃ Y, ∀ c, c ∈ cols Y ↔ ‖φ a c‖ ≤ 1 := by
    obtain ⟨F, h⟩ := exists_column_map (.pi fun _ : Unit => φ a)
    exact ⟨F.submodulePreimage (ball 0), fun c => by rw [mem_cols, ← act_le_iff, ← act_comp, ← h, ← mem_cols, mem_cols_zero]; simp⟩
  choose Y y using this
  have lo (a) : sub X ⊓ ball (B ⊔ r) ≤ Y a := (cols_le_cols).1 fun c m => (y a c).2 <| norm_le_of_denominators <| by
    obtain ⟨m, l⟩ := (cols_inf ..).le m
    filter_upwards [(x c).1 m] with e ⟨u, t, b⟩ n
    simpa using sat _ u t b (fun k => (norm_mul_le_of_le (mem_cols_ball.1 (cols_mono (show ball (B ⊔ r) ≤ (ball B : K.Mod ι) by gcongr; simp) l) k) n).trans (by simp)) a
  have z : sub X ⊓ ball (B ⊔ r) ∈ {M | M ≤ sub X ⊓ ball r ∧ ∀ a, M ≤ Y a} := ⟨inf_le_inf_left _ (by gcongr; simp), lo⟩
  obtain ⟨M, ⟨hi, l⟩, g⟩ := exists_isGreatest (P := {M | M ≤ sub X ⊓ ball r ∧ ∀ a, M ≤ Y a}) (by
    simp only [Set.ofPred_and, Set.ofPred_forall]; exact isClosed_Iic.inter (isClosed_iInter fun _ => isClosed_Iic))
    (fun _ a _ b => ⟨sup_le a.1 b.1, fun k => sup_le (a.2 k) (b.2 k)⟩) z fun _ m => m.1
  obtain ⟨u, b, m, h⟩ := exists_dual_cols (within_ball_iff.2 ⟨_, hi.trans inf_le_right⟩) (g z) (hi.trans inf_le_left)
  refine ⟨u, b, fun k => ⟨f.mem (((x _).1 (cols_mono (hi.trans inf_le_left) (m k))).mono fun _ m => m.1), fun a => (y a _).1 (cols_mono (l a) (m k))⟩,
    fun c m n => h c (g ⟨le_inf ((x c).2 (.of_forall fun _ => Submodule.smul_mem _ _ ⟨m, 1, n⟩)) (mem_cols_ball.2 (bdd c m n)), fun a => (y a c).2 (n a)⟩)⟩

end SteinbergRankThree.Bundles

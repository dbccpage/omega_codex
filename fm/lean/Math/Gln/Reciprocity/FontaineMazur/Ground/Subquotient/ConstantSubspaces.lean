import Gln.Reciprocity.FontaineMazur.Ground.Copies
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.FixedSubspaceLatticeProduct

noncomputable section

open Topology MetricLattice
open Filter (Tendsto atTop)

namespace FontaineMazurTheory

variable {Λ : DepthSpace}

structure Constants (E : Bundle Λ) (V : Type*) [AddCommGroup V] [Module ℚ V] where
  sub : BoundedLatticeHom (Submodule ℚ V) E.Sub
  val_sub : ∀ U, val (sub U) = (Module.finrank ℚ U : ℝ) / Module.finrank ℚ V
  degGE : ∀ U, (sub U).DegGE 0

theorem Ground.nonempty_constants (G : Ground Λ) (V : Type*) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] [Nontrivial V] : Nonempty (Constants G.toBundle V) := by
  obtain ⟨c, hc⟩ := G.exists_constants (Module.finrank ℚ V) Module.finrank_pos
  let e := (Module.finBasis ℚ V).equivFun
  refine ⟨c.comp (Submodule.orderIsoMapComap e), fun U => (hc _).1.trans ?_, fun U => (hc _).2⟩
  rw [← e.finrank_map_eq U]; rfl

theorem finrank_sup_momentCurve (m : ℕ) (u : Finset ℕ) :
    Module.finrank ℚ ↥(u.sup fun i : ℕ => ℚ ∙ fun j : Fin m => (i : ℚ) ^ (j : ℕ)) = min m u.card := by
  have small (u : Finset ℕ) (le : u.card ≤ m) :
      Module.finrank ℚ ↥(u.sup fun i : ℕ => ℚ ∙ fun j : Fin m => (i : ℚ) ^ (j : ℕ)) = u.card := by
    have ind : LinearIndependent ℚ fun (i : Fin u.card) (j : Fin m) => (u.orderEmbOfFin rfl i : ℚ) ^ (j : ℕ) :=
      Fintype.linearIndependent_iff.2 fun g hg => congrFun <|
        Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun i => (u.orderEmbOfFin rfl i : ℚ))
          (Nat.cast_injective.comp (u.orderEmbOfFin rfl).injective) fun j => by
            simpa using congrFun hg (j.castLE le)
    refine Eq.trans (congrArg (fun U : Submodule ℚ (Fin m → ℚ) => Module.finrank ℚ U) ?_)
      ((finrank_span_eq_card ind).trans (Fintype.card_fin _))
    conv_lhs => rw [← u.image_orderEmbOfFin_univ rfl]
    rw [Finset.sup_image, Finset.sup_univ_eq_iSup, Submodule.span_range_eq_iSup]; rfl
  rcases le_total u.card m with le | le
  · rw [small u le, min_eq_right le]
  obtain ⟨v, sub, card⟩ := Finset.exists_subset_card_eq le
  rw [min_eq_left le]
  exact ((Submodule.finrank_le _).trans (by simp)).antisymm
    (((small v card.le).trans card).ge.trans (Submodule.finrank_mono (Finset.sup_mono sub)))

theorem Ground.exists_lines (G : Ground Λ) {m : ℕ} (pos : 0 < m) :
    ∃ C : ℕ → G.Sub, (∀ i, (C i).DegGE 0) ∧ ∀ u : Finset ℕ, val (u.sup C) = min 1 ((m : ℝ)⁻¹ * u.card) := by
  obtain ⟨c, hc⟩ := G.exists_constants m pos
  refine ⟨c ∘ fun i : ℕ => ℚ ∙ fun j : Fin m => (i : ℚ) ^ (j : ℕ), fun _ => (hc _).2, fun u => ?_⟩
  rw [← map_finset_sup, (hc _).1, finrank_sup_momentCurve, Nat.cast_min, ← min_div_div_right (by positivity),
    div_self (by positivity), inv_mul_eq_div]

variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

structure Cells (E : Bundle Λ) (w : ι → ℝ) where
  cell : ι → E.Sub
  val_cell : ∀ i, val (cell i) = w i
  degGE : ∀ i, (cell i).DegGE 0
  iSup_eq : ⨆ i, cell i = ⊤
  sum_eq : ∑ i, w i = E.dim

namespace Cells

variable {E F P : Bundle Λ} (p : Cells F w) (t : Tensor E F P) (S T : ι → E.Sub) {δ : Λ}

include p in
theorem nonneg (i : ι) : 0 ≤ w i := p.val_cell i ▸ CompleteMetricLattice.val_nonneg _

theorem val_sup (s : Finset ι) : val (s.sup p.cell) = ∑ i ∈ s, w i := by
  classical
  have h := CompleteMetricLattice.val_sup_le (s.sup p.cell) (sᶜ.sup p.cell)
  rw [← Finset.sup_union, Finset.union_compl, Finset.sup_univ_eq_iSup, p.iSup_eq, F.val_top, ← p.sum_eq,
    ← s.sum_add_sum_compl] at h
  have le := fun s => Overlap.val_le s p.cell
  simp only [p.val_cell] at le
  linarith [le s, le sᶜ]

theorem inf_sup {s : Finset ι} {i : ι} (h : i ∉ s) : p.cell i ⊓ s.sup p.cell = ⊥ := by
  have := val_sup_add_val_inf (p.cell i) (s.sup p.cell)
  rw [← Finset.sup_cons h, p.val_sup, p.val_sup, p.val_cell, Finset.sum_cons] at this
  exact CompleteMetricLattice.eq_bot_of_val_nonpos (by linarith)

def directSum : P.Sub := ⨆ i, t.left (S i) ⊓ t.right (p.cell i)

theorem directSum_eq : p.directSum t S = Finset.univ.sup fun i => t.left (S i) ⊓ t.right (p.cell i) :=
  (Finset.sup_univ_eq_iSup _).symm

@[simp] theorem directSum_const (S : E.Sub) : p.directSum t (fun _ => S) = t.left S := by
  rw [directSum, ← t.left_inf_right_iSup, p.iSup_eq, map_top, inf_top_eq]

theorem directSum_mono : Monotone (p.directSum t) := fun _ _ h =>
  iSup_mono fun i => inf_le_inf_right _ (t.left_mono (h i))

theorem directSum_sup : p.directSum t (fun i => S i ⊔ T i) = p.directSum t S ⊔ p.directSum t T := by
  simp only [directSum, t.left_sup_inf_right, iSup_sup_eq]

theorem val_directSum : val (p.directSum t S) = ∑ i, w i * val (S i) := by
  have h₁ := Overlap.val_le .univ fun i => t.left (S i) ⊓ t.right (p.cell i)
  have h₂ := Overlap.mono (s := .univ) fun i _ =>
    inf_le_inf_right (t.right (p.cell i)) (t.left_mono (le_top (a := S i)))
  simp only [← directSum_eq, t.val_inf, p.val_cell, directSum_const, ← Finset.mul_sum, p.sum_eq, t.val_left] at h₁ h₂
  simp only [mul_comm (w _)]
  linarith

theorem directSum_inf : p.directSum t (fun i => S i ⊓ T i) = p.directSum t S ⊓ p.directSum t T := by
  refine eq_of_le_of_val_le ((p.directSum_mono t).map_inf_le S T) ?_
  rw [← add_le_add_iff_left (val (p.directSum t S ⊔ p.directSum t T)), val_sup_add_val_inf]
  simp only [← directSum_sup, val_directSum, ← Finset.sum_add_distrib, ← mul_add, val_sup_add_val_inf, le_rfl]

theorem directSum_inf_cell (i : ι) :
    p.directSum t S ⊓ t.right (p.cell i) = t.left (S i) ⊓ t.right (p.cell i) := by
  classical
  have single (S : ι → E.Sub) :
      p.directSum t (fun j => if j = i then S j else ⊥) = t.left (S i) ⊓ t.right (p.cell i) :=
    le_antisymm (iSup_le fun j => by by_cases h : j = i <;> simp [h]) (le_iSup_of_le i (by simp))
  have := p.directSum_inf t S fun j => if j = i then ⊤ else ⊥
  have e (j) : (S j ⊓ if j = i then ⊤ else ⊥) = if j = i then S j else ⊥ := by split_ifs <;> simp
  simp only [e, single, map_top, top_inf_eq] at this
  exact this.symm

theorem relVal_directSum : relVal (p.directSum t S) (p.directSum t T) = ∑ i, w i * relVal (S i) (T i) := by
  simp only [relVal, ← directSum_inf, val_directSum, mul_sub, Finset.sum_sub_distrib]

theorem dist_directSum : dist (p.directSum t S) (p.directSum t T) = ∑ i, w i * dist (S i) (T i) := by
  simp only [dist_eq_relVal_add_relVal, relVal_directSum, mul_add, Finset.sum_add_distrib]

theorem finDeg_directSum (h : ∀ i, (S i).FinDeg) : (p.directSum t S).FinDeg :=
  p.directSum_eq t S ▸ Overlap.finDeg fun i _ => (t.finDeg_left (h i)).inf (t.finDeg_right (p.degGE i).1)

variable [F.IsNeutral]

theorem spanMod_right (h : 0 ≤ δ) :
    Overlap.spanMod δ .univ (fun i => t.right (p.cell i)) = size δ * ∑ i, val (t.right (p.cell i)) := by
  have sup (Y Z : F.Lat) : t.lat E.o (Y ⊔ Z) = t.lat E.o Y ⊔ t.lat E.o Z := by
    refine (eq_of_le_of_val_le
      (sup_le (Term.lat_le_lat t.swap le_sup_left E.o) (Term.lat_le_lat t.swap le_sup_right E.o)) ?_).symm
    have := val_sup_add_val_inf (t.lat E.o Y) (t.lat E.o Z)
    simp only [← t.lat_inf, t.val_lat, t.swap_lat] at this ⊢
    linear_combination E.dim * val_sup_add_val_inf Y Z - this
  have := congrArg (t.lat E.o) (Overlap.redSum_eq (s := .univ) h fun i _ => p.degGE i)
  rw [Finset.sup_univ_eq_iSup, p.iSup_eq, Bundle.Sub.red_top h, Overlap.redSum, map_supOver _ sup] at this
  simp only [Bundle.Sub.red, ← t.cut_right, t.lat_vadd, t.lat_o] at this
  simp [Overlap.spanMod, Overlap.redSum, Bundle.Sub.red, this, p.val_cell, ← Finset.mul_sum, p.sum_eq, t.dim_eq]

theorem lengthMod_directSum (h : 0 ≤ δ) :
    lengthMod δ (p.directSum t S) (p.directSum t T) = ∑ i, w i * lengthMod δ (S i) (T i) := by
  have le (S : ι → E.Sub) : ∀ i ∈ Finset.univ, t.left (S i) ⊓ t.right (p.cell i) ≤ t.right (p.cell i) :=
    fun _ _ => inf_le_right
  have h₁ := Overlap.le_lengthMod h (le S) (le T)
  have h₂ := Overlap.lengthMod_le h .univ (fun i => t.left (S i) ⊓ t.right (p.cell i))
    fun i => t.left (T i) ⊓ t.right (p.cell i)
  have h₃ := Overlap.spanMod_mono h (le S)
  simp only [← directSum_eq, Term.lengthMod_sub t _ h, p.spanMod_right t h, t.val_inf, p.val_cell, val_directSum,
    mul_comm (val (S _))] at h₁ h₂ h₃
  linarith

theorem deg_directSum (h : ∀ i, (S i).FinDeg) : (p.directSum t S).deg = ∑ i, w i * (S i).deg := by
  rw [directSum_eq]
  have zero (s : Finset ι) := Overlap.degGE_zero (s := s) fun i _ => p.degGE i
  have fin (i) := (t.finDeg_left (h i)).inf (t.finDeg_right (p.degGE i).1)
  have right {T : F.Sub} (hT : T.DegGE 0) : (t.right T).deg = val T * (⊤ : E.Sub).deg := by
    simpa using Term.deg_sub t hT .top
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sum_cons, ← ih, ← p.val_cell, ← Term.deg_sub t (p.degGE i) (h i)]
    refine Overlap.deg_sup (t.finDeg_right (p.degGE i).1) (t.finDeg_right (zero s).1) (fin i)
      (Overlap.finDeg fun i _ => fin i) (by rw [← map_inf, p.inf_sup hi, map_bot]) ?_ inf_le_right
      (Finset.sup_le fun j hj => inf_le_of_right_le (t.right_mono (Finset.le_sup hj)))
    rw [← map_sup, ← Finset.sup_cons hi, right (zero _), right (zero _), right (p.degGE i), p.val_sup, p.val_sup,
      p.val_cell, Finset.sum_cons, add_mul]

theorem degGE_directSum {a : ι → ℝ} (h : ∀ i, (S i).DegGE (a i)) :
    (p.directSum t S).DegGE (∑ i, w i * a i) :=
  ⟨p.finDeg_directSum t S fun i => (h i).1, (p.deg_directSum t S fun i => (h i).1) ▸
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (p.nonneg i)⟩

theorem slopesGE_directSum {a : ℝ} (h : ∀ i, SlopesGE Bundle.Sub.deg ⊥ (S i) a) :
    SlopesGE Bundle.Sub.deg ⊥ (p.directSum t S) a :=
  .iSup_bot fun i => by simpa using t.slopesGE_bot (h i) ((p.degGE i).slopesGE .bot bot_le)

end Cells

structure Uniform (E : Bundle Λ) where
  below : ℝ → E.Sub
  above : ℝ → E.Sub
  mono : Monotone below
  anti : Antitone above
  val_below : ∀ t, val (below t) = max 0 (min 1 t)
  val_above : ∀ t, val (above t) = 1 - max 0 (min 1 t)
  isCompl : ∀ t, IsCompl (below t) (above t)
  degGE_below : ∀ t, (below t).DegGE 0
  degGE_above : ∀ t, (above t).DegGE 0

namespace Uniform

variable {G : Ground Λ} (p : Cells G.toBundle fun _ : Bool => 2⁻¹) (b : Bool) {t : ℝ}

def stage : ℕ → ℝ → G.Sub
  | 0, t => if 1 ≤ t then ⊤ else ⊥
  | n + 1, t => p.directSum G.tensor fun i => stage n (2 * t - if i = b then 0 else 1)

theorem stage_mono (n : ℕ) : Monotone (stage p b n) := by
  induction n with
  | zero => intro s t h; simp only [stage]; split_ifs <;> first | exact le_top | exact bot_le | linarith
  | succ n ih => exact fun s t h => p.directSum_mono _ fun i => ih (by linarith)

theorem stage_le_succ (n : ℕ) (t : ℝ) : stage p b n t ≤ stage p b (n + 1) t := by
  induction n generalizing t with
  | zero =>
    by_cases h : 1 ≤ t
    · have (i : Bool) : 1 ≤ 2 * t - if i = b then 0 else 1 := by split_ifs <;> linarith
      simp [stage, this]
    · simp [stage, h]
  | succ n ih => exact p.directSum_mono _ fun i => ih _

theorem degGE_stage (n : ℕ) (t : ℝ) : (stage p b n t).DegGE 0 := by
  induction n generalizing t with
  | zero => rw [stage]; split_ifs <;> exact ⟨by simp, by simp⟩
  | succ n ih => simpa [stage] using p.degGE_directSum G.tensor _ fun i => ih (2 * t - if i = b then 0 else 1)

theorem stage_inf (n : ℕ) {s t : ℝ} (h : s + t = 1) : stage p true n s ⊓ stage p false n t = ⊥ := by
  induction n generalizing s t with
  | zero => simp only [stage]; split_ifs <;> first | linarith | simp
  | succ n ih =>
    rw [stage, stage, ← p.directSum_inf, ← map_bot G.tensor.left, ← p.directSum_const]
    exact congrArg _ (funext fun i => ih (by cases i <;> simp <;> linarith))

theorem val_stage (n : ℕ) (t : ℝ) : val (stage p b n t) = max 0 (min 1 (⌊2 ^ n * t⌋ / 2 ^ n : ℝ)) := by
  induction n generalizing t with
  | zero =>
    rw [stage]; split_ifs with h
    · have : (1 : ℝ) ≤ ⌊t⌋ := by exact_mod_cast Int.le_floor.2 (by exact_mod_cast h)
      simp [this]
    · have : (⌊t⌋ : ℝ) ≤ 0 := by exact_mod_cast Int.floor_le_iff.2 (by simpa using h)
      simp [this]
  | succ n ih =>
    have e (c : ℤ) : (⌊2 ^ n * (2 * t - c)⌋ / 2 ^ n : ℝ) = 2 * (⌊2 ^ (n + 1) * t⌋ / 2 ^ (n + 1)) - c := by
      rw [show 2 ^ n * (2 * t - c) = 2 ^ (n + 1) * t - (2 ^ n * c : ℤ) by push_cast; ring, Int.floor_sub_intCast]
      push_cast; field_simp; ring
    have e₀ := e 0
    have e₁ := e 1
    push_cast at e₀ e₁
    rw [stage, p.val_directSum, Fintype.sum_bool]
    generalize (⌊2 ^ (n + 1) * t⌋ / 2 ^ (n + 1) : ℝ) = x at e₀ e₁
    cases b <;> simp only [ih, ↓reduceIte, reduceCtorEq, e₀, e₁, max_def, min_def] <;> split_ifs <;> linarith

theorem tendsto_stage (t : ℝ) : Tendsto (stage p b · t) atTop (𝓝 (⨆ n, stage p b n t)) :=
  tendsto_atTop_iSup (monotone_nat_of_le_succ fun n => stage_le_succ p b n t)

theorem val_iSup_stage (t : ℝ) : val (⨆ n, stage p b n t) = max 0 (min 1 t) := by
  refine tendsto_nhds_unique ((continuous_val.tendsto _).comp (tendsto_stage p b t)) ?_
  simp only [Function.comp_def, val_stage]
  refine tendsto_const_nhds.max (tendsto_const_nhds.min ?_)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => t - 1 / 2 ^ n) ?_ tendsto_const_nhds
    (fun n => ?_) fun n => (div_le_iff₀' (by positivity)).2 (Int.floor_le _)
  · simpa using ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_div_atTop 1).const_sub t
  · refine (le_div_iff₀' (by positivity)).2 (le_trans (le_of_eq ?_) (Int.sub_one_lt_floor _).le)
    field_simp

end Uniform

open Uniform in
theorem Ground.nonempty_uniform (G : Ground Λ) : Nonempty (Uniform G.toBundle) := by
  obtain ⟨C, deg, hC⟩ := G.exists_lines two_pos
  have p : Cells G.toBundle fun _ : Bool => 2⁻¹ := by
    refine ⟨fun b => C b.toNat, fun b => ?_, fun _ => deg _, eq_of_le_of_val_le le_top ?_, by simp⟩
    · have := hC {b.toNat}
      norm_num at this ⊢; exact this
    · have := hC {1, 0}
      norm_num at this; simp [iSup_bool_eq, this]
  have zero (b t) : (⨆ n, stage p b n t).DegGE 0 :=
    (G.isClosed_degGE 0).mem_of_tendsto (tendsto_stage p b t) (.of_forall fun n => degGE_stage p b n t)
  have above (t) : val (⨆ n, stage p false n (1 - t)) = 1 - max 0 (min 1 t) := by
    simp only [val_iSup_stage, max_def, min_def]; split_ifs <;> linarith
  refine ⟨fun t => ⨆ n, stage p true n t, fun t => ⨆ n, stage p false n (1 - t),
    fun s t h => iSup_mono fun n => stage_mono p _ n h,
    fun s t h => iSup_mono fun n => stage_mono p _ n (by linarith), val_iSup_stage p _, above, fun t => ?_,
    zero _, fun _ => zero _ _⟩
  have bot := tendsto_nhds_unique ((tendsto_stage p true t).inf_nhds (tendsto_stage p false (1 - t)))
    (tendsto_const_nhds.congr fun n => (stage_inf p n (by ring)).symm)
  refine .of_eq bot (eq_of_le_of_val_le le_top ?_)
  have := val_sup_add_val_inf (⨆ n, stage p true n t) (⨆ n, stage p false n (1 - t))
  rw [bot, above, val_iSup_stage, Bundle.val_bot] at this
  rw [Bundle.val_top, G.dim_eq]; linarith

def Ground.uniform (G : Ground Λ) : Uniform G.toBundle := G.nonempty_uniform.some

namespace Uniform

variable {E : Bundle Λ} (υ : Uniform E) {s t : ℝ}

theorem val_below_of_mem (h : 0 ≤ t) (h' : t ≤ 1) : val (υ.below t) = t := by simp [υ.val_below, h, h']

theorem below_eq_bot (h : t ≤ 0) : υ.below t = ⊥ :=
  CompleteMetricLattice.eq_bot_of_val_nonpos (by simp [υ.val_below, h])

theorem below_eq_top (h : 1 ≤ t) : υ.below t = ⊤ := by
  have : υ.above t = ⊥ := CompleteMetricLattice.eq_bot_of_val_nonpos (by simp [υ.val_above, h])
  simpa [this] using (υ.isCompl t).sup_eq_top

theorem below_sup_inf (h : s ≤ t) : υ.below s ⊔ υ.above s ⊓ υ.below t = υ.below t := by
  rw [← sup_inf_assoc_of_le _ (υ.mono h), (υ.isCompl s).sup_eq_top, top_inf_eq]

theorem val_inf (h : s ≤ t) : val (υ.above s ⊓ υ.below t) = val (υ.below t) - val (υ.below s) := by
  have := val_sup_add_val_inf (υ.below s) (υ.above s ⊓ υ.below t)
  rw [υ.below_sup_inf h, ← inf_assoc, (υ.isCompl s).inf_eq_bot, bot_inf_eq, E.val_bot] at this
  linarith

theorem degGE_inf [E.IsNeutral] (s t : ℝ) : (υ.above s ⊓ υ.below t).DegGE 0 := by
  have a := υ.degGE_above s
  have b := υ.degGE_below t
  exact ⟨a.1.inf b.1, by linarith [Overlap.supermodular a.1 b.1, Bundle.IsNeutral.deg_nonpos (a.1.sup b.1), a.2, b.2]⟩

end Uniform

theorem Ground.nonempty_cells (G : Ground Λ) (nonneg : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = 1) :
    Nonempty (Cells G.toBundle w) := by
  classical
  have υ := G.uniform
  have size (s : Finset ι) : val (υ.below (∑ i ∈ s, w i)) = ∑ i ∈ s, w i :=
    υ.val_below_of_mem (Finset.sum_nonneg fun i _ => nonneg i) ((Finset.sum_le_univ_sum_of_nonneg nonneg).trans sum.le)
  have key (s : Finset ι) : ∃ c : ι → G.Sub, (∀ i ∈ s, val (c i) = w i ∧ (c i).DegGE 0) ∧
      s.sup c = υ.below (∑ i ∈ s, w i) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨⊥, by simp, by simp [υ.below_eq_bot]⟩
    | cons i s hi ih =>
      obtain ⟨c, hc, sup⟩ := ih
      have le : ∑ j ∈ s, w j ≤ ∑ j ∈ s.cons i hi, w j := by rw [Finset.sum_cons]; linarith [nonneg i]
      have old (X) : ∀ j ∈ s, Function.update c i X j = c j := fun j hj =>
        Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
      refine ⟨Function.update c i (υ.above (∑ j ∈ s, w j) ⊓ υ.below (∑ j ∈ s.cons i hi, w j)), ?_, ?_⟩
      · rw [Finset.forall_mem_cons, Function.update_self, υ.val_inf le, size, size]
        exact ⟨⟨by rw [Finset.sum_cons]; ring, υ.degGE_inf _ _⟩, fun j hj => by rw [old _ j hj]; exact hc j hj⟩
      · rw [Finset.sup_cons, Function.update_self, Finset.sup_congr rfl (old _), sup, sup_comm, υ.below_sup_inf le]
  obtain ⟨c, hc, sup⟩ := key .univ
  rw [Finset.sup_univ_eq_iSup, υ.below_eq_top sum.ge] at sup
  exact ⟨c, fun i => (hc i (by simp)).1, fun i => (hc i (by simp)).2, sup, by simpa⟩

end FontaineMazurTheory

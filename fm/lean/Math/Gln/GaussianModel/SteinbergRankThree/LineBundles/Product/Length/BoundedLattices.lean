import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.Defs

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms ValuedField Lam MulOpposite

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ α : Type} [Fintype ι] [Fintype κ] [Fintype μ] {S : Set Site} {Y Z : K.Mod ι} {v : ι → Bop K} {t : ℝ}

theorem on_column (o : ∀ i, (v i).On S) : (On S).HasMap (column v) := Class.HasMap.comp (.ofMat _) (.tuple o)

theorem pull_column (v : ι → Bop K) (i) : (Lin.Map.ofMat (.pull fun _ => i)).comp (column v) = Bop.val (v i) := by ext; simp

theorem exists_column {f : K.Map Unit ι} (b : f.act (ball 0) ≲ ball 0) : ∃ v, column v = f := by
  obtain ⟨t, l⟩ := within_ball_iff.1 b
  exact ⟨fun i => .mk ((Lin.Map.ofMat (.pull fun _ => i)).comp f) ⟨t, by simpa [Divisible] using map_le_ball _ l⟩, by ext; simp⟩

def matMap (t : ι → κ → Bop K) : K.Map ι κ := ∑ i, (column (t i)).comp (.ofMat (.pull fun _ => i))

theorem on_matMap {t : ι → κ → Bop K} (o : ∀ i, IsOff S (t i)) : (On Sᶜ).HasMap (matMap t) :=
  .sum fun i _ => (on_column (o i)).comp (.ofMat _)

variable [Datum]

theorem mem_cols : v ∈ cols Y ↔ (column v).act (ball 0) ≤ Y := .rfl

@[gcongr] theorem cols_mono (h : Y ≤ Z) : cols Y ≤ cols Z := fun _ m => mem_cols.2 ((mem_cols.1 m).trans h)

theorem cols_inf (Y Z : K.Mod ι) : cols (Y ⊓ Z) = cols Y ⊓ cols Z := Submodule.ext fun _ => mem_cols.trans le_inf_iff

theorem mem_cols_ball : v ∈ cols (ball t) ↔ ∀ i, ‖v i‖ ≤ (ℓ : ℝ) ^ (-t) := by
  simp only [Bop.norm_le_iff, Divisible, ← pull_column, act_comp, act_ofMat, mem_cols]
  exact ⟨fun h _ => map_le_ball _ h, fun h x m => mem_ball_iff.2 fun i => by simpa using Lin.Sub.map_le_iff.1 (h i) m⟩

theorem mem_cols_zero : v ∈ cols (ball 0) ↔ ∀ i, ‖v i‖ ≤ 1 := by rw [mem_cols_ball, neg_zero, Real.rpow_zero]

theorem mem_cols_sub {X : K.Sub ι} : v ∈ cols (sub X) ↔ (column v).range ≤ X := by rw [mem_cols, ← span_le_iff, span_act, span_ball]

@[simp] theorem cols_bot : cols (⊥ : K.Mod ι) = ⊥ := (Submodule.eq_bot_iff _).2 fun v m => column_injective <| Lin.Map.ext fun x => by
  have := mem_cols_sub.1 (cols_mono (Z := sub ⊥) bot_le m) (Lin.Map.mem_image.2 ⟨x, Lin.Sub.mem_top, rfl⟩)
  rw [column_zero]; simpa using this

theorem single_mem_cols [DecidableEq ι] (i : ι) : Pi.single i (1 : Bop K) ∈ cols (ball 0) :=
  mem_cols_zero.2 fun j => by by_cases e : j = i <;> simp [e]

theorem column_within (v : ι → Bop K) : (column v).act (ball 0) ≲ ball 0 := by
  choose t h using fun i => (v i).exists_divisible
  obtain ⟨s, l⟩ := Finite.exists_ge t
  exact within_ball (mem_cols.1 (mem_cols_ball.2 fun i => Bop.norm_le_iff.2 ((h i).mono (l i)))) 0

@[simp] theorem intCols_apply (c : α → UnitBallSubring₆ K) (i) : intCols K α c i = (c i).1.unop := rfl

theorem intCols_injective : Function.Injective (intCols K α) := fun _ _ e => funext fun i => Subtype.ext (unop_injective (congrFun e i))

theorem range_intCols : LinearMap.range (intCols K ι) = cols (ball 0) := Submodule.ext fun v =>
  Iff.symm (mem_cols_zero.trans ⟨fun h => ⟨fun i => ⟨op (v i), h i⟩, rfl⟩, fun ⟨c, e⟩ i => e ▸ (c i).2⟩)

section
variable {M : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M]

variable (K) in
abbrev comb (x : ι → M) : (ι → Bop K) →ₗ[UnitBallSubring₆ K] M := (combine K x).restrictScalars _

theorem comb_apply (x : ι → M) (c) : comb K x c = ∑ i, op (c i) • x i := rfl

theorem comb_single [DecidableEq ι] (x : ι → M) (i) : comb K x (Pi.single i 1) = x i := by
  rw [comb_apply, Finset.sum_eq_single i] <;> simp +contextual

theorem map_comb (x : ι → M) : (cols (ball 0)).map (comb K x) = .span _ (.range x) := by
  rw [← range_intCols, ← LinearMap.range_comp]; ext y
  exact (Submodule.mem_span_range_iff_exists_fun _).symm

theorem comb_mem {x : ι → M} {A : Submodule (UnitBallSubring₆ K) M} (h : ∀ i, x i ∈ A) (l : ∀ i, ‖v i‖ ≤ 1) : comb K x v ∈ A :=
  A.sum_mem fun i _ => A.smul_mem ⟨op (v i), l i⟩ (h i)

end

theorem colMap_apply (t : ι → α → Bop K) (c a) : colMap t c a = ∑ i, t i a * c i := Finset.sum_apply ..

theorem column_colMap (t : ι → κ → Bop K) (v) : column (colMap t v) = (matMap t).comp (column v) := by
  ext; simp only [column_apply, colMap_apply]; simp [matMap]

theorem matMap_le {t : κ → ι → Bop K} : (matMap t).act (ball 0) ≤ Y ↔ ∀ i, t i ∈ cols Y := by
  classical
  refine ⟨fun h i => ?_, fun h => Finset.sum_induction _ (Lin.Map.act · (ball 0) ≤ Y) (fun _ _ a b => (act_add_le ..).trans (sup_le a b)) (by simp) fun i _ => ?_⟩
  · rw [← comb_single (K := K) t i, mem_cols, column_colMap, act_comp]; exact (act_mono _ (single_mem_cols i)).trans h
  · rw [act_comp, act_ofMat]; exact (act_mono _ (map_ball_le ..)).trans (h i)

theorem matMap_within (t : ι → κ → Bop K) (b : Y ≲ ball 0 := by within) : (matMap t).act Y ≲ ball 0 :=
  (b.act _).trans <| (matMap_le.2 fun i => mem_cols.2 (Finset.le_sup (f := fun i => (column (t i)).act (ball 0)) (Finset.mem_univ i))).trans_within
    (finsetSup_within_iff.2 fun _ _ => column_within _)

theorem exists_matMap {F : K.Map ι κ} (b : F.act (ball 0) ≲ ball 0) (o : (On Sᶜ).HasMap F) : ∃ t, (∀ i, IsOff S (t i)) ∧ matMap t = F := by
  classical
  choose t e using fun i => exists_column (f := F.comp (column (Pi.single i 1))) (by rw [act_comp]; exact (act_mono _ (single_mem_cols i)).trans_within b)
  refine ⟨t, fun i k => ?_, Lin.Map.ext fun x => ?_⟩
  · rw [Bop.On, ← pull_column, e]
    exact Class.HasMap.comp (.ofMat _) (o.comp (on_column fun j => by by_cases e : j = i <;> simp [e]))
  have : x = ∑ i, column (Pi.single i (1 : Bop K)) fun _ => x i := by
    ext j; rw [Finset.sum_apply, Finset.sum_eq_single j] <;> simp +contextual [Ne.symm]
  conv_rhs => rw [this, map_sum]
  simp [matMap, e, -column_apply]

omit [Datum] in
theorem exists_proj_off (c : S.Countable) {X : K.Sub ι} (o : On Sᶜ X) : ∃ e : K.Map ι ι, (On Sᶜ).HasMap e ∧ e.comp e = e ∧ e.act (ball 0) = lat X := by
  obtain ⟨e, m, f, k⟩ := exists_proj_act (ball 0) X
  obtain ⟨g, x, o⟩ := Maass.exists_perm_off c o e.graph
  have i : e.comp e = e := Lin.Map.ext fun x => f _ (m x)
  exact ⟨(perm g).onMap e, by simpa [Class.HasMap] using o, by simpa using congr((perm g).onMap $i), by simpa [move_act, x, lat, inf_comm] using congr(move g $k)⟩

theorem exists_matMap_off (c : S.Countable) (o : Lies Sᶜ Y) (b : Y ≲ ball 0) : ∃ t : ι → ι → Bop K, (∀ i, IsOff S (t i)) ∧ (matMap t).act (ball 0) = Y := by
  obtain ⟨⟨a, -, h, p⟩, e, q, -, k⟩ := And.intro (exists_act_lat_off c o) (exists_proj_off c (Lies.span o))
  rw [← k, ← act_comp] at h
  obtain ⟨t, o, e⟩ := exists_matMap (h.le.trans_within b) (Class.HasMap.comp p q)
  exact ⟨t, o, e ▸ h⟩

theorem exists_matMap_act (b : Y ≲ ball 0) : ∃ t : ι → ι → Bop K, (matMap t).act (ball 0) = Y :=
  (exists_matMap_off Set.countable_empty (by simp) b).imp fun _ h => h.2

theorem comap_cols (t : κ → ι → Bop K) (Y) : (cols Y).comap (colMap t) = cols ((matMap t).submodulePreimage Y) := by
  ext v; rw [Submodule.mem_comap, mem_cols, mem_cols, column_colMap, act_comp, act_le_iff]

theorem map_cols (t : ι → κ → Bop K) (b : Y ≲ ball 0 := by within) : (cols Y).map (colMap t) = cols ((matMap t).act Y) := by
  refine le_antisymm (by rw [Submodule.map_le_iff_le_comap, comap_cols]; exact cols_mono (act_le_iff.1 le_rfl)) fun v m => ?_
  obtain ⟨u, rfl⟩ := exists_matMap_act b
  obtain ⟨c, i, e⟩ := exists_comp_of_act_le ((mem_cols.1 m).trans (act_comp ..).ge)
  obtain ⟨w, rfl⟩ := exists_column i.within
  exact ⟨colMap u w, mem_cols.2 (by rw [column_colMap, act_comp]; exact act_mono _ i), column_injective (by rw [column_colMap, column_colMap, ← e]; rfl)⟩

theorem span_eq_cols (t : ι → κ → Bop K) : .span _ (.range t) = cols ((matMap t).act (ball 0)) := (map_comb t).symm.trans (map_cols t)

theorem cols_le_cols (b : Y ≲ ball 0 := by within) : cols Y ≤ cols Z ↔ Y ≤ Z := by
  obtain ⟨t, rfl⟩ := exists_matMap_act b
  rw [← span_eq_cols, Submodule.span_le, Set.range_subset_iff, matMap_le]; rfl

theorem cols_fg (b : Y ≲ ball 0 := by within) : (cols Y).FG := by
  obtain ⟨t, rfl⟩ := exists_matMap_act b
  exact span_eq_cols t ▸ Submodule.fg_span (Set.finite_range t)

theorem exists_cols {A : Submodule (UnitBallSubring₆ K) (ι → Bop K)} (h : A.FG) : ∃ Y, Y ≲ ball 0 ∧ cols Y = A := by
  obtain ⟨n, t, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 h
  exact ⟨_, matMap_within t .rfl, (span_eq_cols t).symm⟩

theorem cols_sup (y : Y ≲ ball 0 := by within) (z : Z ≲ ball 0 := by within) : cols (Y ⊔ Z) = cols Y ⊔ cols Z := by
  obtain ⟨X, -, e⟩ := exists_cols ((cols_fg y).sup (cols_fg z))
  exact le_antisymm ((cols_mono (sup_le ((cols_le_cols y).1 (le_sup_left.trans e.ge)) ((cols_le_cols z).1 (le_sup_right.trans e.ge)))).trans e.le)
    (sup_le (cols_mono le_sup_left) (cols_mono le_sup_right))

theorem exists_proj_matrix (c : S.Countable) {X : K.Sub ι} (o : On Sᶜ X) :
    ∃ e : ι → ι → Bop K, (∀ j, IsOff S (e j)) ∧ (∀ j k, ‖e j k‖ ≤ 1) ∧ (∀ j, (column (e j)).range ≤ X) ∧ ∀ v, (column v).range ≤ X → colMap e v = v := by
  obtain ⟨f, p, i, l⟩ := exists_proj_off c o
  obtain ⟨e, o, rfl⟩ := exists_matMap (l.le.trans_within (lat_within_ball ..)) p
  refine ⟨e, o, fun j => mem_cols_zero.1 (matMap_le.1 (l.le.trans inf_le_right) j), fun j => mem_cols_sub.1 (matMap_le.1 (l.le.trans inf_le_left) j),
    fun v h => column_injective ?_⟩
  obtain ⟨g, k⟩ := exists_comp_of_range_le (g := matMap e) (h.trans (by simpa using congr(span $l).ge))
  rw [column_colMap, ← k]; exact congr(($i).comp g)

end SteinbergRankThree.Bundles

import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Cell
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Mass
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.Main

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam MeasureTheory
open scoped NNReal Pointwise

section
variable {K : Lin} [Tensor K] [ValuedField K] {M ι : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] (A : Submodule (Bop K)ᵐᵒᵖ M)

theorem dim_quot_tower {B C : Submodule (Bop K)ᵐᵒᵖ M} (h : B ≤ C) : dim (A.map C.mkQ) + dim ((A ⊓ C).map B.mkQ) = dim (A.map B.mkQ) := by
  rw [← dim_map_add (Submodule.factor h) (A.map B.mkQ), ← Submodule.map_comp, Submodule.map_inf_eq_map_inf_comap, ← LinearMap.ker_comp,
    Submodule.factor_comp_mk, Submodule.ker_mkQ]

theorem dim_quot_iInf_le_sum [Fintype ι] (B : ι → Submodule (Bop K)ᵐᵒᵖ M) : dim (A.map (⨅ j, B j).mkQ) ≤ ∑ j, dim (A.map (B j).mkQ) :=
  (dim_map_le_dim_map (g := .pi fun j => (B j).mkQ) (by simp [funext_iff])).trans <|
    (dim_mono (Submodule.map_le_iff_le_comap.2 fun x m j _ => ⟨x, m, rfl⟩)).trans (dim_pi fun j => A.map (B j).mkQ).le

end

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Cuts K AffineLeaf AffineTransversal} {Z Z' : Set G} {z : Hs} {η η' : ℝ}
  {A A' : Addr → ℝ}

structure IsRough (A : Addr → ℝ) : Prop where
  measurable : Measurable A
  le : ∃ c, ∀ u, A u ≤ c
  compact : ∃ C, IsCompact C ∧ ∀ u ∉ C, A u ≤ 0

theorem _root_.SteinbergRankThree.Coordinates.IsThickness.isRough (h : IsThickness A) : IsRough A :=
  ⟨h.continuous.measurable, h.exists_le.imp fun _ => And.right, h.compact⟩

theorem IsRough.of_le (h : IsRough A') (a : Measurable A) (k : ∀ u, A u ≤ max (A' u) 0) : IsRough A :=
  ⟨a, h.le.elim fun c l => ⟨max c 0, fun u => by grw [k, l]⟩, h.compact.imp fun _ ⟨c, l⟩ => ⟨c, fun u n => (k u).trans (max_le (l u n) le_rfl)⟩⟩

theorem IsRough.integrable_cube (h : IsRough A) : Integrable fun u => max (A u) 0 ^ 3 / 6 := by
  obtain ⟨a, ⟨c, l⟩, C, k, o⟩ := h
  refine (Measure.integrableOn_of_bounded (M := max c 0 ^ 3 / 6) k.measure_ne_top (Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun u => ?_)).integrable_of_forall_notMem_eq_zero fun u n => by simp [o u n]
  rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact l u

theorem cellUnit_nonneg : 0 ≤ cellUnit L Z η := by have := L.unit_pos; have := density_pos; unfold cellUnit; positivity

def leafRank (Z : Set G) (η : ℝ) (A : Addr → ℝ) (x : AffineTransversal) : ℝ := Z.indicator (fun _ => η ^ 2 / 2) x.1 * (max (A (-x.2)) 0 ^ 3 / 6)

theorem leafRank_nonneg (x) : 0 ≤ leafRank Z η A x := mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _) (by positivity)

theorem leafRank_le (l : Z ⊆ Z') (p : 0 ≤ η) (e : η ≤ η') (k : ∀ u, A u ≤ max (A' u) 0) (x) : leafRank Z η A x ≤ leafRank Z' η' A' x := by
  by_cases h : x.1 ∈ Z
  · simp only [leafRank, Set.indicator_of_mem h, Set.indicator_of_mem (l h)]; gcongr ?_ ^ 2 / 2 * (?_ ^ 3 / 6); exact max_le (k _) le_sup_right
  · exact le_trans (by simp [leafRank, h]) (leafRank_nonneg x)

theorem integral_leafRank (m : MeasurableSet Z) : L.unit * ∫ x, leafRank Z η A x = cellUnit L Z η * mass A := by
  have := density_pos
  rw [show ∫ x, leafRank Z η A x = _ from integral_prod_mul _ fun u => max (A (-u)) 0 ^ 3 / 6, integral_indicator_const _ m,
    integral_neg_eq_self fun u => max (A u) 0 ^ 3 / 6, cellUnit, mass, smul_eq_mul]
  field_simp

theorem integrable_leafRank (m : MeasurableSet Z) (f : volume Z ≠ ⊤) (a : IsRough A) (η) : Integrable (leafRank Z η A) :=
  ((integrableOn_const (C := η ^ 2 / 2) f).integrable_indicator m).mul_prod a.integrable_cube.comp_neg

instance (L : Cuts K AffineLeaf AffineTransversal) : IsFiniteMeasure (volume.restrict L.window) :=
  isFiniteMeasure_restrict.2 (measure_ne_top_of_subset subset_closure L.bounded.measure_ne_top)

theorem dim_quot_step (m : MeasurableSet Z) (p : 0 ≤ η) (a : Measurable A) {F : Finset ℝ} (q : ∀ r ∈ F, 0 ≤ r) (h : ∀ u, A u ∈ F) :
    dim (Submodule.map (cell L Z z η A).mkQ ⊤) = .ofReal (L.unit * ∫ x in L.window, leafRank Z η A x) := by
  have k := measurableSet_layer m a
  have e : LinearMap.range (∑ r ∈ F, box L (Z ×ˢ {u | A (-u) = r}) z η r) = ⨆ r : F, LinearMap.range (box L (Z ×ˢ {u | A (-u) = r}) z η r) := by
    refine le_antisymm ?_ (iSup_le fun r => ?_) <;> rintro _ ⟨s, rfl⟩
    · rw [LinearMap.sum_apply]; exact sum_mem fun r i => Submodule.mem_iSup_of_mem ⟨r, i⟩ ⟨s, rfl⟩
    refine ⟨L.only (Z ×ˢ {u | A (-u) = r}) s, ?_⟩
    simp only [LinearMap.sum_apply, box_only (k _) (k _)]
    rw [Finset.sum_eq_single_of_mem _ r.2 fun _ _ n => by rw [layer_inter_layer n]; simp [box], Set.inter_self]
  have i (x) : leafRank Z η A x = ∑ r : F, (Z ×ˢ {u | A (-u) = r}).indicator (fun _ => η ^ 2 / 2 * (r.1 ^ 3 / 6)) x := by
    rw [Fintype.sum_eq_single ⟨_, h (-x.2)⟩ fun r n => Set.indicator_of_notMem (fun i => n (Subtype.ext i.2.symm)) _]
    by_cases i : x.1 ∈ Z <;> simp [leafRank, i, q _ (h _)]
  rw [cell_eq_ker m a fun u _ => h u, dim_map_ker, Submodule.map_top, e]
  refine (L.dim_iSup_range (fun r : F => k r) (fun _ _ n => Set.disjoint_iff_inter_eq_empty.2 (layer_inter_layer (Subtype.val_injective.ne n)))
    fun r => isProjection_boxPoly p (q _ r.2) z).trans (congrArg _ ?_)
  rw [funext i, integral_finsetSum _ fun _ _ => (integrable_const _).indicator (k _), Finset.mul_sum]
  simp only [integral_indicator_const _ (k _), measureReal_restrict_apply (k _), smul_eq_mul, mul_assoc]

theorem dim_quot_cell_eq (m : MeasurableSet Z) (p : 0 ≤ η) (a : IsRough A) :
    dim (Submodule.map (cell L Z z η A).mkQ ⊤) = .ofReal (L.unit * ∫ x in L.window, leafRank Z η A x) := by
  obtain ⟨a, ⟨c, l⟩, -⟩ := a
  let B (k n : ℕ) (u) : ℝ := (⌊max (A u) 0 * n⌋₊ + k) / n
  have b (k n) : Measurable (B k n) := by fun_prop
  have lo (n u) : B 0 n u ≤ max (A u) 0 := div_le_of_le_mul₀ n.cast_nonneg le_sup_right (by simpa using Nat.floor_le (by positivity))
  have t (k) : Tendsto (fun n => dim (Submodule.map (cell L Z z η (B k n)).mkQ ⊤)) atTop (𝓝 (.ofReal (L.unit * ∫ x in L.window, leafRank Z η A x))) := by
    refine Tendsto.congr (fun n => (dim_quot_step m p (b k n) (F := (Finset.Iic ⌊max c 0 * n⌋₊).image fun j : ℕ => (j + k : ℝ) / n)
      (Finset.forall_mem_image.2 fun _ _ => by positivity) fun u => Finset.mem_image_of_mem _ (Finset.mem_Iic.2 (by grw [l]))).symm) <|
      ENNReal.tendsto_ofReal <| .const_mul _ <| tendsto_integral_of_dominated_convergence (fun _ => η ^ 2 / 2 * (max (max c 0 + k) 0 ^ 3 / 6))
        (fun n => (((measurable_const.indicator m).comp measurable_fst).mul (by fun_prop)).aestronglyMeasurable) (integrable_const _)
        (fun n => .of_forall fun x => ?_) (.of_forall fun x => .const_mul _ (.div_const (.pow ?_ _) _))
    · rw [Real.norm_of_nonneg (leafRank_nonneg x)]
      refine (leafRank_le (A' := fun _ => max c 0 + k) Z.subset_univ p le_rfl (fun u => le_sup_of_le_left ?_) x).trans (by simp [leafRank])
      exact (add_div ..).trans_le (add_le_add (by simpa [B] using (lo n u).trans (max_le_max_right 0 (l u)))
        (mul_le_of_le_one_right k.cast_nonneg n.cast_inv_le_one))
    · simpa [B, add_div] using (((tendsto_nat_floor_mul_div_atTop (le_max_right (A (-x.2)) 0)).comp tendsto_natCast_atTop_atTop).add
        (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))).max (tendsto_const_nhds (x := (0 : ℝ)))
  refine le_antisymm (ge_of_tendsto (t 1) ((eventually_gt_atTop 0).mono fun n q => dim_quot_anti _ (cell_anti m m a (b ..) le_rfl le_rfl fun u => ?_)))
    (le_of_tendsto' (t 0) fun n => dim_quot_anti _ (cell_anti m m (b ..) a le_rfl le_rfl (lo n)))
  exact le_sup_of_le_left ((le_max_left _ 0).trans ((le_div_iff₀ (Nat.cast_pos.2 q)).2 (by simpa using (Nat.lt_floor_add_one _).le)))

theorem dim_quot_cell (m : MeasurableSet Z) (p : 0 ≤ η) (a : IsRough A) (w : Z ×ˢ {u | 0 < A (-u)} ⊆ L.window) :
    dim (Submodule.map (cell L Z z η A).mkQ ⊤) = .ofReal (cellUnit L Z η * mass A) := by
  rw [dim_quot_cell_eq m p a, setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => ?_, integral_leafRank m]
  obtain h | h := not_and_or.1 (mt (@w x) n); exacts [by simp [leafRank, h], by simp [leafRank, (not_lt.1 h : A (-x.2) ≤ 0)]]

theorem dim_cell_quot_le (m : MeasurableSet Z) (m' : MeasurableSet Z') (f : volume Z' ≠ ⊤) (a : Measurable A) (a' : IsRough A') (l : Z ⊆ Z') (p : 0 ≤ η)
    (e : η ≤ η') (k : ∀ u, A u ≤ max (A' u) 0) :
    dim ((cell L Z z η A).map (cell L Z' z η' A').mkQ) ≤ .ofReal (cellUnit L Z' η' * mass A' - cellUnit L Z η * mass A) := by
  replace a := a'.of_le a k
  have ⟨u, v⟩ := And.intro (integrable_leafRank m (measure_ne_top_of_subset l f) a η) (integrable_leafRank m' f a' η')
  have := dim_quot_tower ⊤ (cell_anti (L := L) (z := z) m m' a.1 a'.1 l e k)
  rw [top_inf_eq, dim_quot_cell_eq m p a, dim_quot_cell_eq m' (p.trans e) a', add_comm] at this
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top this, ← ENNReal.ofReal_sub _ (mul_nonneg L.unit_pos.le (integral_nonneg leafRank_nonneg)),
    ← integral_leafRank m, ← integral_leafRank m', ← mul_sub, ← mul_sub, ← integral_sub v u, ← integral_sub v.restrict u.restrict]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (v.sub u) (.of_forall fun x => sub_nonneg.2 (leafRank_le l p e k x))) L.unit_pos.le)

theorem cellUnit_mul_mass_le (m : MeasurableSet Z) (m' : MeasurableSet Z') (f : volume Z' ≠ ⊤) (a' : IsRough A') (l : Z ⊆ Z') (p : 0 ≤ η) (e : η ≤ η')
    (k : ∀ u, A u ≤ max (A' u) 0) : cellUnit L Z η * mass A ≤ cellUnit L Z' η' * mass A' := by
  rw [← integral_leafRank m, ← integral_leafRank m']
  exact mul_le_mul_of_nonneg_left
    (integral_mono_of_nonneg (.of_forall leafRank_nonneg) (integrable_leafRank m' f a' η') (.of_forall (leafRank_le l p e k))) L.unit_pos.le

theorem dim_quot_cell_le (m : MeasurableSet Z) (f : volume Z ≠ ⊤) (a : IsRough A) (𝒯 : L.Sub) :
    dim (𝒯.map (cell L Z z η A).mkQ) ≤ .ofReal (cellUnit L Z η * mass A) := by
  obtain p | p := le_total η 0
  · exact le_of_eq_of_le (Almost.of_le (by simp [cell_of_nonpos p])) zero_le
  grw [dim_mono (Submodule.map_mono le_top), dim_quot_cell_eq m p a, ← integral_leafRank m]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_leafRank m f a η) (.of_forall leafRank_nonneg)) L.unit_pos.le)

theorem dim_quot_cell_ne_top (m : MeasurableSet Z) (a : IsRough A) (𝒯 : L.Sub) : dim (𝒯.map (cell L Z z η A).mkQ) ≠ ⊤ :=
  dim_ne_top_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((dim_quot_anti _ (cell_anti m m a.1 a.1 le_rfl (le_abs_self η) (by simp))).trans_eq
    (dim_quot_cell_eq m (abs_nonneg η) a))) (Submodule.map_mono le_top)

variable {J : Type} {A A' : J → Addr → ℝ} {𝒯 𝒯' : L.Sub} {Y : J → K.Sub Unit}

theorem dim_conditions_ne_top [Finite J] (m : MeasurableSet Z) (a : ∀ j, IsRough (A j)) (𝒯 : L.Sub) (Y : J → K.Sub Unit) :
    dim (𝒯.map (⨅ j, cell L Z z η (A j) ⊔ valued L (Y j)).mkQ) ≠ ⊤ :=
  have := Fintype.ofFinite J
  ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun j _ => ne_top_of_le_ne_top (dim_quot_cell_ne_top m (a j) 𝒯) (dim_quot_anti _ le_sup_left))
    (dim_quot_iInf_le_sum ..)

theorem conditions_mono [Finite J] (m : MeasurableSet Z) (m' : MeasurableSet Z') (a : ∀ j, Measurable (A j)) (a' : ∀ j, IsRough (A' j)) (l : Z ⊆ Z')
    (e : η ≤ η') (k : ∀ j u, A j u ≤ max (A' j u) 0) (t : 𝒯 ≤ 𝒯') : conditions L Z z η 𝒯 A Y ≤ conditions L Z' z η' 𝒯' A' Y :=
  ENNReal.toReal_mono (dim_conditions_ne_top m' a' _ _) <| (dim_mono (Submodule.map_mono t)).trans <| dim_quot_anti _ <|
    iInf_mono fun j => sup_le_sup_right (cell_anti m m' (a j) (a' j).1 l e (k j)) _

theorem conditions_le_add [Fintype J] (m : MeasurableSet Z) (m' : MeasurableSet Z') (f : volume Z' ≠ ⊤) (a : ∀ j, Measurable (A j))
    (a' : ∀ j, IsRough (A' j)) (l : Z ⊆ Z') (p : 0 ≤ η) (e : η ≤ η') (k : ∀ j u, A j u ≤ max (A' j u) 0) :
    conditions L Z' z η' 𝒯 A' Y ≤ conditions L Z z η 𝒯 A Y + ∑ j, (cellUnit L Z' η' * mass (A' j) - cellUnit L Z η * mass (A j)) := by
  have n (j) := sub_nonneg.2 (cellUnit_mul_mass_le (L := L) m m' f (a' j) l p e (k j))
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (realModuleDim_nonneg₂ _) (Fintype.sum_nonneg n)) ?_
  rw [conditions, ENNReal.ofReal_add (realModuleDim_nonneg₂ _) (Fintype.sum_nonneg n), ENNReal.ofReal_sum_of_nonneg fun j _ => n j,
    ofReal_realModuleDim (dim_conditions_ne_top m (fun j => (a' j).of_le (a j) (k j)) _ _),
    ← dim_quot_tower _ (iInf_mono fun j => sup_le_sup_right (cell_anti m m' (a j) (a' j).1 l e (k j)) (valued L (Y j)))]
  refine add_le_add le_rfl ((dim_quot_iInf_le_sum ..).trans (Finset.sum_le_sum fun j _ =>
    le_trans (dim_mono ?_) ((dim_quot_anti _ le_sup_left).trans (dim_cell_quot_le m m' f (a j) (a' j) l p e (k j)))))
  rw [LinearMap.map_le_map_iff, Submodule.ker_mkQ]
  exact inf_le_of_right_le (iInf_le_of_le j (sup_le_sup_left le_sup_right _))

end SteinbergRankThree.Coordinates.Theta

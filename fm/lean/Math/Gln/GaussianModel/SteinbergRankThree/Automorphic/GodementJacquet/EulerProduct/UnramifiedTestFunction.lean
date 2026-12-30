import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.EulerProduct.Defs
import Gln.GaussianModel.Foundations.Ideles.Main

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Euler

open NumberField GaussianFoundations.Ideles Filter Topology ComplexConjugate
open Statement (Eigenform Splitting)

def compact (K : Type) [NormedField K] [IsUltrametricDist K] : Subgroup (GL (Fin 3) K) := (whole K).toSubmonoid.units

theorem mem_compact {K : Type} [NormedField K] [IsUltrametricDist K] {k} : k ∈ compact K ↔ k.1 ∈ whole K ∧ ‖k.1.det‖ = 1 :=
  (Submonoid.mem_units_iff ..).trans (and_congr_right inv_mem_whole)

variable [Datum] {v : Place E} (f : Eigenform E D) (χ : Global)

theorem maximal_eq (v : Place E) : Statement.maximal v = compact _ := by
  rw [← (compact _).closure_eq, Statement.maximal]
  congr 1; ext k
  simp only [← Valued.toNormedField.norm_le_one_iff, forall_and]; rfl

theorem unit_eq (a) : (Local.prime v).unit a = atFin v a := by
  refine Units.ext (Adele.ext (z := 1 + adeleAt v (a.1 - 1)) (by rw [arch_atFin]; simp) fun w => ?_)
  obtain rfl | n := eq_or_ne w v
  · rw [ev_atFin]; simp
  · rw [ev_atFin_ne n]; simp [ev_adeleAt_ne n]

theorem comp_eq (a) : (Local.prime v).comp χ a = χ (atFin v a) := by rw [Local.comp_apply, unit_eq]

theorem inorm_atFin (a) : inorm (atFin v a) = ‖a.1‖ := by
  rw [inorm_eq, arch_atFin, map_one, one_mul, finprod_eq_single _ v fun w n => by rw [ev_atFin_ne n, norm_one], ev_atFin]

theorem exists_modulus : ∃ N : ℕ, N ≠ 0 ∧ ∀ v u, ‖u.1‖ = 1 → ‖u.1 - 1‖ ≤ ‖(N : v.adicCompletion E)‖ → (Local.prime v).comp χ u = 1 := by
  refine (Facts.exists_U_le_ker χ).imp fun N h => ⟨h.1, fun v u a b => ?_⟩
  refine (comp_eq χ u).trans (h.2 _ ⟨atFin v u, mem_level.2 ⟨arch_atFin _, fun w => ?_⟩, rfl⟩)
  obtain rfl | n := eq_or_ne w v
  · rw [ev_atFin]; exact ⟨a, b⟩
  · rw [ev_atFin_ne n]; simp

variable {χ} in
theorem depth_le_iff {n} : depth v ((Local.prime v).comp χ) ≤ n ↔
    ∀ u, ‖u.1‖ = 1 → ‖u.1 - 1‖ ≤ (pnorm v : ℝ)⁻¹ ^ n → (Local.prime v).comp χ u = 1 := by
  refine ⟨fun l u a b => ?_, fun h => Nat.sInf_le h⟩
  obtain ⟨N, z, h⟩ := exists_modulus χ
  obtain ⟨k, p⟩ := exists_pow_lt v (ε := ‖(N : v.adicCompletion E)‖) (by simpa using z)
  exact Nat.sInf_mem (s := {n | ∀ u, ‖u.1‖ = 1 → ‖u.1 - 1‖ ≤ (pnorm v : ℝ)⁻¹ ^ n → (Local.prime v).comp χ u = 1})
    ⟨k, fun u a b => h v u a (b.trans p.le)⟩ u a (b.trans (pow_le_pow_of_le_one (by simp) (Nat.cast_inv_le_one _) l))

variable {χ} in
theorem depth_eq_zero : depth v ((Local.prime v).comp χ) = 0 ↔ ∀ u, ‖u.1‖ = 1 → (Local.prime v).comp χ u = 1 :=
  Nat.le_zero.symm.trans (depth_le_iff.trans (forall₂_congr fun u a => imp_iff_right ((norm_sub_le_max _ _).trans (by simp [a]))))

theorem eventually_depth : ∀ᶠ v in cofinite, depth v ((Local.prime v).comp χ) = 0 :=
  have ⟨_, z, h⟩ := exists_modulus χ
  (eventually_norm_nat E z).mono fun v e => Nat.le_zero.1 (depth_le_iff.2 fun u a b => h v u a (e ▸ b))

open Classical in
def ramified : Finset (Place E) := (eventually_cofinite.1 (eventually_depth χ)).toFinset \ f.S

variable {f χ}

theorem mem_ramified : v ∈ ramified f χ ↔ depth v ((Local.prime v).comp χ) ≠ 0 ∧ v ∉ f.S := by simp [ramified]

section
variable {θ : Char (v.adicCompletion E)} {a b : v.adicCompletion E}

theorem norm_dirichlet_le : ‖dirichlet v θ a‖ ≤ 1 := by unfold dirichlet; split_ifs <;> simp
@[simp] theorem dirichlet_one : dirichlet v θ 1 = 1 := by simp [dirichlet]
theorem dirichlet_eq_zero (r : depth v θ ≠ 0) (n : ‖a‖ ≠ 1) : dirichlet v θ a = 0 := by simp [dirichlet, r, n]

theorem dirichlet_unit {u} (e : ‖Units.val u‖ = 1) : dirichlet v ((Local.prime v).comp χ) u.1 = (Local.prime v).comp χ u := by
  unfold dirichlet; split_ifs with z
  · rw [depth_eq_zero.1 z u e]; rfl
  · simp

theorem dirichlet_mul (p : ‖a‖ ≤ 1) (q : ‖b‖ ≤ 1) : dirichlet v θ (a * b) = dirichlet v θ a * dirichlet v θ b := by
  by_cases z : depth v θ = 0
  · simp [dirichlet, z]
  obtain p | p := p.eq_or_lt
  · by_cases q : ‖b‖ = 1 <;> simp [dirichlet, z, p, q]
  · simp [dirichlet, z, p.ne, ((mul_le_of_le_one_right (norm_nonneg a) q).trans_lt p).ne]

theorem dirichlet_congr (l : ‖a - b‖ ≤ (pnorm v : ℝ)⁻¹ ^ depth v ((Local.prime v).comp χ)) :
    dirichlet v ((Local.prime v).comp χ) a = dirichlet v ((Local.prime v).comp χ) b := by
  by_cases z : depth v ((Local.prime v).comp χ) = 0
  · simp [dirichlet, z]
  have s := l.trans_lt (pow_lt_one₀ (by simp) (inv_lt_one_of_one_lt₀ (one_lt_pnorm' v)) z)
  have k {a b : v.adicCompletion E} (s : ‖a - b‖ < 1) (e : ‖b‖ = 1) : ‖a‖ = 1 := by
    rw [← sub_add_cancel a b, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (e ▸ s.ne), e, max_eq_right s.le]
  by_cases e : ‖b‖ = 1
  · lift b to (v.adicCompletion E)ˣ using Ne.isUnit fun z => by simp [z] at e
    have d := k s e
    lift a to (v.adicCompletion E)ˣ using Ne.isUnit fun z => by simp [z] at d
    have := depth_le_iff.1 le_rfl (a / b) (by simp [d, e]) (by rwa [Units.val_div_eq_div_val, div_sub_one b.ne_zero, norm_div, e, div_one])
    rw [map_div, div_eq_one] at this
    rw [dirichlet_unit d, dirichlet_unit e, this]
  · rw [dirichlet_eq_zero z e, dirichlet_eq_zero z (mt (k (by rwa [norm_sub_rev])) e)]

theorem isLocallyConstant_dirichlet : IsLocallyConstant (dirichlet v ((Local.prime v).comp χ)) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun b =>
    mem_of_superset (Metric.closedBall_mem_nhds b (pow_pos (inv_pos.2 (pnorm_pos v)) _)) fun _ m => dirichlet_congr (mem_closedBall_iff_norm.1 m)

end

variable {x y : AdelicAlgebra}

theorem outside_eq_zero (h : x ∉ order f) : outside f χ x = 0 := Set.indicator_of_notMem h _

theorem outside_eq (h : x ∈ order f) : outside f χ x = ∏ v ∈ ramified f χ, dirichlet v ((Local.prime v).comp χ) (ev v (reducedNorm₂ x)) :=
  (Set.indicator_of_mem h _).trans <| finprod_cond_eq_prod_of_cond_iff _ fun n => by
    rw [mem_ramified, and_iff_right fun z => n (ite_eq_left z)]

@[simp] theorem outside_one : outside f χ 1 = 1 := by simp [outside_eq (one_mem _)]

theorem outside_mul (a : x ∈ order f) (b : y ∈ order f) : outside f χ (x * y) = outside f χ x * outside f χ y := by
  simp only [outside_eq a, outside_eq b, outside_eq (mul_mem a b), ← Finset.prod_mul_distrib, map_mul]
  refine Finset.prod_congr rfl fun v m => ?_
  have k {x} (a : x ∈ order f) := norm_det_le (mem_order.1 a v (mem_ramified.1 m).2)
  simp only [det_mat] at k
  exact dirichlet_mul (k a) (k b)

theorem outside_mul_core {k} (h : k ∈ core f) (x) : outside f χ (x * k) = outside f χ x * outside f χ k := by
  by_cases a : x ∈ order f
  · exact outside_mul a h.1
  · rw [outside_eq_zero a, outside_eq_zero fun m => a (by simpa using (order f).mul_mem m (y := k⁻¹.1) h.2), zero_mul]

theorem outside_core_mul {k} (h : k ∈ core f) (x) : outside f χ (k * x) = outside f χ k * outside f χ x := by
  by_cases a : x ∈ order f
  · exact outside_mul h.1 a
  · rw [outside_eq_zero a, outside_eq_zero fun m => a (by simpa using (order f).mul_mem (x := k⁻¹.1) h.2 m), mul_zero]

theorem norm_outside_le : ‖outside f χ x‖ ≤ 1 := by
  by_cases a : x ∈ order f
  · rw [outside_eq a, norm_prod]; exact Finset.prod_le_one₀ (by simp) fun _ _ => norm_dirichlet_le
  · simp [outside_eq_zero a]

variable (f χ)

theorem isLocallyConstant_outside : IsLocallyConstant (outside f χ) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  by_cases a : x ∈ order f
  · filter_upwards [(isOpen_order f).mem_nhds a, (ramified f χ).eventually_all.2 fun v _ =>
      ((isLocallyConstant_dirichlet (χ := χ)).comp_continuous ((continuous_ev v).comp continuous_reducedNorm₂)).eventually_eq x] with y b e
    rw [outside_eq a, outside_eq b]; exact Finset.prod_congr rfl e
  · filter_upwards [(isClopen_order f).1.compl_mem_nhds a] with y b
    rw [outside_eq_zero a, outside_eq_zero b]

@[fun_prop] theorem continuous_outside : Continuous (outside f χ) := (isLocallyConstant_outside f χ).continuous

end SteinbergRankThree.Analysis.Standard.Euler

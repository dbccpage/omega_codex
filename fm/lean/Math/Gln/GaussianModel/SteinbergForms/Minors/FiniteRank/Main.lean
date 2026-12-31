import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.CompactQuotient
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
namespace SteinbergForms.Minors
open MeasureTheory Filter Topology Set Function
open scoped Pointwise BoundedContinuousFunction

variable [Datum] {f f' : G → ℝ} {ψ e e' : LeafGroup → ℝ}

theorem mem_finiteRank (K : LeafGroup × LeafGroup →ᵇ ℝ) (V : Submodule ℝ (G → ℝ)) [FiniteDimensional ℝ V] (h : ∀ y, (fun x => K (G.toGc x, y)) ∈ V) : ⇑K ∈ finiteRank := by
  generalize d : Module.finrank ℝ V = k
  induction k using Nat.strong_induction_on generalizing K V with | _ k ih => ?_
  by_cases! z : ∀ x y, K (G.toGc x, y) = 0
  · exact (funext (Prod.forall.2 (G.toGc_surjective.forall.2 z)) : ⇑K = 0) ▸ zero_mem _
  obtain ⟨x, y, z⟩ := z
  let a := K.compContinuous ⟨(·, y), by fun_prop⟩
  let b := (K (G.toGc x, y))⁻¹ • K.compContinuous ⟨(G.toGc x, ·), by fun_prop⟩
  have := ih _ (d ▸ Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun l => z (l (h y)))) (K - a.compContinuous .fst * b.compContinuous .snd)
    (V ⊓ (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) x).ker) (fun u => ⟨by simpa [a, mul_comm _ (b u)] using! sub_mem (h u) (V.smul_mem (b u) (h y)), by simp [a, b, z]⟩) rfl
  exact (Submodule.sub_mem_iff_left _ (Submodule.subset_span (mem_range_self (a, b)))).1 this

def smear (f : G → ℝ) (ψ : LeafGroup → ℝ) (u : LeafGroup) : ℝ := ∫ g, f g * ψ (u * G.toGc g)

theorem integrable_smear (a : Integrable f) (ψ : LeafGroup →ᵇ ℝ) (u) : Integrable fun g => f g * ψ (u * G.toGc g) :=
  a.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => ψ.norm_coe_le_norm _)

theorem smear_sub (a : Integrable f) (b : Integrable f') (ψ : LeafGroup →ᵇ ℝ) (u) : smear f ψ u - smear f' ψ u = smear (f - f') ψ u := by
  simp only [smear, ← integral_sub (integrable_smear a ψ u) (integrable_smear b ψ u), Pi.sub_apply, sub_mul]

theorem abs_smear_le (a : Integrable f) {C} (l : ∀ u, |ψ u| ≤ C) (u) : |smear f ψ u| ≤ (∫ g, |f g|) * C :=
  (norm_integral_le_of_norm_le (f := fun g => f g * ψ (u * G.toGc g)) (a.abs.mul_const C) (.of_forall fun _ => norm_mul_le_of_le le_rfl (l _))).trans_eq (integral_mul_const ..)

theorem integral_smear_le (a : Integrable f) (b : Integrable ψ) (c : ℝ) : Integrable (smear f ψ) ∧
    ∫ u, |smear f ψ u - (∫ g, f g) * (c * ψ u)| ≤ ∫ g, |f g| * ∫ u, |ψ (u * G.toGc g) - c * ψ u| := by
  have i : Integrable (fun p : G × LeafGroup => f p.1 * ψ (p.2 * G.toGc p.1)) (volume.prod volume) := ((MeasurePreserving.id volume).skew_product
    (g := fun g u => u * G.toGc g) (Continuous.measurable (by fun_prop)) (.of_forall fun _ => map_mul_right_eq_self volume _)).integrable_comp_of_integrable (a.mul_prod b)
  have j := (i.sub' (a.mul_prod (b.const_mul c))).abs
  refine ⟨i.integral_prod_right, (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) j.integral_prod_right (i.prod_left_ae.mono fun u h => ?_)).trans_eq ?_⟩
  · beta_reduce; rw [← integral_mul_const, smear, ← integral_sub h (a.mul_const _)]; exact abs_integral_le_integral_abs
  · rw [← integral_prod_symm _ j, integral_prod _ j]; simp only [← mul_sub, abs_mul, integral_const_mul]

section
variable (cont : Continuous ψ) (compact : HasCompactSupport ψ)
include cont compact

theorem integral_smear_sub (a : Integrable f) (b : Integrable f') : ∫ u, |smear f ψ u - smear f' ψ u| ≤ (∫ g, |f g - f' g|) * ∫ u, |ψ u| := by
  simpa [show ∀ u, smear f ψ u - smear f' ψ u = smear _ ψ u from smear_sub a b (ofCompactSupport ψ cont compact), integral_mul_right_eq_self (|ψ ·|),
    integral_mul_const] using (integral_smear_le (a.sub b) (cont.integrable_of_hasCompactSupport compact) 0).2

theorem isFinite_smear (int : Integrable f) (V : Submodule ℝ (G → ℝ)) [FiniteDimensional ℝ V]
    (mem : ∀ φ : G → ℝ, Continuous φ → IsLattice.Periodic deepToG φ → (fun x => ∫ g, f g * φ (x * g)) ∈ V) : IsFinite (smear f ψ) := by
  obtain ⟨⟨C, le⟩, N, bound⟩ := And.intro (cont.bounded_above_of_compact_support compact) (exists_kernel_le compact)
  replace bound := bound subset_closure le
  have ker := continuous_kernel cont compact
  choose a supp near c i using fun i : ℕ => int.exists_hasCompactSupport_integral_sub_le (ε := 1 / (i + 1)) (by positivity)
  replace near : Tendsto (fun i => ∫ g, |a i g - f g|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (by simpa only [abs_sub_comm, Real.norm_eq_abs] using near) tendsto_one_div_add_atTop_nhds_zero_nat
  have big (i) := compact.isCompact.mul ((supp i).image G.continuous_toGc).inv
  have sub (i g) : support (fun u => a i g * ψ (u * G.toGc g)) ⊆ tsupport ψ * (G.toGc '' tsupport (a i))⁻¹ := fun u z =>
    ⟨_, subset_closure (right_ne_zero_of_mul z), _, inv_mem_inv.2 ⟨g, subset_closure (left_ne_zero_of_mul z), rfl⟩, mul_inv_cancel_right ..⟩
  have all (i) : support (smear (a i) ψ) ⊆ _ := fun u z => (exists_ne_zero_of_integral_ne_zero z).elim fun g z => sub i g z
  refine ⟨(integral_smear_le int (cont.integrable_of_hasCompactSupport compact) 0).1, fun i => smear (a i) ψ, _,
    mem_finiteRank (.ofNormedAddCommGroup (fun g => smear f (kernel ψ · g.2) g.1) ?_ _ fun g => abs_smear_le int (bound · _) _) V fun y => ?_,
    fun j => ⟨?_, .of_support_subset_isCompact (big j) (all j)⟩,
    squeeze_zero (fun _ => by positivity) (fun j => integral_smear_sub cont compact (i j) int) (by simpa using near.mul_const _), ?_⟩
  · exact continuous_of_dominated (fun _ => int.1.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      (fun _ => .of_forall fun _ => norm_mul_le_of_le le_rfl (bound _ _)) (int.norm.mul_const _) (.of_forall fun _ => by fun_prop)
  · simpa [smear] using mem (fun x => kernel ψ (G.toGc x) y) (by fun_prop) fun γ x => by
      simpa [deepToG] using kernel_mul_left ψ ⟨_, γ, γ.2, rfl⟩ (G.toGc x) y
  · exact continuous_of_dominated (fun _ => (i j).1.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      (fun _ => .of_forall fun _ => norm_mul_le_of_le le_rfl (le _)) ((i j).norm.mul_const _) (.of_forall fun _ => by fun_prop)
  refine Metric.tendstoUniformly_iff.2 fun ε p => ((near.mul_const (N * C)).eventually_lt_const (u := ε) (by simpa)).mono fun j l ⟨x, y⟩ => ?_
  obtain ⟨s, terms⟩ := exists_terms (big j) (toFinite {x, y}).isCompact
  replace terms {φ} (h) : kernel φ x y = _ := finsum_eq_sum_of_support_subset _ (terms h x (by simp) y (by simp))
  have eq : kernel (smear (a j) ψ) x y = smear (a j) (kernel ψ · y) x := by
    rw [terms (all j)]
    refine (integral_finsetSum _ fun γ _ => integrable_smear (i j) (ofCompactSupport ψ cont compact) _).symm.trans
      (integral_congr_ae (.of_forall fun g => (terms (sub j g)).symm.trans (by simp only [kernel, mul_finsum, mul_assoc])))
  rw [dist_comm, eq]
  exact (congrArg abs (smear_sub (i j) int (.ofNormedAddCommGroup (kernel ψ · y) (by fun_prop) _ (bound · y)) x)).trans_lt
    ((abs_smear_le ((i j).sub int) (bound · y) x).trans_lt l)

end

theorem integral_abs_add_le (a : Integrable e) (b : Integrable e') : ∫ u, |e u + e' u| ≤ (∫ u, |e u|) + ∫ u, |e' u| :=
  (integral_mono (a.add b).abs (a.abs.add b.abs) fun _ => abs_add_le ..).trans_eq (integral_add a.abs b.abs)

theorem IsFinite.smul (h : IsFinite e) (c : ℝ) : IsFinite (c • e) :=
  let ⟨f, K, k, b, s, t⟩ := h.2
  ⟨h.1.smul c, (c • f ·), _, Submodule.smul_mem _ c k, fun i => ⟨(b i).1.const_smul c, (b i).2.comp_left (smul_zero c)⟩,
    by simpa [← mul_sub, integral_const_mul] using s.const_mul |c|, by
      simpa [kernel, ← mul_finsum] using! (uniformContinuous_const_smul c).comp_tendstoUniformly t⟩

theorem IsFinite.add (h : IsFinite e) (k : IsFinite e') : IsFinite (e + e') := by
  obtain ⟨⟨f, K, p, a, s, t⟩, f', K', q, b, u, v⟩ := And.intro h.2 k.2
  refine ⟨h.1.add k.1, f + f', _, add_mem p q, fun i => ⟨(a i).1.add (b i).1, (a i).2.add (b i).2⟩,
    squeeze_zero (fun _ => by positivity) (fun i => ?_) (zero_add (0 : ℝ) ▸ s.add u), ?_⟩
  · simpa [add_sub_add_comm] using integral_abs_add_le (((a i).1.integrable_of_hasCompactSupport (a i).2).sub h.1)
      (((b i).1.integrable_of_hasCompactSupport (b i).2).sub k.1)
  · convert t.add v using 3 with i g; exact finsum_add_distrib (finite_terms (a i).2 _ _) (finite_terms (b i).2 _ _)

theorem IsFinite.inv (h : IsFinite e) : IsFinite (e ·⁻¹) := by
  obtain ⟨f, K, k, b, s, t⟩ := h.2
  refine ⟨h.1.comp_inv, (f · ·⁻¹), K ∘ Prod.swap, (Submodule.span_le (p := finiteRank.comap (.funLeft ℝ ℝ Prod.swap))).2 ?_ k,
    fun i => ⟨(b i).1.comp continuous_inv, (b i).2.comp_homeomorph (.inv LeafGroup)⟩, s.congr fun i => (integral_inv_eq_self _ _).symm, ?_⟩
  · rintro _ ⟨w, rfl⟩; exact Submodule.subset_span ⟨w.swap, funext fun _ => mul_comm ..⟩
  · convert t.comp Prod.swap using 3 with i g; exact .trans (by simp [kernel, mul_assoc]) (finsum_comp_equiv (Equiv.inv lattice))

theorem exists_smear (cont : Continuous ψ) (compact : HasCompactSupport ψ) {N} (ne : N ≠ 0) {ε : ℝ} (p : 0 < ε) :
    ∃ (f : _) (c : ℝ), (∀ g, f g ≠ 0 → awayPart g ∈ NormOneGroup.level _ _ N) ∧ IsFinite (c • smear f ψ) ∧ ∫ u, |c * smear f ψ u - ψ u| ≤ ε := by
  have int := cont.integrable_of_hasCompactSupport (μ := volume) compact
  obtain ⟨C, c, mem⟩ := exists_compact_mem_nhds (1 : LeafGroup)
  have t := (continuousOn_integral_of_compact_support (μ := volume) (f := fun g u => |ψ (u * g) - ψ u|) (s := C) (compact.isCompact.mul c.inv) (by fun_prop)
    fun g u m z => by
      have k {g} (m : g ∈ C) : ψ (u * g) = 0 := image_eq_zero_of_notMem_tsupport fun s => z ⟨_, s, _, inv_mem_inv.2 m, mul_inv_cancel_right ..⟩
      simpa [k m] using k (mem_of_mem_nhds mem)).continuousAt mem
  obtain ⟨w, level, bump, pos, total, sub⟩ := exists_small_gauge
    ((t.tendsto.comp (G.continuous_toGc.tendsto' 1 1 (map_one _))).eventually_le_const (u := ε / 3) (by simpa)) ne
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (a := (∫ g, w.bump g) * (ε / 3)) (by positivity) (∫ u, |ψ u|)
  obtain ⟨f, V, i, within, close, _, mem⟩ := w.exists_space bump q
  have fin := isFinite_smear cont compact i V mem
  obtain ⟨j, a⟩ := integral_smear_le bump int 1
  replace a := a.trans (integral_mono_of_nonneg (.of_forall fun _ => by positivity) (bump.mul_const (ε / 3)) (.of_forall fun g => by
    by_cases z : w.bump g = 0; exacts [by simp [z], by simpa [abs_of_nonneg (pos g)] using mul_le_mul_of_nonneg_left (sub z) (pos g)]))
  have b := integral_abs_add_le (fin.1.sub' j) (j.sub' ((int.const_mul 1).const_mul (∫ g, w.bump g)))
  grw [a, integral_smear_sub cont compact i bump, close, mul_comm δ, small.le, integral_mul_const, ← mul_add, ← inv_mul_le_iff₀ total] at b
  generalize ∫ g, w.bump g = I at total b
  rw [← abs_of_pos (inv_pos.2 total), ← integral_const_mul] at b
  simp only [← abs_mul, sub_add_sub_cancel, mul_sub, one_mul, inv_mul_cancel_left₀ total.ne'] at b
  exact ⟨f, _, fun g z => level g (within z), fin.smul I⁻¹, b.trans (by linarith)⟩

theorem exists_isFinite (h : Integrable e) {ε : ℝ} (p : 0 < ε) : ∃ e', IsFinite e' ∧ ∫ u, |e' u - e u| ≤ ε := by
  obtain ⟨ψ, compact, near, cont, int⟩ := h.exists_hasCompactSupport_integral_sub_le (half_pos p)
  obtain ⟨f, c, -, fin, b⟩ := exists_smear cont compact one_ne_zero (half_pos p)
  have d := integral_abs_add_le (fin.1.sub' int) (int.sub' h)
  simp only [sub_add_sub_cancel, abs_sub_comm (ψ _)] at d
  exact ⟨_, fin, d.trans ((add_le_add b near).trans_eq (add_halves ε))⟩

theorem exists_isFinite_symm (cont : Continuous ψ) (compact : HasCompactSupport ψ) (symm : ∀ u, ψ u⁻¹ = ψ u) {N} (ne : N ≠ 0)
    (level : ∀ u, ∀ g ∈ NormOneGroup.level _ _ N, ψ (u * G.toGc g) = ψ u) {ε : ℝ} (p : 0 < ε) : ∃ e, IsFinite e ∧ (∀ u, e u⁻¹ = e u) ∧ ∫ u, |e u - ψ u| ≤ ε ∧
      (∀ u, (∀ a b, ψ (G.toGc (G.real a) * u * G.toGc (G.real b)) = 0) → e u = 0) ∧
      ∀ u v, (∀ a b, ψ (G.toGc (G.real a) * u * G.toGc (G.real b)) = ψ (G.toGc (G.real a) * v * G.toGc (G.real b))) → e u = e v := by
  obtain ⟨f, c, mem, fin, b⟩ := exists_smear cont compact ne p
  have same {u v} (h : ∀ b, ψ (u * G.toGc (G.real b)) = ψ (v * G.toGc (G.real b))) : smear f ψ u = smear f ψ v :=
    integral_congr_ae <| .of_forall fun g => mul_eq_mul_left_iff.2 <| or_iff_not_imp_right.2 fun z => by
      rw [← show G.real (G.realPart g) * awayPart g = g from mul_inv_cancel_left ..]; simp only [map_mul, ← mul_assoc, level _ _ (mem g z), h]
  have int := fin.1.sub' (cont.integrable_of_hasCompactSupport compact)
  have d := integral_abs_add_le int int.comp_inv
  rw [integral_inv_eq_self fun u => |(c • smear f ψ) u - ψ u|] at d
  refine ⟨_, (fin.add fin.inv).smul 2⁻¹, by simp [add_comm], le_of_eq_of_le ?_ ((div_le_iff₀ two_pos).2 (d.trans ((add_le_add b b).trans (mul_two ε).ge))),
    fun u h => ?_, fun u v h => ?_⟩
  · rw [← integral_div]; congr with u; rw [← abs_two, ← abs_div, abs_two]; simp [symm]; ring_nf
  · have k (u) (h : ∀ b, ψ (u * G.toGc (G.real b)) = 0) : smear f ψ u = 0 := integral_eq_zero_of_ae <| .of_forall fun g => mul_eq_zero.2 <| or_iff_not_imp_left.2 fun z => by
      rw [← show G.real (G.realPart g) * awayPart g = g from mul_inv_cancel_left ..]; simp only [map_mul, ← mul_assoc, level _ _ (mem g z), h]
    simp [k u (by simpa using h 1), k u⁻¹ fun b => by rw [← symm]; simpa using h b⁻¹ 1]
  · simp [same (u := u) (v := v) (by simpa using h 1), same (u := u⁻¹) (v := v⁻¹) fun b => by rw [← symm, ← symm (v⁻¹ * _)]; simpa using h b⁻¹ 1]

end SteinbergForms.Minors

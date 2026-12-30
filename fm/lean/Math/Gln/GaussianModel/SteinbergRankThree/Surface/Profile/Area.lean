import Gln.GaussianModel.SteinbergRankThree.Surface.Defs
import Gln.GaussianModel.MaassForms.Curve.Divisor.DisjointCells
noncomputable section
namespace Maass.Divisor
open SteinbergRankThree Filter Topology MeasureTheory Finset Function
open scoped Pointwise

variable {G : HaarGroup} {I : Type*} {ψ φ χ : Profile G} {g h : G} {c δ ε : ℝ} {V : Set G}

@[simp] theorem about_one (ψ : Profile G) : ψ.about (1 : G) = ψ := by ext; simp

theorem about_sup (ψ φ : Profile G) (g : G) : (ψ ⊔ φ).about g = ψ.about g ⊔ φ.about g := by ext; simp

theorem lower_le_self (ψ : Profile G) (δ) : ψ.lower δ ≤ ψ := le_def.2 (by simp)

@[simp] theorem lower_zero_eq (ψ : Profile G) : ψ.lower 0 = ψ := by ext; simp

@[gcongr] theorem lower_le_lower (l : ψ ≤ φ) (d : ε ≤ δ) : ψ.lower δ ≤ φ.lower ε := le_def.2 fun g => by
  have := le_def.1 l g
  simp only [lower_apply]; gcongr

theorem tsupport_subset (l : ψ ≤ φ) : tsupport ψ ⊆ tsupport φ := closure_mono fun g m => ((apply_pos.2 m).trans_le (l g)).ne'

theorem tsupport_smul_subset (c : ℝ) (ψ : Profile G) : tsupport (c • ψ : Profile G) ⊆ tsupport ψ := closure_mono fun _ m => right_ne_zero_of_mul m

theorem tsupport_sup_eq (ψ φ : Profile G) : tsupport (ψ ⊔ φ : Profile G) = tsupport ψ ∪ tsupport φ := by
  simp only [tsupport, ← closure_union]; congr 1; ext; simp only [Set.mem_union, mem_support, ← apply_pos]; simp

theorem tsupport_add_eq (ψ φ : Profile G) : tsupport (ψ + φ : Profile G) = tsupport ψ ∪ tsupport φ := by
  simp only [tsupport, ← closure_union]; congr 1; ext; simp [add_eq_zero_iff_of_nonneg, imp_iff_not_or]

theorem tsupport_star_eq (ψ : Profile G) : tsupport ψ.star = (tsupport ψ)⁻¹ := tsupport_comp_eq_preimage ψ (.inv G)

theorem tsupport_translate_eq (g : G) (ψ : Profile G) : tsupport (g • ψ : Profile G) = (g⁻¹ * ·) ⁻¹' tsupport ψ :=
  tsupport_comp_eq_preimage ψ (.mulLeft g⁻¹)

theorem tsupport_about_eq (g : G) (ψ : Profile G) : tsupport (ψ.about g) = (· * g⁻¹) ⁻¹' tsupport ψ := by
  rw [show ⇑(ψ.about g) = _ from funext (ψ.about_group_apply g)]; exact tsupport_comp_eq_preimage ψ (.mulRight g⁻¹)

theorem finsetSup_eq_sum {s : Finset I} {ψ : I → Profile G} (d : (s : Set I).PairwiseDisjoint ψ) : s.sup ψ = ∑ i ∈ s, ψ i := (sum_eq_sup d).symm

theorem le_peak (ψ : Profile G) (g) : ψ g ≤ ψ.peak := le_ciSup (ψ.exists_apply_le.imp fun _ => Set.forall_mem_range.2) g

theorem peak_le : ψ.peak ≤ c ↔ ∀ g, ψ g ≤ c := ⟨fun h g => (ψ.le_peak g).trans h, ciSup_le⟩

@[simp] theorem peak_nonneg (ψ : Profile G) : 0 ≤ ψ.peak := (ψ.nonneg 1).trans (ψ.le_peak 1)

@[gcongr] theorem peak_mono (l : ψ ≤ φ) : ψ.peak ≤ φ.peak := peak_le.2 fun g => (l g).trans (φ.le_peak g)

@[simp] theorem peak_zero : (0 : Profile G).peak = 0 := by simp [peak]

theorem peak_pos : 0 < ψ.peak ↔ ψ ≠ 0 := by rw [← not_le, peak_le]; exact (nonpos_iff_eq_zero (a := ψ)).not

@[simp] theorem peak_smul (c : ℝ) (ψ : Profile G) : (c • ψ).peak = max c 0 * ψ.peak := (Real.mul_iSup_of_nonneg (le_max_right ..) _).symm

@[simp] theorem peak_translate (g : G) (ψ : Profile G) : (g • ψ).peak = ψ.peak := (Equiv.mulLeft g⁻¹).iSup_comp (g := ψ)

@[simp] theorem peak_about (g : G) (ψ : Profile G) : (ψ.about g).peak = ψ.peak := by simpa [peak] using (Equiv.mulRight g⁻¹).iSup_comp (g := ψ)

@[simp] theorem peak_star (ψ : Profile G) : ψ.star.peak = ψ.peak := (Equiv.inv G).iSup_comp (g := ψ)

@[simp] theorem peak_sup (ψ φ : Profile G) : (ψ ⊔ φ).peak = max ψ.peak φ.peak := eq_of_forall_ge_iff (by simp [peak_le, forall_and])

theorem peak_add_le (ψ φ : Profile G) : (ψ + φ).peak ≤ ψ.peak + φ.peak := peak_le.2 fun g => add_le_add (ψ.le_peak g) (φ.le_peak g)

theorem area_eq_mass (ψ : Profile G) : ψ.area = (ψ.weigh ψ 1).mass := by simp [mass_eq_integral, area, sq]

theorem integrable_sq (ψ : Profile G) : Integrable fun g => ψ g ^ 2 := (ψ.weigh ψ 1).integrable.congr (.of_forall (by simp [sq]))

@[simp] theorem area_nonneg (ψ : Profile G) : 0 ≤ ψ.area := by simp [area_eq_mass]

@[gcongr] theorem area_mono (l : ψ ≤ φ) : ψ.area ≤ φ.area :=
  integral_mono ψ.integrable_sq φ.integrable_sq fun g => pow_le_pow_left₀ (ψ.nonneg g) (l g) 2

@[simp] theorem area_zero : (0 : Profile G).area = 0 := by simp [area]

theorem area_pos : 0 < ψ.area ↔ ψ ≠ 0 := by simp [area_eq_mass, mass_pos, Divisor.ext_iff]

@[simp] theorem area_smul (c : ℝ) (ψ : Profile G) : (c • ψ).area = max c 0 ^ 2 * ψ.area := by simp [area, mul_pow, integral_const_mul]

@[simp] theorem area_translate (g : G) (ψ : Profile G) : (g • ψ).area = ψ.area := integral_mul_left_eq_self (fun u => ψ u ^ 2) g⁻¹

@[simp] theorem area_about (g : G) (ψ : Profile G) : (ψ.about g).area = ψ.area := by
  simpa [area] using integral_mul_right_eq_self (μ := volume) (fun u => ψ u ^ 2) g⁻¹

@[simp] theorem area_star (ψ : Profile G) : ψ.star.area = ψ.area := by rw [area_eq_mass, area_eq_mass, ← mass_star]; congr 1; ext; simp

theorem area_sup_add_inf (ψ φ : Profile G) : (ψ ⊔ φ).area + (ψ ⊓ φ).area = ψ.area + φ.area := by
  simp only [area, ← integral_add (integrable_sq _) (integrable_sq _)]
  congr; ext g
  obtain h | h := le_total (ψ g) (φ g) <;> simp [h, add_comm]

theorem area_add (d : Disjoint ψ φ) : (ψ + φ).area = ψ.area + φ.area := by simp [← area_sup_add_inf ψ φ, d.eq_bot, sup_eq_add d]

theorem area_sum {s : Finset I} {ψ : I → Profile G} (d : (s : Set I).PairwiseDisjoint ψ) : (∑ i ∈ s, ψ i).area = ∑ i ∈ s, (ψ i).area := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    rw [sum_cons, sum_cons, area_add (disjoint_sum_right.2 fun j m => d (by simp) (by simp [m]) (by grind)), ih (d.subset (by simp))]

theorem area_le (ψ : Profile G) : ψ.area ≤ ψ.peak ^ 2 * volume.real (tsupport ψ) := by
  rw [area, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport ψ) fun g m => by simp [image_eq_zero_of_notMem_tsupport m]]
  exact (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (f := fun g => ψ g ^ 2) (IsCompact.measure_lt_top ψ.hasCompactSupport)
    fun g _ => by simpa using pow_le_pow_left₀ (ψ.nonneg g) (ψ.le_peak g) 2)

theorem le_area (p : 0 ≤ c) (l : ∀ g ∈ V, c ≤ ψ g) : c ^ 2 * volume.real V ≤ ψ.area := by
  obtain rfl | q := p.eq_or_lt
  · simp
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) ψ.integrable_sq (c ^ 2))
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun g m => pow_le_pow_left₀ p (l g m) 2)
    (ψ.integrable_sq.measure_ge_lt_top (pow_pos q 2)).ne) (sq_nonneg _)

def areaDist (ψ φ : Profile G) : ℝ := ∫ g, |ψ g ^ 2 - φ g ^ 2|

theorem areaDist_eq (ψ φ : Profile G) : ψ.areaDist φ = 2 * (ψ ⊔ φ).area - ψ.area - φ.area := by
  have : ψ.areaDist φ = (ψ ⊔ φ).area - (ψ ⊓ φ).area := by
    rw [area, area, ← integral_sub (integrable_sq _) (integrable_sq _), areaDist]
    congr; ext g
    obtain h | h := le_total (ψ g) (φ g) <;> simp [h, abs_of_nonpos, pow_le_pow_left₀ (nonneg _ _) h 2]
  linarith [area_sup_add_inf ψ φ]

theorem areaDist_of_le (l : ψ ≤ φ) : ψ.areaDist φ = φ.area - ψ.area := by rw [areaDist_eq, sup_of_le_right l]; ring

theorem abs_area_sub_le (ψ φ : Profile G) : |ψ.area - φ.area| ≤ ψ.areaDist φ := by
  rw [area, area, ← integral_sub (integrable_sq _) (integrable_sq _)]; exact abs_integral_le_integral_abs

theorem tendsto_areaDist [TopologicalSpace I] {ψ : I → Profile G} {i : I} (c : Continuous fun p : I × G => ψ p.1 p.2) (k : IsCompact V)
    (s : ∀ᶠ j in 𝓝 i, support (ψ j) ⊆ V) : Tendsto (fun j => (ψ j).areaDist (ψ i)) (𝓝 i) (𝓝 0) := by
  have := continuousOn_integral_of_compact_support (μ := volume) (f := fun j g => |ψ j g ^ 2 - ψ i g ^ 2|) (s := {j | support (ψ j) ⊆ V}) k
    (Continuous.continuousOn (by unfold uncurry; fun_prop)) fun j g m n => by
      simp [support_subset_iff'.1 m g n, support_subset_iff'.1 s.self_of_nhds g n]
  simpa [areaDist] using (this.continuousAt s).tendsto

theorem tendsto_areaDist_lower (ψ : Profile G) (δ) : Tendsto (fun t => (ψ.lower t).areaDist (ψ.lower δ)) (𝓝 δ) (𝓝 0) :=
  tendsto_areaDist (by simp only [lower_apply]; fun_prop) ψ.hasCompactSupport
    (.of_forall fun t => (subset_tsupport _).trans (tsupport_subset (ψ.lower_le_self t)))

theorem tendsto_areaDist_add_smul (ψ φ : Profile G) (c : ℝ) : Tendsto (fun t : ℝ => (ψ + t • φ).areaDist (ψ + c • φ)) (𝓝 c) (𝓝 0) :=
  tendsto_areaDist (ψ := fun t : ℝ => ψ + t • φ) (by simp only [add_apply, smul_apply]; fun_prop) (IsCompact.union ψ.hasCompactSupport φ.hasCompactSupport)
    (.of_forall fun t => by grw [subset_tsupport, tsupport_add_eq, tsupport_smul_subset])

theorem tendsto_areaDist_translate (ψ : Profile G) (g : G) : Tendsto (fun u : G => (u • ψ).areaDist (g • ψ)) (𝓝 g) (𝓝 0) :=
  let ⟨_, c, n⟩ := exists_compact_mem_nhds g
  tendsto_areaDist (ψ := fun u : G => u • ψ) (by simp only [translate_apply]; fun_prop) (c.mul ψ.hasCompactSupport)
    (mem_of_superset n fun u m v k => ⟨u, m, _, subset_tsupport ψ k, by simp⟩)

theorem tendsto_areaDist_about (ψ : Profile G) (g : G) : Tendsto (fun u : G => (ψ.about u).areaDist (ψ.about g)) (𝓝 g) (𝓝 0) :=
  let ⟨_, c, n⟩ := exists_compact_mem_nhds g
  tendsto_areaDist (by simp only [about_group_apply]; fun_prop) (IsCompact.mul ψ.hasCompactSupport c)
    (mem_of_superset n fun u m v k => ⟨v * u⁻¹, subset_tsupport ψ (by simpa using k), u, m, by simp⟩)

theorem tendsto_area_of_areaDist {l : Filter I} {φ : I → Profile G} (t : Tendsto (fun i => (φ i).areaDist ψ) l (𝓝 0)) :
    Tendsto (fun i => (φ i).area) l (𝓝 ψ.area) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_area_sub_le ..) t)

theorem tendsto_area_lower (ψ : Profile G) : Tendsto (fun δ => (ψ.lower δ).area) (𝓝 0) (𝓝 ψ.area) := by
  simpa using tendsto_area_of_areaDist (ψ.tendsto_areaDist_lower 0)

theorem tendsto_area_add_smul (ψ φ : Profile G) : Tendsto (fun t : ℝ => (ψ + t • φ).area) (𝓝 0) (𝓝 ψ.area) := by
  convert tendsto_area_of_areaDist (ψ.tendsto_areaDist_add_smul φ 0); ext; simp

theorem exists_sup_subset (ψ : Profile G) {W : G → Set G} (w : ∀ g, W g ∈ 𝓝 g) :
    ∃ (n : ℕ) (φ : Fin n → Profile G) (g : Fin n → G), (∀ i, tsupport (φ i) ⊆ W (g i) ∧ φ i ≤ ψ) ∧ univ.sup φ = ψ := by
  have k (g : G) : ∃ φ : Profile G, (tsupport φ ⊆ W g ∧ φ ≤ ψ) ∧ ∀ᶠ u in 𝓝 g, φ u = ψ u := by
    obtain ⟨C, m, c, s⟩ := exists_mem_nhds_isClosed_subset (w g)
    obtain ⟨K, n, l, k⟩ := local_compact_nhds (interior_mem_nhds.2 m)
    obtain ⟨χ, a, b, r⟩ := exists_profile k isOpen_interior l
    exact ⟨χ.weigh ψ 1, ⟨(closure_minimal (fun u m => interior_subset (b (left_ne_zero_of_mul m))) c).trans s,
      le_def.2 fun u => by simpa using mul_le_of_le_one_left (ψ.nonneg u) (r u)⟩, mem_of_superset n fun u m => by simp [a u m]⟩
  choose φ a b using k
  obtain ⟨t, -, c⟩ := IsCompact.elim_nhds_subcover ψ.hasCompactSupport (fun g => {u | φ g u = ψ u}) fun g _ => b g
  refine ⟨_, fun i => φ (t.equivFin.symm i), _, fun _ => a _, le_antisymm (Finset.sup_le fun _ _ => (a _).2) (le_def.2 fun u => ?_)⟩
  by_cases z : ψ u = 0
  · simp [z]
  obtain ⟨g, m, e⟩ := Set.mem_iUnion₂.1 (c (subset_tsupport ψ z))
  exact e.ge.trans (le_def.1 (le_sup_of_le (mem_univ (t.equivFin ⟨g, m⟩)) (by simp)) u)

theorem exists_sup_translate (ψ : Profile G) (v : V ∈ 𝓝 1) : ∃ (n : ℕ) (φ : Fin n → Profile G) (g : Fin n → G),
    (∀ i, tsupport (φ i) ⊆ V ∧ (φ i).peak ≤ ψ.peak) ∧ (univ.sup fun i => g i • φ i) = ψ := by
  obtain ⟨n, φ, g, a, e⟩ := ψ.exists_sup_subset (W := fun g => (g⁻¹ * ·) ⁻¹' V) fun g => (continuous_const_mul _).tendsto' g 1 (by simp) v
  refine ⟨n, fun i => (g i)⁻¹ • φ i, g, fun i => ⟨?_, by simpa using peak_mono (a i).2⟩, by simpa⟩
  rw [tsupport_translate_eq]; exact fun u m => by simpa using (a i).1 m

theorem exists_sup_about (ψ : Profile G) (v : V ∈ 𝓝 1) : ∃ (n : ℕ) (φ : Fin n → Profile G) (g : Fin n → G),
    (∀ i, tsupport (φ i) ⊆ V ∧ (φ i).peak ≤ ψ.peak) ∧ (univ.sup fun i => (φ i).about (g i)) = ψ := by
  obtain ⟨n, φ, g, a, e⟩ := ψ.exists_sup_subset (W := fun g => (· * g⁻¹) ⁻¹' V) fun g => (continuous_mul_const _).tendsto' g 1 (by simp) v
  refine ⟨n, fun i => (φ i).about (g i)⁻¹, g, fun i => ⟨?_, by simpa using peak_mono (a i).2⟩, by simpa [about_about]⟩
  rw [tsupport_about_eq]; exact fun u m => by simpa using (a i).1 m

theorem area_sub_le (l : φ ≤ ψ) : ψ.area - φ.area ≤ 2 * ψ.peak * (ψ.mass - φ.mass) := by
  rw [area, area, mass_eq_integral, mass_eq_integral, ← integral_sub ψ.integrable_sq φ.integrable_sq, ← integral_sub ψ.integrable φ.integrable,
    ← integral_const_mul]
  refine integral_mono (ψ.integrable_sq.sub φ.integrable_sq) ((ψ.integrable.sub φ.integrable).const_mul _) fun g => ?_
  dsimp only; nlinarith [ψ.le_peak g, le_def.1 l g]

theorem exists_tiles (ψ : Profile G) (v : V ∈ 𝓝 1) (e : 0 < ε) : ∃ (n : ℕ) (φ : Fin n → Profile G) (g : Fin n → G),
    (∀ i, φ i ≠ 0 ∧ tsupport (φ i) ⊆ V ∧ (φ i).about (g i) ≤ ψ) ∧ (Pairwise fun i j => Disjoint ((φ i).about (g i)) ((φ j).about (g j))) ∧
      ψ.area - ε ≤ ∑ i, (φ i).area ∧ ∑ i, (φ i).area ≤ ψ.area := by
  obtain ⟨δ, p, q⟩ := exists_pos_mul_lt e (2 * ψ.peak)
  obtain ⟨n, φ, g, a, d, l, m⟩ := ψ.exists_packing v p
  replace d := d.mono fun _ _ => disjoint_about
  have s := area_sum (s := univ) (ψ := fun i => (φ i).about (g i)) (d.set_pairwise _)
  have t := area_sub_le l
  simp only [area_about, mass_sum, mass_about] at s t
  exact ⟨n, φ, g, fun i => ⟨(a i).1, (a i).2.1, (single_le_sum_of_canonicallyOrdered (f := fun i => (φ i).about (g i)) (mem_univ i)).trans l⟩, d,
    by nlinarith [ψ.peak_nonneg], s ▸ area_mono l⟩

end Maass.Divisor

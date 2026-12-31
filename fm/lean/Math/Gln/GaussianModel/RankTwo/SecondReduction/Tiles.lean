import Gln.GaussianModel.RankTwo.Leaf.CyclicNets
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes

noncomputable section
namespace RankTwoForms
open MeasureTheory Filter Topology Finset Metric

namespace Angle
variable {d r : ℕ} {θ : Angle} {S : Set Angle}

def node (d r : ℕ) : Adele := lift (spot d r)

@[simp] theorem coe_node : (node d r : Angle) = spot d r := coe_lift _
theorem node_mem (d r) : node d r ∈ Adele.cell 1 := lift_mem _
theorem norm_node_le (d r) : ‖node d r‖ ≤ Adele.cellSize := norm_lift_le _
theorem norm_sub_node (p : 0 < d) (m : θ ∈ tile d r) : ‖θ - node d r‖ ≤ mesh d := by rw [coe_node, ← mem_tile.1 m]; exact norm_sub_spot p θ

theorem ae_continuousAt_lift : ∀ᵐ θ, ContinuousAt lift θ := by
  have a : ∀ᵐ x : Adele, ∀ i, archBasis.repr x.1 i ≠ 1 := ae_all_iff.2 fun i => Measure.quasiMeasurePreserving_fst.ae (p := fun x => archBasis.repr x i ≠ 1) <| by
    refine measure_mono_null (fun x h => ?_) ((measure_preimage_add _ (-archBasis i) _).trans (Measure.addHaar_submodule volume (archBasis.coord i).ker fun e => ?_))
    · simp_all
    · simpa using e.ge (Submodule.mem_top (x := archBasis i))
  filter_upwards [preserving_lift.quasiMeasurePreserving.ae (ae_restrict_of_ae a)] with θ h
  have k : ∀ᶠ x in 𝓝 (lift θ), x ∈ Adele.cell 1 := eventually_all.2 fun i =>
    ((archBasis.coord i).continuous_of_finiteDimensional.comp continuous_fst).continuousAt (Ioc_mem_nhds (lift_mem θ i).1 ((lift_mem θ i).2.lt_of_ne (h i)))
  rw [← coe_lift θ, ← isOpenQuotientMap_coe.continuousAt_comp_iff]
  exact continuousAt_id.congr (k.mono fun _ m => (lift_of_mem m).symm)

theorem tendsto_nodes {f : Adele → ℝ} (c : Continuous f) :
    Tendsto (fun d : ℕ => (∑ r ∈ range d, f (node d r)) / d) atTop (𝓝 (∫ θ in Adele.cell 1, f θ)) := by
  obtain ⟨C, h⟩ := (isCompact_closedBall 0 Adele.cellSize).exists_bound_of_continuousOn c.continuousOn
  rw [← preserving_lift.map_eq, integral_map (by fun_prop) (by fun_prop)]
  refine (tendsto_integral_of_dominated_convergence (F := fun d θ => f (node d (index d θ))) (fun _ => C)
    (fun d => (measurable_from_nat.comp (g := fun r => f (node d r)) measurable_index).aestronglyMeasurable) (by simp)
    (fun _ => .of_forall fun _ => h _ (by simp [norm_node_le])) (ae_continuousAt_lift.mono fun θ k => (c.continuousAt.comp k).tendsto.comp ?_)).congr' ?_
  · exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (by simp) ((eventually_gt_atTop 0).mono fun _ p => (norm_sub_rev ..).trans_le (norm_sub_spot p θ)) tendsto_mesh)
  · exact (eventually_gt_atTop 0).mono fun d p => (integral_index p fun r => f (node d r)).trans (inv_mul_eq_div ..)

def Jordan (S : Set Angle) : Prop := volume (frontier S) = 0

theorem jordan_tile : Jordan (tile d r) := volume_frontier_tile
theorem jordan_univ : Jordan .univ := by simp [Jordan]
theorem Jordan.preimage (h : Jordan S) {f : Angle → Angle} (c : Continuous f) (m : MeasurePreserving f) : Jordan (f ⁻¹' S) :=
  measure_mono_null (c.frontier_preimage_subset S) (m.quasiMeasurePreserving.preimage_null h)
theorem Jordan.compl (h : Jordan S) : Jordan Sᶜ := by rwa [Jordan, frontier_compl]
theorem Jordan.union {T} (h : Jordan S) (k : Jordan T) : Jordan (S ∪ T) :=
  measure_mono_null ((frontier_union_subset ..).trans (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right)) (measure_union_null h k)

theorem index_lt_succ : {θ | index d θ < r + 1} = {θ | index d θ < r} ∪ tile d r := by ext; simp [le_iff_lt_or_eq]

theorem jordan_index_lt : ∀ {r}, Jordan {θ | index d θ < r}
  | 0 => by simp [Jordan]
  | _ + 1 => index_lt_succ ▸ jordan_index_lt.union jordan_tile

theorem exists_jordan (θ : Angle) {δ : ℝ} (p : 0 < δ) : ∃ S, Jordan S ∧ 0 < volume.real S ∧ ∀ z ∈ S, ‖z - θ‖ ≤ δ := by
  obtain ⟨d, l, z⟩ := ((tendsto_mesh.eventually_le_const (half_pos p)).and (eventually_gt_atTop 0)).exists
  refine ⟨tile d (index d θ), jordan_tile, by rw [volume_tile (index_lt z θ)]; positivity, fun φ m => ?_⟩
  linarith [norm_sub_le_norm_sub_add_norm_sub φ (node d (index d θ)) θ, norm_sub_node z m, norm_sub_rev θ _ ▸ norm_sub_node (θ := θ) z rfl]

end Angle

namespace RayPrime
variable (p : RayPrime) (θ : Adele) {S T : Set Angle} {a b : FldInt}

theorem exists_rep (j : ZMod p.1) : ∃ a : FldInt, p.residue a = j ∧ (p.Principal → ‖a * p.inv - θ‖ = ‖p.angle j - θ‖) := by
  obtain ⟨x, e, n⟩ := Angle.exists_norm_eq (p.angle j - θ)
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective j
  rw [angle_natCast, ← Angle.coe_sub] at e
  obtain ⟨a, rfl⟩ := Angle.coe_eq_coe_iff.1 e.symm
  refine ⟨k + a * p.gen, by simp, fun _ => .trans (congrArg _ ?_) n⟩
  simp only [map_add, map_mul, map_natCast]; linear_combination (a : Adele) * p.gen_mul_inv

def rep (j : ZMod p.1) : FldInt := (p.exists_rep θ j).choose

@[simp] theorem residue_rep (j) : p.residue (p.rep θ j) = j := (p.exists_rep θ j).choose_spec.1
theorem norm_rep [h : p.Principal] (j) : ‖p.rep θ j * p.inv - θ‖ = ‖p.angle j - θ‖ := (p.exists_rep θ j).choose_spec.2 h
theorem rep_injective : Function.Injective (p.rep θ) := Function.LeftInverse.injective (p.residue_rep θ)

open Classical in
def residues (S : Set Angle) : Finset (ZMod p.1) := {j | p.angle j ∈ S}

@[simp] theorem mem_residues {j} : j ∈ p.residues S ↔ p.angle j ∈ S := by simp [residues]

def arc (S : Set Angle) : Finset FldInt := (p.residues S).map ⟨_, p.rep_injective θ⟩

variable {p θ}

theorem mem_arc : a ∈ p.arc θ S ↔ ∃ j, p.angle j ∈ S ∧ p.rep θ j = a := by simp [arc]
theorem card_arc : #(p.arc θ S) = #(p.residues S) := card_map _
theorem arc_mono (l : S ⊆ T) : p.arc θ S ⊆ p.arc θ T := fun _ m => mem_arc.2 ((mem_arc.1 m).imp fun _ h => ⟨l h.1, h.2⟩)
theorem angle_mem_of_arc (m : a ∈ p.arc θ S) : p.angle (p.residue a) ∈ S := by obtain ⟨j, h, rfl⟩ := mem_arc.1 m; simpa
theorem dvd_sub_iff [p.Principal] : p.gen ∣ a - b ↔ p.residue a = p.residue b := by rw [← residue_eq_zero, map_sub, sub_eq_zero]

theorem not_dvd_of_mem_arc [p.Principal] (h : a ∈ p.arc θ S) (k : b ∈ p.arc θ T) (n : a ≠ b) : ¬p.gen ∣ a - b := by
  obtain ⟨⟨i, -, rfl⟩, j, -, rfl⟩ := And.intro (mem_arc.1 h) (mem_arc.1 k)
  simpa [dvd_sub_iff] using ne_of_apply_ne _ n

theorem norm_of_mem_arc [p.Principal] {δ} (l : ∀ z ∈ S, ‖z - θ‖ ≤ δ) (m : a ∈ p.arc θ S) : ‖a * p.inv - θ‖ ≤ δ := by
  obtain ⟨j, h, rfl⟩ := mem_arc.1 m; exact (norm_rep ..).trans_le (l _ h)

theorem eventually_dense {δ : ℝ} (z : 0 < δ) : ∀ᶠ p : RayPrime in cofinite, ∀ z, ∃ j, ‖z - p.angle j‖ ≤ δ := by
  obtain ⟨C, -, h⟩ := angle_spaced
  exact ((((tendsto_pow_atTop two_ne_zero).comp (tendsto_fldRoot.comp (tendsto_natCast_atTop_atTop.comp tendsto_val))).const_div_atTop C).eventually_le_const z).mono
    fun p l z => ((h p).2 z).imp fun _ h => h.trans l

theorem exists_tendsto_angle (θ : Adele) : ∃ j : RayPrime → FldInt, Tendsto (fun p => j p * p.inv) (cofinite ⊓ 𝓟 {p | p.Principal}) (𝓝 θ) := by
  choose j h using fun p : RayPrime => Finite.exists_min fun j => ‖p.angle j - θ‖
  refine ⟨fun p => p.rep θ (j p), nhds_basis_closedBall.tendsto_right_iff.2 fun _ z => eventually_inf_principal.2 <| (eventually_dense z).mono fun p k (_ : p.Principal) =>
    (k θ).elim fun i l => ?_⟩
  rw [mem_closedBall_iff_norm, norm_rep]; exact (h p i).trans (norm_sub_rev (θ : Angle) _ ▸ l)

theorem card_residues_le {δ} (h : ∀ z, ∃ j, ‖z - p.angle j‖ ≤ δ) (S) : #(p.residues S) / p.1 ≤ volume.real (cthickening δ S) := by
  classical
  have m : MeasurableSet (cthickening δ S) := isClosed_cthickening.measurableSet
  have i (j) : Integrable fun z => (cthickening δ S).indicator (1 : Angle → ℝ) (z + p.angle j) := ((integrable_const 1).indicator m).comp_add_right _
  have := integral_mono (integrable_const (#(p.residues S) : ℝ)) (integrable_finsetSum univ fun j _ => i j) fun z => by
    obtain ⟨k, l⟩ := h z
    simp only [Set.indicator_apply, Pi.one_apply, sum_boole, Nat.cast_le]
    refine card_le_card_of_injOn (· - k) (fun j m => mem_filter.2 ⟨mem_univ _, mem_cthickening_of_dist_le _ _ _ _ (p.mem_residues.1 m) ?_⟩) sub_left_injective.injOn
    rw [dist_eq_norm, map_sub]; convert l using 2; abel
  rw [integral_finsetSum _ fun j _ => i j] at this
  exact (div_le_iff₀' (mod_cast p.2.pos)).2 (by simpa [integral_add_right_eq_self, integral_indicator_one m] using this)

theorem eventually_residues_lt (h : Angle.Jordan S) {c} (l : volume.real S < c) :
    ∃ δ > 0, ∀ᶠ p : RayPrime in cofinite, ∀ T ⊆ cthickening δ S, #(p.residues T) / p.1 < c := by
  have t := (ENNReal.tendsto_toReal (by simp)).comp (tendsto_measure_cthickening (μ := volume) (s := S) ⟨1, by simp⟩)
  rw [measure_closure_of_null_frontier h] at t
  obtain ⟨δ, l, z⟩ := (((t.eventually_lt_const l).filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := .Ioi 0))).exists
  replace z : 0 < δ / 2 := half_pos z
  refine ⟨_, z, (eventually_dense z).mono fun p h T s => ((card_residues_le h T).trans (measureReal_mono ?_)).trans_lt l⟩
  exact (cthickening_subset_of_subset _ s).trans (by simpa using cthickening_cthickening_subset z.le z.le S)

theorem tendsto_residues_near {I : Type} {l : Filter I} {p : I → RayPrime} {T : I → Set Angle} (t : Tendsto p l cofinite) (h : Angle.Jordan S) (a : ∀ i, S ⊆ T i)
    (b : ∀ δ > 0, ∀ᶠ i in l, T i ⊆ cthickening δ S) : Tendsto (fun i => (#((p i).residues (T i)) / (p i).1 : ℝ)) l (𝓝 (volume.real S)) := by
  refine tendsto_order.2 ⟨fun c k => ?_, fun c k => ?_⟩
  · obtain ⟨δ, -, k⟩ := eventually_residues_lt (c := 1 - c) h.compl (by rw [measureReal_compl₀ (nullMeasurableSet_of_null_frontier h)]; simpa)
    filter_upwards [t.eventually k] with i k
    specialize k (T i)ᶜ ((Set.compl_subset_compl.2 (a i)).trans (self_subset_cthickening _))
    rw [show (p i).residues (T i)ᶜ = ((p i).residues (T i))ᶜ by ext; simp, card_compl, Nat.cast_sub (card_le_univ _), ZMod.card, sub_div, div_self (mod_cast (p i).2.ne_zero)] at k
    linarith
  · obtain ⟨δ, z, k⟩ := eventually_residues_lt h k
    exact ((t.eventually k).and (b δ z)).mono fun _ k => k.1 _ k.2

theorem tendsto_residues (h : Angle.Jordan S) : Tendsto (fun p : RayPrime => (#(p.residues S) / p.1 : ℝ)) cofinite (𝓝 (volume.real S)) :=
  tendsto_residues_near tendsto_id h (fun _ => subset_rfl) fun _ _ => .of_forall fun _ => self_subset_cthickening _

end RayPrime
end RankTwoForms

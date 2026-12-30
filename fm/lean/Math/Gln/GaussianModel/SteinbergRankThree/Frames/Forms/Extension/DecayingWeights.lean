import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Extension.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights

noncomputable section

namespace SteinbergRankThree.Lam.Extension

open Maass Half Filter Function Topology
open scoped NNReal

variable [Datum] {σ : Scale} {S : Set (GL (Fin 3) ℚ_[ℓ])} {γ : GL (Fin 3) ℚ_[ℓ]}

theorem cost_decayConstant_pos (k) : 0 < extensionWidthCost k := by simp [extensionWidthCost]

theorem otherGap_le_one (S y z) : otherGap S y z ≤ 1 := finprod_mem_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') (by simp)

theorem Distant.otherGap_le (h : Distant S) (m : γ ∈ S) (y z) : otherGap S y z ≤ gap (γ • y) z := by
  have : (S ∩ mulSupport fun γ => gap (γ • y) z).Subsingleton := fun γ a δ b => by_contra fun n => by
    have := (le_sup_right.trans (h.pairwise a.1 b.1 n y)).trans <| exists_spread_le_of_gap.choose_spec _ _ <|
      (gap_triangle _ z _).trans_lt (max_lt ((gap_le_one ..).lt_of_ne a.2) (gap_comm .. ▸ (gap_le_one ..).lt_of_ne b.2))
    simp at this
  rw [otherGap, ← finprod_mem_mul_sdiff' (Set.singleton_subset_iff.2 m) this.finite, finprod_mem_singleton]
  exact mul_le_of_le_one_right' (otherGap_le_one ..)

theorem distant_image {V} (h : Sparse graphSpread V) {g g'} (m : shift g g' 1 ∈ V) : Distant (unitMat '' {δ | δ ≠ 1 ∧ shift g g' δ ∈ V}) := by
  refine ⟨((h.shift g g').mono fun _ => And.right).image, Set.forall_mem_image.2 fun δ k z => (gap_le_one ..).eq_of_not_lt fun l => ?_⟩
  have := le_sup_right.trans (h.shift g g' k.2 m k.1 z)
  grw [map_one, one_smul, exists_spread_le_of_gap.choose_spec _ _ l] at this
  simp at this

theorem distant_toGt {V} (h : Sparse graphSpread V) (m : 1 ∈ V) : Distant (unitMat '' {δ | δ ≠ 1 ∧ toGt δ ∈ V}) := by
  simpa [shift] using distant_image h (g := 1) (g' := 1) (by simpa [shift])

theorem exists_distant : ∃ V ∈ 𝓝 (1 : Gt), ∀ g₀ : G, ∃ S, Distant S ∧
    ∀ g g' δ, G.toGt (g₀⁻¹ * g) ∈ V → G.toGt (g₀⁻¹ * g') ∈ V → shift g g' δ ∈ V → δ ≠ 1 → unitMat δ ∈ S := by
  obtain ⟨U, u, s⟩ := (eventually_sparse graphSpread).exists_mem_of_smallSets
  obtain ⟨V, v, h⟩ := exists_nhds_one_split4 u
  refine ⟨_, inter_mem v (inv_mem_nhds_one _ v), fun g₀ => ⟨_, distant_image s (g := g₀) (g' := g₀) (by simpa [shift] using mem_of_mem_nhds u),
    fun g g' δ a b c n => ⟨δ, ⟨n, ?_⟩, rfl⟩⟩⟩
  simpa [shift, mul_assoc] using h b.1 c.1 (Set.mem_inv.1 a.2) (mem_of_mem_nhds v)

theorem canon_le_spread (y z) : canon y ≤ spread y z ^ 3 * canon z := by
  obtain ⟨γ, e⟩ := exists_logForm_eq y
  grw [← e, nnnorm_logForm, div_le_iff₀ (Hs.prod_row_pos ..), det_le_canon _ z, Finset.prod_le_prod fun i _ => Hs.form_le_spread z y (γ i)]
  rw [Finset.prod_mul_distrib, Fin.prod_const, spread_comm, mul_left_comm, mul_assoc]

theorem exists_pairs : ∃ N : Hs × Hs → ℝ≥0, Nef ⊥ N ∧ (∀ z, N (z, z) = canon z ^ 4) ∧
    ∀ y z, N (y, z) ^ 6 ≤ ℓ ^ 4 * (canon y * canon z) ^ 12 / spread y z := by
  classical
  let u (γ) (z : Hs × Hs) := slash 2 γ peak z.1 * slash 2 γ peak z.2
  have le (γ z) : ‖u γ z‖₊ ≤ canon z.1 ^ 2 * canon z.2 ^ 2 := by grw [nnnorm_mul, slash_peak_le, slash_peak_le]
  have bdd (z) : BddAbove (Set.range (‖u · z‖₊)) := ⟨_, Set.forall_mem_range.2 (le · z)⟩
  have few (R) : ∃ s : Finset _, ∀ z ∈ region _ R, s.sup (‖u · z‖₊) = ⨆ γ, ‖u γ z‖₊ := by
    refine (Hs.finitelyManyUpToPow_slash_bump Hs.peak_unit R).exists_finset.imp fun s h z m => le_antisymm (Finset.sup_le fun γ _ => le_ciSup (bdd z) γ) (ciSup_le' fun γ => ?_)
    obtain ⟨δ, d, k, h⟩ := h γ
    rw [← Hs.peak_eq] at h; rw [mem_region_prod] at m
    refine Finset.le_sup_of_le d ?_
    simp only [u, nnnorm_mul, h _ m.1, h _ m.2]
    apply mul_le_mul' <;> exact mul_le_of_le_one_left' (pow_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) _)
  refine ⟨fun z => ⨆ γ, ‖u γ z‖₊, fun R => ?_, fun z => ?_, fun y z => ?_⟩
  · obtain ⟨s, h⟩ := few R
    exact ⟨s.image u, Finset.forall_mem_image.2 fun γ _ => by simp only [u]; is_fn, fun z m => (Finset.sup_image ..).trans (h z m)⟩
  · obtain ⟨γ, h⟩ := Ideals.exists_crest z
    rw [pow_add _ 2 2]
    exact le_antisymm (ciSup_le' (le · _)) (le_ciSup_of_le (bdd _) γ (by simp [u, Ideals.mem_crest.1 h]))
  · obtain ⟨R, m⟩ := exists_region (y, z)
    obtain ⟨s, h⟩ := few R
    simp only [← h _ m]
    refine Finset.sup_induction (p := (· ^ 6 ≤ _)) (by simp) (fun a h b k => max_rec' (· ^ 6 ≤ _) h k) fun γ _ => ?_
    grw [← peak_pow_mul_spread γ y z]
    have := canon_pos y; have := canon_pos z; have := spread_pos y z
    simp only [u, nnnorm_mul]; apply le_of_eq; field_simp

theorem Distant.exists_weight (h : Distant S) : ∃ α : Hs × Hs → ℝ≥0, Nef ⊥ α ∧ (∀ z, α (z, z) = canon z ^ (2 * (graphCostWidth + 12))) ∧
    ∀ y z, α (y, z) ≤ ℓ ^ 4 * (canon y * canon z) ^ (graphCostWidth + 12) / spread y z * otherGap S y z := by
  obtain ⟨N, n, e, l⟩ := exists_pairs
  refine ⟨fun z => N z ^ 6 * ((canon z.1 * canon z.2) ^ graphCostWidth * otherGap S z.1 z.2),
    (n.pow 6).mul (nef_graphs.choose_spec.choose_spec ⊥ S (h.pairwise.imp fun _ _ h z => le_sup_left.trans (h z))), fun z => ?_, fun y z => ?_⟩
  · simp only [e, otherGap, finprod_mem_of_eqOn_one fun γ m => h.gap_eq γ m z]; ring
  · dsimp only; grw [l]; exact le_of_eq (by ring)

variable {ι H : Type} [Fintype ι] [TopologicalSpace H] [MeasurableSpace H]

theorem isWeight_moved (k S) (a : ι) (B t u v) : IsWeight fun (i : σ) (_ : H) => moved k S a B t u v i := by
  have c (b w) : IsWeight fun (i : σ) (_ : H) (z : ι → Hs) => canon (z b) ^ expo w i := ((nef_canon ⊥).comp (isFn_apply b)).isWeight.power (.expo w)
  exact (c ..).mul <| .prod fun b _ => ((IsMetric.size _).toIsWeight.mul (c ..)).mul <| .power (.of_bounded fun _ => ⟨1, fun z _ =>
    div_le_one_of_le₀ ((otherGap_le_one ..).trans (one_le_pow₀ (one_le_spread ..))) zero_le⟩) (.expo t)

end SteinbergRankThree.Lam.Extension

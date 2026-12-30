import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.Dilation
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Modulus

noncomputable section
namespace SteinbergRankThree.Separation
open Filter Topology MeasureTheory
open scoped Pointwise

variable [Datum] {N M : ℕ} {r s : ℝ} {i j : ℤ} {u u' : Addr} {c : Set Addr}

def levelCell (N : ℕ) (r : ℝ) : Set Addr := {u | u ∈ Addr.multiples N ∧ size u < r}

theorem unitCell_eq : unitCell = levelCell 1 1 := rfl
theorem isOpen_levelCell (h : N ≠ 0) : IsOpen (levelCell N r) := (Addr.isOpen_multiples h).and (isOpen_lt continuous_size continuous_const)
theorem zero_mem_levelCell (p : 0 < r) : 0 ∈ levelCell N r := by simpa [levelCell]
theorem levelCell_mem_nhds (h : N ≠ 0) (p : 0 < r) : levelCell N r ∈ 𝓝 0 := (isOpen_levelCell h).mem_nhds (zero_mem_levelCell p)
theorem levelCell_mono (h : N ∣ M) (l : r ≤ s) : levelCell M r ⊆ levelCell N s := fun _ m => ⟨Addr.multiples_le h m.1, m.2.trans_le l⟩
theorem levelCell_subset_unitCell (l : r ≤ 1) : levelCell N r ⊆ unitCell := levelCell_mono (one_dvd _) l
@[simp] theorem re_mem_levelCell {v} : re v ∈ levelCell N r ↔ ‖v‖ < r := by simp [levelCell]
@[simp] theorem neg_mem_levelCell : -u ∈ levelCell N r ↔ u ∈ levelCell N r := by simp [levelCell]
theorem add_mem_levelCell (a : u ∈ levelCell N r) (b : u' ∈ levelCell N s) : u + u' ∈ levelCell N (r + s) :=
  ⟨add_mem a.1 b.1, (size_add_le ..).trans_lt (add_lt_add a.2 b.2)⟩
theorem isOpen_unitCell : IsOpen unitCell := isOpen_levelCell one_ne_zero
theorem unitCell_mem_nhds : unitCell ∈ 𝓝 0 := levelCell_mem_nhds one_ne_zero one_pos
theorem isCompact_closedCell (N r) : IsCompact {u | u ∈ Addr.multiples N ∧ size u ≤ r} := by
  convert ((isCompact_closedBall 0 r).image continuous_re).add (Addr.isCompact_lattice (N := N))
  refine Set.Subset.antisymm (fun u h => ⟨_, ⟨realPart₂ u, mem_closedBall_zero_iff.2 h.2, rfl⟩, _, addrFinitePart_mem_lattice.2 h.1, realAddress_add_addrFinitePart u⟩) ?_
  rintro _ ⟨_, ⟨v, h, rfl⟩, f, m, rfl⟩
  exact ⟨add_mem (re_mem_multiples _ _) m.2, by simpa [size_eq, realPart₂_eq_zero.2 m.1] using h⟩

theorem exists_levelCell_subset_add {V : Set Addr} (h : V ∈ 𝓝 0) : ∃ r > 0, r ≤ 1 ∧ ∀ N, levelCell N r ⊆ V + Addr.lattice N := by
  obtain ⟨r, p, h⟩ := exists_re_mem h
  exact ⟨min r 1, by positivity, min_le_right .., fun N u m => ⟨_, h (realPart₂ u) (m.2.le.trans (min_le_left ..)), _, addrFinitePart_mem_lattice.2 m.1, realAddress_add_addrFinitePart u⟩⟩
theorem exists_levelCell_subset {V : Set Addr} (h : V ∈ 𝓝 0) : ∃ N ≠ 0, ∃ r > 0, levelCell N r ⊆ V := by
  obtain ⟨W, h, a⟩ := exists_nhds_zero_half h
  obtain ⟨r, p, -, b⟩ := exists_levelCell_subset_add h
  obtain ⟨N, n, c⟩ := exists_lattice_subset h
  exact ⟨N, n, r, p, (b N).trans (Set.add_subset_iff.2 fun x m y k => a x m y (c y k))⟩

theorem volume_ne_top_of_subset (h : c ⊆ levelCell N r) : volume c ≠ ⊤ :=
  measure_ne_top_of_subset (fun _ m => by exact ⟨(h m).1, (h m).2.le⟩) (isCompact_closedCell N r).measure_ne_top
theorem volume_levelCell_pos (h : N ≠ 0) (p : 0 < r) : 0 < volume.real (levelCell N r) :=
  ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ (levelCell_mem_nhds h p)).ne' (volume_ne_top_of_subset subset_rfl)

def dilSet (k : ℤ) (c : Set Addr) : Set Addr := {u | u * (dil ^ k).1.1 ∈ c}

theorem mem_dilSet : u ∈ dilSet i c ↔ u * (dil ^ i).1.1 ∈ c := .rfl
@[simp] theorem dilSet_zero (c) : dilSet 0 c = c := by simp [dilSet]
theorem isOpen_dilSet (k) (h : IsOpen c) : IsOpen (dilSet k c) := h.preimage (continuous_mul_const _)
theorem mem_dilSet_levelCell : u ∈ dilSet i (levelCell N r) ↔ u ∈ Addr.multiples N ∧ ‖dilRe i (realPart₂ u)‖ < r :=
  and_congr mul_dil_mem_multiples (by rw [size_eq, realPart₂_mul_dil])
theorem dilSet_levelCell_mono (h : i ≤ j) : dilSet i (levelCell N r) ⊆ dilSet j (levelCell N r) := fun _ m =>
  mem_dilSet_levelCell.2 ((mem_dilSet_levelCell.1 m).imp_right (norm_dilRe_anti h _).trans_lt)
theorem eventually_dilSet_subset (r) (p : 0 < s) : ∀ᶠ k in atBot, ∀ N, dilSet k (levelCell N r) ⊆ levelCell N s := by
  filter_upwards [tendsto_neg_atBot_atTop.eventually (eventually_dilRe_le r (half_pos p))] with k h N u m
  exact (mem_dilSet_levelCell.1 m).imp_right fun l => (half_lt_self p).trans_le' (by simpa [size_eq] using h _ l.le)
theorem volume_dilSet (k c) : volume.real (dilSet k c) = (dilRatio ^ k) ^ 3 * volume.real c := by
  have p := dilRatio_pos
  have e : dilSet k c = (· * (dil ^ k).1⁻¹.1) '' c :=
    (congrFun (Set.image_eq_preimage_of_inverse (g := (· * (dil ^ k).1.1)) (fun _ => Units.inv_mul_cancel_right ..) fun _ => Units.mul_inv_cancel_right ..) c).symm
  rw [measureReal_def, e, Addr.volume_mul_right, map_inv, modulus_dil_zpow, inv_inv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl

theorem exists_tiles (h : N ≠ 0) (M) : ∃ F : Finset Addr, (∀ f ∈ F, f ∈ Addr.lattice M) ∧ ∀ k r, dilSet k (levelCell M r) ⊆ ↑F + dilSet k (levelCell N r) := by
  refine (exists_cosets_lattice h M).imp fun F ⟨a, b⟩ => ⟨a, fun k r u m => ?_⟩
  rw [mem_dilSet_levelCell] at m
  obtain ⟨f, n, h⟩ := b _ (addrFinitePart_mem_lattice.2 m.1)
  refine ⟨f, n, u - f, mem_dilSet_levelCell.2 ⟨addrFinitePart_mem_lattice.1 ?_, ?_⟩, add_sub_cancel ..⟩
  · rwa [map_sub, addrFinitePart_of_mem (a f n).1]
  · simpa [realPart₂_eq_zero.2 (a f n).1] using m.2

theorem exists_re_net {C : Set RealAddress} (h : IsCompact C) : ∃ s : Finset RealAddress, ↑s ⊆ C ∧ (∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 < ‖x - y‖) ∧ ∀ x ∈ C, ∃ y ∈ s, ‖x - y‖ ≤ 1 := by
  obtain ⟨t, -, f, c⟩ := Metric.exists_finite_isCover_of_isCompact (ε := 1 / 2) (by simp) h
  have n : Metric.packingNumber 1 C ≠ ⊤ := by
    simpa using (((Metric.packingNumber_two_mul_le_externalCoveringNumber _ C).trans c.externalCoveringNumber_le_encard).trans_lt f.encard_lt_top).ne
  have f := Set.encard_ne_top_iff.1 (Metric.encard_maximalSeparatedSet n ▸ n)
  refine ⟨f.toFinset, by simpa using Metric.maximalSeparatedSet_subset, fun x a y b n => ?_, fun x m => ?_⟩
  · simpa [edist_dist, dist_eq_norm, -ofReal_norm] using Metric.isSeparated_maximalSeparatedSet (f.mem_toFinset.1 a) (f.mem_toFinset.1 b) n
  · simpa [dist_eq_norm] using Metric.isCover_iff_subset_iUnion_closedBall.1 (Metric.isCover_maximalSeparatedSet n) m

theorem volume_le_of_cover {n : ℕ} {A : Set Addr} {u : Fin n → Addr} (p : 0 < volume.real c) (h : ∀ x ∈ A, ∃ i, x - u i ∈ c) : volume.real A ≤ n * volume.real c := by
  have k : A ⊆ ⋃ i, (· + -u i) ⁻¹' c := fun x m => by simpa [sub_eq_add_neg] using h x m
  replace k := (measure_mono (μ := volume) k).trans (measure_iUnion_fintype_le ..)
  simp only [measure_preimage_add_right, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at k
  simpa [measureReal_def] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.toReal_pos_iff.1 p).2.ne) k

theorem exists_packing : ∃ κ > 0, ∀ a b : ℤ, ∃ (n : ℕ) (u : Fin n → RealAddress), (∀ i, ‖dilRe b (u i)‖ ≤ 1) ∧
    (∀ i j, i ≠ j → ∃ k ∈ Finset.Icc a b, dilRe k (u i - u j) ∈ shell) ∧ ∀ c, κ * volume.real c * (dilRatio ^ b) ^ 3 ≤ n * volume.real (dilSet a c) := by
  have p := volume_levelCell_pos one_ne_zero two_pos
  refine ⟨_, div_pos (volume_levelCell_pos one_ne_zero one_half_pos) p, fun a b => ?_⟩
  obtain ⟨s, m, d, h⟩ := exists_re_net ((isCompact_closedBall (0 : RealAddress) (1 / 2)).image (dilRe (a - b)).continuous)
  let u i := dilRe (-a) (s.equivFin.symm i)
  have l i : ‖dilRe b (u i)‖ ≤ 1 / 2 := by
    obtain ⟨v, l, e⟩ := m (s.equivFin.symm i).2
    simpa [u, ← e, sub_eq_add_neg] using l
  refine ⟨_, u, fun i => by linarith [l i], fun i j n => ?_, fun c => ?_⟩
  · refine (exists_mem_shell_between (i := a) (j := b) ?_ ?_).imp fun k h => ⟨Finset.mem_Icc.2 ⟨h.1.le, h.2.1⟩, h.2.2⟩
    · simpa [u] using d _ (s.equivFin.symm i).2 _ (s.equivFin.symm j).2 (Subtype.coe_injective.ne (s.equivFin.symm.injective.ne n))
    · grw [map_sub, norm_sub_le, l, l]; norm_num
  have k := volume_le_of_cover (A := dilSet b (levelCell 1 (1 / 2))) (c := dilSet a (levelCell 1 2)) (u := fun i => re (u i))
    (by rw [volume_dilSet]; exact mul_pos (pow_pos (zpow_pos dilRatio_pos _) _) p) fun x m => by
      rw [mem_dilSet_levelCell] at m
      obtain ⟨y, n, h⟩ := h _ ⟨_, mem_closedBall_zero_iff.2 m.2.le, rfl⟩
      exact ⟨s.equivFin ⟨y, n⟩, mem_dilSet_levelCell.2 ⟨sub_mem m.1 (re_mem_multiples _ _), by simpa [u] using h.trans_lt one_lt_two⟩⟩
  rw [volume_dilSet b, volume_dilSet a] at k
  rw [volume_dilSet, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ p]
  generalize volume.real (levelCell 1 2) = x, volume.real (levelCell 1 (1 / 2)) = y at k ⊢
  linarith only [mul_le_mul_of_nonneg_right k (measureReal_nonneg (μ := volume) (s := c))]

end SteinbergRankThree.Separation

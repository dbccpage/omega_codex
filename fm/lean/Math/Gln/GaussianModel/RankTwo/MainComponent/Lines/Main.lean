import Gln.GaussianModel.RankTwo.MainComponent.Lines.SliceStep

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology MeasureTheory

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {κ : I → ℝ} {N V : Fam K P I} {Y : I → K.Mod Unit}
  {S : I → Set Site} {a b k A θ : ℝ} [Unbounded (𝒰 : Filter I)] [Rows 𝓢 𝒰] [OppositeSectionBounds 𝓢 𝒰] [Maximum 𝓢 𝒰] [Curve 𝓢 𝒰] [Pencils 𝓢 𝒰] [Diagonal 𝓢 𝒰]

namespace Surface.IsFrame
variable (h : 𝓢.IsFrame 𝒰 N.familySample κ a b)
include h

theorem matching (v : 𝓢.Rect 𝒰 V.familySample A 0) (f : 𝓢.IsFrame 𝒰 (N * V).familySample κ (a + A) b) (o : N.IsSupportedOn S) (o' : V.IsSupportedOn Sᶜ) (y : ∀ i, Lies (S i) (Y i))
    (l : Y ≤ N.lat) (hk : 0 ≤ k) : A * 𝓢.dim 𝒰 κ N Y 0 k ≤ (a + b) * 𝓢.dim 𝒰 κ (N * V) (Y ⊓ V.lat) 0 k := by
  wlog s : ∀ i, (S i).Countable generalizing S
  · obtain ⟨T, t, n, z⟩ := N.exists_on Y
    exact this (S := S ⊓ T) ⟨fun i => On.inter (o.source i) (n.source i), fun i z => On.inter (o.kernel i z) (n.kernel i z)⟩
      (o'.mono (compl_le_compl inf_le_left)) (fun i => Lies.inter (y i) (z i)) fun i => (t i).mono Set.inter_subset_right
  have e := h.sized; have e' := f.sized; have l' := Fam.inf_le_lat l V
  have p := mul_nonneg (add_nonneg h.flat.fst_nonneg h.flat.snd_nonneg) (e'.dim_nonneg (𝒰 := 𝒰) (Y ⊓ V.lat) 0 k)
  obtain rfl | hA := v.fst_nonneg.eq_or_lt
  · rwa [zero_mul]
  obtain rfl | hk := hk.eq_or_lt
  · rwa [e.dim_eq_zero (has_zero l), mul_zero]
  have sum {θ} (hθ : 0 < θ) (n : ℕ) : A * 𝓢.dim 𝒰 κ N Y 0 (n * θ) ≤ (a + b + 142 * θ) * 𝓢.dim 𝒰 κ (N * V) (Y ⊓ V.lat) 0 (n * θ) := by
    induction n with
    | zero => simp [e.dim_eq_zero (has_zero l), e'.dim_eq_zero (has_zero l')]
    | succ n ih =>
      have z := (e.has_largest 0 (n * θ)).of_le e.toEven (inf_le_right (a := Y))
      have y (i) : Lies (S i) ((Y ⊓ e.largest 0 (n * θ)) i) := Class.inf _ (y i) (e.lies_largest o ..)
      have := e'.dim_le_add_length (inf_le_left.trans l') ((LengthLe.of_le e'.toScaled (inf_le_inf_right _ inf_le_left)).inf
        ((e'.isLargest ..).ge (z.mul_lat v.toEven o o' y))) 0 (n * θ + θ)
      rw [Nat.cast_succ, add_one_mul, e.dim_add (e.isLargest 0 (n * θ)) l le_rfl (by linarith), e'.dim_add (e'.isLargest 0 (n * θ)) l' le_rfl (by linarith),
        mul_add, mul_add]
      exact add_le_add ih <| (h.matching_slice (by positivity) hθ v f.flat s o o' y z hA).trans <|
        mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.flat.fst_pos, h.flat.snd_pos])
  have t := (((tendsto_const_div_atTop_nhds_zero_nat k).const_mul 142).const_add (a + b)).mul_const (𝓢.dim 𝒰 κ (N * V) (Y ⊓ V.lat) 0 k)
  rw [mul_zero, add_zero] at t
  refine ge_of_tendsto t <| (eventually_gt_atTop 0).mono fun n p => ?_
  simpa only [mul_div_cancel₀ k (by positivity : (n : ℝ) ≠ 0)] using sum (θ := k / n) (by positivity) n

theorem slope_le (hk : k ∈ Set.Icc 0 (min a b)) (hθ : 0 < θ) {n : ℕ} (p : 0 < n) : 𝓢.dim 𝒰 κ N N.lat 0 (k + θ) - 𝓢.dim 𝒰 κ N N.lat 0 k ≤
    θ * ((k + θ + 20 * n * θ) * (a + b - k + 141 * θ + (k + θ) / n)) := by
  obtain ⟨hk, u⟩ := hk
  have sum {δ} (hδ : 0 ≤ δ) (j : ℕ) (l : j * δ ≤ k + θ) :
      𝓢.SliceLe 𝒰 a b k θ (k + θ - j * δ) (θ * (δ + 20 * θ) * j * (a + b + 142 * θ - δ * (j - 1))) := by
    induction j with
    | zero => simpa using sliceLe_self hk hθ
    | succ j ih =>
      push_cast at l ⊢
      convert (ih (by linarith)).step hk hθ u (τ := k + θ - (j + 1) * δ) ⟨by linarith, sub_le_self _ (by positivity)⟩ (by linarith) using 1; ring
  have q : n * ((k + θ) / n) = k + θ := by field_simp
  have := sum (by positivity) n q.le
  rw [q, sub_self] at this
  rw [← h.sized.dim_largest le_rfl (by linarith)]
  exact (this h (h.sized.has_largest 0 k) order_zero).trans_eq (by field_simp; ring)

theorem dim_gauss_le (hk : k ∈ Set.Icc 0 (min a b)) : 𝓢.dim 𝒰 κ N N.lat 0 k ≤ ∫ u in 0..k, u * (a + b - u) := by
  have d (x) := (Continuous.integral_hasStrictDerivAt (f := fun u => u * (a + b - u)) (by fun_prop) 0 x).hasDerivAt
  have e := h.sized
  refine image_le_of_liminf_slope_right_le_deriv_boundary (f := 𝓢.dim 𝒰 κ N N.lat 0) (LipschitzOnWith.of_le_add_mul' (a * b) fun x _ y p => ?_).continuousOn
    (by simp [e.dim_eq_zero (has_zero le_rfl)]) (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => (d x).hasDerivWithinAt) (fun x p r l => ?_) hk
  · rw [← h.flat.dim_add_const le_rfl p.1 dist_nonneg]
    exact e.dim_mono le_rfl le_rfl (fun _ => by simp) (sub_le_iff_le_add'.1 (le_abs_self _))
  obtain ⟨n, l, q⟩ := (((((tendsto_const_div_atTop_nhds_zero_nat x).const_add (a + b - x)).const_mul x).eventually_lt_const
    (u := r) (by simpa)).and (eventually_gt_atTop 0)).exists
  have c : Continuous fun z : ℝ => (z + 20 * n * (z - x)) * (a + b - x + 141 * (z - x) + z / n) := by fun_prop
  refine Eventually.frequently ?_
  filter_upwards [nhdsWithin_le_nhds ((c.tendsto x).eventually_lt_const (u := r) (by simpa)), self_mem_nhdsWithin] with z l (u : x < z)
  refine lt_of_le_of_lt ?_ l
  rw [slope_def_field, div_le_iff₀' (sub_pos.2 u)]
  simpa only [add_sub_cancel] using h.slope_le (Set.Ico_subset_Icc_self p) (sub_pos.2 u) q

end Surface.IsFrame

instance lines : Lines 𝓢 𝒰 where
  matching h := h.matching
  dim_le {N κ a b Y k m} h hY p q u := by
    set x := (k - ∫ Λ, m Λ) * 𝓢.gaussShare 𝒰 N Y k
    have ab := add_pos h.flat.fst_pos h.flat.snd_pos
    obtain ⟨S, s, o, y⟩ := N.exists_on Y
    rw [mul_assoc, ← div_le_iff₀' ab]
    refine le_of_forall_pos_le_add fun ε e => ?_
    obtain ⟨A, H, hA, big⟩ := (((tendsto_atTop_add_const_left _ a tendsto_id).eventually (Curve.dim_le (𝓢 := 𝓢) (𝒰 := 𝒰) h.flat.snd_pos p q u _
      (half_pos e))).and ((eventually_gt_atTop 0).and (eventually_ge_atTop (a * (x + ε / 2) / (ε / 2))))).exists
    obtain ⟨V, o', v, f⟩ := h.exists_block o s hA
    have H : _ ≤ A * (x + ε) := (H _ κ _ f (hY.mul_lat v.toEven o o' y)).trans <| by
      rw [v.gaussShare_mul o o' y hY.le, id]; linarith [(div_le_iff₀ (half_pos e)).1 big]
    have := h.matching v f o o' y hY.le ((integral_nonneg p).trans u)
    grw [H] at this
    exact (div_le_iff₀' ab).2 (le_of_mul_le_mul_left (this.trans_eq (mul_left_comm ..)) hA)

instance exact : Exact 𝓢 𝒰 where
  dim_eq {N κ a b k m} h u p := by
    obtain ⟨Λ⟩ := nonempty_of_isProbabilityMeasure (volume : Measure Lattices.Lat)
    have hk := (p Λ).1.trans (p Λ).2
    have i (s t) : IntervalIntegrable (density a b k) volume s t := Continuous.intervalIntegrable (by unfold density; simp only [posPart_def]; fun_prop) ..
    have low := OppositeSectionBounds.raise (m := 0) (m' := m) h hk le_rfl fun Λ => (p Λ).1
    have high := OppositeSectionBounds.raise (m := m) (m' := k) h hk (fun Λ => (p Λ).1) fun Λ => (p Λ).2
    have sum := integral_add (m.integrable_comp fun x => ∫ τ in 0..x, density a b k τ) (m.integrable_comp fun x => ∫ τ in x..k, density a b k τ)
    have all : ∫ τ in 0..k, density a b k (k - τ) = ∫ u in 0..k, (a * b - u * (a + b - u)) := intervalIntegral.integral_congr fun τ l => by
      rw [Set.uIcc_of_le hk] at l; rw [le_min_iff] at u
      rw [density, posPart_eq_self.2 (by linarith [l.2]), posPart_eq_self.2 (by linarith [l.2])]; ring
    rw [intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_sub intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) ..)] at all
    simp only [intervalIntegral.integral_add_adjacent_intervals (i ..) (i ..), integral_const, probReal_univ, smul_eq_mul, sub_self, sub_zero,
      intervalIntegral.integral_const, SimpleFunc.const_apply, SimpleFunc.coe_zero, Pi.zero_apply, h.flat.dim_const hk le_rfl] at low high sum all
    linarith [h.dim_gauss_le ⟨hk, u⟩]

end RankTwoForms.Component

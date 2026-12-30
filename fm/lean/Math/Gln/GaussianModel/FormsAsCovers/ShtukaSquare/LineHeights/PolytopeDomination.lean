import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LineHeights.TwoCountings
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SmallSystems

namespace FormsAsCovers.Blur.Lines
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology Powers
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Variety (late)
open Grand.Volume (Exact Rep vol)
open Grand.Toric (points)
open scoped Pointwise Grand.Volume

variable {𝓕 : Factor} {H : Count.Sizes 𝓕.k} {d : ℕ} {B N M : ℕ → Sys 𝓕.F} {X : Sys 𝓕.F} {P G : Val 𝓕.E → ℝ} {v c ε δ Λ : ℝ}

structure IsFull (N : ℕ → Sys 𝓕.F) (P : Val 𝓕.E → ℝ) : Prop where
  polytope : IsPolytope P
  fills : 𝓕.isUnits.Fills 𝓕.stable N (points P)

noncomputable abbrev grow (s : ℕ) (N : ℕ → Sys 𝓕.F) : ℕ → Sys 𝓕.F := fun n => 𝓕.φ.flow s (N n)

theorem IsFull.mul (a : IsFull N P) (b : IsFull M G) : IsFull (N * M) (P + G) :=
  ⟨a.1.add b.1, by rw [Toric.points_add a.1 b.1]; exact a.2.mul b.2⟩

theorem IsFull.flow (a : IsFull N P) {s : ℕ} (p : 0 < s) : IsFull (grow s N) ((s : ℝ) • P) := ⟨a.1.natCast_smul s, by
  have q : (0 : ℚ) < s := Nat.cast_pos.2 p
  simpa only [← Volume.points_smul q, Rat.cast_natCast] using a.2.flow q⟩

theorem IsFull.hull_eq (a : IsFull N P) (z : 0 ≤ Λ) : 𝓕.stable.hull N Λ = min (vol 𝓕.numbers P) Λ := a.2.hull_eq a.1 z

theorem exists_under (R : 𝓕.Ruler) (x : X.Over 𝓕.k ⊤) (p : 0 < ε) :
    ∃ b > 0, ∀ M, Systems 𝓕.k late M → ∀ Λ ≥ 0, 𝓕.stable.hull ((fun _ => X) * M) Λ ≤ 𝓕.stable.hull (grow b R.X * M) Λ + ε * Λ := by
  obtain ⟨δ, q, h⟩ := R.exists_ratio one_pos p
  obtain ⟨b, b0, small⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually (Sizes.eventually_tilt_flow 𝓕.stable.scales x q))).exists
  have z : (0 : ℝ) < b := Nat.cast_pos.2 b0
  obtain ⟨Z, neg, h⟩ := h (fun _ => 𝓕.φ.flow (b : ℝ)⁻¹ X) (.of_forall fun _ => ⟨𝓕.φ.over_flow _ x, small⟩)
  replace neg := neg.flow 𝓕.stable.scales z
  refine ⟨b, b0, fun M m Λ l => ?_⟩
  have w : Systems 𝓕.k late (grow b R.X * M) := (R.fills.systems.flow ..).mul m
  obtain ⟨P, κ, r, r'⟩ := 𝓕.stable.exists_reads₂ ((Systems.const x).mul m) (neg.systems.mul w)
  rw [← 𝓕.stable.hull_negligible neg w l]
  refine le_of_tendsto_of_tendsto (r.tendsto l) ((r'.tendsto l).add_const _) ?_
  filter_upwards [h, m, r.negligible.systems] with n h m o
  have κ0 := r.pos n
  have c : Sys.Covers 𝓕.k ε (𝓕.φ.flow b (Z n * R.along 1 n)) (𝓕.φ.flow b (𝓕.φ.flow (b : ℝ)⁻¹ X)) :=
    (h.emb (k := 𝓕.k) (σ := 𝓕.φ.emb b) fun m => (𝓕.φ.emb_const _ m).symm ▸ m).covers
  rw [map_mul, 𝓕.φ.flow_flow z (inv_pos.2 z), mul_inv_cancel₀ z.ne', Factor.Ruler.along, Rat.cast_one, 𝓕.φ.flow_one, 𝓕.φ.flow_one] at c
  have := c _ (o.mul m) (Λ * κ n) (by positivity)
  rw [mul_left_comm X, mul_left_comm _ (P n), mul_assoc _ _ (M n)] at this
  exact (div_le_div_of_nonneg_right this κ0.le).trans_eq (by rw [add_div, ← mul_assoc ε, mul_div_cancel_right₀ _ κ0.ne']; rfl)

variable (𝓢 : Count.Stable 𝓕.φ H late d) (le : H ⊆ 𝓕.H) (d0 : d ≠ 0) (R : 𝓕.Ruler) (v0 : 0 < v) (e : ∀ Λ ≥ 0, 𝓢.hull R.X Λ = min v Λ) (legs : IsFull B G)
  (neg : H.Negligible late B) (c0 : 0 < c) (lim : ∀ s : ℕ, Tendsto (fun T : ℕ => vol 𝓕.numbers ((s : ℝ) • R.Q + (T : ℝ) • G) / T ^ 2) atTop (𝓝 (s ^ d * c)))
include le d0 v0 e legs neg c0 lim

theorem exists_absorbs (q : 0 < ε) (one : 20 * ε ≤ 1) : ∃ δ > 0, ∀ X : Sys 𝓕.F, X.Over 𝓕.k ⊤ → H.tilt X 1 ≤ δ → ∃ T > (0 : ℕ), ∃ w > 0,
    w = vol 𝓕.numbers (R.Q + (T : ℝ) • G) ∧ 𝓕.stable.hull ((fun _ => X) * (R.X * grow T B)) (2 * w) ≤ (1 + 4 * (20 * ε)) * w := by
  have full : IsFull R.X R.Q := ⟨R.polytope, R.fills⟩
  have w := R.fills.systems
  refine (𝓢.small (Λ := 2 / ε ^ 4 * v) (ε := ε ^ 3 * v) w (by positivity) (by positivity)).imp fun δ => .imp_right fun small X x tiny => ?_
  replace small := (small (fun _ => X) (.of_forall fun _ => ⟨x, tiny⟩)).trans (add_le_add ((e _ (by positivity)).trans_le (min_le_left ..)) le_rfl)
  have sys : Systems 𝓕.k late fun _ => X := .const x
  obtain ⟨b, b0, under⟩ := exists_under R x (ε := ε ^ 5 / 4) (by positivity)
  obtain ⟨a, near⟩ := ((((tendsto_const_nhds (x := (b + 1 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).add_const 1).pow d
    |>.eventually_lt_const (u := 1 + ε ^ 5 / 2) (by rw [zero_add, one_pow, lt_add_iff_pos_right]; positivity)).exists
  obtain ⟨s, s0, eq⟩ : ∃ s > (0 : ℕ), (2 : ℝ) ^ a = s := ⟨2 ^ a, by positivity, by simp⟩
  have z : (0 : ℝ) < s := Nat.cast_pos.2 s0
  rw [eq, div_add_one z.ne', div_pow, div_lt_iff₀ (by positivity)] at near
  have base := lim 1
  simp only [Nat.cast_one, one_smul, one_pow, one_mul] at base
  obtain ⟨T, T0, pos, lo, hi⟩ := ((eventually_gt_atTop 0).and <| (base.eventually_const_lt c0).and <|
    ((base.const_mul ((s : ℝ) ^ d)).eventually_lt (lim (1 + s)) (by gcongr; omega)).and <|
    (lim (b + 1 + s)).eventually_lt (base.const_mul ((1 + ε ^ 5 / 2) * s ^ d)) (by push_cast; gcongr)).exists
  have T2 : (0 : ℝ) < T ^ 2 := by positivity
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right T2] at lo hi
  replace pos := (div_pos_iff_of_pos_right T2).1 pos
  have thin : H.Negligible late (grow T B) := neg.flow 𝓢.scales (Nat.cast_pos.2 T0)
  have same {Λ} (l : 0 ≤ Λ) : 𝓢.hull ((fun _ => X) * (R.X * grow T B)) Λ = 𝓢.hull ((fun _ => X) * R.X) Λ := by
    rw [← mul_assoc, mul_comm, 𝓢.hull_negligible thin (sys.mul w) l]
  have all := (full.mul (legs.flow T0)).mul (full.flow s0)
  refine ⟨T, T0, _, pos, rfl, hull_le_of_meter (M := grow s R.X) (t := s ^ d) 𝓢 𝓕.stable le (sys.mul (w.mul thin.systems)) (w.flow ..) v0 pos (by positivity) q one
    ((same (by positivity)).trans_le small) (((e v v0.le).trans (min_self v)).ge.trans ((𝓢.hull_le_mul_left w sys v0.le).trans (same v0.le).ge)) (fun Λ l => ?_) ?_ ?_⟩
  · have := 𝓢.hull_dyadic_min w e a l
    unfold Scaling.dyadic at this; rwa [zpow_natCast, eq] at this
  · rw [mul_assoc (fun _ => X)]
    refine le_trans ?_ (𝓕.stable.hull_le_mul_left all.2.systems sys (by positivity))
    rw [all.hull_eq (by positivity)]
    exact le_min (lo.le.trans_eq (congrArg _ (by push_cast; module))) le_rfl
  · rw [mul_assoc (fun _ => X)]
    refine (under _ all.2.systems _ (by positivity)).trans ?_
    grw [((full.flow b0).mul all).hull_eq (by positivity), min_le_left]
    rw [show (b : ℝ) • R.Q + (R.Q + (T : ℝ) • G + (s : ℝ) • R.Q) = ((b + 1 + s : ℕ) : ℝ) • R.Q + (T : ℝ) • G by push_cast; module]
    linarith

set_option maxHeartbeats 800000 in
theorem exists_covers {Ω : Lin} [Tensor Ω] [Complete Ω] [Laurent.Products Ω] {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding 𝓕.F Ω}
    (const : ∀ {ι : Type} [Finite ι] {A : 𝓕.F.Sub ι}, 𝓕.k A → k (σ A)) (base : ∀ T > 0, ∀ i, Sys.Covers k 0 1 (sysMap σ (grow T B i))) (p : 0 < δ)
    (w : 𝓕.H.Within late R.X 1 (δ / 3)) : ∃ η > 0, ∀ X A, Rep 𝓕.k X A → 1 ∈ A → H.tilt X 1 ≤ η →
      ∃ Y : Sys 𝓕.F, (Y.Over 𝓕.k ⊤ ∧ 𝓕.H.tilt Y 1 ≤ δ) ∧ Sys.Covers k δ (sysMap σ Y) (sysMap σ X) := by
  obtain ⟨θ, t, move⟩ := 𝓕.exists_precision p
  obtain ⟨ε, q, a, b⟩ : ∃ ε > 0, ε ≤ θ / 100 ∧ ε ≤ 1 / 20 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine (exists_absorbs 𝓢 le d0 R v0 e legs neg c0 lim q (by linarith)).imp fun η => .imp_right fun few X A rep one small => ?_
  obtain ⟨T, T0, u, u0, eq, few⟩ := few X (rep.over one) small
  have all := IsFull.mul ⟨R.polytope, R.fills⟩ (legs.flow T0)
  obtain ⟨V, r, o, -⟩ := all.2.holds
  obtain ⟨g, off⟩ := Volume.exists_separatedFamilies_smul (fun _ => A) V
  have one' := Volume.one_le_copy (Z := fun _ : ℕ => A) (fun _ => Finset.one_subset.2 one) g
  have mult : (Volume.counter 𝓕.stable).HasMult V u := fun Λ z => (Volume.tail_eq _ r o z).trans (eq ▸ all.hull_eq z.le)
  obtain ⟨Z, ⟨P, r', o', thin⟩, apt, frac⟩ := move _ V V u u mult mult u0 o off off (by
    rw [sup_eq_left.2 ((Volume.le_mul_of_one one' V).trans off.commute.eq.ge), ← two_mul]
    refine ((Volume.tail_eq 𝓕.stable (X := (fun _ => X) * (R.X * grow T B)) (fun i => (rep.copy (g i)).mul (r i) (off.1 i))
      (one'.trans (Volume.le_mul_of_one o _)) (by positivity)).trans_le few).trans_lt ?_
    grw [a]; linarith [mul_pos t u0]) V
  obtain ⟨i, frac, tiny⟩ := (frac.and ((w.mul (thin _ (div_pos p three_pos)) zero_le_one).mono (s' := δ) (by linarith))).exists
  have cov := Vol.covers_of_frac (Frac.emb const frac) (rep_emb const (rep.copy (g i))) (rep_emb const ((r i).mul (r' i) (apt.1 i)))
    (Finset.mem_image.2 ⟨1, Finset.one_subset.1 (one' i), map_one _⟩) (Finset.mem_image.2 ⟨1, Finset.one_subset.1 (o.trans (Volume.le_mul_of_one o' V) i), map_one _⟩)
  refine ⟨R.X i * P i, tiny, fun M m Λ z => (cov M m Λ z).trans (add_le_add ?_ le_rfl)⟩
  have := base T T0 i (sysMap σ (R.X i * P i) * M) ((over_emb const tiny.1).mul m) Λ z
  rw [one_mul, zero_mul, add_zero, ← mul_assoc, ← map_mul, mul_left_comm, ← mul_assoc] at this
  exact this

end FormsAsCovers.Blur.Lines

import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.Levi
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.Jordan
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LevelsAndLattice

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open Filter Topology Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] [Datum] {s : Split ℚ_[p]} {H : Subgroup G} {g k : G} {x y : ℚ_[p]} {N : ℕ}

theorem isProfinite_level : IsProfinite (G.level N) := fun V v => by
  obtain ⟨M, n, l⟩ := G.exists_level_subset v
  have : CompactSpace (G.level N) := isCompact_iff_compactSpace.1 G.isCompact_level
  have o : IsOpen ((G.level M).subgroupOf (G.level N) : Set (G.level N)) := Subgroup.isOpen_of_mem_nhds _ (g := 1) <| by
    filter_upwards [(continuous_subtype_val.tendsto (1 : G.level N)).eventually (G.eventually_level n)] with g h
    simpa [G.realPart_of_level g.2, Subgroup.mem_subgroupOf] using h
  have := Subgroup.quotient_finite_of_isOpen _ o
  exact ⟨G.level M, Subgroup.index_ne_zero_of_finite, l⟩

variable (s) in
def elliptic : Set G := {g | ‖s.slAt g 2 2 - s.slAt g 1 1‖ ≤ ‖(p : ℚ_[p])‖ ∧ ‖s.slAt g 1 2‖ = ‖(p : ℚ_[p])‖ ∧ ‖s.slAt g 2 1‖ = 1}

theorem isClopen_elliptic : IsClopen (elliptic s) := by
  have n := norm_ne_zero_iff.2 (prime_ne (p := p))
  convert ((IsUltrametricDist.isClopen_closedBall 0 n).preimage ((continuous_entry (s := s) 2 2).sub (continuous_entry (s := s) 1 1))).inter
    (((IsUltrametricDist.isClopen_sphere 0 n).preimage (continuous_entry (s := s) 1 2)).inter
      ((IsUltrametricDist.isClopen_sphere 0 one_ne_zero).preimage (continuous_entry (s := s) 2 1)))
  ext; simp [elliptic]

theorem exists_elliptic (i : s.Integral) (n : ‖(N : ℚ_[p])‖ = 1) : ∃ g ∈ G.level N, g ∈ levi s ∧ g ∈ elliptic s := by
  have e : ‖(1 - p : ℚ_[p])‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm] <;> rw [norm_neg, norm_one]
    exacts [max_eq_left Padic.norm_p_lt_one.le, Padic.norm_p_lt_one.ne']
  have z : (1 - p : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.1 (by simp [e])
  obtain ⟨c, v⟩ : ∃ c : SL(3, ℚ_[p]), c.1 = !![(1 - p : ℚ_[p])⁻¹, 0, 0; 0, 1, p; 0, 1, 1] := ⟨⟨_, by simp [det_fin_three]; field_simp⟩, rfl⟩
  refine ⟨s.sl c, i.sl_mem_level (fun i k => ?_) n, ?_, ?_⟩
  · rw [v]; fin_cases i <;> fin_cases k <;> simp [e, -Padic.norm_p, Padic.norm_p_lt_one.le]
  · rw [mem_levi_iff, s.slAt_sl, v]; simp
  · rw [elliptic, Set.mem_ofPred, s.slAt_sl, v]; simp

theorem form_ne_zero (h : g ∈ elliptic s) (n : ¬(x = 0 ∧ y = 0)) :
    x * (s.slAt g 2 1 * x + s.slAt g 2 2 * y) - y * (s.slAt g 1 1 * x + s.slAt g 1 2 * y) ≠ 0 := fun z => by
  obtain ⟨a, b, c⟩ := h
  generalize s.slAt g = M at *
  have q := Padic.norm_p_lt_one (p := p)
  have r := norm_pos_iff.2 (prime_ne (p := p))
  have y₀ : y ≠ 0 := by rintro rfl; simp_all [norm_ne_zero_iff.1 (c ▸ one_ne_zero : ‖M 2 1‖ ≠ 0)]
  obtain ⟨t, rfl⟩ : ∃ t, x = t * y := ⟨x / y, by field_simp⟩
  have e : M 1 2 = t * (M 2 1 * t + (M 2 2 - M 1 1)) := mul_left_cancel₀ (mul_ne_zero y₀ y₀) (by linear_combination -z)
  rw [e, norm_mul] at b
  obtain l | l := le_or_gt ‖t‖ ‖(p : ℚ_[p])‖
  · have : ‖M 2 1 * t + (M 2 2 - M 1 1)‖ ≤ ‖(p : ℚ_[p])‖ := (IsUltrametricDist.norm_add_le_max ..).trans (max_le (by rwa [norm_mul, c, one_mul]) a)
    nlinarith [norm_nonneg t]
  · rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_mul, c, one_mul]; exact (a.trans_lt l).ne'), norm_mul, c, one_mul,
      max_eq_left (a.trans l.le)] at b
    refine l.not_ge ?_
    rw [Padic.norm_p, ← _root_.zpow_neg_one, Padic.norm_le_pow_iff_norm_lt_pow_add_one]; norm_num; nlinarith

section
variable (c : IsClosed (H : Set G)) (n : slopeAt s ∈ Subgroup.normalizer (H : Set G))
include c n

theorem line_mem (h : unip s x y ∈ H) (t : ℚ_[p]) : unip s (t * x) (t * y) ∈ H := by
  have nat (j : ℕ) : unip s (j * x) (j * y) ∈ H := by
    induction j with
    | zero => simp
    | succ j m => simpa [add_mul, unip_mul] using mul_mem m h
  have int (t : ℤ_[p]) : unip s (t * x) (t * y) ∈ H := PadicInt.denseRange_natCast.induction_on t
    (c.preimage (continuous_unip (continuous_subtype_val.mul_const x) (continuous_subtype_val.mul_const y))) nat
  obtain ⟨j, l⟩ := (((tendsto_cube (p := p)).mul_const t).norm.eventually_le_const (u := 1) (by simp)).exists
  have := (Subgroup.mem_normalizer_iff.1 (pow_mem n j) _).1 (int ⟨_, l⟩)
  rw [slope_unip] at this; simpa [mul_assoc, (Fact.out : p.Prime).ne_zero] using this

theorem unip_mem (h : unip s x y ∈ H) (z : unip s x y ≠ 1) (m : g ∈ H) (l : g ∈ levi s) (e : g ∈ elliptic s) (u v) : unip s u v ∈ H := by
  have d := form_ne_zero (x := x) (y := y) e fun h => z (by simp [h.1, h.2])
  have k := line_mem c n (conj_unip l ▸ mul_mem (mul_mem m h) (inv_mem m)) (s.slAt g 0 0)
  simp only [mul_div_cancel₀ _ (corner_ne l)] at k
  generalize s.slAt g 1 1 * x + s.slAt g 1 2 * y = x', s.slAt g 2 1 * x + s.slAt g 2 2 * y = y' at d k
  have := mul_mem (line_mem c n h ((u * y' - v * x') / (x * y' - y * x'))) (line_mem c n k ((v * x - u * y) / (x * y' - y * x')))
  rw [unip_mul] at this
  convert this using 2 <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff d] <;> ring

theorem isParabolic_of_radical (h : ∀ x y, k⁻¹ * unip s x y * k ∈ H) {C : Set G} (b : IsCompact C) (l : ∀ g ∈ H, g ∈ levi s → g ∈ C) :
    IsParabolic s k := by
  let A := (s.slAt k⁻¹).1
  have entry (x y i j) : s.slAt (k⁻¹ * unip s x y * k) i j = (1 : M3 ℚ_[p]) i j + (A i 1 * x + A i 2 * y) * s.slAt k 0 j := by
    have : (1 : M3 ℚ_[p]) = A * (s.slAt k).1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, val_unip, this]
    change (A * _ * (s.slAt k).1 : M3 ℚ_[p]) i j = _
    generalize s.slAt k = M, A = A
    simp [mul_apply, Fin.sum_univ_three]; ring
  obtain ⟨x, y, z, i, i₀, d⟩ : ∃ x y, A 0 1 * x + A 0 2 * y = 0 ∧ ∃ i ≠ 0, A i 1 * x + A i 2 * y ≠ 0 := by
    have det : A.det = 1 := (s.slAt k⁻¹).2
    obtain ⟨x, y, z, n⟩ : ∃ x y, A 0 1 * x + A 0 2 * y = 0 ∧ ![0, x, y] ≠ 0 := by
      by_cases z : A 0 1 = 0
      exacts [⟨1, 0, by simp [z], by simp⟩, ⟨-A 0 2, A 0 1, by ring, by simp [z]⟩]
    refine ⟨x, y, z, ?_⟩
    by_contra! e
    refine n (eq_zero_of_mulVec_eq_zero (det ▸ one_ne_zero) (funext fun i => ?_))
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using (eq_or_ne i 0).elim (· ▸ z) (e i)
  suffices ∀ j ≠ 0, s.slAt k 0 j = 0 from ⟨this _ (by decide), this _ (by decide)⟩
  intro j j₀; by_contra e
  refine (b.image (continuous_entry (s := s) i j)).ne_univ (Set.eq_univ_of_forall fun u => ?_)
  let t := (u - (1 : M3 ℚ_[p]) i j) / ((A i 1 * x + A i 2 * y) * s.slAt k 0 j)
  have scale (i) : A i 1 * (t * x) + A i 2 * (t * y) = t * (A i 1 * x + A i 2 * y) := by ring
  have P : IsParabolic s (k⁻¹ * unip s (t * x) (t * y) * k) := by constructor <;> rw [entry, scale, z] <;> simp
  obtain ⟨m, a, lim, same, -⟩ := P.tendsto
  refine ⟨m, l m (c.mem_of_tendsto lim (.of_forall fun _ => (Subgroup.mem_normalizer_iff.1 (zpow_mem n _) _).1 (h ..))) a, ?_⟩
  dsimp only
  rw [same i j (by simp [wt, i₀, j₀]), entry, scale, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero d e)]; ring

end

theorem unip_mem_level (i : s.Integral) (n : ‖(N : ℚ_[p])‖ = 1) (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : unip s x y ∈ G.level N :=
  sl_unip (s := s) ▸ i.sl_mem_level (fun i k => by rw [val_unip]; fin_cases i <;> fin_cases k <;> simp [a, b]) n

theorem IsParabolic.exists_levi (h : IsParabolic s k) (i : s.Integral) (n : ‖(N : ℚ_[p])‖ = 1) :
    ∃ x y, (k ∈ G.level N → unip s x y ∈ G.level N) ∧ unip s x y * k ∈ levi s := by
  have le {g : G} (m : g ∈ G.level N) (a b) : ‖s.slAt g a b‖ ≤ 1 := i.norm_le_one m a b
  have e : s.slAt k 0 0 * s.slAt k⁻¹ 0 0 = 1 := by
    have : ((s.slAt k).1 * (s.slAt k⁻¹).1) 0 0 = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one]; simp
    simpa only [Matrix.mul_apply, Fin.sum_univ_three, h.1, h.2, zero_mul, add_zero] using this
  have small (m : k ∈ G.level N) (a) : ‖-(s.slAt k a 0 * s.slAt k⁻¹ 0 0)‖ ≤ 1 := by
    rw [norm_neg, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (le m ..)).trans (le (inv_mem m) ..)
  refine ⟨_, _, fun m => unip_mem_level i n (small m 1) (small m 2), ?_⟩
  obtain ⟨a, b⟩ := h
  rw [mem_levi_iff, map_mul, Matrix.SpecialLinearGroup.coe_mul, val_unip]
  rw [mul_comm] at e
  generalize s.slAt k = M, s.slAt k⁻¹ = A at a b e
  simp [mul_apply, Fin.sum_univ_three, a, b, mul_assoc, e]

end SteinbergRankThree.Gauss.Parabolic

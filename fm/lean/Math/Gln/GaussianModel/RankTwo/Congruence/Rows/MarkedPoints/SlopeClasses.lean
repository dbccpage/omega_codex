import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.Equidistribution
import Gln.GaussianModel.RankTwo.Lattices.Hecke

noncomputable section
namespace RankTwoForms.Congruence.Rows
open Lattices Filter Topology MeasureTheory Finset
open scoped MatrixGroups

variable {p : RayPrime} {R ε : ℝ} {Λ : Lat} {g h : G}

open Classical in
def disc (p : RayPrime) (j : ℕ) (R : ℝ) (Λ : Lat) (c : Fld) : Finset G := {g ∈ line R Λ | coord g 1 1 ∉ p.asIdeal ∧ p.abv (slope g - c) ≤ ((p : ℝ) ^ j)⁻¹}

theorem neighbour_mul_lower (p : RayPrime) (g : G) (b : FldInt) : neighbour p (g * slide (b * p.inv)) = neighbour p g := by
  simpa only [pow_one] using! mk_slide_heckeMatrix_pow p g b 1

open scoped Classical
variable (p)

theorem exists_index_eq_neighbour (g : G) : ∃ i, neighbourLattice₂ p g i = neighbour p g := (mem_range_neighbour₂ p).2 ⟨g, rfl, rfl⟩

theorem abv_eq_one {a : FldInt} (h : a ∉ p.asIdeal) : p.abv a = 1 := p.notMem_iff_norm.1 h
theorem abv_sub_le (x y : Fld) : p.abv (x - y) ≤ max (p.abv x) (p.abv y) := by simpa [sub_eq_add_neg] using p.isNonarchimedean_abv x (-y)
theorem abv_natCast_le (n : ℕ) : p.abv n ≤ 1 := p.norm_int_le n
theorem padicNorm_sub_le_iff {a b c d : FldInt} {j : ℕ} (x : b ∉ p.asIdeal) (y : d ∉ p.asIdeal) :
    p.abv (a / b - c / d) ≤ ((p : ℝ) ^ j)⁻¹ ↔ b * c - a * d ∈ p.asIdeal ^ j := by
  rw [div_sub_div _ _ (by simp; rintro rfl; simp at x) (by simp; rintro rfl; simp at y), map_div₀, map_mul, abv_eq_one p x, abv_eq_one p y, sub_mem_comm_iff, p.mem_pow_iff_norm]
  simp [p.abv_apply]
theorem padicNorm_lt_iff {x : Fld} (j : ℕ) : p.abv x < ((p : ℝ) ^ j)⁻¹ ↔ p.abv x ≤ ((p : ℝ) ^ (j + 1))⁻¹ := by
  simp only [p.abv_apply, ← zpow_natCast, ← zpow_neg, Padic.norm_le_pow_iff_norm_lt_pow_add_one]; simp
theorem padicNorm_lt_one_iff {x : Fld} : p.abv x < 1 ↔ p.abv x ≤ (p : ℝ)⁻¹ := by simpa using padicNorm_lt_iff p 0

theorem keeps_eq_iff_slope {γ δ : IntMat} (i : δ 1 1 ∉ p.asIdeal) :
    (γ : _ ⧸ keeps p.asIdeal) = δ ↔ γ 1 1 ∉ p.asIdeal ∧ p.abv (γ 0 1 / γ 1 1 - δ 0 1 / δ 1 1) < 1 := by
  by_cases k : γ 1 1 ∈ p.asIdeal
  · have d := γ.det_eq ▸ mt (p.asIdeal.mem_of_dvd γ.det_dvd) p.mu_notMem
    rw [keeps_gen_eq_iff]
    simp only [p.mem_ideal, map_sub, map_mul, map_one] at *
    grind
  · simpa [keeps_eq_iff, padicNorm_lt_one_iff, k] using (padicNorm_sub_le_iff p k i (a := γ 0 1) (c := δ 0 1) (j := 1)).symm
theorem neighbour_eq_mul_iff {δ} : neighbour p g = (basis g * ofInt δ * hop p.leg : G) ↔ (coord g : _ ⧸ keeps p.asIdeal) = δ := by
  rw [← mul_dil_eq_iff p (basis g), basis_mul_coord, neighbour]

theorem padicNorm_slope (i : coord g 1 1 ∉ p.asIdeal) : p.abv (slope g) ≤ 1 := by
  rw [slope, map_div₀, abv_eq_one p i, div_one]; exact p.norm_int_le _
theorem neighbour_eq_none : neighbour p g = neighbourLattice₂ p g none ↔ coord g 1 1 ∈ p.asIdeal := by
  simp [neighbourLattice₂, neighbour_eq_mul_iff p, keeps_eq_iff, turn, -ofInt_fricke]
theorem neighbour_eq_some {b : Fin p} : neighbour p g = neighbourLattice₂ p g (some b) ↔ coord g 1 1 ∉ p.asIdeal ∧ p.abv (slope g - b.1) < 1 := by
  rw [neighbourLattice₂, neighbour_eq_mul_iff p, keeps_eq_iff_slope p (by simpa [turn] using p.asIdeal.one_notMem)]; simp [turn, slope]
theorem neighbour_eq_iff (e : (h : Lat) = g) (i : coord g 1 1 ∉ p.asIdeal) :
    neighbour p h = neighbour p g ↔ coord h 1 1 ∉ p.asIdeal ∧ p.abv (slope h - slope g) < 1 := by
  rw [slope, slope, ← keeps_eq_iff_slope p i, ← neighbour_eq_mul_iff p, e, basis_mul_coord]; rfl

theorem one_le_close_iff {a c : Fld} : 1 ≤ close p a c ↔ p.abv (a - c) ≤ (p : ℝ)⁻¹ := by
  have : (1 / p : ℝ) ≤ 1 := by simpa using Nat.cast_inv_le_one p
  rw [← padicNorm_lt_one_iff p]; grind [close]

theorem close_eq_two_iff {a c : Fld} : close p a c = 2 ↔ p.abv (a - c) ≤ ((p : ℝ) ^ 2)⁻¹ := by
  have : (1 / p : ℝ) ≤ 1 := by simpa using Nat.cast_inv_le_one p
  rw [← padicNorm_lt_iff p, pow_one, ← one_div]; grind [close]

theorem row_eq_disc (i : coord g 1 1 ∉ p.asIdeal) : row p R g = disc p 1 R g (slope g) := by
  ext h
  simp only [mem_row, disc, Finset.mem_filter, pow_one, ← padicNorm_lt_one_iff p]
  exact and_congr_right fun m => neighbour_eq_iff p (mem_line.1 m).2 i

theorem disc_zero {c : Fld} (i : p.abv c ≤ 1) : disc p 0 R Λ c = {g ∈ line R Λ | coord g 1 1 ∉ p.asIdeal} :=
  filter_congr fun _ _ => and_iff_left_of_imp fun k => by simpa using (abv_sub_le p _ _).trans (max_le (padicNorm_slope p k) i)

theorem eventually_card_disc (j : ℕ) (s : ℝ) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ Λ, altitude Λ ≤ s → ∀ c, p.abv c ≤ 1 →
    |(#(disc p j R Λ c) / #(line R Λ) - p / (p + 1) / p ^ j : ℝ)| ≤ ε := by
  have := p.2.pos
  obtain _ | j := j
  · filter_upwards [eventually_slopes (p := p) (j := 0) s e univ] with R h Λ l c i
    rw [disc_zero p i]
    convert h Λ l using 7 with g
    · exact (and_iff_left_of_imp fun k => by simpa [eq_comm] using exists_eq_mul_left_of_dvd (isUnit_cast_iff (j := 0).2 k).dvd).symm
    · simp
  filter_upwards [eventually_all.2 fun t => eventually_slopes (p := p) (j := j) s e {t}] with R h Λ l c i
  obtain ⟨t, k⟩ : ∃ t : ℕ, p.abv (c - t) ≤ ((p : ℝ) ^ (j + 1))⁻¹ := by
    obtain ⟨t, k⟩ := PadicInt.denseRange_natCast.exists_dist_lt (⟨p.toPadic c, i⟩ : ℤ_[p.1]) (ε := ((p : ℝ) ^ (j + 1))⁻¹) (by positivity)
    exact ⟨t, by rw [p.abv_apply, map_sub, map_natCast, ← dist_eq_norm]; exact k.le⟩
  convert h t Λ l using 3
  · congr 3
    refine filter_congr fun g _ => and_congr_right fun i => .trans (b := p.abv (slope g - t) ≤ ((p : ℝ) ^ (j + 1))⁻¹) ⟨fun l => ?_, fun l => ?_⟩ ?_
    · simpa using (p.isNonarchimedean_abv _ _).trans (max_le l k)
    · simpa using (abv_sub_le p _ _).trans (max_le l k)
    · simpa [slope, p.mem_ideal_pow, sub_eq_zero, mul_comm] using padicNorm_sub_le_iff p i p.asIdeal.one_notMem (a := coord g 0 1) (c := t) (j := j + 1)
  · simp; field_simp; ring

theorem eventually_card_neighbour_proportion (s : ℝ) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ Λ, altitude Λ ≤ s → ∀ i,
    |(#{g ∈ line R Λ | neighbour p g = neighbourLattice₂ p Λ i} / #(line R Λ) - 1 / (p + 1) : ℝ)| ≤ ε := by
  have := p.2.pos
  filter_upwards [eventually_card_disc p 0 s e, eventually_card_disc p 1 s e, eventually_card_line s 1] with R a b n Λ l
  rintro (_ | i)
  · have z := one_pos.trans_le (n Λ l)
    have k := card_filter_add_card_filter_not (s := line R Λ) (coord · 1 1 ∈ p.asIdeal)
    rify at k
    refine le_of_eq_of_le ?_ (a Λ l 0 (by simp))
    rw [filter_congr fun g m => (mem_line.1 m).2 ▸ neighbour_eq_none p (g := g), disc_zero p (by simp), abs_sub_comm, eq_sub_of_add_eq k]
    congr 1; field_simp; ring
  · convert b Λ l i.1 (abv_natCast_le p _) using 3
    · congr 3
      exact filter_congr fun g m => by rw [← (mem_line.1 m).2, neighbour_eq_some p, padicNorm_lt_one_iff p, pow_one]
    · field_simp

theorem eventually_card_row (s : ℝ) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ g : G, altitude g ≤ s → |(#(row p R g) / #(line R g) - 1 / (p + 1) : ℝ)| ≤ ε :=
  (eventually_card_neighbour_proportion p s e).mono fun R h g l => by obtain ⟨i, k⟩ := exists_index_eq_neighbour p g; rw [row, ← k]; exact h g l i

theorem eventually_lineMean (s : ℝ) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ Λ, altitude Λ ≤ s → ∀ (φ : Lat → ℝ) C, (∀ Λ, |φ Λ| ≤ C) →
    |lineMean R (fun g => φ (neighbour p g)) Λ - hecke p φ Λ / (p + 1)| ≤ ε * C := by
  classical
  filter_upwards [eventually_card_neighbour_proportion p s (ε := ε / (p + 1)) (by positivity)] with R h Λ l φ C b
  rw [lineMean, ← sum_fiberwise_of_maps_to' (t := univ.image (neighbourLattice₂ p Λ)) (fun g m => by simpa [(mem_line.1 m).2] using exists_index_eq_neighbour p g),
    sum_image (neighbour_injective₂ p Λ).injOn, hecke, sum_div, sum_div, ← sum_sub_distrib]
  refine (norm_sum_le_of_le (E := ℝ) _ (n := fun _ => ε / (p + 1) * C) fun i _ => ?_).trans (by simp; field_simp; rfl)
  convert norm_mul_le_of_le (α := ℝ) (h Λ l i) (b (neighbourLattice₂ p Λ i)) using 2
  simp; ring

end RankTwoForms.Congruence.Rows

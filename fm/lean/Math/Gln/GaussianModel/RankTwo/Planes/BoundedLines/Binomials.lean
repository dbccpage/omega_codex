import Gln.GaussianModel.RankTwo.Planes.PascalLattice.MixedLattice

noncomputable section
namespace RankTwoForms.Planes.Bounded
open Pascal Finset
open GaussianFoundations.Motives (Qbar)
variable {S W : ℝ}

theorem card_triangle_le (a : 0 < S) (b : 0 < W) : #(triangle S W) ≤ (S + 2) * (W + 2) / 2 := by
  let f (m : ℕ × ℕ) := (⌊S⌋₊ + 1 - m.1, ⌊W⌋₊ + 1 - m.2)
  have l {m} (h : m ∈ triangle S W) : m.1 < ⌊S⌋₊ + 1 ∧ m.2 < ⌊W⌋₊ + 1 := by simpa using (mem_filter.1 h).1
  have d : Disjoint (triangle S W) ((triangle S W).image f) := disjoint_right.2 fun _ i k => by
    obtain ⟨m, h, rfl⟩ := mem_image.1 i
    rw [mem_triangle a b, Nat.cast_sub (l h).1.le, Nat.cast_sub (l h).2.le, sub_div, sub_div] at k
    push_cast at k
    linarith [(mem_triangle a b).1 h, (one_lt_div a).2 (Nat.lt_floor_add_one S), (one_lt_div b).2 (Nat.lt_floor_add_one W)]
  have := card_le_card (show triangle S W ∪ (triangle S W).image f ⊆ range (⌊S⌋₊ + 2) ×ˢ range (⌊W⌋₊ + 2) by grind)
  rw [card_union_of_disjoint d, card_image_of_injOn fun m h n k e => by have := l h; have := l k; grind, card_product, card_range, card_range] at this
  have : (#(triangle S W) + #(triangle S W) : ℝ) ≤ (⌊S⌋₊ + 2) * (⌊W⌋₊ + 2) := mod_cast this
  grw [Nat.floor_le a.le, Nat.floor_le b.le] at this
  linarith

def factor (m : ℕ × ℕ) : ℕ := m.1.factorial * m.2.factorial

def pascal (S W : ℝ) (a : Pt) (m : triangle S W) : FldInt := (descPochhammer _ m.1.1).eval (a 0) * (descPochhammer _ m.1.2).eval (a 1)

theorem intEmb_pascal (a m) : intEmb (pascal S W a m) = factor m * binom m a := by simp [pascal, map_falling, factor, binom]; ring

theorem exists_restrict [Basics] [Congruences] {p : RayPrime} [p.Principal] {k : ℕ} {c : ℝ} (s : 0 < S) (w : 0 < W) (c0 : 0 < c) (l : 1 + k / (S / c) + k / (W / c) ≤ c)
    (big : max S W < p.1) {f : Pt → FldInt} (h : IsInt fldRange 0 (p.1 * (S / c)) (p.1 * (W / c)) (intEmb <| f ·)) (b : Pt) :
    ∃ c : triangle S W → ZMod (p.1 ^ k), ∀ a, ∑ l, p.residuePow k (pascal S W a l) * c l = p.residuePow k (f (b + p.gen • a)) := by
  obtain ⟨g, int, near⟩ := Congruences.restrict (k := k) (a := c) 1 b p le_rfl (div_pos s c0) (div_pos w c0) (by simpa) (by simpa using h)
  simp only [mul_div_cancel₀ _ c0.ne', Pi.one_apply, pow_one] at int near
  obtain ⟨x, mem, e⟩ := Basics.expand s w int
  choose y hy using fun m : triangle S W => exists_intEmb (mem m m.2)
  obtain ⟨D, hD⟩ : IsUnit ((∏ m : triangle S W, factor m : ℕ) : ZMod (p.1 ^ k)) := (ZMod.isUnit_iff_coprime ..).2 <| .pow_right _ <| .prod_left fun m _ => by
    have u : m.1.1 ≤ ⌊S⌋₊ ∧ m.1.2 ≤ ⌊W⌋₊ := by simpa using (mem_filter.1 m.2).1
    rw [max_lt_iff, ← Nat.floor_lt s.le, ← Nat.floor_lt w.le] at big
    exact ((p.2.coprime_factorial_of_lt (by omega)).mul_right (p.2.coprime_factorial_of_lt (by omega))).symm
  choose q hq using fun m : triangle S W => dvd_prod_of_mem (factor ·.1) (mem_univ m)
  generalize ∏ m : triangle S W, factor m = d at hD hq
  refine ⟨fun m => p.residuePow k (y m) * q m * D⁻¹.1, fun a => ?_⟩
  obtain ⟨z, hz⟩ := exists_intEmb (mem_subfieldIntegers.2 ⟨div_mem (sub_mem (h.mem _).1 (int.mem _).1) (pow_mem (intEmb_mem le_rfl _).1 _), 
    map_pow intEmb _ k ▸ near a (p.gen ^ k) (by rw [← Ideal.span_singleton_pow, p.span_gen])⟩)
  rw [eq_div_iff (pow_ne_zero _ ((map_ne_zero_iff _ injective_intEmb).2 p.gen_ne_zero))] at hz
  have : ∑ m, pascal S W a m * (y m * q m) = (f (fun j => b j + p.gen * a j) - z * p.gen ^ k) * d := injective_intEmb <| by
    simp only [map_sum, map_mul, map_sub, map_pow, hz, sub_sub_cancel, ← e, Finset.sum_apply, ← sum_coe_sort (triangle S W), sum_mul]
    exact sum_congr rfl fun m _ => by simp [hq m, intEmb_pascal, hy]; ring
  have := congr(p.residuePow k ($this) * D⁻¹.1)
  rw [map_mul, map_sub, map_mul, p.residuePow_eq_zero.2 dvd_rfl] at this
  simpa [← hD, sum_mul, mul_assoc] using! this

theorem exists_double (s : 0 < S) (w : 0 < W) (z : Pt) : ∃ c c' : Matrix (triangle S W) (triangle S W) Qbar, c * c' = 1 ∧
    ∀ m t, ∑ l, c m l * intEmb (pascal S W t l) = intEmb (pascal S W (z + (2 : FldInt) • t) m) := by
  let v m t := intEmb (pascal S W t m)
  let T := LinearMap.funLeft Qbar Qbar (z + (2 : FldInt) • ·)
  have ne m : (factor m : Qbar) ≠ 0 := by simp [factor, Nat.factorial_ne_zero]
  have hv (m : triangle S W) : v m = (factor m : Qbar) • binom m := funext (intEmb_pascal · m)
  have free : LinearIndependent Qbar v := funext hv ▸ (independent_binom.comp _ Subtype.val_injective).units_smul fun m => .mk0 _ (ne m.1)
  have mem m : v m ∈ polys 0 S W := hv m ▸ Submodule.smul_mem _ _ (binom_mem s w m.2)
  have span : polys 0 S W ≤ .span Qbar (.range v) := (polys_eq_span_binom s w).trans_le <| Submodule.span_le.2 <| Set.image_subset_iff.2 fun m h =>
    (Submodule.smul_mem_iff _ (ne m)).1 (Submodule.subset_span ⟨⟨m, h⟩, hv _⟩)
  have onto : polys 0 S W ≤ (polys 0 S W).map T := Submodule.span_le.2 <| Set.image_subset_iff.2 fun m h => by
    have H {f d} (j) (p : 0 ≤ d) (x : f ∈ graded 0 S W d) := graded.pow (Submodule.smul_mem _ (2⁻¹ : Qbar) (sub_mem x (graded.const (intEmb (z j)) p)))
    refine ⟨_, (polys_eq s w).ge (graded.mono (graded.mul (H 0 (by positivity) graded.fst m.1) (H 1 (by positivity) graded.snd m.2)) ?_), ?_⟩
    · simpa only [mul_one_div] using (mem_triangle s w).1 h
    · ext; simp [T, map_ofNat]
  choose c hc using fun m => (Submodule.mem_span_range_iff_exists_fun _).1 (span (polys_affine s w z 2 (mem m)))
  choose c' hc' using fun m => (Submodule.mem_span_range_iff_exists_fun Qbar (v := T ∘ v)).1 <| by
    simpa only [Submodule.map_span, ← Set.range_comp] using Submodule.map_mono span (onto (mem m))
  refine ⟨.of c, .of c', mul_eq_one_comm.1 (Matrix.ext fun m => Fintype.linearIndependent_iffₛ.1 free _ _ ?_), fun m t => by simpa using congrFun (hc m) t⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, sum_smul, mul_smul]
  rw [sum_comm]
  simp only [← smul_sum, hc]
  exact (hc' m).trans (by simp [Matrix.one_apply])

end RankTwoForms.Planes.Bounded

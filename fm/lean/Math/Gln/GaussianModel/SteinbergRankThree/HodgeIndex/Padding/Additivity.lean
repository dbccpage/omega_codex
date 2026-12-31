import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.RoofDegreeBound

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

variable {Ω : Lin} [Tensor Ω]

def Polarised.IsAdditive (V : Polarised Ω) : Prop := ∀ η > (0 : ℝ), ∀ w > (0 : ℝ), ∀ w' > (0 : ℝ), ∀ i j : ℕ, ∀ Λ > (0 : ℝ), ∀ δ > (0 : ℝ),
  ∀ᶠ q in V.pads w', ∀ᶠ z in V.pads w, ∀ᶠ p in V.pads η,
    |(p.1 * z.1 ^ i * q.1 ^ j).hull V.const (p.2 * Λ) / p.2 - min ((η + i * w + j * w') ^ 2) Λ| ≤ δ

namespace Pads

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {V : Variety Ω} {𝓕 : Family V} {N L q : ℕ → Sys Ω} {a w C ρ : ℝ} {u M : ℕ → ℕ}

variable (V) in
def Adds (ρ : ℝ) (q z : Sys Ω) (w : ℝ) (u : ℕ) (c : ℕ × ℕ × ℚ × ℚ) : Prop := ∀ᶠ p in V.pads (c.2.2.1 * (ρ * u)),
  |(p.1 * z ^ c.1 * q ^ (u * c.2.1)).hull V.const (p.2 * ((ρ * u) ^ 2 * c.2.2.2)) / p.2 -
    min ((c.2.2.1 * (ρ * u) + c.1 * w + u * c.2.1 * ρ) ^ 2) ((ρ * u) ^ 2 * c.2.2.2)| ≤ 1

variable (V) in
structure Sharp (C ρ : ℝ) (M : ℕ) (q z : Sys Ω) (w : ℝ) : Prop where
  left : V.Width q (C * ρ)
  right : V.Width z (C * w)
  near : ∀ u ∈ Finset.Ioc 0 M, ∀ c : ℕ × ℕ × ℚ × ℚ, Encodable.encode c ≤ M → 0 < c.2.2.1 → 0 < c.2.2.2 → Adds V ρ q z w u c

theorem exists_sharp (h : V.IsAdditive) (r : 0 < ρ) : ∃ C, ∀ M, ∀ w > (0 : ℝ), ∀ᶠ q in V.pads ρ, ∀ᶠ z in V.pads w, Sharp V C ρ M q.1 z.1 w := by
  obtain ⟨C, width⟩ := V.pad_width
  refine ⟨C, fun M w p => ?_⟩
  have f : {c : ℕ × ℕ × ℚ × ℚ | Encodable.encode c ≤ M}.Finite := (Set.finite_Iic M).preimage Encodable.encode_injective.injOn
  have : ∀ᶠ z in (V.pads ρ).curry (V.pads w), ∀ u ∈ Finset.Ioc 0 M, ∀ c ∈ {c : ℕ × ℕ × ℚ × ℚ | Encodable.encode c ≤ M}, 0 < c.2.2.1 → 0 < c.2.2.2 →
      Adds V ρ z.1.1 z.2.1 w u c := by
    simp only [eventually_all_finset, f.eventually_all, eventually_imp_distrib_left]
    intro u m c _ _ _
    have := (Finset.mem_Ioc.1 m).1
    simpa only [eventually_curry_iff, Adds, Nat.cast_mul] using
      h (c.2.2.1 * (ρ * u)) (by positivity) w p ρ r c.1 (u * c.2.1) ((ρ * u) ^ 2 * c.2.2.2) (by positivity) 1 one_pos
  filter_upwards [eventually_curry_iff.1 this, width ρ r] with q h a
  filter_upwards [h, width w p] with z h b using ⟨a.1, b.1, h⟩

variable [Complete Ω]

theorem good_of_sharp (unit : ∀ n, 𝓕.unit n = ρ * u n) (a0 : 0 < a)
    (h : ∀ᶠ n in 𝓕.𝒰, u n ≤ M n ∧ Sharp V C ρ (M n) (q n) (L n) (a * 𝓕.unit n)) :
    (∀ j, 𝓕.Pure ((fun n => q n ^ u n) ^ j)) ∧ 𝓕.vol (fun n => q n ^ u n) = 1 ∧ Good 𝓕 (fun n => q n ^ u n) L a := by
  have n : 𝓕.Rational fun n => q n ^ u n := .of_narrow (C := C) fun ε e => h.mono fun n h =>
    ((Polarised.Narrow.of_width h.2.left le_rfl).pow _).mono (by rw [unit]; linarith) (by simpa using e.le)
  have l : 𝓕.Rational L := .of_width (C := C * a) (h.mono fun n h => by simpa only [mul_assoc] using h.2.right)
  have x (i j) := (l.pow i).mul (n.pow j)
  have at' (i j : ℕ) {η Λ : ℚ} (w : 0 < η) (p : 0 < Λ) : 𝓕.hullAt (L ^ i * (fun n => q n ^ u n) ^ j) η Λ = min ((η + i * a + j) ^ 2) Λ := by
    refine eq_of_forall_dist_le fun ε e => ?_
    have : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), |𝓕.term (L ^ i * (fun n => q n ^ u n) ^ j) Λ (n, p) - min ((η + i * a + j) ^ 2) Λ| ≤ ε := by
      filter_upwards [h, 𝓕.large.eventually_ge_atTop (ρ * (Encodable.encode (i, j, η, Λ) : ℕ)),
        (((tendsto_pow_atTop two_ne_zero).comp 𝓕.large).const_mul_atTop e).eventually_ge_atTop 1] with n ⟨le, h⟩ code big
      have z := 𝓕.unit_pos n
      simp only [term, Function.comp, unit] at code big z h ⊢
      have r := pos_of_mul_pos_left z (Nat.cast_nonneg _)
      refine (h.near (u n) (Finset.mem_Ioc.2 ⟨Nat.cast_pos.1 (pos_of_mul_pos_right z r.le), le⟩) (i, j, η, Λ)
        ((Nat.cast_le.1 (le_of_mul_le_mul_left code r)).trans le) w p).mono fun p h =>
        le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (h.trans big)) (pow_pos z 2)
      rw [← abs_of_pos (pow_pos z 2), ← abs_mul, abs_of_pos (pow_pos z 2), sub_mul, min_mul_of_nonneg _ _ (sq_nonneg _)]
      simp only [Pi.mul_apply, Pi.pow_apply, pow_mul, mul_assoc]
      congr 2
      exacts [by have := pos_of_mul_pos_right z r.le; field_simp, by congr 1 <;> ring]
    simp only [abs_sub_le_iff, eventually_and] at this
    exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 (hullAt_le_of_eventually (x i j).over.sourced (by positivity) (by positivity)
      (by simpa only [sub_le_iff_le_add] using this.1)), sub_le_comm.1 (le_hullAt_of_eventually (x i j).over.sourced (by positivity) (by positivity)
      (this.2.mono fun _ h => h.mono fun _ => sub_le_comm.1))⟩
  generalize (fun n => q n ^ u n) = N at *
  have full (i j : ℕ) : (i * a + j) ^ 2 ≤ 𝓕.hull (L ^ i * N ^ j) ((i * a + j) ^ 2) := le_of_forall_rat_lt_imp_le fun Λ lt => by
    obtain z | p := le_or_gt Λ 0
    · exact (Rat.cast_nonpos.2 z).trans (hull_nonneg (x i j).over (sq_nonneg _))
    refine le_trans (ge_of_tendsto ((tendsto_hullAt (x i j).over.sourced (by positivity)).comp tendsto_inv_nat) ?_) (hull_mono (x i j).over (by positivity) lt.le)
    filter_upwards [eventually_gt_atTop 0] with s z
    have := at' i j (η := (s : ℚ)⁻¹) (by positivity) p
    push_cast at this
    exact (le_min (lt.le.trans (by gcongr; simp)) le_rfl).trans this.ge
  have vol (i j : ℕ) : 𝓕.vol (L ^ i * N ^ j) = (i * a + j) ^ 2 := (le_vol (x i j) (full i j)).antisymm' (not_lt.1 fun lt => by
    obtain ⟨c, lo, hi⟩ := exists_between lt
    obtain ⟨Λ, big⟩ := exists_rat_gt c
    have p : 0 < Λ := Rat.cast_pos.1 (((sq_nonneg _).trans_lt lo).trans big)
    obtain ⟨s, small, z⟩ := ((((tendsto_inv_atTop_nhds_zero_nat.add_const (i * a + j)).pow 2).eventually_lt_const (u := c) (by simpa)).and
      (eventually_gt_atTop 0)).exists
    obtain ⟨m, le, z'⟩ := ((Power.eventually_le_hullAt_pow (η := (s : ℝ)⁻¹) (x i j).over (by positivity) (by positivity)
      (lt_min (hi.trans_eq (Power.vol_eq_low (x i j))) big)).and (eventually_gt_atTop 0)).exists
    have := at' (i * m) (j * m) (η := (s : ℚ)⁻¹ * m) (Λ := Λ * m ^ 2) (by positivity) (by positivity)
    push_cast at this
    rw [mul_pow, ← pow_mul, ← pow_mul, this, le_div_iff₀ (by positivity), le_min_iff] at le
    exact le.1.not_gt (by linear_combination (m ^ 2 : ℝ) * small))
  have v : 𝓕.vol N = 1 := by simpa using vol 0 1
  refine ⟨fun j => pure_of_le (n.pow j) (by simpa [vol_pow n, v] using full 0 j), v, a0, l, fun j => by simpa using full 1 j, ?_⟩
  have := vol 1 1
  rw [pow_one, pow_one, mul_comm, vol_mul n l, v, show 𝓕.vol L = a ^ 2 by simpa using vol 1 0] at this
  push_cast at this
  linarith

end Pads
end SteinbergRankThree.Hodge

import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.BalancedFractions

noncomputable section
namespace RankTwoForms.Integers.Orbits.Sharp
open Lattices Finset Filter
open Adele (cellSize)
open Leg (maxSkew)
open scoped Classical MatrixGroups

theorem card_class : ∃ c ≥ 1, ∃ C ≥ 1, ∀ {s : Leg} {a : FldInt} {X : ℝ}, s.val = a → s.skew ≤ maxSkew → s ≤ X → ∀ j,
    (#{t ∈ intBall (c * fldRoot X ^ 2) | a ∣ t - j} : ℝ) ∈ Set.Icc (X / s) (C * (X / s)) := by
  obtain ⟨C, C0, ball⟩ := card_intBall_le
  have m := Leg.one_le_maxSkew
  have k := Adele.one_le_cellSize
  obtain ⟨c, c1, ec⟩ : ∃ c ≥ 1, c = maxSkew * (3 * cellSize) := ⟨_, by nlinarith, rfl⟩
  refine ⟨c, c1, max 1 (C * (maxSkew * c) ^ fldDeg), le_max_left .., fun {s a X} e skew l j => ?_⟩
  obtain ⟨Y, Y1, rfl⟩ : ∃ Y ≥ (1 : ℝ), X = Y * s := ⟨X / s, (one_le_div s.pos).2 l, by field⟩
  rw [mul_div_cancel_right₀ _ s.pos.ne', fldRoot_mul (by linarith) s.pos, mul_pow (fldRoot Y)]
  have r : 1 ≤ fldRoot Y ^ 2 := one_le_pow₀ (one_le_fldRoot Y1)
  have pow : (fldRoot Y ^ 2) ^ fldDeg = Y := by rw [← pow_mul, fldRoot_pow (by linarith)]
  generalize fldRoot Y ^ 2 = ρ at r pow
  have n : a ≠ 0 := fun z => s.isUnit_val.ne_zero (by simp [e, z])
  have key (u : FldInt) (v) : ‖toArch (j + a * u : FldInt) v‖ = ‖s.val.1 v‖ * ‖(u - -(s⁻¹.val * j) : Adele).1 v‖ := by
    rw [← norm_mul]
    exact congrArg (‖·.1 v‖) (show ((j + a * u : FldInt) : Adele) = s.val * (u - -(s⁻¹.val * j)) by rw [map_add, map_mul, ← e]; linear_combination -(j : Adele) * s.val_mul_inv)
  have := s.skew_pos
  constructor
  · refine pow.ge.trans <| (le_card_intBall r (-(s⁻¹.val * j))).trans <| Nat.cast_le.2 <| card_le_card_of_injOn (j + a * ·)
      (fun u h => mem_filter.2 ⟨mem_intBall.2 fun v => ?_, by simp⟩) fun _ _ _ _ => by simp [n]
    grw [key, (s.norm_val_apply v).2, Adele.norm_apply_le, mem_intBall'.1 h, skew, ec]; linarith
  refine le_trans (Nat.cast_le.2 <| card_le_card_of_surjOn (j + a * ·) fun t h => ?_) <| (ball (-(s⁻¹.val * j)) (maxSkew * c * ρ)
    (one_le_mul_of_one_le_of_one_le (by nlinarith) r)).trans (by rw [mul_pow, pow, ← mul_assoc]; gcongr; exact le_max_right ..)
  obtain ⟨h, u, d⟩ := mem_filter.1 h
  obtain rfl := eq_add_of_sub_eq' d
  refine ⟨u, mem_intBall'.2 ((Adele.norm_le_iff (one_le_mul_of_one_le_of_one_le (by nlinarith) r)).2 fun v => ?_), rfl⟩
  replace h := mem_intBall.1 h v
  grw [key, ← (s.norm_val_apply v).1, skew] at h
  exact le_of_mul_le_mul_left (h.trans_eq (by field)) (by positivity)

def translationSize : ℝ := ‖toAdele auxMu‖ * cellSize
theorem one_le_translationSize : 1 ≤ translationSize := one_le_mul_of_one_le_of_one_le one_le_norm_mu Adele.one_le_cellSize

namespace Frac
variable (z : Frac) {D : ℝ}

theorem coprime_add (t) : IsCoprime (auxMu * (z.num + t * z.den)) z.den := by simpa only [mul_add, mul_assoc] using z.coprime.add_mul_right_left (auxMu * t)

def add (t : FldInt) : Frac := ⟨z.val + t, z.num + t * z.den, z.den, by simp [add_mul, z.mul_den], z.coprime_add t, z.one_le⟩

def Short (B : G) (l : ℝ) : Prop := ∃ γ : IntMat, γ 0 1 = z.num ∧ γ 1 1 = z.den ∧ size (B * ofInt γ) ≤ l

variable {z}

theorem Short.mono {B l l'} (h : z.Short B l) (le : l ≤ l') : z.Short B l' := h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans le⟩

theorem short_upper (h : ‖toArch z.den‖ ≤ D) : z.Short (upper (-Adele.inf (toArch z.val))) (4 * (translationSize * D)) := by
  obtain ⟨a, b, e⟩ := z.coprime
  obtain ⟨t, l⟩ : ∃ t : FldInt, ‖Adele.inf (-toArch a * (toArch z.den)⁻¹) - t‖ ≤ cellSize := ⟨_, Adele.norm_sub_floor _⟩
  let γ : SL(2, FldInt) := ⟨!![b - auxMu * t * z.num, z.num; auxMu * (-a - t * z.den), z.den], by rw [Matrix.det_fin_two_of]; linear_combination e⟩
  have m : auxMu ∣ γ 1 0 := dvd_mul_right ..
  suffices ∀ i j, ‖(upper (-Adele.inf (toArch z.val)) * ofSL γ) i j‖ ≤ translationSize * D from
    ⟨.of γ m, by rw [IntMat.mat_of]; rfl, by rw [IntMat.mat_of]; rfl, by rw [ofInt_of, size_eq]; linarith [this 0 0, this 0 1, this 1 0, this 1 1]⟩
  replace h := ArchOf.norm_le_iff.1 h
  have D1 := (z.one_le (Classical.arbitrary _)).trans (h _)
  have o := one_le_mul_of_one_le_of_one_le one_le_translationSize D1
  refine fun i j => (Adele.norm_le_iff o).2 fun v => ?_
  have n := norm_pos_iff.1 (one_pos.trans_le (z.one_le v))
  have k : toArch z.val v * toArch z.den v = toArch z.num v := by simp [← z.mul_den]
  have e' : toArch a v * (toArch auxMu v * toArch z.num v) + toArch b v * toArch z.den v = 1 := by simpa using congrArg (fun a : FldInt => toArch a v) e
  simp only [mul_entry, ofSL_apply]
  fin_cases i <;> fin_cases j
  · refine le_trans (le_of_eq ?_) ((inv_le_one_of_one_le₀ (z.one_le v)).trans o)
    rw [← norm_inv]; congr 1; refine eq_inv_of_mul_eq_one_left ?_
    simp [γ, ← k, ← e']; ring
  · simpa [γ, k] using zero_le_one.trans o
  · refine le_trans (le_of_eq ?_) (norm_mul_le_of_le (norm_mul_le_of_le (Adele.norm_apply_le (toAdele auxMu) v) ((Adele.norm_apply_le _ v).trans l)) (h v))
    congr 1; simp [γ, sub_mul, mul_assoc, n]
  · simpa [γ] using (h v).trans (le_mul_of_one_le_left (by linarith) one_le_translationSize)

theorem short {k : G} {t : Leg} {s X : ℝ} (h : size k ≤ s) (skew : t.skew ≤ maxSkew) (l : (t : ℝ) ≤ 1) (a : ‖toArch z.den‖ ≤ D) (b : fldRoot t ^ 2 * ‖toArch z.val‖ ≤ X) :
    z.Short (k * dil t) (8 * maxSkew * translationSize * s * (2 + maxSkew * X) * D / fldRoot t) := (short_upper a).imp fun γ ⟨x, y, c⟩ => ⟨x, y, by
  have := t.skew_pos
  have := this.trans_le skew
  have := (size_pos k).trans_le h
  have X0 : 0 ≤ X := le_trans (by positivity) b
  have u : size (upper (t.val * Adele.inf (toArch z.val))) ≤ 2 + maxSkew * X := by
    rw [size_upper, show t.val * Adele.inf (toArch z.val) = Adele.inf (t.val.1 * toArch z.val) by ext <;> simp, Adele.norm_inf]
    grw [norm_mul_le, ArchOf.norm_le_iff.2 fun v => (t.norm_val_apply v).2, mul_assoc, b, skew]
  have r : fldRoot t ≤ 1 := by simpa using fldRoot_le_fldRoot t.pos l
  have d := size_dil_le t
  grw [max_eq_right (r.trans ((one_le_inv₀ (by positivity)).2 r)), skew] at d
  have mul {g h a b} (x : size g ≤ a) (y : size h ≤ b) : size (g * h) ≤ a * b := (size_mul_le ..).trans (mul_le_mul x y (size_pos _).le ((size_pos _).le.trans x))
  convert mul h (mul (mul u d) c) using 1
  · rw [← dil_mul_upper, ← upper_inv]; simp only [mul_assoc, mul_inv_cancel_left]
  · ring⟩

end Frac

def centre (p : RayPrime) (j : ℕ) : FldInt := j - p.gen * Adele.floor (j * p.inv)

theorem norm_centre (p : RayPrime) [p.Principal] (j) : ‖p.inv * centre p j‖ ≤ cellSize := by
  convert Adele.norm_sub_floor (j * p.inv) using 2
  rw [centre, map_sub, map_mul, mul_sub, ← mul_assoc, p.inv_mul_gen, one_mul, map_natCast, mul_comm]

structure Bubbles (Z : Finset Frac) (p : RayPrime) (H a b : ℝ) where
  j : Z → Fin p.1
  w : Z → Frac
  eq (z) : z.1.val = centre p (j z) + p.gen * (w z).val
  den (z) : (w z).den = z.1.den
  unit (z : Z) : ¬p.gen ∣ z.1.den
  size (z) : ‖toArch (w z).val‖ ≤ H
  apart : Pairwise fun y z => j y = j z → ‖p.toPadic ((w y).val - (w z).val)‖ = 1
  count (i) : (#{z | j z = i} : ℝ) ∈ Set.Icc a b

def Frac.res (z : Frac) (p : RayPrime) : ZMod p.1 := p.residue z.num / p.residue z.den

variable {Z : Finset Frac} {p : RayPrime} {D H a b : ℝ}

theorem not_dvd_of_norm {m : FldInt} (n : m ≠ 0) (h : ‖toArch m‖ ≤ H) (l : H ^ fldDeg < p.1) : ¬p.gen ∣ m := fun d =>
  l.not_ge ((p.le_norm_of_dvd n d).trans (by grw [norm_toAdele, h]))

theorem nonempty_bubbles [p.Principal] (inj : Set.InjOn Frac.val Z) (h : ∀ z ∈ Z, ‖toArch z.den‖ ≤ D ∧ ‖toArch z.val‖ ≤ H * fldRoot p.1 ^ 2) (l : D ^ fldDeg < p.1)
    (big : (2 * (maxSkew * H + cellSize) * (D * D)) ^ fldDeg < p.1) (count : ∀ i : ℕ, (#{z ∈ Z | Frac.res z p = i} : ℝ) ∈ Set.Icc a b) :
    Nonempty (Bubbles Z p (maxSkew * H + cellSize) a b) := by
  have unit (z : Z) := not_dvd_of_norm z.1.den_ne (h z z.2).1 l
  have (z : Z) : ∃ w : Frac, z.1.val = centre p (z.1.res p).val + p.gen * w.val ∧ w.den = z.1.den := by
    obtain ⟨c, e⟩ : p.gen ∣ z.1.num + -centre p (z.1.res p).val * z.1.den := p.residue_eq_zero.1 (by simp [centre, Frac.res, p.residue_eq_zero.not.2 (unit z)])
    have n : (z.1.den : Fld) ≠ 0 := by simpa using z.1.den_ne
    refine ⟨⟨c / z.1.den, c, _, div_mul_cancel₀ _ n, .of_mul_left_right (x := p.gen) (by rw [mul_left_comm, ← e]; exact z.1.coprime_add _), z.1.one_le⟩, ?_, rfl⟩
    replace e := congrArg (algebraMap _ Fld) e
    simp only [map_add, map_mul, map_neg] at e
    field_simp; linear_combination e + z.1.mul_den
  choose w eq den using this
  have size (z) : ‖toArch (w z).val‖ ≤ maxSkew * H + cellSize := by
    have i : p.inv.1 * toArch p.gen = 1 := congrArg Prod.fst p.inv_mul_gen
    rw [show toArch (w z).val = p.inv.1 * toArch z.1.val - (p.inv * centre p (z.1.res p).val).1 by
      rw [eq, map_add, map_mul, Prod.fst_mul, toAdele_fst]; linear_combination -toArch (w z).val * i]
    refine norm_sub_le_of_le ?_ ((norm_fst_le _).trans (norm_centre ..))
    have := Leg.one_le_maxSkew
    grw [norm_mul_le, p.inv_eq, ArchOf.norm_le_iff.2 fun v => (p.leg⁻¹.norm_val_apply v).2, Leg.skew_inv, p.skew_le, (h z z.2).2, Leg.coe_inv, fldRoot_inv, p.coe_leg]
    exact le_of_eq (by field)
  refine ⟨fun z => ⟨_, (z.1.res p).val_lt⟩, w, eq, den, unit, size, fun y z n e => ?_, fun i => ?_⟩
  · obtain ⟨m, k⟩ : ∃ m : FldInt, m = ((w y).val - (w z).val) * (y.1.den * z.1.den) :=
      ⟨(w y).num * z.1.den - (w z).num * y.1.den, by simp only [map_sub, map_mul, ← Frac.mul_den, den]; ring⟩
    have d : (w y).val ≠ (w z).val := fun d => n (Subtype.ext (inj y.2 z.2 (by rw [eq y, eq z, d, Fin.mk.inj e])))
    have := p.norm_eq_one_iff.2 <| not_dvd_of_norm (m := m) (fun o => by simp [o, sub_eq_zero, d, Frac.den_ne] at k) (by
      rw [k, map_mul, map_mul, map_sub, two_mul]
      exact norm_mul_le_of_le (norm_sub_le_of_le (size y) (size z)) (norm_mul_le_of_le (h y y.2).1 (h z z.2).1)) big
    simpa [k, p.norm_eq_one_iff.2 (unit _)] using this
  convert count i using 2
  rw [card_filter, card_filter, ← sum_coe_sort Z]
  exact sum_congr rfl fun z _ => if_congr (by rw [Fin.ext_iff, ← (ZMod.val_injective _).eq_iff, ZMod.val_cast_of_lt i.2]) rfl rfl

theorem exists_directions : ∃ C ≥ 1, ∃ c ≥ 1, ∀ᶠ A : ℝ in atTop, ∀ R > 0, ∃ H ≥ 0, ∀ᶠ X : ℝ in atTop, ∃ Z : Finset Frac, Set.InjOn Frac.val Z ∧ (#Z : ℝ) ∈ Set.Icc (A * X) (C * (A * X)) ∧
    (∀ z ∈ Z, ‖toArch z.den‖ ≤ c * fldRoot A ∧ ‖toArch z.val‖ ≤ c * fldRoot X ^ 2) ∧
      ∀ (p : RayPrime) [p.Principal], p.1 ≤ X → X ≤ R * p.1 → Nonempty (Bubbles Z p H (A * (X / p.1)) (C * (A * (X / p.1)))) := by
  obtain ⟨c, c1, C, C1, card⟩ := card_class
  obtain ⟨D, D1, h⟩ := exists_fractions
  have m := Leg.one_le_maxSkew
  have := Adele.cellSize_pos
  refine ⟨2 * C, by linarith, D + c, by linarith, ?_⟩
  filter_upwards [h, eventually_ge_atTop 0] with A ⟨T, many, size, apart⟩ A0 R R0
  refine ⟨maxSkew * ((D + c) * fldRoot R ^ 2) + cellSize, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (R * (D * fldRoot A) ^ fldDeg),
    eventually_gt_atTop (R * (2 * (maxSkew * ((D + c) * fldRoot R ^ 2) + cellSize) * (D * fldRoot A * (D * fldRoot A))) ^ fldDeg)] with X X1 l big
  let U := T ×ˢ intBall (c * fldRoot X ^ 2)
  let g (x : Frac × FldInt) := x.1.add x.2
  have inj : Set.InjOn (Frac.val ∘ g) U := fun x a y b (e : x.1.val + _ = y.1.val + _) =>
    have := apart _ (mem_product.1 a).1 _ (mem_product.1 b).1 (y.2 - x.2) (by simp only [map_sub]; linear_combination -e)
    Prod.ext this (by simpa [this] using e)
  have small : ∀ z ∈ U.image g, ‖toArch z.den‖ ≤ D * fldRoot A ∧ ‖toArch z.val‖ ≤ (D + c) * fldRoot X ^ 2 := forall_mem_image.2 fun x k => ⟨(size _ (mem_product.1 k).1).1, by
    rw [add_mul, show toArch (g x).val = _ from map_add ..]
    exact norm_add_le_of_le ((size _ (mem_product.1 k).1).2.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (one_le_fldRoot X1))))
      (ArchOf.norm_le_iff.2 (mem_intBall.1 (mem_product.1 k).2))⟩
  have count {P : Frac → Prop} [DecidablePred P] {Y : ℝ} (o : 0 ≤ Y) (h : ∀ z ∈ T, (#{t ∈ intBall (c * fldRoot X ^ 2) | P (z.add t)} : ℝ) ∈ Set.Icc Y (C * Y)) :
      (#{z ∈ U.image g | P z} : ℝ) ∈ Set.Icc (A * Y) (2 * C * (A * Y)) := by
    rw [card_filter, sum_image inj.of_comp, sum_product, Nat.cast_sum]; simp only [← card_filter]
    exact ⟨le_trans (by grw [nsmul_eq_mul, ← many.1]) (card_nsmul_le_sum _ _ _ fun z k => (h z k).1),
      (sum_le_card_nsmul _ _ _ fun z k => (h z k).2).trans (by grw [nsmul_eq_mul, many.2]; linarith)⟩
  have inj' : Set.InjOn Frac.val (U.image g) := coe_image (f := g) ▸ inj.image_of_comp
  refine ⟨U.image g, inj', ?_, fun z k => ⟨(small z k).1.trans (by gcongr; linarith), (small z k).2⟩, fun p _ a b => ?_⟩
  · simpa using count (P := fun _ => True) (Y := X) (by linarith) fun _ _ => by simpa using card (s := 1) (a := 1) (X := X) (by simp) (by simpa) (by simpa) 0
  replace l := lt_of_mul_lt_mul_left (l.trans_le b) R0.le
  refine nonempty_bubbles inj' (fun z k => ⟨(small z k).1, ?_⟩) l (lt_of_mul_lt_mul_left (big.trans_le b) R0.le) fun i => count (by positivity) fun z k => ?_
  · grw [(small z k).2, fldRoot_le_fldRoot (by linarith) b, fldRoot_mul R0 (prime_pos p)]; linarith
  have n := p.residue_eq_zero.not.2 (not_dvd_of_norm z.den_ne (size z k).1 l)
  rw [← p.coe_leg] at a ⊢
  convert card p.val_leg p.skew_le a (i - (z.res p).val) using 4 with t
  simp [← p.residue_eq_zero, Frac.res, Frac.add, add_div, n, sub_eq_zero, eq_sub_iff_add_eq']

end RankTwoForms.Integers.Orbits.Sharp

import Gln.GaussianModel.SteinbergForms.Minors.PiecewisePolynomials.PiecewiseLinear
import Gln.GaussianModel.SteinbergForms.HalfSpace.CanonicalWeight
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.TropicalFunctions

noncomputable section
namespace SteinbergForms
open SteinbergRankThree.Half SteinbergForms.Lam SteinbergForms.Minors Finset Filter Topology
open SteinbergRankThree.Bundles (lg logNorm_mul₃ rpow_logNorm rpow_logb one_lt_ell_real ell_rpow_strictMono)
open scoped NNReal MatrixGroups Matrix

variable [SteinbergRankThree.Datum] {m : ℕ} {x y z : Hs m} {b c : Simplex (Fin (m + 1))} {k : Fin (m + 1)} {δ : SL(m + 1, ℚ_[ℓ])} {K : ℝ≥0}

namespace Minors

theorem exists_log_eq_rat (q : ℚ) : ∃ r : Cl, r ≠ 0 ∧ lg r = q := by
  obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq ((ℓ : Cl)⁻¹ ^ q.num) q.den_pos
  refine ⟨r, ne_zero_pow q.den_ne_zero (e ▸ zpow_ne_zero _ (by simp [NeZero.ne ℓ])), ?_⟩
  rw [Rat.cast_def, eq_div_iff (by simp), mul_comm, ← SteinbergRankThree.Bundles.logNorm_pow₆, e, SteinbergRankThree.Bundles.logNorm_zpow]; simp

theorem exists_int_logb (c : ℚ_[ℓ]) : ∃ n : ℤ, Real.logb ℓ ‖c‖ = n := by
  obtain rfl | n := eq_or_ne c 0
  · exact ⟨0, by simp⟩
  exact ⟨-c.valuation, by
    rw [Padic.norm_eq_zpow_neg_valuation n, ← Real.rpow_intCast, Real.logb_rpow (one_pos.trans one_lt_ell_real) one_lt_ell_real.ne']⟩

theorem exists_rat_log_eq (r : Cl) : ∃ q : ℚ, lg r = q := by
  obtain rfl | n := eq_or_ne r 0
  · exact ⟨0, by simp [lg]⟩
  have c := minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) r) n
  obtain ⟨k, e⟩ := exists_int_logb ((minpoly ℚ_[ℓ] r).coeff 0)
  refine ⟨1 / (minpoly ℚ_[ℓ] r).natDegree * k, ?_⟩
  rw [lg, ← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, Real.logb_rpow_eq_mul_logb_of_pos (norm_pos_iff.2 c), e]
  simp

theorem log_le_log₂ {r s : Cl} (p : r ≠ 0) (q : s ≠ 0) : lg r ≤ lg s ↔ ‖r‖₊ ≤ ‖s‖₊ := by
  rw [← rpow_logNorm p, ← rpow_logNorm q, ell_rpow_strictMono.le_iff_le]

theorem logFunction_congr {r s : Cl} (h : ‖r‖₊ = ‖s‖₊) : lg r = lg s := congrArg (fun t : ℝ≥0 => Real.logb ℓ t) h

def drop (b : Fin (m + 1) → ℚ) (i : Fin (m + 1)) : ℚ := ∑ k, b k * if i < k then -1 else 0

omit [SteinbergRankThree.Datum] in
@[simp] theorem drop_last (b : Fin (m + 1) → ℚ) : drop b (.last m) = 0 := by simp [drop, (Fin.le_last _).not_gt]

omit [SteinbergRankThree.Datum] in
@[simp] theorem drop_vertex (k i : Fin (m + 1)) : drop (Simplex.vertex k) i = if i < k then -1 else 0 := by
  simp only [drop, Simplex.vertex_val, boole_mul, sum_ite_eq', mem_univ, ite_true]

end Minors

namespace Hs

structure Over (z : Hs m) (b : Simplex (Fin (m + 1))) : Prop where
  orth : z.Orth
  log_vec₂ (i) : lg (z.vec i) = drop b i

theorem exists_over (b : Simplex (Fin (m + 1))) : ∃ z : Hs m, z.Over b := by
  choose r n e using fun i : Fin m => exists_log_eq_rat (drop b i.castSucc)
  obtain ⟨z, o, h, -⟩ := exists_orth 0 0 n
  exact ⟨z, o, Fin.lastCases (by simp [z.vec_last]) fun i => (logFunction_congr (h i)).trans (e i)⟩

def pt (b : Simplex (Fin (m + 1))) : Hs m := (exists_over b).choose

theorem over_pt (b : Simplex (Fin (m + 1))) : (pt b).Over b := (exists_over b).choose_spec

def corner (k : Fin (m + 1)) : Hs m := pt (.vertex k)

theorem over_corner (k : Fin (m + 1)) : (corner k).Over (.vertex k) := over_pt _

protected def star (k : Fin (m + 1)) : Set (Hs m) := {z | spread (corner k) z < ℓ}

def barycentricCoordinate (k : Fin (m + 1)) (z : Hs m) : ℝ := 1 - Real.logb ℓ (spread (corner k) z)

theorem spread_corner (k) (z : Hs m) : spread (corner k) z = (ℓ : ℝ≥0) ^ (1 - barycentricCoordinate k z) := by
  rw [barycentricCoordinate, sub_sub_cancel, rpow_logb (spread_pos ..)]

theorem mem_star : z ∈ Hs.star k ↔ 0 < barycentricCoordinate k z := by
  simpa [Hs.star, spread_corner] using ell_rpow_strictMono.lt_iff_lt (a := 1 - barycentricCoordinate k z) (b := 1)

namespace Over

theorem vec (h : z.Over b) (i) : ‖z.vec i‖₊ = (ℓ : ℝ≥0) ^ (drop b i : ℝ) := by rw [← h.log_vec₂, rpow_logNorm (by simp)]

theorem mem_chamber (h : z.Over b) : z ∈ chamber := by
  refine ⟨h.orth, ?_, fun i j l => ?_⟩
  · rw [h.vec, ← NNReal.rpow_neg_one]
    refine ell_rpow_strictMono.monotone (mod_cast (?_ : -1 ≤ drop b 0))
    exact le_trans (by simp) (sum_le_sum (f := fun k => b k * -1) fun k _ => mul_le_mul_of_nonneg_left (by split <;> simp) (b.nonneg k))
  · simp only [h.vec]
    exact ell_rpow_strictMono.monotone (Rat.cast_le.2 (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by grind) (b.nonneg k)))

theorem mem_region (h : z.Over b) : z ∈ region (Hs m) 1 := chamber_subset h.mem_chamber

theorem spread_eq (h : y.Over b) (k : z.Over b) : spread y z = 1 :=
  (h.orth.spread_le k.orth (by simp [h.vec, k.vec])).antisymm (by simp)

theorem congr (h : y.Over b) (e : spread y z = 1) : z.Over b :=
  ⟨((mem_chamber_congr e).1 h.mem_chamber).1, fun i => h.log_vec₂ i ▸ logFunction_congr (by simpa using (spread_eq_one.1 e (Pi.single i 1)).symm)⟩

theorem log_form_eq_sum (h : z.Over b) (a) : lg (z.form a) = ∑ k, b k * lg ((corner k).form a) := by
  obtain rfl | n := eq_or_ne a 0
  · simp [lg]
  obtain ⟨i, e⟩ := exists_form_eq_term a
  have p : a i ≠ 0 := fun p => n (by simpa [p] using e z h.mem_chamber)
  have q {z : Hs m} {b} (h : z.Over b) : lg (z.form a) = lg (algebraMap _ _ (a i)) + drop b i := by
    rw [← h.log_vec₂, ← logNorm_mul₃ (by simpa) (by simp)]; exact logFunction_congr (by simpa using e z h.mem_chamber)
  simp only [q h, q (over_corner _), drop_vertex, mul_add, sum_add_distrib, ← sum_mul]
  simp only [drop, Rat.cast_sum, Rat.cast_mul, Simplex.sum_cast, one_mul]

theorem barycentricCoordinate_eq (h : z.Over b) (k) : barycentricCoordinate k z = b k := by
  have o := over_corner k
  have e (i j) : drop (Simplex.vertex k) i + drop b j - (1 - b k + (drop b i + drop (Simplex.vertex k) j)) = ∑ l, b l *
      ((if i < k then -1 else 0) + (if j < l then -1 else 0) - (1 - (if l = k then 1 else 0) + ((if i < l then -1 else 0) + if j < k then -1 else 0))) := by
    simp only [drop_vertex, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, b.sum, one_mul, mul_boole, sum_ite_eq', mem_univ, ite_true]; rfl
  suffices spread (corner k) z = (ℓ : ℝ≥0) ^ (1 - b k : ℝ) by linarith [ell_rpow_strictMono.injective (spread_corner k z ▸ this)]
  refine (o.orth.spread_le h.orth fun i j => ?_).antisymm ?_
  · simp only [o.vec, h.vec, ← NNReal.rpow_add ell_pos.ne']
    refine ell_rpow_strictMono.monotone (mod_cast sub_nonpos.1 ((e i j).trans_le (sum_nonpos fun l _ => ?_)))
    exact mul_nonpos_of_nonneg_of_nonpos (b.nonneg l) (by clear * -; grind)
  · obtain ⟨i, p⟩ : ∃ i : Fin (m + 1), i.1 + 1 = k ∨ k.1 = 0 ∧ i.1 = m := k.cases ⟨.last m, by simp⟩ fun i => ⟨i.castSucc, by simp⟩
    have l := spread_le_iff.1 (le_refl (spread (corner k) z)) (Pi.single k 1) (Pi.single i 1)
    have q := sub_eq_zero.1 ((e k i).trans (sum_eq_zero fun l _ => mul_eq_zero_of_right _ (by clear * - p; grind)))
    simp only [form_single, o.vec, h.vec, spread_corner, ← NNReal.rpow_add ell_pos.ne', ell_rpow_strictMono.le_iff_le] at l ⊢
    replace q := congrArg (Rat.cast (K := ℝ)) q
    push_cast at q; linarith

end Over

theorem exists_over_of_mem (h : z ∈ chamber) : ∃ b, z.Over b := by
  choose t e using fun i => exists_rat_log_eq (z.vec i)
  let b : Fin (m + 1) → ℚ := Fin.cons (1 + t 0) fun i => t i.succ - t i.castSucc
  have d (i) : drop b i = t i := by
    induction i using Fin.reverseInduction with
    | last => exact (drop_last b).trans (Rat.cast_injective (α := ℝ) (by simp [← e, z.vec_last]))
    | cast i h =>
      have : drop b i.succ - drop b i.castSucc = b i.succ := by
        rw [drop, drop, ← sum_sub_distrib, Fintype.sum_eq_single i.succ fun k n => by clear * - n; grind]; simp
      simp only [b, Fin.cons_succ] at this h ⊢; linarith
  have p : 0 ≤ b 0 := by
    have := (log_le_log₂ (r := ℓ) (by simp [NeZero.ne ℓ]) (z.vec_ne_zero 0)).2 (by simpa using h.2.1)
    rw [← Rat.cast_nonneg (K := ℝ)]; simp [b, e] at this ⊢; linarith
  have q (i : Fin m) : 0 ≤ b i.succ := by simpa [b, e] using (log_le_log₂ (z.vec_ne_zero _) (z.vec_ne_zero _)).2 (h.2.2 i.castSucc_le_succ)
  refine ⟨⟨b, Fin.cases p q, ?_⟩, h.1, by simpa [d]⟩
  have := d 0
  simp [drop, Fin.sum_univ_succ, b] at this ⊢; linarith

theorem exists_smul_over (z : Hs m) : ∃ (δ : SL(m + 1, ℚ_[ℓ])) (b : _), (δ • z).Over b :=
  (exists_smul_mem_chamber z).imp fun _ => exists_over_of_mem

theorem exists_spread_pow_le (z : Hs m) : ∃ (δ : SL(m + 1, ℚ_[ℓ])) (k : _), spread (corner k) (δ • z) ^ (m + 1) ≤ ℓ ^ m := by
  obtain ⟨δ, b, h⟩ := z.exists_smul_over
  obtain ⟨k, -, l⟩ := exists_le_of_sum_le univ_nonempty (f := fun _ => 1) (g := fun k => (m + 1) * (b k : ℝ)) (by simp [← mul_sum])
  refine ⟨δ, k, ?_⟩
  rw [spread_corner, h.barycentricCoordinate_eq, ← NNReal.rpow_mul_natCast, ← NNReal.rpow_natCast]
  exact ell_rpow_strictMono.monotone (by push_cast; linarith)

theorem star_subset (k : Fin (m + 1)) : Hs.star k ⊆ region (Hs m) 2 := fun z (h : spread _ z < ℓ) => mem_region_iff_height.2 <| by
  grw [height_le_spread (corner k), h, mem_region_iff_height.1 (over_corner k).mem_region, pow_one, sq]

theorem isVertex_corner (k : Fin (m + 1)) : IsVertex (corner k) :=
  (over_corner k).orth.isVertex (r := fun i => if i < k then ℓ else 1) fun i => by
    rw [(over_corner k).vec, drop_vertex]; split <;> simp [NNReal.rpow_neg_one, nnnorm_ell_padic]

theorem canon_corner (k : Fin (m + 1)) : canon (corner k) = ℓ ^ k.1 := by
  simp [(over_corner k).orth.canon_eq, (over_corner k).vec, apply_ite, prod_ite, NNReal.rpow_neg_one, filter_gt_eq_Iio]

def normStabiliser (S : Set (Hs m)) : Subgroup SL(m + 1, ℚ_[ℓ]) where
  carrier := {δ | ∀ z ∈ S, spread (δ • z) z = 1}
  one_mem' := by simp
  mul_mem' {γ δ} a b z h := le_antisymm (by grw [spread_triangle _ (γ • z), mul_smul, spread_sl_smul, a z h, b z h, one_mul]) (by simp)
  inv_mem' {δ} a z h := by rw [← spread_sl_smul δ, smul_inv_smul, spread_comm, a z h]

theorem normStabiliser_anti {S S' : Set (Hs m)} (h : S ⊆ S') : normStabiliser S' ≤ normStabiliser S := fun _ k z m => k z (h m)

theorem spread_smul_self : spread (δ • z) z = 1 ↔ ∀ a, ‖z.form (a ᵥ* δ.1)‖₊ = ‖z.form a‖₊ := by
  have k (e : ‖z.factor δ.toGL‖₊ = 1) : spread (δ • z) z = 1 ↔ ∀ a, ‖z.form (a ᵥ* δ.1)‖₊ = ‖z.form a‖₊ := by
    simp only [spread_eq_one, sl_smul, nnnorm_form_smul, e, div_one]; rfl
  refine ⟨fun h => (k ?_).1 h, fun h => (k ?_).2 h⟩
  · simpa [canon_sl_smul, pow_eq_one_iff] using canon_congr h
  · simpa [factor, z.vec_last] using! h (Pi.single (.last m) 1)

theorem isOpen_fixer {S : Set (Hs m)} {R} (h : S ⊆ region _ R) : IsOpen (normStabiliser S : Set SL(m + 1, ℚ_[ℓ])) := by
  have p := ell_pos
  have k : ∀ᶠ δ : SL(m + 1, ℚ_[ℓ]) in 𝓝 1, ∀ i j, ‖(δ.1 - 1) i j‖₊ ≤ ((ℓ : ℝ≥0) ^ R * ℓ ^ R * ℓ)⁻¹ :=
    eventually_all.2 fun i => eventually_all.2 fun j => Tendsto.eventually_le_const (v := 0) (by positivity) <|
      Continuous.tendsto' ((continuous_subtype_val.sub continuous_const).matrix_elem i j).nnnorm _ _ (nnnorm_eq_zero.2 (sub_self _))
  refine Subgroup.isOpen_of_mem_nhds _ (k.mono fun δ k z s => spread_smul_self.2 fun a => ?_)
  obtain rfl | n := eq_or_ne a 0
  · simp
  have l : ‖z.form (a ᵥ* (δ.1 - 1))‖₊ < ‖z.form a‖₊ := by
    grw [form_le_height, nnnorm_vecMul_le k, z.le_height_mul_form a, mem_region_iff_height.1 (h s)]
    exact lt_of_eq_of_lt (by field_simp) (div_lt_self (by simpa) one_lt_ell)
  simpa [Matrix.vecMul_sub] using (IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm l.ne).trans (max_eq_right l.le)

def stab (k : Fin (m + 1)) : Subgroup SL(m + 1, ℚ_[ℓ]) := normStabiliser {corner k}

theorem mem_stab : δ ∈ stab k ↔ spread (δ • corner k) (corner k) = 1 := by simp [stab, normStabiliser]

theorem normStabiliser_le_stab (k : Fin (m + 1)) : normStabiliser (region _ 1) ≤ stab k := normStabiliser_anti (by simpa using (over_corner k).mem_region)

theorem isOpen_stab (k : Fin (m + 1)) : IsOpen (stab k : Set SL(m + 1, ℚ_[ℓ])) := Subgroup.isOpen_mono (normStabiliser_le_stab k) (isOpen_fixer le_rfl)

theorem isCompact_stab (k : Fin (m + 1)) : IsCompact (stab k : Set SL(m + 1, ℚ_[ℓ])) :=
  let ⟨_, c, h⟩ := Lam.exists_isCompact (m := m) 1
  have r := (over_corner k).mem_region
  c.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_stab k)) fun δ s => h δ _ r ((mem_region_congr (mem_stab.1 s)).2 r)

theorem spread_congr (h : spread x y = 1) (z) : spread x z = spread y z :=
  le_antisymm (by simpa [h] using spread_triangle x y z) (by simpa [h, spread_comm y x] using spread_triangle y x z)

theorem tentFunction_smul_of_mem_stabilizer (h : δ ∈ stab k) (z : Hs m) : barycentricCoordinate k (δ • z) = barycentricCoordinate k z := by
  rw [barycentricCoordinate, ← spread_congr (mem_stab.1 h), spread_sl_smul, barycentricCoordinate]

theorem mem_chamber_of_near (v : IsVertex y) (l : spread y z < ℓ) (h : z ∈ chamber) : y ∈ chamber := by
  have k {a b} (h : ‖z.form a‖₊ ≤ ‖z.form b‖₊) : ‖y.form a‖₊ ≤ ‖y.form b‖₊ := not_lt.1 fun c => by
    have n : a ≠ 0 := by rintro rfl; simp at c
    have p : 0 < ‖z.form a‖₊ := by simpa
    have q : 0 < ‖y.form b‖₊ := by simpa using p.trans_le h
    obtain ⟨⟨s, e⟩, t, f⟩ := And.intro (v.exists_nnnorm a) (v.exists_nnnorm b)
    have d : ‖y.form b‖₊ * ℓ ≤ ‖y.form a‖₊ := by rw [e, f] at c ⊢; exact mul_ell_le c
    refine (spread_le_iff.1 (le_refl (spread y z)) a b).not_gt ((mul_lt_mul_of_pos_right l (mul_pos p q)).trans_le ?_)
    grw [← d, ← h]; exact le_of_eq (by ring)
  have s (z : Hs m) (i) (c : ℚ_[ℓ]) : ‖z.form (c • Pi.single i 1)‖₊ = ‖c‖₊ * ‖z.vec i‖₊ := by simp [nnnorm_smul]
  refine ⟨fun a i => s y .. ▸ k (s z .. ▸ h.1 a i), ?_, fun i j l => ?_⟩
  · have := @k ((ℓ : ℚ_[ℓ]) • Pi.single (.last m) 1) (Pi.single 0 1)
    rw [s, s] at this; simpa [vec_last, nnnorm_ell_padic, h.2.1] using this
  · simpa [h.2.2 l] using @k (Pi.single i 1) (Pi.single j 1)

namespace Over

theorem mem_stab_of_pos (h : z.Over b) (p : 0 < barycentricCoordinate k (δ • z)) : δ ∈ stab k := by
  have v : IsVertex (δ⁻¹ • corner k) := by simpa using isVertex_corner k
  obtain ⟨c, o⟩ := exists_over_of_mem (mem_chamber_of_near v (by rw [← spread_sl_smul δ, smul_inv_smul]; exact mem_star.2 p) h.mem_chamber)
  obtain ⟨j, n⟩ := c.exists_ne_zero
  have e := (isVertex_corner j).spread_eq_one v (mem_star.2 (o.barycentricCoordinate_eq j ▸ mod_cast (c.nonneg j).lt_of_ne' n))
  obtain rfl : j = k := by
    obtain ⟨s, f⟩ := (isVertex_corner k).exists_nnnorm (δ⁻¹.toGL (.last m))
    obtain ⟨t, g⟩ := exists_int_logb s
    have q := canon_congr e
    rw [canon_sl_smul, canon_corner, canon_corner, ← rpow_logb (factor_pos ..), factor, f, coe_nnnorm, g, ← NNReal.rpow_mul_natCast,
      ← NNReal.rpow_natCast, ← NNReal.rpow_natCast, ← NNReal.rpow_add ell_pos.ne'] at q
    have r : (j.1 : ℤ) = t * (m + 1 : ℕ) + k.1 := mod_cast ell_rpow_strictMono.injective q
    have a := j.2; have b := k.2
    obtain rfl : t = 0 := by zify at a b; push_cast at r; nlinarith
    omega
  exact (stab j).inv_mem_iff.1 (mem_stab.2 (spread_comm .. ▸ e))

theorem mem_stab (h : z.Over b) (o : (δ • z).Over c) (n : c k ≠ 0) : δ ∈ stab k :=
  h.mem_stab_of_pos (o.barycentricCoordinate_eq k ▸ mod_cast (c.nonneg k).lt_of_ne' n)

theorem unique (h : z.Over b) (o : (δ • z).Over c) : c = b := by
  refine Simplex.ext (funext fun k => (sum_eq_sum_iff_of_le fun k _ => ?_).1 (c.sum.trans b.sum.symm) k (mem_univ k))
  by_cases n : c k = 0
  · simp [n]
  · exact Rat.cast_le (K := ℝ).1 (by rw [← o.barycentricCoordinate_eq, ← h.barycentricCoordinate_eq, tentFunction_smul_of_mem_stabilizer (h.mem_stab o n)])

theorem spread_smul (h : z.Over b) (s : ∀ k, b k ≠ 0 → δ ∈ stab k) : spread (δ • z) z = 1 := by
  refine spread_smul_self.2 fun a => ?_
  obtain rfl | n := eq_or_ne a 0
  · simp
  have p : z.form (a ᵥ* δ.1) ≠ 0 := right_ne_zero_of_mul (form_smul δ.toGL z a ▸ mt form_eq_zero.1 n)
  rw [← rpow_logNorm p, ← rpow_logNorm (mt form_eq_zero.1 n), h.log_form_eq_sum, h.log_form_eq_sum]
  refine congrArg _ (sum_congr rfl fun k _ => ?_)
  by_cases n : b k = 0
  · simp [n]
  · rw [logFunction_congr (spread_smul_self.1 (Hs.mem_stab.1 (s k n)) a)]

theorem smul (h : z.Over b) (s : ∀ k, b k ≠ 0 → δ ∈ stab k) : (δ • z).Over b := h.congr (spread_comm .. ▸ h.spread_smul s)

end Over
end Hs

namespace Minors
open Hs

def logGap (y z : Hs m) : ℝ≥0 := 1 ⊓ ⨆ a, ‖(y.form a - z.form a) / z.form a‖₊

@[simp] theorem logGap_le_one (y z : Hs m) : logGap y z ≤ 1 := inf_le_left

theorem iSup_sub_le_iff : ⨆ a, ‖(y.form a - z.form a) / z.form a‖₊ ≤ K ↔ ∀ a, ‖y.form a - z.form a‖₊ ≤ K * ‖z.form a‖₊ := by
  refine (ciSup_le_iff ⟨height y * height z + height z * height z, Set.forall_mem_range.2 fun a => ?_⟩).trans (forall_congr' fun a => ?_)
  · grw [sub_div, nnnorm_sub_le, form_div_le, form_div_le]
  · obtain rfl | n := eq_or_ne a 0
    · simp
    · rw [nnnorm_div, div_le_iff₀ (by simpa)]

theorem logGap_le_iff (l : K < 1) : logGap y z ≤ K ↔ ∀ a, ‖y.form a - z.form a‖₊ ≤ K * ‖z.form a‖₊ := by
  rw [logGap, min_le_iff, or_iff_right l.not_ge, iSup_sub_le_iff]

theorem spread_of_logGap (l : logGap y z < 1) : spread y z = 1 := spread_eq_one.2 fun a => by
  obtain rfl | n := eq_or_ne a 0
  · simp
  have k := ((logGap_le_iff l).1 le_rfl a).trans_lt (mul_lt_of_lt_one_left (by simpa) l)
  simpa using (IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm k.ne).trans (max_eq_right k.le)

theorem logGap_of_far (h : spread y z ≠ 1) : logGap y z = 1 := (logGap_le_one y z).eq_of_not_lt (mt spread_of_logGap h)

@[simp] theorem logGap_smul (γ : GL (Fin (m + 1)) ℚ_[ℓ]) (y z : Hs m) : logGap (γ • y) (γ • z) = logGap y z := by
  suffices k : ∀ (γ : GL (Fin (m + 1)) ℚ_[ℓ]) (y z : Hs m), logGap (γ • y) (γ • z) ≤ logGap y z from
    (k ..).antisymm (by simpa using k γ⁻¹ (γ • y) (γ • z))
  intro γ y z
  obtain e | l := (logGap_le_one y z).eq_or_lt
  · simp [e]
  have h := (logGap_le_iff l).1 le_rfl
  have f : ‖y.factor γ‖₊ = ‖z.factor γ‖₊ := spread_eq_one.1 (spread_of_logGap l) _
  have g : ‖(z.factor γ - y.factor γ) / z.factor γ‖₊ ≤ logGap y z := by rw [nnnorm_div, div_le_iff₀ (factor_pos ..), ← nnnorm_neg, neg_sub]; exact h _
  refine (logGap_le_iff l).2 fun a => ?_
  have e : (γ • y).form a - (γ • z).form a =
      (y.form (a ᵥ* γ.1) - z.form (a ᵥ* γ.1) + (z.factor γ - y.factor γ) / z.factor γ * z.form (a ᵥ* γ.1)) / y.factor γ := by
    have := y.factor_ne_zero γ; have := z.factor_ne_zero γ
    rw [y.form_smul, z.form_smul]; field_simp; ring
  grw [e, nnnorm_div, IsUltrametricDist.nnnorm_add_le_max, h, nnnorm_mul, g, max_self, f, nnnorm_form_smul, mul_div_assoc]

@[simp] theorem logGap_sl_smul (δ : SL(m + 1, ℚ_[ℓ])) (y z : Hs m) : logGap (δ • y) (δ • z) = logGap y z := logGap_smul δ.toGL y z

end Minors
end SteinbergForms

import Gln.GaussianModel.SteinbergForms.Leaf.Lists.PolynomialsNearVertex

noncomputable section

namespace SteinbergForms.Leaf.Grids

open Finset MvPolynomial Filter Topology Matrix
open SteinbergRankThree.Datum (ℓ)
open Roots (log fn)
open Filling (Divisor Wall)
open scoped NNReal

variable [SteinbergRankThree.Datum] {m : ℕ} (v : Vertex m) (k : Fin 2) {y : Roots ℂ_[ℓ]} {f g : Pt (m + 1) → Curve}

theorem leg_ell (o : y ≠ 0) : y.leg (ℓ - -1 * teich (y.root ^ (ℓ - 1))) ≤ ‖y‖₊ ^ (4⁻¹ : ℝ) * y.leg ℓ := by
  obtain ⟨u, p, e, s⟩ := Curve.exists_size o
  have two := Curve.two_le
  have := (Roots.leg_le_gauss _ o).trans <| Roots.gauss_fn_sub (Roots.size_pos o) y {0, 1} (C := pw (ℓ * u * 4⁻¹ + (ℓ - 1) * u + u)) fun i n => by
    rw [e, s, negPower_rpow, ← pw_add, negPower_le_negPower]
    suffices 5 * ℓ / 4 ≤ i * (ℓ - 1) + ℓ * (ℓ : ℝ) ^ (-i) by nlinarith
    obtain rfl | l | l : i = 2 ∨ 3 ≤ i ∨ i < 0 := by grind
    · simp only [_root_.zpow_neg, zpow_ofNat, Int.cast_ofNat]; field_simp; nlinarith
    · rify at l; nlinarith [show 0 ≤ ℓ * (ℓ : ℝ) ^ (-i) by positivity]
    obtain ⟨j, rfl⟩ := Int.eq_negSucc_of_lt_zero l
    have : (j + 1 : ℝ) * ℓ ≤ ℓ ^ (j + 1) := mod_cast Nat.mul_le_mul_right ℓ (Nat.lt_pow_self Curve.prime.one_lt)
    rw [Int.neg_negSucc, zpow_natCast]; grw [← this]; push_cast; nlinarith [j.cast_nonneg (α := ℝ), mul_nonneg j.cast_nonneg (sub_nonneg.2 two)]
  rw [← mul_le_mul_iff_left₀ (negPower_pos u), e, negPower_rpow, ← map_natCast (algebraMap ℚ_[ℓ] Curve), Roots.leg_algebraMap o, Curve.nnnorm_ell, negPower_rpow, one_mul, s, ← pw_add, ← pw_add]
  rw [← Curve.nnnorm_root e, ← Roots.nnnorm_coord, ← y.leg_teich, ← map_mul, ← Roots.root]
  convert y.leg.map_sub_le (y.leg_self.trans_le zero_le) this using 2
  rw [sub_mul, mul_assoc, ← map_mul, pow_sub_one_mul Curve.prime.ne_zero, Roots.root_pow]; simp [Roots.root, Algebra.smul_def, add_comm]

theorem sharp_sum {ι : Type} (s : Finset ι) {f : ι → Curve} {B} (h : ∀ i, y.leg (f i) ≤ B) :
    ‖y.sharp (∑ i ∈ s, f i) ^ ℓ - ∑ i ∈ s, y.sharp (f i) ^ ℓ‖₊ ≤ y.blur * B ^ ℓ := by
  induction s using Finset.cons_induction with
  | empty => simp [NeZero.ne]
  | cons i s _ I =>
    have S := y.leg.map_sum_le (s := s) fun i _ => h i
    rw [sum_cons, sum_cons]
    replace h := h i; generalize f i = a at h ⊢; generalize ∑ i ∈ s, f i = b at S I ⊢
    have l {a} (h : y.leg a ≤ B) : ‖y.sharp a‖₊ ≤ B := by simpa
    have A := Curve.val_pow_pow_sub NormedField.valuation (l (y.leg.map_add_le h S)) (nn_add_le (l h) (l S)) (Curve.nnnorm_ell'.trans_le y.le_blur) y.blur_le_one
      ((y.sharp_add a b).trans (by grw [max_le h S])) 1
    have C := Curve.val_binomial NormedField.valuation (l h) (l S)
    simp only [NormedField.valuation_apply, pow_one] at A C
    grw [Curve.nnnorm_ell', y.le_blur, l S, pow_sub_one_mul Curve.prime.ne_zero] at C
    convert nn_add_le (nn_add_le (A.trans (mul_le_of_le_one_left' y.blur_le_one)) C) I using 2; ring

@[simps] def rim : Rim := ⟨v.centre, v.depth, v.pos⟩

theorem tendsto_coord (j) : Tendsto (‖v.coord j ·‖₊) (margin v) (𝓝 1) := tendsto_order.2
  ⟨fun _ l => margin_of (((tendsto_negPower_mul 1).eventually_const_lt l).mono fun _ h _ _ i => h.trans_le (by simpa using (i.2.1 j).1)),
    fun _ l => margin_of (((tendsto_negPower_mul (-1)).eventually_lt_const l).mono fun _ h _ _ i => h.trans_le' (by simpa using (i.2.1 j).2))⟩

theorem hasPositiveGenericLimit_coord (j) : HasPositiveGenericLimit v (‖v.coord j ·‖₊) :=
  ⟨1, one_pos, tendsto_coord v j, mem_of_superset (piece_mem (F := 1) (by simp [Primitive])) fun _ i => by simpa using i.2.1 j⟩

theorem centre_eq (z : Pt (m + 1)) : ‖z.base - v.centre‖₊ = ‖v.coord none z‖₊ * pw v.depth := (div_eq_iff (pw_ne_zero _)).1 (nnnorm_place (rim v) z.base).symm

theorem tendsto_centre : Tendsto (‖·.base - v.centre‖₊) (margin v) (𝓝 (pw v.depth)) := by simpa [centre_eq] using (tendsto_coord v none).mul_const (pw v.depth)

theorem margin_base (y : Roots ℂ_[ℓ]) : ∃ u > (0 : ℝ), ‖y‖₊ ≤ pw (ℓ * u) ∧ ‖v.centre‖₊ ≤ pw (ℓ * u) ∧ ∀ᶠ z in margin v, ‖z.base‖₊ ≤ pw (ℓ * u) := by
  obtain ⟨r, a, b⟩ := _root_.exists_between (show max ‖y‖₊ (max ‖v.centre‖₊ (pw v.depth)) < 1 from
    max_lt y.norm_lt_one (max_lt v.centre.norm_lt_one (powNeg_lt_one_iff.2 (Rat.cast_pos.2 v.pos))))
  obtain ⟨u, p, rfl⟩ := Curve.exists_depth a.pos b
  simp only [max_lt_iff] at a
  exact ⟨u, p, a.1.le, a.2.1.le, ((tendsto_centre v).eventually_le_const a.2.2).mono fun _ l => (nn_le_iff l).2 a.2.1.le⟩

theorem margin_blur : ∃ q < 1, ∀ᶠ z in margin v, (z.side k).blur ≤ q := by
  obtain ⟨u, p, -, -, h⟩ := margin_base v 0
  refine ⟨pw (min 1 u), by simpa, (h.and (margin_log v)).mono fun z ⟨l, o⟩ => (z.blur_side k).trans (negPower_anti (min_le_min_left _ ?_))⟩
  obtain ⟨t, q, e, s⟩ := Curve.exists_size (Roots.ne_of_log o)
  rw [e, negPower_le_negPower, mul_le_mul_iff_right₀ (by linarith [Curve.two_le])] at l; nlinarith [Curve.two_le]

theorem same_base (y : Roots ℂ_[ℓ]) : (Same v (fun z => untilt (z.base - y).coord) fun z => toC (scalar v.depth) * v.coord none z + untilt (v.centre - y).coord) ∧
    Tendsto (‖·.base - y‖₊) (margin v) (𝓝 ((rim v).size y)) ∧ ∀ᶠ z in v.generic, ‖z.base - y‖₊ = (rim v).size y := by
  obtain ⟨u, p, a, b, h⟩ := margin_base v y
  have n : toC (scalar v.depth) ≠ 0 := by rw [← nnnorm_ne_zero_iff, nnnorm_toC]; simp
  obtain ⟨S, le, T⟩ := Same.sum (v := v) (g := fun z => untilt (z.base - y).coord) (P := ![C (toC (scalar v.depth)) * X none, C (untilt (v.centre - y).coord)])
    (f := ![fun z => untilt (z.base - v.centre).coord, fun _ => untilt (v.centre - y).coord]) (q := pw (min 1 (u / 2)))
    (Fin.forall_fin_two.2 ⟨.of_eq (by simp [Vertex.coord, mul_div_cancel₀ _ n]), .of_eq (by simp)⟩)
    (fun B h => Fin.forall_fin_two.2 ⟨fun t l => by simpa using nn_sub_le (h t l) (h 0 (by simp)), fun _ _ => by simpa using h 0⟩) (by simpa) <| h.mono fun z c B l => by
      replace l : ‖z.base - v.centre‖₊ ≤ B ∧ ‖v.centre - y‖₊ ≤ B := by simpa using l
      obtain rfl | o := eq_zero_or_pos B
      · simp only [nonpos_iff_eq_zero, nnnorm_eq_zero, sub_eq_zero] at l; simp [l]
      obtain ⟨t, q, e⟩ := Curve.exists_depth (lt_min o (negPower_pos (ℓ * u))) (min_lt_of_right_lt (powNeg_lt_one_iff.2 (by nlinarith [Curve.two_le])))
      have : u ≤ t := by have := negPower_le_negPower.1 (e.ge.trans inf_le_right); nlinarith [Curve.two_le]
      have := (coord_add q (e ▸ le_min l.1 (nn_sub_le c b)) (e ▸ le_min l.2 (nn_sub_le b a))).trans
        (mul_le_mul' (b := pw (min 1 (u / 2))) (by gcongr) (e.ge.trans inf_le_left))
      simpa using this
  refine ⟨by simpa using S, ?_⟩
  obtain e | _ := (margin v).eq_or_neBot; · simp [e, le_bot_iff.1 (generic_le.trans e.le)]
  obtain ⟨⟨M, o, t, E⟩, -⟩ := T 0 (((tendsto_centre v).eventually_ne (pw_ne_zero _)).mono fun _ h => by rw [← nnnorm_ne_zero_iff]; simpa using h)
  simp only [nnnorm_untilt, Roots.nnnorm_coord] at t E
  suffices M = (rim v).size y from this ▸ ⟨t, E⟩
  refine (max_eq_left (le_of_forall_gt_imp_ge_of_dense fun c l => ?_)).symm.trans (tendsto_nhds_unique (t.max (tendsto_centre v))
    ((tendsto_const_nhds.max (tendsto_centre v)).congr fun z => eq_of_forall_ge_iff fun c => ?_))
  · exact (le_of_tendsto_of_tendsto (tendsto_centre v) (t.const_mul (c / M)) ((le _ ((one_lt_div o).2 l)).mono fun _ h => by simpa using h 0)).trans (div_mul_cancel₀ _ o.ne').le
  · simp only [max_le_iff]; exact and_congr_left fun h => by rw [← nnnorm_neg]; exact (nn_le_iff (by simpa using h)).symm

theorem hasPositiveGenericLimit_dist (y) : HasPositiveGenericLimit v (‖·.base - y‖₊) := ⟨_, Rim.size_pos .., (same_base v y).2⟩

theorem same_mul (f g : Pt (m + 1) → Curve) : Same v (fun z => (z.side k).sharp (f z * g z)) ((fun z => (z.side k).sharp (f z)) * fun z => (z.side k).sharp (g z)) :=
  (margin_blur v k).imp fun _ h => h.imp_right fun h => h.mono fun z l => by grw [Pi.mul_apply, Roots.sharp_mul, l, Roots.nnnorm_sharp]

theorem same_lead {g} (h : ∀ z : Pt (m + 1), log z.base ≠ 0 → ∃ b, untilt b = g z ∧ (z.side k).leg (f z - teich b) ≤ (z.side k).blur * (z.side k).leg (f z)) :
    Same v (fun z => (z.side k).sharp (f z)) g := (margin_blur v k).imp fun _ l => l.imp_right fun l => (l.and (margin_log v)).mono fun z l => by
  obtain ⟨b, e, h⟩ := h z l.2
  grw [← e, Curve.sharp_sub le_rfl h, l.1, Roots.nnnorm_sharp]

def based : Submonoid Curve where
  carrier := {c | ∃ Q : Polynomial ℂ_[ℓ], Same v ((fun z : Pt (m + 1) => (z.side k).sharp c) ^ ℓ) fun z => Q.eval (v.coord none z)}
  one_mem' := ⟨1, by simpa using! (same_lead v k (f := 1) (g := 1) fun _ _ => ⟨1, by simp⟩).pow ℓ⟩
  mul_mem' {a b} := fun ⟨P, p⟩ ⟨Q, q⟩ => ⟨P * Q, ((same_mul v k (fun _ => a) fun _ => b).pow ℓ).trans (by simpa [mul_pow] using! p.mul q)⟩

theorem mem_based {c b} (h : ∀ y : Roots ℂ_[ℓ], y ≠ 0 → y.leg (c - teich b) ≤ y.blur * y.leg c) : c ∈ based v k :=
  ⟨.C (untilt b ^ ℓ), by simpa using! (same_lead v k (f := fun _ => c) (g := fun _ => untilt b) fun _ o => ⟨b, rfl, h _ (Shtuka.side_ne o k)⟩).pow ℓ⟩

theorem int_mem_based (c : ℤ_[ℓ]) : algebraMap ℚ_[ℓ] _ c ∈ based v k := by
  have U {c : ℚ_[ℓ]} (e : ‖c‖ = 1) : algebraMap _ _ c ∈ based v k := (Roots.exists_tilts e.le).elim fun _ h => mem_based v k fun y o =>
    (h y o).2.trans (by simp [Roots.leg_algebraMap o, show ‖c‖₊ = 1 from NNReal.eq e, Roots.blur])
  obtain rfl | n := eq_or_ne c 0; · exact mem_based v k (b := 0) (by simp)
  rw [PadicInt.unitCoeff_spec n, PadicInt.coe_mul, PadicInt.coe_pow, map_mul, map_pow, PadicInt.coe_natCast, map_natCast]
  refine mul_mem (U (PadicInt.norm_units _)) (pow_mem ?_ _)
  obtain rfl | n := eq_or_ne k 0; · exact ⟨.C (Roots.unity.sharp ℓ ^ ℓ), .of_eq (by simp [Shtuka.side])⟩
  obtain ⟨Q, q⟩ := U (c := -1) (by simp)
  have : Same v (fun z => (z.side k).sharp ℓ) fun z => (z.side k).sharp (-1 * teich (z.base.root ^ (ℓ - 1))) := by
    obtain ⟨⟨u, p, -, -, h⟩, q, l, b⟩ := And.intro (margin_base v 0) (margin_blur v k)
    refine ⟨_, max_lt l (NNReal.rpow_lt_one (z := 4⁻¹) ((powNeg_lt_one_iff (v := ℓ * u)).2 (by nlinarith [Curve.two_le])) (by simp)), ?_⟩
    filter_upwards [h, b, margin_log v] with z h b o
    rw [Roots.nnnorm_sharp]; refine Roots.sharp_sub_le ?_ (by grw [b, ← le_max_left])
    grw [Shtuka.side, ite_eq_right n, leg_ell (Roots.ne_of_log o), h, ← le_max_right]
  replace := (this.trans ((same_mul v k _ _).trans ((Same.of_eq fun _ => rfl).mul (same_lead v k fun z _ => ⟨z.base.root ^ (ℓ - 1), rfl, by simp⟩)))).pow ℓ
  refine ⟨Q * (.C (toC (scalar v.depth)) * .X + .C (untilt v.centre.coord)) ^ (ℓ - 1), this.trans ?_⟩
  convert q.mul ((same_base v 0).1.pow (ℓ - 1)) using 1 <;> ext z <;> simp [mul_pow, ← Roots.root_pow, pow_right_comm _ ℓ]

theorem same_row (i) : Same v (·.form k (v.row k i)) (v.form k i) := same_lead v k fun _ o => exists_lead v o k i

theorem margin_form : ∀ᶠ z in margin v, v.form k 0 z ≠ 0 := by
  filter_upwards [margin_log v, eventually_all.2 fun i => (same_row v k i).norm_eq,
    eventually_all.2 fun i => (tendsto_coord v (some (k, i))).eventually_ne one_ne_zero] with z o e h n
  exact (metric_pos v o k).not_ge (metric_eq v o k ▸ Finset.sup_le fun i _ => i.cases (by simp [← e, n]) fun i => by simpa [Vertex.coord, n] using h i)

theorem hasPositiveGenericLimit_sum {c : Fin (m + 1) → Curve} (h : ∀ i, c i ∈ based v k) (j) (o : ∀ y : Roots ℂ_[ℓ], y ≠ 0 → y.leg (c j) ≠ 0) :
    (HasPositiveGenericLimit v fun z => (z.side k).leg (∑ i, c i * v.row k i ⬝ᵥ z.vector k) / ‖v.form k 0 z‖₊) ∧
      ∀ i, ∀ᶠ z in v.generic, (z.side k).leg (c i * v.row k i ⬝ᵥ z.vector k) ≤ (z.side k).leg (∑ i, c i * v.row k i ⬝ᵥ z.vector k) := by
  choose Q h using h
  obtain ⟨q, l, b⟩ := margin_blur v k
  let T : Fin (m + 1) → MvPolynomial (Colour m) ℂ_[ℓ] := Fin.cons 1 fun i => X (some (k, i))
  have E (t) (P : Polynomial ℂ_[ℓ]) : eval t (P.toMvPolynomial (none : Colour m)) = P.eval (t none) := eval_toMvPolynomial ..
  have R (i) : Same v (fun z => v.form k i z / v.form k 0 z) fun z => eval (v.coord · z) (T i) :=
    ⟨0, one_pos, (margin_form v k).mono fun z n => by cases i using Fin.cases <;> simp [T, n, Vertex.coord]⟩
  refine ((Same.sum (v := v) (g := fun z => ((z.side k).sharp (∑ i, c i * v.row k i ⬝ᵥ z.vector k) / v.form k 0 z) ^ ℓ)
    (f := fun i z => ((z.side k).sharp (c i * v.row k i ⬝ᵥ z.vector k) / v.form k 0 z) ^ ℓ) (P := fun i => (Q i).toMvPolynomial none * T i ^ ℓ)
    (fun i => ?_) (fun B H i t l => ?_) l ?_).2.2 j ?_).imp (fun h => (h.rpow (ℓ : ℝ)⁻¹).congr (.of_forall fun z => by simp [NNReal.pow_rpow_inv_natCast _ Curve.prime.ne_zero]))
    fun h i => ((h i).and (generic_le (margin_form v k))).mono fun z ⟨l, n⟩ => by simpa [pow_le_pow_iff_left₀, div_le_div_iff_of_pos_right (nnnorm_pos.2 n)] using l
  · have a := ((same_mul v k (fun _ => c i) (v.row k i ⬝ᵥ ·.vector k)).trans ((Same.of_eq fun _ => rfl).mul (same_row v k i))).mul (.of_eq (f := (v.form k 0)⁻¹) fun _ => rfl)
    refine (a.pow ℓ).trans ?_
    convert (h i).mul ((R i).pow ℓ) using 1 <;> ext <;> simp [div_eq_mul_inv, mul_pow, mul_assoc]
  · have O := H (Pi.single none (t none)) (by simp [Option.forall, l])
    simp only [Fin.sum_univ_succ] at O H
    cases i using Fin.cases with
    | zero => simpa [T, NeZero.ne] using O
    | succ i =>
      simpa [T, NeZero.ne] using nn_sub_le (H (fun j => j.elim (t none) fun j => if j.2 = i then t j else 0) (by rintro (_ | j); exacts [l _, by dsimp; split <;> simp [l]])) O
  · filter_upwards [b, margin_form v k] with z b n B H
    obtain ⟨i, -, e⟩ := univ.exists_max_image (fun i => (z.side k).leg (c i * v.row k i ⬝ᵥ z.vector k)) univ_nonempty
    grw [← H i]; simp only [div_pow, ← sum_div, ← sub_div, nnnorm_div]
    grw [sharp_sum univ fun j => e j (by simp), b]; simp [mul_div_assoc]
  · filter_upwards [margin_log v, margin_form v k, (same_row v k j).norm_eq, eventually_all.2 fun i => (tendsto_coord v (some (k, i))).eventually_ne one_ne_zero] with z p n e h
    have : v.form k j z ≠ 0 := j.cases n fun i e => h i (by simp [Vertex.coord, e])
    rw [← nnnorm_ne_zero_iff, nnnorm_pow, nnnorm_div, Roots.nnnorm_sharp, map_mul, ← nnnorm_form, ← e]; simp [n, this, o _ (Shtuka.side_ne p k)]

theorem hasPositiveGenericLimit_scalar {c : ℚ_[ℓ]} (n : c ≠ 0) : HasPositiveGenericLimit v fun z => (z.side k).leg (algebraMap _ _ c) := by
  wlog l : ‖c‖ ≤ 1
  · exact ((this v k (inv_ne_zero n) (by simpa using inv_le_one_of_one_le₀ (le_of_not_ge l))).rpow (-1)).congr <| (margin_log v).mono fun z o => by
      simp [Roots.leg_algebraMap (Shtuka.side_ne o k), NNReal.rpow_neg_one, NNReal.inv_rpow]
  refine (hasPositiveGenericLimit_sum v k (c := fun i => algebraMap _ _ (if i = 0 then c else 0)) (fun i => int_mem_based v k ⟨if i = 0 then c else 0, by split <;> simp [l]⟩) 0
    fun y o => by simp [Roots.leg_algebraMap o, n]).1.congr ?_
  filter_upwards [margin_form v k, (same_row v k 0).norm_eq] with z n e using by simp [Fin.sum_univ_succ, ← nnnorm_form, ← e, n]

theorem wall_sum {z : Pt (m + 1)} (o : log z.base ≠ 0) (u) :
    z.wall k (u ᵥ* v.basis k) = (z.side k).leg (∑ i, u i • ((algebraMap ℚ_[ℓ] _ ∘ v.basis k i) ⬝ᵥ z.vector k)) := by
  rw [Shtuka.wall_eq o, nnnorm_form]; congr 1
  simp only [dotProduct, Function.comp, vecMul, map_sum, mul_sum, sum_mul, Algebra.smul_def, map_mul, mul_assoc]; exact sum_comm

theorem wall_terms {u} (n : u ≠ 0) : (HasPositiveGenericLimit v fun z => z.wall k (u ᵥ* v.basis k) / ‖v.form k 0 z‖₊) ∧
    ∀ i, ∀ᶠ z in v.generic, (z.side k).leg (u i • ((algebraMap ℚ_[ℓ] _ ∘ v.basis k i) ⬝ᵥ z.vector k)) ≤ z.wall k (u ᵥ* v.basis k) := by
  obtain ⟨j, -, h⟩ := univ.exists_max_image (‖u ·‖) univ_nonempty
  have o : u j ≠ 0 := fun e => n (_root_.funext (by simpa [e] using h))
  let b (i) := Function.surjInv untilt_surjective (toC (scalar (v.height k i)))⁻¹
  have z (i) : b i ≠ 0 := (map_ne_zero untilt).1 (by rw [Function.surjInv_eq untilt_surjective, ← nnnorm_ne_zero_iff, nnnorm_inv, nnnorm_toC]; simp)
  have E (Q i) : u i • ((algebraMap ℚ_[ℓ] _ ∘ v.basis k i) ⬝ᵥ Q) = algebraMap _ _ (u j) * (algebraMap _ _ (u i / u j) * teich (b i)⁻¹ * v.row k i ⬝ᵥ Q) := by
    have A := congr(teich $(inv_mul_cancel₀ (z i)))
    rw [map_mul, map_one] at A
    conv_lhs => rw [← div_mul_cancel₀ (u i) o, ← one_mul (_ ⬝ᵥ Q), ← A]
    simp only [dotProduct, Function.comp, Vertex.row, Algebra.smul_def, map_mul, b, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  refine (hasPositiveGenericLimit_sum v k (c := fun i => algebraMap _ _ (u i / u j) * teich (b i)⁻¹)
    (fun i => mul_mem (int_mem_based v k ⟨_, by simpa using div_le_one_of_le₀ (h i (by simp)) (norm_nonneg _)⟩) (mem_based v k (b := (b i)⁻¹) (by simp))) j
    fun _ _ => by simp [o, z]).imp (fun h => ((hasPositiveGenericLimit_scalar v k o).mul h).congr ((margin_log v).mono fun x p => ?_)) fun h i => ?_
  · simp only [wall_sum v k p, E, ← mul_sum, map_mul, mul_div_assoc]
  · filter_upwards [h i, generic_le (margin_log v)] with x l p
    simp only [wall_sum v k p, E, ← mul_sum, map_mul _ (algebraMap ℚ_[ℓ] Curve (u j))]; gcongr

theorem hasPositiveGenericLimit_wall {l} (n : l ≠ 0) : HasPositiveGenericLimit v fun z => z.wall k l / ‖v.form k 0 z‖₊ := by
  obtain ⟨u, rfl⟩ := vecMul_surjective_iff_isUnit.2 (v.basis k).isUnit l
  exact (wall_terms v k (by rintro rfl; simp at n)).1

theorem metric_div : ∀ᶠ z in margin v, v.metric k z / ‖v.form k 0 z‖₊ = 1 ⊔ univ.sup fun i => ‖v.coord (some (k, i)) z‖₊ := by
  filter_upwards [margin_log v, eventually_all.2 fun i => (same_row v k i).norm_eq, margin_form v k] with z o e n
  exact eq_of_forall_ge_iff (by simp [metric_eq v o, ← e, NNReal.finset_sup_div, Fin.forall_fin_succ, n, Vertex.coord])

theorem hasPositiveGenericLimit_metric : HasPositiveGenericLimit v fun z => v.metric k z / ‖v.form k 0 z‖₊ := by
  refine .congr ?_ (EventuallyEq.symm (metric_div v k))
  induction (univ : Finset (Fin m)) using Finset.cons_induction with
  | empty => simpa using .const one_pos
  | cons i _ _ h => simpa only [sup_cons, sup_left_comm (1 : ℝ≥0)] using (hasPositiveGenericLimit_coord v _).max h

theorem hasPositiveGenericLimit_size (c : Rim) : HasPositiveGenericLimit v (c.size ·.base) := (hasPositiveGenericLimit_dist v _).max (.const (negPower_pos _))

theorem hasPositiveGenericLimit_bound (D β) : HasPositiveGenericLimit v (v.bound D β) :=
  .mul (.prod fun l => .rpow _ <| ((hasPositiveGenericLimit_metric v l.side).div (hasPositiveGenericLimit_wall v l.side l.ne_zero)).congr <|
    (margin_form v l.side).mono fun _ n => div_div_div_cancel_right₀ (by simpa) ..) (.prod fun c => (hasPositiveGenericLimit_size v c).rpow _)

end SteinbergForms.Leaf.Grids

import Gln.GaussianModel.RankTwo.Points.FixedPoints.RowBezoutBound
import Gln.GaussianModel.RankTwo.Points.FixedPoints.ColumnMean
import Gln.GaussianModel.RankTwo.Points.Rows.RandomRowLaw
import Gln.GaussianModel.RankTwo.Points.Rows.Formula
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Main

noncomputable section
namespace RankTwoForms.Points.Fixed
open GaussianFoundations Maass Planes Filter Topology Finset Lattices Points.Rows
open GaussianFoundations.Motives (Qbar)
open Weight (uniform)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) (Y : Rules W) {α : Type} [Fintype α] {θ δ : ℝ}

theorem ae_prod {P Q : Type} {w : Weight P} {v : Weight Q} {p : P × Q → Prop} (h : ∀ᶠ x in w.ae, ∀ᶠ y in v.ae, p (x, y)) : ∀ᶠ z in (w.prod v).ae, p z :=
  w.ae_bind (by simpa using h)

theorem ae_ne (r : ∀ i, ZMod (F.p i).1) : ∀ᶠ k in F.slope.ae, ∀ᶠ i in F.𝒰, k i ≠ r i := by
  refine (Weight.ae_ulim_iff_tendsto_prob_zero (p := fun i (k : ℕ) => k ≠ r i) _).2 ((tendsto_inv_atTop_zero.comp F.tendsto_real).congr fun i => ?_)
  simpa [Weight.ite_const (slopes _), Weight.uniform_apply] using! (slopes_residue fun k => if k = r i then 1 else 0).symm

theorem ae_apart (n) : ∀ᶠ y in F.slope.ae, ∀ᶠ x in F.slope.ae, ∀ᶠ i in F.𝒰, ∀ a : Bool × Fin n, ¬((F.p i : ℕ) : ℤ) ∣ y i - num (x i) a := by
  simp only [eventually_all, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  rintro ⟨_ | _, a⟩
  · exact (ae_ne F fun _ => a).mono fun _ h => .of_forall fun _ => by simpa [num, eq_comm] using h
  · exact .of_forall fun y => by simpa [num, eq_sub_iff_add_eq] using ae_ne F fun i => y i - a

def rowExcess (Λ : Planes.Levels W) (m : Member) (θ M : ℝ) (n : ℕ) (ω : (F.I → Lattices.Lat) × (F.I → ℕ) × (F.I → ℕ)) : ℝ :=
  excess F Λ (fun _ => M) θ (fun (a : Bool × Fin n) i => (intEmb auxMu * (ω.2.1 i - num (ω.2.2 i) a))⁻¹) fun a => F.value Y (F.point ω.1 ω.2.1 fun i => num (ω.2.2 i) a) m

@[fun_prop] theorem bdd_rowExcess (Λ m M n) : Bdd (rowExcess F Y Λ m θ M n) := bdd_excess ..

theorem rowExcess_le {Λ : Planes.Levels W} (d : Disjoint Λ.sites Y.sites) {m M n r l} {y x : F.I → ℕ} (σ : 0 < M) (p : 0 < θ) (T : F.AtDepth (M / 2 + 1 + θ)) {φ : F.I → _}
    (one : ((2 * n : ℕ) : ℝ)⁻¹ + (M / 2 + 1 + θ) / M ≤ 1) (h : ∀ᶠ i in F.𝒰, (T.D i).IsBound (Λ.frame M) (fun B z => Y.member (Line.direction B ((F.p i).leg, 1) z) m)
      ⊤ ((T.D i).ball θ) ((2 * n : ℕ) : ℝ)⁻¹ (((2 * n : ℕ) : ℝ)⁻¹ + (M / 2 + 1 + θ) / M) (2 * n) (φ i))
    (apart : ∀ᶠ i in F.𝒰, ∀ a : Bool × Fin n, ¬((F.p i : ℕ) : ℤ) ∣ y i - num (x i) a) (lt : r < rowExcess F Y Λ m θ M n (l, y, x) + 1 / 4) :
    ∀ᶠ i in F.𝒰, θ / (M / 2 + 1 + θ) * r ≤ φ i (farLine (F.p i) (rowBasis (l i) (y i)), rowBasis (l i) (y i)) := by
  by_contra low
  refine lt.not_ge (le_sub_iff_add_le.1 (excess_le Y d σ p T ?_))
  filter_upwards [h, T.eq, apart, Ultrafilter.eventually_not.2 low, (IsFormula.member F.tendsto Y m).basis,
    (F.tendsto_real.const_mul_atTop (m.pos 0)).eventually_ge_atTop (m.scale 1)] with i h e apart low inv le
  have row (a : Bool × Fin n) : OnRow (F.p i) (intEmb (F.p i).gen * (intEmb auxMu * (y i - num (x i) a))⁻¹) :=
    ⟨1, auxMu * (y i - num (x i) a : ℤ), (F.p i).ideal.isPrime.mul_notMem (F.p i).mu_notMem (by
      rw [RayPrime.mem_ideal, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact apart a), by simp [div_eq_mul_inv]⟩
  have := h.zeros_le (fun _ _ => On.compl (Y.on _) (Λ.sites_frame M ▸ d)) (Class.top _) (Depth.on_ball ..) (by positivity) (by positivity) inv
    (by simp [e, Λ.scale_width σ, σ.ne']) (rowBasis (l i) (y i)) Unit (s := univ) (by simpa only [Nat.card_unique, Nat.cast_one]) (by simp) (e.1.symm ▸ row)
  simp only [Lin.Sub.pow_unit, congrArg RayPrime.leg e.1, congrArg RayPrime.gen e.1, congrArg farLine e.1, onFar, congrArg farMat e.1, congrArg farDir e.1] at this
  simp only [Far.point, crossing, div_eq_mul_inv (_ : Qbar), ← onFar_member Y le]
  exact ⟨row, this.trans (le_of_not_ge low)⟩

theorem eventually_random {Λ : Planes.Levels W} (d : Disjoint Λ.sites Y.sites) (m) (p : 0 < θ) (e : 0 < δ) : ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∀ F : Far W,
    F.lattice.prod (F.slope.prod F.slope) (rowExcess F Y Λ m θ M n) ≤ 2 * δ := by
  filter_upwards [eventually_ge_atTop (4 * (1 + θ)), (tendsto_id.const_div_atTop ((1 + θ) / 2 + 2 * Y.C * m.scale 0 + 1)).eventually_le_const e] with M large small
  have σ : 0 < M := by linarith
  have o : 0 < M / 2 + 1 + θ := by positivity
  have := m.pos 0; have := Y.C_pos
  have t : Tendsto (fun p : RayPrime => (p : ℕ)) cofinite atTop := RayPrime.tendsto_val
  have formula := IsFormula.member t Y m
  obtain ⟨P, price, h⟩ := price_exists_exc_red_bezout_bound W t o M (div_pos p o).le (div_pos p o)
  obtain ⟨r, pos, h⟩ := h (d := 2 * Y.C * m.scale 0) (by positivity) formula fun B =>
    .of_forall fun p => by simpa only [mul_assoc, p.coe_leg] using eventually_tiltHt_le Y (m := m) (p := p.leg) (Λ := P * (p : ℕ)) (by positivity) B
  filter_upwards [(tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_id.const_mul_atTop' two_pos)).eventually_le_const (show 0 < r / M ⊓ 4⁻¹ by positivity),
    eventually_gt_atTop 0] with n thin n₀ F
  simp only [Function.comp_apply, id, le_inf_iff, le_div_iff₀ σ, div_le_iff₀ σ] at thin small
  have scale := Λ.scale_width σ
  have off (P) : On (Λ.frame M).sitesᶜ (Y.member P m) := On.compl (Y.on _) (Λ.sites_frame M ▸ d)
  obtain ⟨T⟩ := F.nonempty_atDepth o
  replace h := h (Λ.frame M) (by linarith) (fun _ _ _ => off _) ((2 * n : ℕ) : ℝ)⁻¹ (by positivity) (by rw [scale]; exact thin.1) (2 * n)
    (by rw [scale, mul_inv_cancel_left₀ (by positivity)])
  obtain ⟨φ, h⟩ := Filter.skolem.1 <| ((F.tendsto_cofinite.eventually h).and T.eq).mono fun i h => h.1 (T.D i) (by rw [h.2.1]) ⊤ ((T.D i).ball θ) (Class.top _)
    (Depth.on_ball ..) (((T.D i).range_scalar _ (by rw [h.2.2.2, scale]; positivity)).trans_le (by simp [h.2.2.2, scale, σ.ne', o.ne']))
  replace h := (h.and T.eq).mono fun i h => And.intro h.1.1 <| And.intro h.2 <| show (edgeMean (F.p i) fun x => (M * φ i x - θ / 2)⁺) ≤ _ from h.1.2.trans_eq' <| by
    simp only [excess_ball_sup_red (T.D i) p.le (by linarith [h.2.2.2]), Rules.member, Y.rk_val, h.2, scale, Weight.const, Weight.IsMean.mass_eq, one_mul]
    congr! 4; field_simp; ring
  have key := Far.IsRandomRow.mean_le (w := F.lattice.prod (F.slope.prod F.slope)) (g := fun ω i => rowBasis (ω.1 i) (ω.2.1 i)) F.isRandomRow
    (u := fun x => M * (θ / (M / 2 + 1 + θ) * (rowExcess F Y Λ m θ M n x.1 + 1 / 4 - δ)) - θ / 2) (ψ := fun i x _ => (M * φ i x - θ / 2)⁺) (C := M)
    (c := θ / (M / 2 + 1 + θ) * (2 * Y.C * m.scale 0) + θ / (M / 2 + 1 + θ))
  rw [scale] at h
  have one : ((2 * n : ℕ) : ℝ)⁻¹ + (M / 2 + 1 + θ) / M ≤ 1 := by grw [thin.2]; field_simp; linarith
  replace key := key (h.mono fun i h => ⟨fun _ => by have := h.1.measurable; fun_prop,
      fun x _ => by rw [abs_of_nonneg (posPart_nonneg _)]; exact sup_le (by nlinarith [(h.1.mem x).2.trans one]) σ.le, by simpa using h.2.2⟩) ?_ (by fun_prop)
  · rw [Weight.prod_apply] at key
    simp only [Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.map_sub, Weight.const_mul, Weight.map_add] at key
    field_simp at key; exact le_of_mul_le_mul_left (by linarith) σ
  refine ae_prod (ae_prod (.of_forall fun l => ae_prod ((ae_apart F n).mono fun y k => k.mono fun x apart => .of_forall fun _ => ?_)))
  exact (rowExcess_le F Y d σ p T (l := l) one (h.mono fun _ h => h.1) apart (sub_lt_self _ e)).mono fun _ h => by grw [h]; exact le_posPart _

theorem slope_add {Φ : (F.I → ℕ) → ℝ} (m : Measurable Φ) (b : Bdd Φ) (a : ℕ) : (F.slope fun x => Φ fun i => x i + a) = F.slope Φ := by
  have lim := Weight.isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)
  refine (lim.map fun _ x => x + a).apply_eq lim (fun ε e => ((F.tendsto_real.const_div_atTop (a : ℝ)).eventually_le_const e).mono fun i h A => ?_) m b
  let f := A.indicator fun _ => (1 : ℝ)
  have e := (sum_range_add f a ((F.p i).1 ^ (F.p i).1)).symm.trans ((congrArg (∑ x ∈ range ·, f x) (add_comm ..)).trans (sum_range_add ..))
  have lo : 0 ≤ ∑ x ∈ range a, f x := sum_nonneg fun _ _ => Set.indicator_nonneg (by simp) _
  have hi := sum_le_card_nsmul (range a) (fun x => f ((F.p i).1 ^ (F.p i).1 + x)) 1 fun _ _ => Set.indicator_le_self' (by simp) _
  have := prime_pos (F.p i)
  change (uniform (Fin _) fun x => f (x + a)) ≤ (uniform (Fin _) fun x => f x) + ε
  rw [Weight.uniform_apply, Weight.uniform_apply, ← sum_range fun x => f (x + a), ← sum_range, ← sub_le_iff_le_add', ← sub_div]
  refine h.trans' (div_le_div₀ a.cast_nonneg ?_ this (by rw [Fintype.card_fin]; exact mod_cast Nat.le_self_pow (F.p i).2.ne_zero _))
  simp only [add_comm _ a, card_range, nsmul_eq_mul] at hi ⊢; linarith

theorem slope_point (p m) (X : (F.K.Red θ).Sub (Σ _ : α, Unit)) (o : 0 < θ) (l) (x : ℕ) :
    (F.slope fun y => F.testOf Y p m X (F.point l y fun _ => x)) = F.columnMean Y p m X fun i => basis (l i) * upper (x : Adele) := by
  rw [← F.slope_eq_columnMean Y p m X o _ (fun i y => ((F.p i).residue auxMu * (y - x))⁻¹.val)
    (fun i => ((Equiv.subRight ↑x).trans (.mulLeft₀ _ (F.p i).residue_mu)).trans (.inv _)) (by simp)]
  refine F.slope.congr_ae ((ae_ne F fun _ => x).mono fun y h => F.testOf_congr Y p m X (F.value_eq_of_near Y fun m _ o => ?_))
  filter_upwards [h, (F.tendsto_real.const_mul_atTop (m.pos 0)).eventually_ge_atTop (m.scale 1)] with i h le
  simpa only [crossPoint, map_mul, ofInt_upper, ofInt_slide, map_natCast, ← mul_assoc] using! (near_crossPoint (Λ := l i) h le).symm.mono o.le

theorem eventually_columns (m : α → Member) (o : 0 < θ) (e : 0 < δ) : ∀ᶠ n in atTop, ∀ (F : Far W) (p) (X : (F.K.Red θ).Sub _),
    (F.lattice fun l => |(F.slope fun y => F.slope fun x => F.testOf Y p m X (F.point l y x)) -
      uniform (Fin n) fun x => F.columnMean Y p m X fun i => basis (l i) * upper (x.1 : Adele)|) ≤ δ := by
  obtain ⟨Λ, d⟩ := Levels.exists_fresh (W := W) Y.countable
  obtain ⟨η, pos, small⟩ := exists_pos_mul_lt e (4 * Fintype.card α)
  obtain ⟨M, h⟩ := (eventually_all.2 fun j => eventually_random Y d.symm (m j) o pos).exists
  filter_upwards [eventually_all.2 h, eventually_gt_atTop 0] with n h n₀ F p X
  have : Nonempty (Fin n) := ⟨0, n₀⟩
  replace h := mul_le_mul_of_nonneg_left (sum_le_card_nsmul univ _ _ fun j _ => h j F) zero_le_two
  rw [← Weight.map_sum, ← Weight.const_mul, Weight.prod_apply] at h
  refine ((F.lattice.mono fun l => ?_).trans h).trans (by simp; linarith)
  let T (b) (ω : _ × (F.I → ℕ)) := uniform (Fin n) fun a => F.testOf Y p m X (F.point l ω.1 fun i => num (ω.2 i) (b, a))
  refine le_trans ?_ (((F.slope.prod F.slope).abs_sub_le (f := T true) (g := T false)).trans (Weight.mono_ae _ ?_))
  · simp only [T, Weight.IsFinite.comm (uniform (Fin n)) (F.slope.prod _)]
    have this (y a) := slope_add F (Φ := fun x => F.testOf Y p m X (F.point l y x))
      ((F.measurable_testOf Y p m X o).comp (Loeb.measurable_map F.𝒰 fun i => crossing (F.p i) (l i) (y i))) (by fun_prop) a
    simp [num, this, slope_point, o]
  refine ae_prod ((ae_apart F n).mono fun y h => h.mono fun x h => ?_)
  dsimp only [T, rowExcess]
  refine F.abs_sub_le_excess Y p m X d.symm _ o n₀ ?_ fun a => F.point l y fun i => num (x i) a
  filter_upwards [h, F.eventually_distinct n] with i h k
  refine ⟨fun a => by simpa using (powers_inv (W := W) (h a)).mul (powers_intEmb_inv (F.p i).mu_notMem),
    fun b a a' ne => ⟨by simpa [intEmb_ne_zero (F.p i).mu_notMem] using (k (x i) b ne).1, ?_⟩⟩
  have z (a : Bool × Fin n) : (y i - num (x i) a : Qbar) ≠ 0 := fun e => h a (by rw [Nat.cast_injective (sub_eq_zero.1 e), sub_self]; exact dvd_zero _)
  rw [mul_inv, mul_inv, ← mul_sub, mul_inv, inv_inv, inv_sub_inv (z _) (z _), inv_div, sub_sub_sub_cancel_left]
  exact (powers_intEmb _).mul ((((Powers.nat _).sub (.nat _)).mul ((Powers.nat _).sub (.nat _))).mul (k _ b ne).2)

end RankTwoForms.Points.Fixed

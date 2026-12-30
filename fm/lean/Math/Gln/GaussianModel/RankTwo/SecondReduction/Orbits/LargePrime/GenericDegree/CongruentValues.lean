import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.ShortDirections
import Gln.GaussianModel.RankTwo.Points.Line.Bezout
import Gln.GaussianModel.RankTwo.Points.Line.MemberDirections

noncomputable section
namespace RankTwoForms.Integers.Orbits.Sharp
open GaussianFoundations Maass Lattices Planes Filter Topology Finset Real Points.Line
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Y : Rules W} {B : G} {r s w : Leg} {h l γ : ℝ}

theorem near_rat (l : (w : ℝ) ≤ s) (γ : IntMat) {z : Qbar} (e : z * intEmb (γ 1 1) = intEmb (γ 0 1)) : Near 0 ⟨B * ofInt γ, s, w, 0⟩ ⟨B, s, w, z⟩ :=
  .basis γ l (by simpa [mul_comm])

theorem eventually_fits (m : Member) : ∀ᶠ r : Leg in atTop.comap Leg.toReal, ((m.leg 1 * 1 : Leg) : ℝ) ≤ (m.leg 0 * r : Leg) := by
  simpa only [Leg.coe_mul] using (tendsto_comap.const_mul_atTop (m.leg 0).pos).eventually_ge_atTop _

theorem exists_size_on (g e) : ∃ c ≥ 0, ∀ s w : Leg, (Problem.ofPoint g s w e).Size ((s + w) * c) := by
  let E : Leg := .exp (0, 0, -e)
  have := E.skew_pos; have := Leg.one_le_maxSkew; have := size_pos g
  refine ⟨log (2 + Leg.maxSkew * E.skew * size g), log_nonneg (le_add_of_le_of_nonneg one_le_two (by positivity)), fun s w => ?_⟩
  obtain ⟨t, k, l, low⟩ : ∃ t : Leg, posn w.log = posn (t * s).log ∧ t.skew ≤ Leg.maxSkew * E.skew ∧ IsBoundedSheet (e + t.cls) :=
    ⟨.exp (posn (w.log - s.log - E.log)).lift * E, by simp [-posn_apply], (Leg.skew_mul_le ..).trans (by gcongr; exact Leg.skew_le_maxSkew (Leg.norm_lift_le _)),
      (add_add_neg_cancel'_right e _).symm ▸ isBoundedSheet_lift _⟩
  have n : ((t * s : Leg) : ℝ) = w := congrArg (exp ·.1) k.symm
  have := t.skew_pos; have := column_nonneg g 0; have := column_nonneg g 1; have := column_nonneg (g * dil t) 0; have := column_nonneg (g * dil t) 1
  refine .congr (Problem.Bound.size (Problem.bound_ordinary.mono ?_) (by simpa)) (.near_ofPoint_of_position_eq rfl k)
  rw [n, mul_div_cancel_right, show fldRoot (s / w) = (fldRoot t)⁻¹ by rw [← n, Leg.coe_mul, div_mul_cancel_right₀ s.pos.ne', fldRoot_inv]]
  grw [column_dil_zero, column_dil_one, l, column_le, column_le]
  rw [div_inv_eq_mul, div_mul_cancel₀ _ (exp_ne_zero _), mul_inv_cancel_right₀ (exp_ne_zero _), add_mul]

theorem eventually_size (x : Letter) : ∀ᶠ C : ℝ in atTop, ∀ᶠ r : Leg in atTop.comap Leg.toReal, ∀ H ≥ 1, ∀ B (z : Frac), z.Short B (H * fldRoot r) →
    (x.problem ⟨B, r, 1, z⟩).Size (C * H * r) := by
  obtain ⟨g, m⟩ := x
  have a := m.pos 0
  have b := m.pos 1
  have u := size_pos m.g
  obtain _ | g := g; swap
  · obtain ⟨c, c0, h⟩ := exists_size_on (m.g * (g.g * dil (m.leg 0 / m.leg 1))) (g.sheet + (m.leg 0 / m.leg 1).cls)
    filter_upwards [eventually_ge_atTop ((m.scale 0 + m.scale 1) * c)] with C k
    filter_upwards [tendsto_comap.eventually_ge_atTop 1] with r r1 H H1 B z _
    have := h (m.leg 0 * r) (m.leg 1 * 1)
    rw [← Problem.translate_ofPoint, ← Problem.scale_ofPoint] at this
    refine this.mono ?_
    simp only [Leg.coe_mul, Member.coe_leg, Leg.coe_one]
    grw [← k, H1]; linear_combination m.scale 1 * c * r1
  filter_upwards [eventually_ge_atTop (4 * m.scale 0 * (2 + size m.g / fldRoot (m.scale 0 / m.scale 1)))] with C k
  filter_upwards [eventually_fits m] with r fit H H1 B z ⟨γ, x, y, sz⟩
  refine ((Problem.size_short (R := size m.g / fldRoot (m.scale 0 / m.scale 1) * H) fit ?_).congr (near_rat (B := m.g * B) fit γ (x ▸ y ▸ z.emb_mul)).symm).mono ?_ <;>
    simp only [Leg.coe_mul, Member.coe_leg, mul_one]
  · grw [mul_assoc, size_mul_le, sz, mul_div_right_comm, fldRoot_mul (div_pos a b) r.pos]; exact le_of_eq (by field)
  · grw [log_le_self (by positivity), ← k]; linear_combination 8 * m.scale 0 * r.toReal * H1.le

theorem congruent_bubble (x : Letter) (p : RayPrime) [p.Principal] (o : 0 ≤ h) (fit : ((x.2.leg 1 * 1 : Leg) : ℝ) ≤ (x.2.leg 0 * r : Leg)) (j : FldInt) {z : Frac} (n : ¬p.gen ∣ z.den) :
    Planes.Congruent W (power W p (h * (x.2.leg 0 * r : Leg))) h (x.problem ⟨B * upper (j : Adele) * dil p.leg, r, 1, z⟩)
      (x.problem ⟨B, p.leg * r, 1, intEmb j + intEmb p.gen * z⟩) := by
  obtain ⟨g, m⟩ := x
  have c (g : G) (e) : Planes.Congruent W (power W p (h * (m.leg 0 * r : Leg))) h (.on e (g * dil p.leg) (m.leg 0 * r) (m.leg 1 * 1) 0) (.on e g (m.leg 0 * (p.leg * r)) (m.leg 1 * 1) 0) := by
    simpa only [pow_one, mul_left_comm p.leg, p.cls_eq_zero, smul_zero, add_zero] using Planes.Congruent.first_on (W := W) (g := g) (s := m.leg 0 * r) p o 1 e
  obtain _ | g := g; swap
  · convert c (m.g * (g.g * dil (1 / (p.leg * r)))) (g.sheet + (1 / (p.leg * r)).cls) using 1
    swap; rfl
    ext : 1 <;> simp [Letter.problem, mul_assoc, ← dil_mul]
  have fit' : ((m.leg 1 * 1 : Leg) : ℝ) ≤ (m.leg 0 * (p.leg * r) : Leg) :=
    fit.trans (by rw [mul_left_comm, p.leg.coe_mul, p.coe_leg]; exact le_mul_of_one_le_left (Leg.pos _).le (one_lt_prime p).le)
  obtain ⟨u, v, e⟩ : IsCoprime (p.gen * (auxMu * z.num)) z.den := .mul_left (p.isCoprime_gen_iff.2 (p.mem_iff_dvd.not.2 n)) z.coprime
  let γ : SL(2, FldInt) := ⟨!![v, p.gen * z.num; auxMu * -u, z.den], by rw [Matrix.det_fin_two_of]; linear_combination e⟩
  let γ' : SL(2, FldInt) := ⟨!![v, z.num; auxMu * (-u * p.gen), z.den], by rw [Matrix.det_fin_two_of]; linear_combination e⟩
  have d : auxMu ∣ γ 1 0 ∧ auxMu ∣ γ' 1 0 := ⟨dvd_mul_right .., dvd_mul_right ..⟩
  have k : dil p.leg * ofSL γ' = ofSL γ * dil p.leg := by
    obtain ⟨t, t', i, e, -, k⟩ := exists_dil p.leg
    rw [p.val_leg] at e
    apply ext_entries <;> simp only [mul_entry, k, ofSL_apply] <;> simp [γ, γ', e] <;> grind
  have n₁ := (near_rat (B := m.g * (B * upper (j : Adele) * dil p.leg)) fit (.of γ' d.2) (by rw [IntMat.mat_of]; exact z.emb_mul)).symm
  have n₂ := (near_rat (B := m.g * B * upper (j : Adele)) fit' (.of γ d.1) (z := intEmb p.gen * z) (by rw [IntMat.mat_of]; simp [γ, ← z.emb_mul, mul_assoc])).trans (Near.upper fit' j)
  rw [show m.g * (B * upper (j : Adele) * dil p.leg) * ofInt (.of γ' d.2) = m.g * B * upper (j : Adele) * ofInt (.of γ d.1) * dil p.leg by simp [mul_assoc, k]] at n₁
  simpa [add_comm, Letter.problem, Member.problem] using! ((Planes.Congruent.near n₁).trans (c _ 0)).trans (.near n₂)

variable (f : Degree.Family Y Unit)

def Sized (P : Problem) (l : ℝ) : Prop := ∀ a, ((f.x a).problem P).Size l

theorem exists_sized : ∃ C > 0, ∀ᶠ r : Leg in atTop.comap Leg.toReal, ∀ H ≥ 1, ∀ B (z : Frac), z.Short B (H * fldRoot r) → Sized f ⟨B, r, 1, z⟩ (C * H * r) :=
  ((eventually_gt_atTop 0).and (eventually_all.2 fun a => eventually_size (f.x a))).exists.imp fun _ h =>
    ⟨h.1, by have := h.2; filter_upwards [eventually_all.2 this] with _ h H l B z s a using h a H l B z s⟩

variable {f} in
theorem Sized.ht_block {P} (h : Sized f P l) : ht (f.block P) ≤ Fintype.card f.α * Y.C * l := (f.ht_block h).trans_eq (by simp [mul_assoc])

variable {f} in
theorem Sized.ht_val {P} (h : Sized f P l) : ht (f.val P) ≤ Fintype.card f.α * Y.C * l := by
  have b := f.block_mem_class P
  grw [← h.ht_block, Degree.Family.val, Lin.Sub.relImage, ht_map_le _ (Class.inf _ (Class.comap _ b) f.neutral.1), ht_inf_le (Class.comap _ b) f.neutral.1, ht_comap_le _ b,
    f.neutral.2, add_zero]

theorem tendsto_far : Tendsto (fun r : Leg => (r, (1 : Leg))) (atTop.comap Leg.toReal) farLegs := tendsto_comap_iff.2 (by simpa only [Function.comp_def, Leg.coe_one, div_one] using! tendsto_comap)

theorem nonneg_of_tilt {Λ d : ℝ} (o : 0 ≤ Λ) (h : ∀ᶠ l in farLegs, ∀ᶠ ζ in atTop, f.tilt Λ 1 l ζ ≤ d) : 0 ≤ f.corank ∧ 0 ≤ d := by
  have : (atTop.comap Leg.toReal).NeBot := comap_neBot fun _ m => let ⟨t, h⟩ := (tendsto_exp_atTop.eventually m).exists; ⟨.exp (t, 0), h⟩
  refine ⟨le_of_forall_pos_le_add fun ε p => ?_, ?_⟩
  · obtain ⟨r, h⟩ := (tendsto_far.eventually (f.eventually_good 1 (half_pos p))).exists
    obtain ⟨ζ, h⟩ := h.exists
    linarith [(abs_le.1 h.corank).2, rk_le_card (f.val (onLine 1 (r, 1) ζ))]
  obtain ⟨r, h⟩ := (tendsto_far.eventually h).exists
  obtain ⟨ζ, h⟩ := h.exists
  exact le_trans (div_nonneg (tiltHt_nonneg (by dsimp; positivity) _) (by dsimp; positivity)) h

theorem exists_mean_dist (o : 0 < γ) : ∃ h > 0, ∃ C > 0, ∀ {P} {P' : RayPrime → Problem} {V : _ → L.Div} {S : Finset _} {l}, 0 ≤ l → Sized f P l →
    (S : Set _).Pairwise (fun p q => V p ⊓ V q = 0) → (∀ p ∈ S, Modulus W (V p) ∧ ∃ l' ≥ 0, Sized f (P' p) l' ∧ f.Cong (V p) h (P' p) P ∧ C * l' ≤ γ * ddeg (V p)) →
      ∑ p ∈ S, ddeg (V p) * distAt (V p) (f.val (P' p)) (f.val P) ≤ 2 * γ * ∑ p ∈ S, ddeg (V p) + C * l := by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt o (Fintype.card f.α)
  have C0 := one_pos.trans_le Y.one_le
  refine ⟨δ ^ 2 / Y.C, by positivity, Fintype.card f.α * Y.C * ((2 * δ)⁻¹ + 2) + 1, by positivity, fun {P P' V S l} l0 s dis h => ?_⟩
  let bad (V : L.Div) (P) := (2 * δ)⁻¹ * ∑ a, Y.defect V ((f.x a).problem P) + ∑ j, (rk (red V (f.block P) ⊓ red V (f.test j)) - rk (f.block P ⊓ f.test j))
  have key {P l} (s : Sized f P l) {T} (t : T ⊆ S) :
      ∑ p ∈ T, ddeg (V p) * bad (V p) P ≤ Fintype.card f.α * Y.C * ((2 * δ)⁻¹ + 2) * l := by
    have m p (k : p ∈ T) := (h p (t k)).1
    have a := sum_le_card_nsmul univ _ _ fun a _ => Y.sum_defect T V (s a) m (dis.mono t)
    have b j : ∑ p ∈ T, ddeg (V p) * (rk (red (V p) (f.block P) ⊓ red (V p) (f.test j)) - rk (f.block P ⊓ f.test j)) ≤ Fintype.card f.α * Y.C * l := by
      have := sum_distAt_liouville (fun p k => (m p k).nonneg) (dis.mono t) (f.block_mem_class P) (f.neutral_test j).1
      rw [(f.neutral_test j).2, mul_zero, add_zero, ← div_le_iff₀' two_pos, sum_div] at this
      refine le_trans (sum_le_sum fun p k => le_of_eq ?_) (this.trans s.ht_block)
      simp only [distAt_eq (m p k).1, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq]; ring
    rw [sum_comm, card_univ, nsmul_eq_mul] at a
    simp only [bad, Fintype.sum_bool, mul_add, sum_add_distrib, mul_left_comm _ (2 * δ)⁻¹, ← mul_sum] at a ⊢
    linear_combination (2 * δ)⁻¹ * a + b true + b false
  have (p) (k : p ∈ S) : ddeg (V p) * distAt (V p) (f.val (P' p)) (f.val P) ≤ 2 * γ * ddeg (V p) + ddeg (V p) * bad (V p) P := by
    obtain ⟨m, l', z, s', c, deep⟩ := h p k
    have b := key s' (singleton_subset_iff.2 k)
    rw [sum_singleton] at b
    have a (a) : distAt (V p) (Y.letter (P' p) (f.x a)) (Y.letter P (f.x a)) ≤ δ + (2 * δ)⁻¹ * (Y.defect (V p) ((f.x a).problem (P' p)) + Y.defect (V p) ((f.x a).problem P)) := by
      have := Y.dist_congruent m (c a)
      rw [mul_div_cancel₀ _ C0.ne'] at this
      rw [← sub_le_iff_le_add', le_inv_mul_iff₀ (by positivity), Rules.letter, Rules.letter]
      nlinarith [sq_nonneg (distAt (V p) (Y.val ((f.x a).problem (P' p))) (Y.val ((f.x a).problem P)) - δ)]
    have d := f.distAt_val m.1 (P' p) P
    have e : dist (red (V p) (f.block (P' p))) (red (V p) (f.block P)) ≤ _ := le_trans (by
      rw [← distAt_eq m.1, Degree.Family.block, Degree.Family.block, blockOf, blockOf, distAt_sigma m.1]; simp) (sum_le_sum (s := univ) fun x _ => a x)
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at d e
    have : distAt (V p) (f.val (P' p)) (f.val P) ≤ γ + bad (V p) (P' p) + bad (V p) P := by simp only [bad]; linarith
    nlinarith [m.1.pos]
  grw [sum_le_sum this, sum_add_distrib, key s le_rfl, ← mul_sum]; linarith

theorem exists_isRational : ∃ w > 0, ∃ n, ∀ᶠ r : Leg in atTop.comap Leg.toReal, ∀ B, IsRational W w r n (fun z => f.val ⟨B, r, 1, z⟩) ∧ ∀ ζ : ℕ, f.val ⟨B, r, 1, ζ⟩ = f.val (onLine B (r, 1) ζ) := by
  obtain ⟨a, a1, x⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun x => eventually_ge_atTop ((f.x x).2.scale 0))).exists
  have ha := one_pos.trans_le a1
  obtain ⟨w, y, hw : 0 < w⟩ := ((eventually_all.2 fun x => Ioc_mem_nhdsGT ((f.x x).2.pos 1)).and self_mem_nhdsWithin).exists
  refine ⟨w, hw, (9 * ∑ _ : f.α, 4 * Y.C ^ 2 + 8) * a, ?_⟩
  filter_upwards [eventually_all.2 fun x => (tendsto_comap.const_mul_atTop ((f.x x).2.pos 0)).eventually_ge_atTop ((f.x x).2.scale 1 * (1 : Leg)), tendsto_comap.eventually_ge_atTop w,
    (tendsto_comap.const_mul_atTop ha).eventually_ge_atTop w] with r l l₁ l₂ B
  have fit k : Fits (r, 1) w (a * r) (f.x k).2 := ⟨hw, by simpa using (y k).2, l k, mul_le_mul_of_nonneg_right (x k) (hw.le.trans l₁)⟩
  have h k : IsRational W w (a * r) (4 * Y.C ^ 2) (fun z => Y.letter ⟨B, r, 1, z⟩ (f.x k)) ∧ ∀ ζ : ℕ, Y.letter ⟨B, r, 1, ζ⟩ (f.x k) = Y.letter (onLine B (r, 1) ζ) (f.x k) := by
    specialize fit k
    generalize f.x k = x at fit
    obtain ⟨_ | g, m⟩ := x
    · exact ⟨isRational_member Y fit B, fun ζ => (member_onLine Y fit B ζ).symm⟩
    · exact ⟨(IsRational.const hw l₂ (Y.member (.ofPoint g.g r 1 g.sheet) m)).mono (by positivity), fun _ => rfl⟩
  have k := (IsRational.sigma hw l₂ fun k => (h k).1.perm (f.p k)).relImage f.K
  refine ⟨⟨hw, l₁, by positivity, fun p o => (k.regular p o).imp fun _ h => ⟨h.1.trans_eq (by ring),
    fun z n => (h.2 z n).mono (mul_pos p hw) le_rfl (by gcongr ?_ * _; exact le_mul_of_one_le_right (by positivity) a1)⟩, fun p => ?_⟩, fun ζ => ?_⟩
  · simpa only [mul_assoc _ a] using! k.degree p
  · simp only [Degree.Family.val, Degree.Family.block, blockOf, (h _).2]

theorem eventually_rankOn (M : ℝ) (o : 0 < γ) : ∀ᶠ Λ : ℝ in atTop, ∀ (f : Degree.Family Y Unit) d, (∀ B, ∀ᶠ l in farLegs, ∀ᶠ ζ in atTop, f.tilt Λ B l ζ ≤ d) →
    ∃ ε > 0, ∀ 𝒦 : Set G, IsCompact 𝒦 → ∀ᶠ r : Leg in atTop.comap Leg.toReal, ∀ B ∈ 𝒦, ∀ {Q : Width τ} [Q.Linear] (Φ : Planes.Frame W Q), 0 < Q.scale → (∀ P, On Φ.sitesᶜ (f.val P)) →
      ∀ (κ : Type) [Finite κ] {α : Type} {S : Finset α} {c e v}, Jets S c e (ε / Q.scale) → ∑ j ∈ S, e j ≤ M * (r / Q.scale) → 0 ≤ v → v ≤ M * (r / Q.scale) →
        rankOn Φ.toActs κ v ⊤ (fun z => f.val ⟨B, r, 1, z⟩) S c e ≤ v * (f.corank + γ) + (d + 2 * γ) * (r / Q.scale) := by
  filter_upwards [eventually_bezout W M o, eventually_gt_atTop 0] with Λ bez Λ0 f d tilt
  obtain ⟨w, w0, n, rat⟩ := exists_isRational f
  obtain ⟨h, h0, bez⟩ := bez n
  refine ⟨h * w, by positivity, fun 𝒦 c => ?_⟩
  have k : ∀ᶠ x : Leg × G in atTop.comap Leg.toReal ×ˢ 𝓝ˢ 𝒦, ∀ᶠ ζ in atTop, f.tilt Λ x.2 (x.1, 1) ζ ≤ d + γ ∧ 1 - rk (f.val (onLine x.2 (x.1, 1) ζ)) ≤ f.corank + γ := by
    refine c.mem_prod_nhdsSet_of_forall fun B _ => ?_
    filter_upwards [(tendsto_far.eventually ((tilt B).and (f.eventually_good B (δ := γ / 4) (by positivity)))).prod_mk
      (((continuous_mul_const B⁻¹).tendsto' B 1 (by simp)).eventually ((f.continuous (half_pos o)).and (f.continuous (div_pos o Λ0))))] with ⟨r, B'⟩ ⟨⟨a, b⟩, u, v⟩
    filter_upwards [a, b, eventually_gt_atTop 1] with ζ a b z
    specialize u (B * upper (ζ : Adele)) r 1
    specialize v (B * upper (ζ : Adele)) r 1
    rw [mul_assoc, inv_mul_cancel_left, dist_comm] at u v
    have p : 0 < r * log ζ := mul_pos r.pos (log_pos (mod_cast z))
    have e := (abs_le.1 b.corank).2
    simp only [Degree.Family.tilt, div_le_iff₀ p, onLine, Nat.card_unique, Nat.cast_one] at a e u v ⊢
    exact ⟨(tiltHt_le_add (by positivity) _ _).trans (by grw [a, v]; exact le_of_eq (by field)), by linarith [(abs_le.1 ((abs_rk_sub_le ..).trans u)).1]⟩
  filter_upwards [k.curry, rat] with r k rat B m Q _ Φ s off κ _ α S c e v jets mass v0 l
  replace k := k.self_of_nhdsSet B m
  refine (bez (d := d + γ) Φ κ (rat B).1 s (Class.top _) (fun _ => off _) (fun _ => le_top) jets mass v0 l ((k.and (eventually_gt_atTop 1)).frequently.mono fun ζ h => ?_)).trans ?_
  · rw [(rat B).2]; exact (div_le_iff₀ (mul_pos r.pos (log_pos (mod_cast h.2)))).1 h.1.1
  · have := le_of_tendsto ((rat B).1.tendsto.const_sub 1) (k.mono fun ζ h => (rat B).2 ζ ▸ h.2)
    rw [two_mul, ← add_assoc d]; gcongr; simpa using this

end RankTwoForms.Integers.Orbits.Sharp

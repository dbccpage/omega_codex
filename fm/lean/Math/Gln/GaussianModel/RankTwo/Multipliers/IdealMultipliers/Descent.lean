import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Jets
import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Parameters
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.Main
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Main
import Gln.GaussianModel.RankTwo.Multipliers.Jets.FatPointExistence
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Generic.Main
import Gln.GaussianModel.RankTwo.TameSystems.Norm.Main

noncomputable section
namespace RankTwoForms.Label
open GaussianFoundations GaussianFoundations.Galois Maass Surf Filter Topology Varieties

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ}

variable (O) in
def HasJets (E : Multiset Member) : Prop := ∃ C : ℕ, ∀ᶠ z : ℕ in atTop, ∀ (p : 0 < (z : ℝ)⁻¹) {N : Ground} (f : K.Hom N) {u} (t : ℕ),
  Tendsto u (hyperfilter ℕ) atTop → z ^ C ≤ t → ∃ F, (N.scaled u).Box F (fun _ => t) ∧ ∀ᶠ X : (N.scaled u).Pad in (N.scaled u).late .univ,
    ∃ T : MovingFatPoint₂ (O.map f) ⟨E, _, p⟩ u, (∀ m, T.Line ((O.map f).power E u ^ m * (X.sys * F))) ∧ ∀ i, (N.scaled u).deg (T.jets (X.sys * F)) i ≤ 3 * t

variable (O) in
theorem eventually_hasJets : ∀ᶠ E in atTop, HasJets O E := by
  obtain ⟨B, small⟩ := O.eventually_small.exists
  filter_upwards [O.eventually_hasTails one_pos, eventually_ge_atTop B.members] with E ⟨C, h⟩ le
  have lim := (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  use C * 2
  filter_upwards [lim.eventually h, lim.eventually (Ioc_mem_nhdsGT B.pos)] with z h r p N e u t top large
  choose f box using fun k => exists_box (N.scaled u) (a := Pi.single k 1) fun _ => by rw [Pi.single_apply]; positivity
  have b : (N.scaled u).Box (f 0 ^ t * f 1 ^ t) fun _ => t := by
    convert (Stable.box_pow (box 0) t).mul (Stable.box_pow (box 1) t) with i
    fin_cases i <;> simp
  refine ⟨_, b, (eventually_width_le_of_mem _ one_half_pos).mono fun X w => ?_⟩
  obtain ⟨s, c, lines, tails⟩ := h p e u f _ _ box X.box fun k => by linarith [w k (by simp)]
  have := c.to_subtype
  obtain ⟨T, serves⟩ := ((small.mono (B' := ⟨E, _, p⟩) ⟨le, r.2⟩).map e).exists_movingFatPoint (P := fun _ => 1)
    (X := Sum.elim (fun x : s => x.1) fun m : ℕ => (O.map e).power E u ^ m * (X.sys * (f 0 ^ t * f 1 ^ t))) top
    (Sum.forall.2 ⟨fun x => lines _ x.2, fun m => (((O.map e).line_power top E).pow m).mul (X.box.mul b).line⟩) (fun _ => .one) fun _ => ⟨1, by simp⟩
  have line : T.Line (X.sys * (f 0 ^ t * f 1 ^ t)) := by simpa using (serves (.inr 0)).1
  refine ⟨T, fun m => (serves (.inr m)).1, fun i => ?_⟩
  have k := tails T (fun x m => (serves (.inl ⟨x, m⟩)).1) (fun _ => t) t i (mod_cast (Nat.one_le_pow _ _ (by simpa using p)).trans large) fun _ => le_rfl
  dsimp only [Function.comp_apply] at k
  grw [inv_inv, Real.le_sqrt_of_sq_le (x := z ^ C) (y := t) (by rw [← pow_mul]; exact_mod_cast large), Real.mul_self_sqrt t.cast_nonneg] at k
  linarith [line.rational_jets.deg_le_upper (u := t + 1 * t) i (by positivity)]

theorem eventually_hull_le {P} {s : ℝ} {C : ℕ} (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop) (p : (K.scaled u).Rational P) (big : 100 ≤ s)
    (w : s⁻¹ ^ C ≤ O.weight B) (v : O.variation B u P ≤ 1 / 28) (e : O.degree B ≤ s) (d : ∀ i, (K.scaled u).deg P i ≤ s * s / 2) :
    ∀ᶠ n in hyperfilter ℕ, (P n).hull K.S.V.const (s ^ (C + 6)) ≤ s ^ (C + 6) / 2 := by
  have s0 : 0 < s := by linarith
  refine (h.hull_le (d := s * s) t p v (by simp) fun i => ?_).mono fun n h => (h _ (by positivity)).trans ?_
  · have := (fst_le_norm _ i).trans (Surf.nef_cls (S := K.S) (O.prod B.members)).norm_le
    simp [Origin.degree] at e
    nlinarith [d i]
  · grw [← w, inv_pow, pow_add]
    field_simp
    nlinarith

theorem exists_descends (small : O.Small B) (jets : HasJets O B.members) {c : ℕ} (c0 : 0 < c) : ∃ a ≥ 60, ∃ a', ∀ᶠ b : ℕ in atTop,
    ∀ {N : Ground} (f : K.Hom N) {u G} {s : ℕ}, Tendsto u (hyperfilter ℕ) atTop → b ^ a ≤ s → (N.scaled u).Converges G → (N.scaled u).NormLe G (c * s) →
      (∀ {β : ℝ} (p : 0 < β), c * β ≤ 1 → (O.map f).variation ⟨B.members, β, p⟩ u G ≤ c * β + 1 / (b ^ a : ℕ)) → ∃ M : ℝ, b ^ 60 ≤ M ∧
        Descends (O.map f) B b u M ((N.scaled u).dot ((N.scaled u).cls G) ((N.scaled u).cls G) / s ^ 2) (s ^ a' : ℕ) fun n => (s * u n : ℝ)⁻¹ • N.S.cls (G n) := by
  obtain ⟨C₁, generates⟩ := Origin.exists_generates
  obtain ⟨C₂, jets⟩ := jets
  obtain ⟨C₃, mass⟩ := O.exists_le_weight B.members
  let E := Surf.dot (K.S.cls (O.prod B.members)) (K.S.cls (O.prod B.members))
  have ge (x : ℝ) := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x
  refine ⟨(121 * C₁ * 2 + 125) * (C₃ + 2 + C₂), by nlinarith [Nat.zero_le (C₁ * (C₃ + 2 + C₂))], C₃ + 6, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 jets, ge 100, ge (c + 1), ge (O.degree B), ge (8 * O.degree B * c), ge E, ge (32 * (E / (B.radius * O.weight B))),
    ge (B.radius / 3)⁻¹] with b jets big hc deg deg' hE hE' radius N f u G s top large conv norm var
  have b0 : (0 : ℝ) < b := by linarith
  have b1 : 0 < b := mod_cast b0
  rw [pow_mul, pow_add b, pow_mul, pow_mul, show 125 = 62 + 63 from rfl, pow_add b, ← mul_assoc] at large var
  have y1 : 1 ≤ (b ^ 121) ^ C₁ := Nat.one_le_pow _ _ (by positivity)
  generalize hy : (b ^ 121) ^ C₁ = y at *
  generalize hm : y ^ 2 * b ^ 62 = m at *
  generalize hz : m * b ^ 63 = z at *
  generalize hk : z ^ (C₃ + 2 + C₂) = k at *
  rify at hy hm hz hk large y1
  have bm : (b : ℝ) ^ 62 ≤ m := by grw [← hm, ← y1]; simp
  have m1 := (pow_gap big 62 63).1.trans bm
  have bz : 100 * b ^ 6 * m ≤ (z : ℝ) := by grw [(pow_gap big 6 63).2, mul_comm, hz]
  have bz' : 100 * b ^ 6 ≤ (z : ℝ) := by grw [← bz, ← m1, mul_one]
  have z1 : (b : ℝ) ≤ z := by linarith only [bz', pow_gap big 1 6]
  have z0 := b0.trans_le z1
  have zk {n} (h : n ≤ C₃ + 2 + C₂) : (z : ℝ) ^ n ≤ k := hk ▸ pow_le_pow_right₀ (by linarith) h
  have zk' : (z : ℝ) < k := by nlinarith only [zk (n := 2) (by omega), z1, big]
  have k0 := z0.trans zk'
  have s0 := k0.trans_le large
  have s1 : (100 : ℝ) ≤ s := by linarith
  have c1 : (1 : ℝ) ≤ c := mod_cast c0
  have ball {x : ℝ} (l : b ≤ x) : x⁻¹ ≤ B.radius / 3 := inv_le_of_inv_le₀ (by linarith [B.pos]) (radius.trans l)
  have inside {x : ℝ} (l : b ≤ x) (p) : O.Small ⟨B.members, x⁻¹, p⟩ := small.mono ⟨le_rfl, by linarith [ball l, B.pos]⟩
  have rat := norm.rational.pow m
  replace var {x : ℝ} (l : b ≤ x) (l' : x ≤ k) (p) : (O.map f).variation ⟨B.members, x⁻¹, p⟩ u (G ^ m) ≤ m * (b / x) := by
    have := b0.trans_le l
    grw [Origin.variation_pow_le _ _ _ norm.rational.over, var p (mul_inv_le_one_of_le₀ (by linarith) this.le), ← l', ← hc]
    exact le_of_eq (by ring)
  have square : Surf.dot (N.S.cls ((O.map f).prod B.members)) (N.S.cls ((O.map f).prod B.members)) = E := by
    rw [O.prod_map, Balls.cls_map _ (O.fixed_prod _), IsChange.dot_cl]
  refine ⟨m * s, by grw [← s1]; linarith only [bm, pow_gap big 60 62], fun q Y _ l q0 few thin room => ?_⟩
  obtain ⟨F, box, fat⟩ := jets z (mod_cast z1) (inv_pos.2 z0) f (y * (c * s)) top (by rify; grw [zk (by omega), large, ← y1, ← c1]; simp)
  have power : (q / (b ^ 61 : ℝ)⁻¹) ^ C₁ ≤ y := by grw [few, ← hy]; simp [← pow_add]
  obtain ⟨X, ⟨T, lines, d⟩, gen⟩ := (fat.and <| eventually_all.2 fun i => generates (l := l i) (m := m) (ε := (b ^ 61)⁻¹) (τ := (c ^ 2 * b ^ 11)⁻¹) (small.map f) top norm box
    (by positivity) (by positivity) (by field_simp; linarith only [pow_gap big 0 61]) (by gcongr; grw [show (c : ℝ) ≤ b by linarith]; linarith only [pow_gap big 13 61]) q0
    (by grw [power]; simp) (by grw [power, ← hm, ← (pow_gap big 62 63).1]; push_cast; linarith only)
    (fun j => ⟨(thin i j).1, by grw [mul_left_comm (m : ℝ), ← (thin i j).2, O.degree_map, (le_div_iff₀ (by positivity)).2 deg']; exact le_of_eq (by field_simp)⟩)
    (by convert room i using 1 <;> field_simp)).exists
  have line : T.Line (X.sys * F) := by simpa only [pow_zero, one_mul] using lines 0
  obtain ⟨J, j, moved, terms⟩ := exists_moved line.rational_jets top
  obtain ⟨degJ, terms⟩ := terms (m * s / b ^ 60 / 2) fun i => (d i).trans_lt <| by
    rw [← hm]; push_cast; field_simp; nlinarith only [y1, big, hc, mul_le_mul_of_nonneg_right y1 (sq_nonneg (b : ℝ))]
  refine ⟨J * G ^ m, j.mul rat, fun i => ?_, ?_⟩
  · refine ((hasSections_jets (ε := (b ^ 61)⁻¹) lines (small.map f) rfl rat ((var z1 zk'.le _).trans_lt ?_) (fun j => (thin i j).1) (gen i) (by linarith [ball z1, B.pos]) ?_).move
      (j.mul rat).over ((moved _ (by positivity)).mono fun _ h => h.mul _) (by positivity)).mono (by field_simp; linarith only [big])
    · rw [← hz]; field_simp; linarith only [big]
    · dsimp only
      grw [square, small.proper.weight_map, hE', ← hz, ← bm]; field_simp; linarith only [pow_gap big 0 2]
  have w {x : ℝ} (l : b ≤ x) (p) : x⁻¹ ^ C₃ ≤ (O.map f).weight ⟨B.members, x⁻¹, p⟩ := (mass _ (inside l p) rfl).trans_eq ((inside l p).proper.weight_map f).symm
  have bk := z1.trans zk'.le
  have hull := eventually_hull_le (C := C₃) ((inside bk (inv_pos.2 k0)).map f) top ((j.mul rat).pow (b ^ 5)) s1 (by grw [← w bk, large]) (by
      have v := line.variation_jets (B' := ⟨B.members, _, inv_pos.2 k0⟩) ⟨le_rfl, inv_anti₀ z0 zk'.le⟩ (inv_strictAnti₀ z0 zk')
      dsimp only at v
      have := ((inside z1 (inv_pos.2 z0)).map f).weight_pos
      grw [square, hE, ← w z1] at v
      grw [Origin.variation_pow_le _ _ _ (j.mul rat).over, Origin.variation_mul_le _ _ _ j.over rat.over, variation_move line.rational_jets.over j.over moved, v, var bk le_rfl]
      have := zk (n := C₃ + 2) (by omega)
      rw [pow_add] at this
      push_cast; rw [inv_pow]; field_simp
      linarith only [this, bz, zk', mul_le_mul_of_nonneg_right bz' (show 0 ≤ (z : ℝ) * z ^ C₃ by positivity), k0])
    (by rw [O.degree_map]; exact deg.trans (bk.trans large)) fun i => by
      grw [deg_pow (j.mul rat), deg_mul j rat, deg_pow norm.rational, norm.upperLe.deg_le, degJ, ← (pow_gap big 60 61).1, show (c : ℝ) ≤ b - 1 by linarith]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right (bz.trans (zk'.le.trans large)) s0.le, show 0 ≤ (b ^ 5 * m * s : ℝ) by positivity, mul_pos s0 s0]
  filter_upwards [hull, terms, conv.term, top.eventually_gt_atTop 0] with n hull ⟨x, le⟩ (g : N.S.Fixed _) u0
  refine ⟨x.mul (g.pow m), ?_, Nat.cast_pow (α := ℝ) .. ▸ hull⟩
  rw [Pi.mul_apply, Pi.pow_apply, Surf.cls_mul x (g.pow m), Surf.cls_pow g, smul_smul, mul_assoc _ (s : ℝ), mul_inv_cancel_right₀ (by positivity), add_sub_cancel_right]
  exact le.trans_eq (by ring)

end RankTwoForms.Label

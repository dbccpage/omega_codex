import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Cells
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Average

noncomputable section

open NumberField Matrix MeasureTheory Filter Topology Real
open UnitaryLift (GG OddUnitaryBorelRadical UQ mG uG uX mat whittakerArgument rationalPointsToAdelic₂)
open UnitaryWhittaker (ht)
open UnitaryWhittaker.AdelicUnitaryHeight (one_le_ht)
open LocalHarmonicAnalysis.FlathNumberField (LogIdeleNorm φK)
open AutomorphicRepresentationsGL (dK)
open FontaineMazurTheory.Automorphy.Geometry
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {M n r p q q₁ A κ ν w : ℕ} {C : ℝ} {W : G E r → ℂ}
  {b 𝒲 : UnitaryLift.AdelicOddUnitary E r → ℂ}

structure IsRough (M B : ℕ) (β : G E r → ℂ) : Prop where
  continuous : Continuous β
  inner : ∀ y, β (innerPart M y) = β y
  whittaker : ∀ x y, β (upper x * y) = psi E ((1 - outerOne E M) * superSum x) * β y
  ne_zero : β 1 ≠ 0
  le : ∃ C, ∀ y, ‖β y‖ ≤ exp (C - B * modHt (mG (innerPart M y)))

def RoughSeries (M : ℕ) (W : G E r → ℂ) (θ : ℝ) : Prop := ∀ B : ℕ, ∃ β, IsRough M B β ∧
  ∃ C x₀, ∀ u h, x₀ ≤ degree h → SlopesLE (θ * degree h) h → ‖series (fun y => β y * W y) u h‖ ≤ exp (C - B * degree h)

omit [IsCMField E] in
theorem series_mul_right (F : G E r → ℂ) (u h k) : series F ((k⁻¹).val *ᵥ u) (h * k) = series (fun y => F (y * k)) u h := by
  refine tsum_congr fun γ => ?_
  rw [← mul_assoc]
  generalize rat E γ.out⁻¹ * h = y
  rw [show lastRow (y * k) = lastRow y ᵥ* k.val from rfl, ← dotProduct_mulVec, mulVec_mulVec, Units.mul_inv, one_mulVec]

omit [IsCMField E] in
theorem degree_parts (M) (y : G E r) : degree (innerPart M y) + degree (outerPart M y) = degree y := by
  rw [← degree_mul, inner_mul_outer]

theorem exp_add_exp_le {x y z : ℝ} (hx : x ≤ z - 1) (hy : y ≤ z - 1) : exp x + exp y ≤ exp z := by
  grw [hx, hy, exp_sub, ← add_one_le_exp 1]; linarith

theorem IsWeight.exists_le {κ₀ V} (h : IsWeight κ₀ V) (le : κ₀ ≤ κ) : ∃ C, ∀ t, ‖V t‖ ≤ exp (C - κ * t) :=
  (h.decay κ le).imp fun C hC t => by grw [hC, sub_eq_add_neg, exp_add, ← le_exp_self C]

theorem norm_series_le {V : ℝ → ℂ} {h : G E r} (counts : Counts E r κ (exp C)) (hb : Decays M A b) (hW : IsCellSum M w W)
    (ext : IsExtension M q₁ q b (fun y => V (outerDegree M y - degree h) * W y) 𝒲) {η η' ξ : ℝ}
    (all : ∀ g, ‖𝒲 g‖ ≤ exp (η' - κ * modHt g))
    (far : ∀ x γ, ¬IsParabolic γ → ‖𝒲 (rationalPointsToAdelic₂ γ * (mG ((shift E M r q)⁻¹ * h) * uX x))‖ ≤
      exp (η - κ * modHt (rationalPointsToAdelic₂ γ * (mG ((shift E M r q)⁻¹ * h) * uX x))))
    (small : ∀ x, ‖poincare 𝒲 (mG ((shift E M r q)⁻¹ * h) * uX x)‖ ≤ exp ξ) (u) :
    ‖series (fun y => centralSum M q₁ b (mG y) * V (-degree (innerPart M y)) * W y) u h‖ ≤ exp ξ + exp (η + C) := by
  have main : series (fun y => centralSum M q₁ b (mG y) * V (-degree (innerPart M y)) * W y) u h =
      series (fun y => ∑' ε : unitary E, 𝒲 (rationalPointsToAdelic₂ (central r ε) * mG y)) ((shift E M r q)⁻¹⁻¹.val *ᵥ u) ((shift E M r q)⁻¹ * h) := by
    rw [(shift_comm q h).inv_left.eq, series_mul_right]
    refine tsum_congr fun γ => congrArg (· * _) ?_
    have deg : degree (rat E γ.out⁻¹ * h) = degree h := by rw [degree_mul, degree_rat, zero_add]
    generalize rat E γ.out⁻¹ * h = y at deg
    have out : outerPart M (scale E r q * (y * (shift E M r q)⁻¹)) = outerPart M y := by
      rw [(scale_comm q y).left_comm]; simp only [map_mul, map_inv, shift, outer_outer, mul_inv_cancel, mul_one]
    beta_reduce
    rw [ext.tsum_central, outerDegree_eq, out, hW.congr out, ← deg, ← degree_parts M y, sub_add_cancel_right, mul_assoc,
      ← hb.centralSum_inner (mG (y * _)), unitaryInner_leviElement, map_mul, map_inv, shift, inner_outer, inv_one, mul_one, ← unitaryInner_leviElement,
      hb.centralSum_inner]
  rw [main]
  generalize (shift E M r q)⁻¹⁻¹.val *ᵥ u = u
  generalize (shift E M r q)⁻¹ * h = y at far small
  have sum := (counts.summable distinct_out η' (mG y * uX (-star u))).of_norm_bounded fun _ => all _
  have part := sum.indicator {γ | IsParabolic γ.out⁻¹}
  rw [← ext.isWhittakerU.tsum_parabolic y u part]
  refine (norm_le_insert (poincare 𝒲 (mG y * uX (-star u))) _).trans (add_le_add (small _) ?_)
  refine (congrArg norm (sum.tsum_sub part)).ge.trans (counts.norm_tsum_le (g := mG y * uX (-star u)) distinct_out fun γ => ?_)
  rw [Set.indicator_apply]
  split_ifs with hγ
  exacts [by rw [sub_self, norm_zero]; positivity, by rw [sub_zero]; exact far _ _ hγ]

theorem exists_isRough (hE : UnitaryLift.Unr E) (r κ₀ B : ℕ) : ∀ᶠ A in atTop, ∀ {q₁ V} {b : UnitaryLift.AdelicOddUnitary E r → ℂ}, Decays M A b → IsWeight κ₀ V →
    centralSum M q₁ b 1 ≠ 0 → IsRough M B fun y => centralSum M q₁ b (mG y) * V (-degree (innerPart M y)) := by
  obtain ⟨κ, C, counts⟩ := exists_counts hE r
  obtain ⟨d, hd⟩ := exists_degree_le_modHt E r
  filter_upwards [eventually_ge_atTop (κ + 2 * (B + κ₀ * d))] with A hA q₁ V b hb hV ne
  refine ⟨((hb.dominated hE counts (by omega) q₁ continuous_id).continuous_tsum.comp UnitaryLift.continuous_oddLevi).mul
    (hV.continuous.comp (continuous_degree.comp (continuous_part (outerOne_idem (M := M)).one_sub)).neg),
    fun y => by rw [inner_inner, ← unitaryInner_leviElement, hb.centralSum_inner], fun x y => ?_, ?_, ?_⟩
  · rw [UnitaryLift.oddLevi_mul, hb.centralSum_whittaker (UnitaryLift.oddLevi_mem_NG_iff.2 (unitriangular_upper x)), characterArg_leviElement_upper, map_mul (innerPart M), degree_mul,
      degree_eq_zero_of_unitriangular (ν := innerPart M (upper x)) (unitriangular_part _ (unitriangular_upper x)), zero_add, mul_assoc]
  · rw [UnitaryLift.oddLevi_one, map_one, degree_one, neg_zero]; exact mul_ne_zero ne hV.ne_zero
  obtain ⟨η, hη⟩ := hb.centralSum_le hE counts hA q₁
  obtain ⟨ξ, hξ⟩ := hV.exists_le le_rfl
  refine ⟨η + ξ + 2 * κ₀ * d, fun y => ?_⟩
  grw [norm_mul, hη, hξ, ← exp_add, exp_le_exp]; push_cast
  linarith [mul_le_mul_of_nonneg_left (hd (innerPart M y)) κ₀.cast_nonneg]

omit [IsCMField E] in
variable (E) in
theorem eventually_exists_level (hp : p.Prime) (hM : ¬p ∣ M) (r c₁ : ℕ) {θ : ℝ} (pos : 0 < θ) (le : θ ≤ 1 / 8) :
    ∀ᶠ x : ℝ in atTop, ∃ c ≥ c₁, c ≤ x ∧ c * log p ≤ 3 * θ * x ∧ degree (shift E M r (p ^ c)) ≤ r * x ∧
      ∀ h, SlopesLE (θ * x) h → ∀ i, slopes ((shift E M r (p ^ c))⁻¹ * h) i ≤ -(θ * x) := by
  obtain ⟨ℓ, hℓ, step⟩ := exists_step E hp hM
  have half : 1 / 2 ≤ ℓ := by linarith [log_le_log two_pos (mod_cast hp.two_le : (2 : ℝ) ≤ p), log_two_gt_d9]
  have ℓ0 : 0 < ℓ := by linarith
  have far := tendsto_id.const_mul_atTop pos
  filter_upwards [far.eventually_ge_atTop (c₁ * ℓ), far.eventually_ge_atTop (ℓ + slack E r), eventually_ge_atTop 0] with x h₁ h₂ x0
  simp only [id] at h₁ h₂
  have up := (le_div_iff₀ ℓ0).1 (Nat.floor_le (a := 3 * θ * x / ℓ) (by positivity))
  have down := (div_lt_iff₀ ℓ0).1 (Nat.lt_floor_add_one (3 * θ * x / ℓ))
  have big : c₁ ≤ ⌊3 * θ * x / ℓ⌋₊ := Nat.le_floor ((le_div_iff₀ ℓ0).2 (by nlinarith))
  generalize ⌊3 * θ * x / ℓ⌋₊ = c at *
  have c0 := c.cast_nonneg (α := ℝ)
  refine ⟨c, big, by nlinarith, by nlinarith, ?_, fun h hh i => ?_⟩
  · rw [(step r c).1]; gcongr _ * ?_; nlinarith
  · linarith [((step r c).2 _ h hh).slopes_le i]

set_option maxHeartbeats 400000 in
theorem SmallPoincare.roughSeries {a : Place E → Fin n → ℂ} (h : SmallPoincare a M p r ν) (hE : UnitaryLift.Unr E) (hp : p.Prime)
    (hM : ¬p ∣ M) (ha : IsUnitary a) {θ : ℝ} (pos : 0 < θ) (le : θ ≤ 1 / 8) (le' : ν * θ ≤ 1 / 6) :
    ∃ (W₀ : G E r → ℂ) (w : ℕ), IsUnitCell M W₀ ∧ IsCellSum M w (lower (off (M * p) a) W₀) ∧
      RoughSeries M (lower (off (M * p) a) W₀) θ := by
  obtain ⟨m, W₀, κ₀, unit, h⟩ := h
  obtain ⟨w, hW⟩ := unit.isCellSum ((Hecke.omits_off (M * p) a).of_dvd (dvd_mul_right ..)) fun v i => by
    unfold off; split_ifs <;> simp [ha v i]
  refine ⟨W₀, w, unit, hW, fun B => ?_⟩
  generalize lower (off (M * p) a) W₀ = W at h hW
  obtain ⟨κ, C, counts⟩ := exists_counts hE r
  obtain ⟨d, gap⟩ := exists_gap hE r
  obtain ⟨P, point⟩ := exists_logHt_point_le hE r
  obtain ⟨U, hU, S, L, s, sobolev⟩ := exists_mean_le hE m M hp.pos
  obtain ⟨vol, square⟩ := exists_eLpNorm_le hE m
  obtain ⟨l, l₀, hl⟩ := ((eventually_ge_atTop κ₀).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_ge_atTop (B + w + κ + κ * r))).exists
  obtain ⟨A, rough, hA⟩ := ((exists_isRough (M := M) hE r κ₀ B).and
    (eventually_ge_atTop (κ₀ + (κ + l * d) + 2 * (B + κ * r + L + s * r)))).exists
  have hκ : κ ≤ A := by omega
  obtain ⟨b, V, c₁, D, hb, hV, ne, h⟩ := h A (by omega)
  replace hb := hb.decays
  obtain ⟨g₀, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨Ω, sub, hΩ, ne⟩ := hb.exists_mean hE counts hκ ne m hU
  have hb' := hb.mean (m := m) (g₀ := g₀) hE hΩ
  obtain ⟨T, all⟩ := hb.exists_norm_le hE hκ
  obtain ⟨_, all'⟩ := hb'.exists_norm_le hE hκ
  obtain ⟨T', far⟩ := hb'.exists_term_le hE (κ := κ) (l := l) (c := d) (by omega)
  obtain ⟨ξ, hξ⟩ := hV.exists_le (κ := w + κ + l) (by omega)
  obtain ⟨x₀, level⟩ := eventually_atTop.1 (eventually_exists_level E hp hM r c₁ pos le)
  obtain ⟨Z, Z₁, Z₂⟩ := exists_ge_ge (S + D + vol + T + C + s * (P + logHt (innerU M g₀))) (T' + ξ + w + C)
  refine ⟨_, rough hb' hV ne, Z + 1, x₀, fun u y hx stable => ?_⟩
  obtain ⟨c, hc, cx, clog, deg, sparse⟩ := level _ hx
  have x0 := c.cast_nonneg.trans cx
  have hq := pow_ne_zero c hp.ne_zero
  obtain ⟨𝒲₀, 𝒲, ext₀, ext, cont, small⟩ := h c hc _ x0
  clear h level
  have cells : OnCells M fun z => V (outerDegree M z - degree y) * W z := fun z ne => hW.onCells z (right_ne_zero_of_mul ne)
  have size (z) (_ : V (outerDegree M z - degree y) * W z ≠ 0) : ‖V (outerDegree M z - degree y) * W z‖ ≤
      exp (ξ + w + (w + κ + l) * degree y - (κ + l) * degree (outerPart M z)) := by
    grw [norm_mul, hξ, hW.le, ← exp_add, exp_le_exp, outerDegree_eq]; push_cast; linarith
  have size' (z ne) := (size z ne).trans (exp_le_exp.2 (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right l.cast_nonneg) (cells.degree_nonneg ne)) _))
  have κdeg := mul_le_mul_of_nonneg_left deg κ.cast_nonneg
  replace small : eLpNorm (poincare 𝒲) 2 (m.μ.restrict m.D) ≤ .ofReal (exp (D + vol + T + C + (κ * r - A / 2) * degree y)) := by
    have bound₀ := all ext₀ hq unit.onCells (η := 0) (fun z ne => by simpa [unit.degree_eq ne] using unit.norm_le z)
    have cont₀ : Continuous 𝒲₀ := by
      have zero : ∀ᶠ e : Adele E in 𝓝 0, ∀ v : Place E, ‖at_ v e‖ ≤ ‖((p ^ c : ℕ) : v.adicCompletion E)‖ :=
        (isOpen_multiples (K := E) (Nat.pos_of_ne_zero hq)).mem_nhds fun v => by rw [map_zero, norm_zero]; exact norm_nonneg _
      have entry (i j) : Continuous fun x : UnitaryLift.AdelicOddUnitary E r => (mat x - mat (1 : UnitaryLift.AdelicOddUnitary E r)) i j := by
        simp only [Matrix.sub_apply]; exact (UnitaryLift.mat_entry_cont i j).sub continuous_const
      have near' : ∀ᶠ x : UnitaryLift.AdelicOddUnitary E r in 𝓝 1, ∀ i j, ∀ v : Place E,
          ‖at_ v ((mat x - mat (1 : UnitaryLift.AdelicOddUnitary E r)) i j)‖ ≤ ‖((p ^ c : ℕ) : v.adicCompletion E)‖ := by
        refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
        have t := ((entry i j).tendsto' 1 0 (by simp only [sub_self, Matrix.zero_apply])).eventually zero
        exact t
      have near : ∀ᶠ x : UnitaryLift.AdelicOddUnitary E r in 𝓝 1, Congruent M (p ^ c) x 1 := near'.mono fun x hx v _ i j => hx i j v
      have near₂ : ∀ᶠ x : UnitaryLift.AdelicOddUnitary E r in 𝓝 1, Congruent M (p ^ c) x 1 ∧ Congruent M (p ^ c) x⁻¹ 1 :=
        near.and ((continuous_inv.tendsto' 1 1 inv_one).eventually near)
      refine continuous_iff_continuousAt.2 fun g => ?_
      have t : Continuous fun z : UnitaryLift.AdelicOddUnitary E r => g⁻¹ * z := continuous_const.mul continuous_id
      have t' : Continuous fun z : UnitaryLift.AdelicOddUnitary E r => 𝒲₀ (g * innerU M (g⁻¹ * z)) := (ext₀.continuous_inner hb.continuous g).comp t
      have t'' := (t.tendsto' g 1 (inv_mul_cancel g)).eventually near₂
      refine t'.continuousAt.congr (t''.mono fun z hz => ?_)
      refine (ext₀.level hb (pow_dvd_pow p hc) hz.1 hz.2 (g * innerU M (g⁻¹ * z))).symm.trans (congrArg 𝒲₀ ?_)
      rw [mul_assoc, innerU_mul_outerU, mul_inv_cancel_left]
    have cont₁ : Continuous (poincare 𝒲₀) := (counts.dominated hE distinct_out (φ := fun x : UnitaryLift.AdelicOddUnitary E r => x)
      (F := fun γ x => 𝒲₀ (rationalPointsToAdelic₂ γ.out⁻¹ * x)) continuous_id (fun γ => cont₀.comp (continuous_const.mul continuous_id))
      fun _ _ => bound₀ _).continuous_tsum
    have := square (poincare 𝒲₀) _ (fun g => counts.norm_tsum_le distinct_out fun _ => bound₀ _) cont₁.aestronglyMeasurable
    clear bound₀ cont₀ cont₁
    grw [small, this, ← ENNReal.ofReal_mul' (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← exp_log (Nat.cast_pos.2 hp.pos), ← exp_nat_mul]
    nth_grw 1 [le_exp_self D]
    simp only [← exp_add, exp_le_exp]; push_cast
    linarith [mul_le_mul_of_nonneg_left clog (by positivity : (0 : ℝ) ≤ ν * A),
      mul_le_mul_of_nonneg_left le' (by positivity : 0 ≤ A * degree y)]
  refine (norm_series_le counts hb' hW ext.mean (all' ext.mean hq cells size') (ξ := Z - B * degree y)
    (fun x γ hγ => far ext.mean hq cells size (L := degree y + θ * degree y) _ fun v hv z k eq => ?_) (fun x => ?_) u).trans
    (exp_add_exp_le (by linarith) (by linarith [mul_le_mul_of_nonneg_right hl x0]))
  · have := gap _ _ (by positivity) (sparse y stable) x γ hγ v hv z k eq
    rw [degree_mul, degree_inv] at this
    gcongr _ * ?_; linarith
  obtain ⟨δ, hδ⟩ := point _ (fun i => (sparse y stable i).trans (neg_nonpos.2 (by positivity))) x
  rw [degree_mul, degree_inv] at hδ
  rw [← ext.mean.isWhittakerU.poincare_rat_mul δ, ext.poincare_mean hb.continuous hE counts (all ext hq cells size') hΩ]
  refine (sobolev Ω sub _ cont ext.isWhittakerU.poincare_rat_mul c (fun k h₁ h₂ g => tsum_congr fun γ => by
    rw [← mul_assoc, ext.level hb (pow_dvd_pow p hc) h₁ h₂]) _ small _).trans (exp_le_exp.2 ?_)
  have hA' : (2 * (B + κ * r + L + s * r) : ℝ) ≤ A := by norm_cast; omega
  grw [logHt_mul_le, hδ, deg, cx]
  linarith [mul_le_mul_of_nonneg_right hA' x0, mul_nonneg s.cast_nonneg x0]

end FontaineMazurTheory.Automorphy.Twists

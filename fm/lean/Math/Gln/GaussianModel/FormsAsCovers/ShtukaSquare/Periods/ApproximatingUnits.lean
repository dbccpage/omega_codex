import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Homogeneity.Periods

noncomputable section
namespace FormsAsCovers.Blur.Periods
open Grand Chain 𝔸 MeasureTheory Set Filter Topology NumberField Hodge Homog Real
open Matrix hiding vec
open GaussianFoundations.Ideles (Place)
open scoped Pointwise

variable {n : ℕ} {c : Chain n} {ψ : Test (Fin n) ℝ} {r ρ : ℝ}

variable (n) in
def gaussians : Submodule ℝ (Test (Fin n) ℝ) where
  carrier := {ψ | ∀ᶠ R : ℝ in atTop, ∃ A ≥ 0, ∀ x, |ψ x| ≤ A * exp (-π * (‖real x‖ / R) ^ 2)}
  zero_mem' := .of_forall fun _ => ⟨0, by simp⟩
  add_mem' h k := (Eventually.and h k).mono fun _ ⟨⟨A, p, h⟩, B, q, k⟩ => ⟨A + B, add_nonneg p q, fun x => (abs_add_le ..).trans (add_mul A B _ ▸ add_le_add (h x) (k x))⟩
  smul_mem' a _ h := Eventually.mono h fun _ ⟨A, p, h⟩ => ⟨|a| * A, by positivity, fun x => by rw [Test.smul_apply, smul_eq_mul, abs_mul, mul_assoc]; grw [h x]⟩

theorem translate_mem (h : ψ ∈ gaussians n) {u} (z : real u = 0) : Test.translate u ψ ∈ gaussians n :=
  Eventually.mono h fun _ ⟨A, p, h⟩ => ⟨A, p, fun x => by simpa [z] using h (x - u)⟩

theorem bell_mem (g : GL (Fin n) 𝔸) : g • bell n ∈ gaussians n := (eventually_gt_atTop ‖realMap g.1‖).mono fun R l => ⟨1, zero_le_one, by
  have p := (norm_nonneg _).trans_lt l
  refine (mulEquiv g).surjective.forall.2 fun x => ?_
  change |(g • bell n) (g.1 *ᵥ x)| ≤ 1 * exp (-π * (‖real (g.1 *ᵥ x)‖ / R) ^ 2)
  rw [Test.act_apply, inv_mulVec_mulVec, abs_of_nonneg (bell_nonneg _), bell_apply, one_mul]
  split; swap; positivity
  rw [neg_mul, neg_mul]; gcongr
  grw [div_le_iff₀' p, real_mulVec, (realMap g.1).le_opNorm, l]⟩

theorem eventually_widen_le (m : ψ ∈ gaussians n) (p : 0 < ρ) : ∀ᶠ r in 𝓝[>] 0, ∀ c : Chain n, IsProper c → ∀ μ ≤ whole c, |∫ x, widen r ψ x ∂μ| ≤ gaussianMass (whole c) ρ / 2 := by
  obtain ⟨R, pR, A, pA, b⟩ := ((eventually_gt_atTop 0).and m).exists
  have z := ψ.level_ne_zero
  have q : (ψ.level : ℚ) ≠ 0 := mod_cast z
  have small (B : ℝ) : ∀ᶠ r in 𝓝[>] 0, B * r ≤ ρ := (((continuous_const_mul B).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually_le_const p
  filter_upwards [eventually_mem_nhdsWithin, small (ψ.level * R), small (16 * A * (ψ.level * R))] with r (pr : 0 < r) l l' c h μ le
  let φ := A • shrink ψ.level (widen (ψ.level * R * r) (bell n))
  have k (x) : ‖widen r ψ x‖ ≤ φ x := by
    rw [Test.smul_apply, shrink_apply q, smul_eq_mul, widen_apply pr.ne']
    obtain e | e := eq_or_ne (ψ (vec (r⁻¹ • real x) (finite x))) 0
    · rw [e, norm_zero]; exact mul_nonneg pA ((isTheta_bell.widen (by positivity)).nonneg _)
    have : finite ((ψ.level : ℚ) • x) ∈ lattice (Fin n) 1 := by rw [map_smul, smul_mem_lattice_iff q, mul_one]; exact ψ.hasLevel.support (x := vec _ (finite x)) e
    refine (b _).trans_eq ?_
    rw [widen_bell (by positivity), ite_eq_left this, map_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    congr 4; simp [norm_smul, abs_of_pos pr, abs_of_pos pR, field]
  grw [← Real.norm_eq_abs, norm_integral_le_of_norm_le ((h.integrates_whole φ).mono_measure le) (ae_of_all _ k),
    integral_mono_measure le (ae_of_all _ fun x => (norm_nonneg _).trans (k x)) (h.integrates_whole φ)]
  simp only [φ, Test.smul_apply, smul_eq_mul]
  rw [integral_const_mul, h.rational_whole.integral_shrink q, ← gaussianMass]
  grw [h.grows_whole (by positivity) l]
  field_simp; nlinarith [gaussianMass_nonneg (whole c) p]

theorem eventually_heat_le_mul_divisor (g : GL (Fin n) 𝔸) {δ : ℝ} (p : 0 < δ) : ∀ᶠ ρ in 𝓝[>] 0, ∀ c : Chain n, IsProper c → gaussianMass (whole c) ρ ≤ δ * divisor c (g • bell n) := by
  have one (g : GL (Fin n) 𝔸) {δ : ℝ} (p : 0 < δ) : ∀ᶠ ρ in 𝓝[>] 0, ∀ μ, Integrates μ → IsRational (μ.map (g⁻¹.1 *ᵥ ·)) → Grows μ →
      gaussianMass μ ρ ≤ δ * ∫ x, (g • bell n) x ∂μ := by
    obtain ⟨m, b⟩ := exists_act_le g⁻¹
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < (2 ^ m)⁻¹ by positivity), Ioc_mem_nhdsGT (show 0 < δ / 8 * (2 ^ m)⁻¹ by positivity)] with ρ l l' μ i r grows
    have := b _ (i.map_mulVec _) r (2 ^ m)⁻¹ (by positivity)
    rw [gaussianMass, integral_map_mulVec, integral_map_mulVec, inv_inv, smul_inv_smul, mul_inv_cancel₀ (by positivity), widen_one] at this
    exact (grows l.1 l.2).trans (mul_le_mul (by rw [div_le_iff₀ (by positivity)]; linarith [l'.2]) this (gaussianMass_nonneg _ (by positivity)) p.le)
  filter_upwards [one g p, one (dualGL g) (mul_pos p (absDet_pos g))] with ρ a b c h
  have x := a _ h.integrates (tail_smul c g⁻¹ ▸ (h.smul _).rational_tail) h.grows_tail
  have y := a _ (isTransform_middle c).left (middle_smul c g⁻¹ ▸ (h.smul _).rational_middle) h.grows_middle
  have z := b _ h.mirror.integrates (tail_smul c.mirror _ ▸ (h.mirror.smul _).rational_tail) h.mirror.grows_tail
  simp only [gaussianMass, h.integral_whole, divisor, Test.mirror_act, mirror_bell, Test.smul_apply, smul_eq_mul, integral_const_mul] at x y z ⊢
  linarith

theorem exists_val (ψ : Test (Fin n) ℝ) [NeZero n] : ∃ φ : Exponent n, ∀ c : Chain n, c.val φ = c.G ψ :=
  ⟨⟨ψ - ψ 0 • origin n - (∫ x, ψ x) • Test.mirror (origin n), by simp [integral_origin (NeZero.ne n)], by
    rw [← Test.mirror_apply_zero]; simp only [map_sub, map_smul, Test.sub_apply, Test.smul_apply]; simp [integral_origin (NeZero.ne n)]⟩, by simp⟩

variable [HasField n] {v : Place (Fld n)} {B L : Set (Vectors v)} {a : (Fld n)ˣ}

theorem order_of_le {ξ} {ε : ℝ} (P : IsPeriod a L ξ ψ) (l : IsStable L) (small : ‖FinitePlace.embedding v a.1‖ < 1) (h : HasLeg c v) (p : 0 < r)
    (H : ∀ μ ≤ whole c, |∫ x, widen r ψ x ∂μ| ≤ ε / 2) : lam v c (integralSublattice L ξ) ≤ c.G (widen r ψ) + c.fieldAnomaly a + ε ∧
      (lam v c (integralSublattice L ξ) + c.fieldAnomaly a < lam v c L → c.G (widen r ψ) ≤ lam v c (integralSublattice L ξ) + ε) := by
  obtain ⟨φ, u, f, m, mem, pole, rfl⟩ := P
  have z := (map_ne_zero (FinitePlace.embedding v)).2 a.ne_zero
  have l' := l.isStable_integralSublattice ξ
  have per := (f.widen p).period_wave_mem_Icc (a := a) h l'.1 m (fun o => (one_lt_inv₀ (norm_pos_iff.2 z)).2 small |>.not_ge (by rw [← norm_inv, ← pole]; exact o.2))
    (l'.smul_subset small.le) ⟨l.smul_mem small.le mem, show ‖_‖ ≤ 1 by rw [dotProduct_smul, pole, smul_eq_mul, mul_inv_cancel₀ z, norm_one]⟩
  have one := abs_le.1 (H _ tail_le_whole)
  have two := abs_le.1 (H _ middle_le_whole)
  have e := h.G_eq (widen r (secondDifference₃ u φ))
  rw [divisor, period.eq_1 c.mirror] at e
  rw [widen_wave_comm p.ne' m.1] at e one two ⊢
  refine ⟨by linarith [upto_mirror_secondDifference_nonneg (u := u) (f.widen p).nonneg c.mirror (edge c.mirror), per.1, one.1, two.1], fun lt => ?_⟩
  suffices c.mirror.upto (edge c.mirror) (Test.mirror (secondDifference₃ u (widen r φ))) = 0 by linarith [per.2, one.2, two.2]
  obtain ⟨s, A, x, stab, re, inL, out⟩ := exists_mem_of_lam_lt h (l'.1.smul ((map_ne_zero (FinitePlace.embedding v)).2 a⁻¹.ne_zero)) l.1
    (by rwa [h.lam_smul l'.1, h.fixed.fieldAnomaly_inv, sub_neg_eq_add])
  rw [Units.val_inv_eq_inv_val, map_inv₀, mem_inv_smul_set_iff₀ z] at out
  have big : 1 < ‖FinitePlace.embedding v a.1 * ξ ⬝ᵥ component v x‖ := not_le.1 fun q => out ⟨l.smul_mem small.le inL, show ‖_‖ ≤ 1 by rwa [dotProduct_smul]⟩
  have ne := right_ne_zero_of_mul (norm_pos_iff.1 (one_pos.trans big))
  have inv := (norm_inv _).trans_lt (inv_lt_one_of_one_lt₀ big)
  obtain ⟨t, int, near⟩ := (v.denseRange_algebraMap (Fld n)).exists_mem_open (s := {t | ‖t‖ < 1} ∩ (fun t => component v u - t • component v x) ⁻¹' integralSublattice L ξ)
    ((isOpen_lt continuous_norm continuous_const).inter (l'.isOpen.preimage (by fun_prop))) ⟨_, inv, by
      obtain ⟨K, rfl⟩ := l.group
      refine ⟨sub_mem (H := K) mem (l.smul_mem inv.le inL), show ‖_‖ ≤ 1 from ?_⟩
      rw [dotProduct_sub, dotProduct_smul, pole, mul_inv, smul_eq_mul, inv_mul_cancel_right₀ ne, sub_self, norm_zero]; exact zero_le_one⟩
  have stab : multIn n 𝔸 t *ᵥ x ∈ c.fwd.stab s :=
    A.group_time 1 ▸ h.fixed.mult_mem_group 1 h.sharp (h.prime ▸ Period.mk_le_one.1 (le_of_lt int)) (A.group_time 1 ▸ stab)
  rw [(f.widen p).secondDifference_congr (isAt_sub m (h.isAt A stab (by rw [real_mulVec, re, map_zero]))) (by rw [map_sub, component_multIn]; exact near)]
  exact upto_edge_mirror_secondDifference_eq_zero h.1 A stab

variable (a) in
def up (j : ℕ) (B : Set (Vectors v)) : Set (Vectors v) := {y | FinitePlace.embedding v a.1 ^ j • y ∈ B}

theorem up_eq (j) : up a j B = FinitePlace.embedding v (a ^ (-j : ℤ)).1 • B := by
  ext; simp [up, mem_inv_smul_set_iff₀ (pow_ne_zero j ((map_ne_zero (FinitePlace.embedding v)).2 a.ne_zero))]

theorem isStable_up (l : IsStable B) (j) : IsStable (up a j B) :=
  ⟨up_eq (B := B) j ▸ l.1.smul ((map_ne_zero _).2 (Units.ne_zero _)), fun t m => by simpa only [up, mem_ofPred_eq, smul_comm (_ ^ j)] using l.smul_mem t m⟩

theorem lam_up (h : HasLeg c v) (l : IsStable B) (j) : lam v c (up a j B) = lam v c B + j * c.fieldAnomaly a := by
  rw [up_eq, h.lam_smul l.1, h.fixed.fieldAnomaly_zpow]; simp

theorem up_subset (small : ‖FinitePlace.embedding v a.1‖ < 1) (l : IsStable L) (s : B ⊆ L) {i j} (le : i ≤ j) : up a i B ⊆ up a j L := fun y m => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' le
  simpa only [up, mem_ofPred_eq, pow_add, mul_smul] using l.smul_mem ((norm_pow _ k).trans_le (pow_le_one₀ (norm_nonneg _) small.le)) (s m)

variable (v a c) in
structure Over : Prop extends HasLeg c v where
  pos : 0 < c.fieldAnomaly a

variable (a ρ L) in
def Approx (ξ : Vectors v) (φ : Exponent n) : Prop := ∀ ⦃c B⦄, Over c v a → IsStable B → B ⊆ L →
  lam v c (integralSublattice B ξ) ≤ c.val φ + (c.fieldAnomaly a + gaussianMass (whole c) ρ) ∧
    (lam v c (integralSublattice B ξ) + c.fieldAnomaly a < lam v c B → c.val φ ≤ lam v c (integralSublattice B ξ) + (c.fieldAnomaly a + gaussianMass (whole c) ρ))

theorem exists_approx [NeZero n] (good : (latticeDenominator n : 𝓞 (Fld n)) ∉ v.asIdeal) (small : ‖FinitePlace.embedding v a.1‖ < 1) (l : IsStable L) (p : 0 < ρ) {ξ} (z : ξ ≠ 0) :
    ∃ φ, Approx ρ L a ξ φ := by
  obtain ⟨i, z⟩ := Function.ne_iff.1 z
  obtain ⟨u, at_, e⟩ := exists_isAt (v := v) (Pi.single i ((ξ i)⁻¹ * (FinitePlace.embedding v a.1)⁻¹))
  obtain ⟨j, one, mem⟩ := ((eventually_ge_atTop 1).and (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).smul_const (component v u)).eventually_mem
    (l.isOpen.mem_nhds (by obtain ⟨H, rfl⟩ := l.group; simp)))).exists
  have l' := isStable_up (a := a) l j
  obtain ⟨φ, m, f⟩ := exists_cell_mem good (l'.isStable_integralSublattice ξ).1 fun g u => translate_mem (bell_mem g)
  have P : IsPeriod a (up a j L) ξ (secondDifference₃ u φ) := ⟨φ, u, f, at_, mem, by rw [e, dotProduct_single, mul_inv_cancel_left₀ z], rfl⟩
  obtain ⟨r, pr, H⟩ := (eventually_mem_nhdsWithin.and (eventually_widen_le (ψ := secondDifference₃ u φ)
    (sub_mem m (Submodule.smul_mem _ _ (add_mem (translate_mem m at_.1) (translate_mem m (isAt_neg at_).1)))) p)).exists
  obtain ⟨χ, e⟩ := exists_val (widen r (secondDifference₃ u φ))
  refine ⟨χ, fun c B h b s => ?_⟩
  obtain ⟨lo, hi⟩ := order_of_le P l' small h.1 pr (H c h.toIsProper)
  have sub : B ⊆ up a j L := by simpa [up] using up_subset small l s j.zero_le
  have min := h.min_lam_le (l'.isStable_integralSublattice ξ).1 b.1 small ((l'.isStable_integralSublattice ξ).smul_subset small.le) (b.smul_subset small.le)
  rw [show integralSublattice (up a j L) ξ ∩ B = integralSublattice B ξ by rw [integralSublattice, inter_right_comm, inter_eq_right.2 sub, integralSublattice]] at min
  rw [e]
  refine ⟨by linarith [h.lam_mono (b.isStable_integralSublattice ξ).1 (l'.isStable_integralSublattice ξ).1 (inter_subset_inter_left _ sub)], fun lt => ?_⟩
  have := (min_le_iff.1 min).resolve_right lt.not_ge
  linarith [hi (by linarith [lam_up (a := a) h.1 l j, h.lam_mono b.1 l.1 s, le_mul_of_one_le_left h.pos.le (Nat.one_le_cast.2 one)])]

end FormsAsCovers.Blur.Periods

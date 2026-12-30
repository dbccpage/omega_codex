import Gln.GaussianModel.QuaternionForms.Stepanov.Curve

noncomputable section
namespace QuaternionForms.Stepanov
open Set Function MeasureTheory Topology Filter Ram
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F D B R R' : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D]
  {S : Scaling F D} {Δ : Disc S} [NRing B] [NRing R] [NRing R'] [HasConst B] {c : Const F →ᵣ B} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'}
  {V : Vars c d Unit} {y : Pt B} [y.IsAnchored] {a b o : Point c} {u ψ ψ' χ : Pt R → ℝ≥0∞} {r w ε N h h' k k' m m' n : ℝ} {ℓ : Size (inertia D)}
  {A : Pt (ConfigurationRing F (Fin 3)) → ℝ} {K : Set (Pt R)}

theorem mean_mono (i : IsPot K u) (a : V.HasMass {y} ψ m) (b : V.HasMass {y} ψ' m') (p : 0 ≤ k) (p' : 0 ≤ k') (s : ∀ᵐ q ∂Δ.zeros V y ψ, q ∈ K)
    (s' : ∀ᵐ q ∂Δ.zeros V y ψ', q ∈ K) (l : ∀ q ∈ V.space y, .ofReal k * ψ q ≤ .ofReal k' * ψ' q) :
    .ofReal k * ∫⁻ q, u q ∂Δ.zeros V y ψ ≤ .ofReal k' * ∫⁻ q, u q ∂Δ.zeros V y ψ' := by
  have t := ENNReal.Tendsto.const_mul (a := .ofReal k') ((ENNReal.tendsto_ofReal (Continuous.tendsto' (f := fun ε => (ε + ε) * m') (by fun_prop) 0 0 (by simp))).const_add
    (∫⁻ q, u q ∂Δ.zeros V y ψ')) (by simp)
  rw [ENNReal.ofReal_zero, add_zero] at t
  refine ge_of_tendsto (t.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun ε (pε : 0 < ε) => ?_)
  obtain ⟨f, c, e⟩ := i ε pε
  grw [lintegral_mono_ae (s.mono fun q m => le_self_add.trans (e q m).2.ge), lintegral_iSup' (fun n => (c n).isPot.aemeasurable s)
    (s.mono fun q m => ENNReal.ofReal_mono.comp (e q m).1), ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  obtain ⟨g, j, x⟩ := Potential.exists_basic (c n) pε
  have := Δ.lintegral_zeros_mono (a.const_mul p) (b.const_mul p') l j.isContinuousPotential₂.isPot
  rw [zeros_mul Δ a, zeros_mul Δ b, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul] at this
  grw [lintegral_mono_ae (s.mono fun q m => ENNReal.ofReal_le_ofReal (x q m).1), this, ENNReal.ofReal_mul' b.nonneg, ← Δ.zeros_univ b, ← lintegral_const,
    ← lintegral_add_right _ measurable_const]
  refine mul_le_mul_right (lintegral_mono_ae (s'.mono fun q m => ?_)) _
  grw [(x q m).2, ENNReal.ofReal_add_le, ENNReal.ofReal_add pε.le pε.le, ← add_assoc, ← (e q m).2, ← le_iSup _ n]

theorem mean_add_mono (i : IsPot (V.space y) u) (a : V.HasMass {y} ψ m) (b : V.HasMass {y} ψ' m') (c : V.HasMass {y} χ n) (p : 0 ≤ k) (p' : 0 ≤ k')
    (l : ∀ q ∈ V.space y, ψ q + .ofReal k * χ q ≤ ψ' q + .ofReal k' * χ q) : ∫⁻ q, u q ∂Δ.zeros V y ψ + .ofReal k * ∫⁻ q, u q ∂Δ.zeros V y χ ≤
      ∫⁻ q, u q ∂Δ.zeros V y ψ' + .ofReal k' * ∫⁻ q, u q ∂Δ.zeros V y χ := by
  have := Δ.lintegral_zeros_mono (a.add (c.const_mul p)) (b.add (c.const_mul p')) l i
  rwa [zeros_add Δ a (c.const_mul p), zeros_add Δ b (c.const_mul p'), zeros_mul Δ c, zeros_mul Δ c, lintegral_add_measure, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure] at this

theorem le_mean (a : V.HasMass {y} ψ m) (l : ∀ᵐ q ∂Δ.zeros V y ψ, .ofReal k ≤ u q) : .ofReal k * .ofReal m ≤ ∫⁻ q, u q ∂Δ.zeros V y ψ := by
  simpa [Δ.zeros_univ a] using lintegral_mono_ae l

theorem mean_le (a : V.HasMass {y} ψ m) {M} (l : ∀ q ∈ V.space y, u q ≤ M) : ∫⁻ q, u q ∂Δ.zeros V y ψ ≤ M * .ofReal m := by
  simpa [Δ.zeros_univ a] using lintegral_mono_ae ((Δ.ae_zeros (u := ψ)).mono l)

theorem le_boundary (t : a.depthAt y ≠ 0) (i : Δ.Integrable V y u) {M} (f : M ≠ ∞) (l : ∀ q ∈ V.space y, .ofReal k ≤ u q ∧ u q ≤ M) :
    ENNReal.ofReal k ≤ Δ.boundary V y u := by
  have m {s : ℝ} := hasMass_cap Δ (V := V) (P := unit D) (s := s) t
  have := tendsto_lintegral_filter_of_dominated_convergence (l := 𝓝[>] 0) (F := cap Δ V (unit D) a) (f := 0) (cap Δ V (unit D) a 1)
    (.of_forall fun _ => (Δ.lowerSemicontinuous_greenAt _ _).measurable.min measurable_const)
    (mem_of_superset (Ioc_mem_nhdsGT one_pos) fun s m => ae_of_all _ fun _ => min_le_min_left _ (ENNReal.ofReal_le_ofReal m.2))
    (ne_top_of_le_ne_top (by finiteness) (le_add_self.trans ((lintegral_omega Δ t one_pos i).ge.trans (mean_le (m one_pos) fun q m => (l q m).2))))
    (ae_of_all _ fun _ => ((continuous_const.min ENNReal.continuous_ofReal).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
  refine ge_of_tendsto (by simpa using this.const_add (Δ.boundary V y u : ℝ≥0∞)) (eventually_nhdsWithin_of_forall fun s p => ?_)
  simpa [lintegral_omega Δ t p i] using le_mean (m p) (Δ.ae_zeros.mono fun q m => (l q m).1)

variable (A) in
def value (x z a : Point d) (p : Pt R) : ℝ≥0∞ := .ofReal (A (p.comap (ConfigurationRing.lift ![x, z, a])))

theorem value_comap {x z a : Point d} (x' z' a' : Point d') {φ : R →ᵣ R'} (p : Pt R') (h : ∀ b, φ (x b) = x' b ∧ φ (z b) = z' b ∧ φ (a b) = a' b := by simp) :
    value A x z a (p.comap φ) = value A x' z' a' p := by
  rw [value, Pt.comap_comap]
  refine congrArg (fun φ => ENNReal.ofReal (A (p.comap φ))) (ConfigurationRing.hom_ext (fun b => by simpa using (h (𝒪.ofConst F b)).1) ?_)
  simp [Fin.forall_fin_succ, h]

theorem value_eq (x z a : Point d) (p : Pt R) : value A x z a p = .ofReal (A (ConfigurationRing.lift ![x.map p.hom, z.map p.hom, a.map p.hom]).pt) :=
  (congrArg _ p.pt_hom.symm).trans (value_comap (φ := p.hom) (x.map p.hom) (z.map p.hom) (a.map p.hom) (.ground _))

namespace IsCurve
variable (C : IsCurve Δ r w ε N ℓ h h' A) (H : Sudden Δ r ε)
include C

theorem isPot (x z a : Point d) (K) : IsPot K (value A x z a) := C.pot.isPot.comap _ (mapsTo_univ ..)
theorem continuous (x z a : Point d) : Continuous (value A x z a) := ENNReal.continuous_ofReal.comp (C.pot.continuous.comp (Pt.continuous_comap _))

theorem le_value {x z a : Point d} {p} (t : a.depthAt p = 1) (l : .ofReal r ≤ Δ.GAt (unit D) z a p) :
    .ofReal (N * w * r) ≤ value A x z a p ∧ (.ofReal r ≤ Δ.GAt (unit D) x a p → .ofReal ((N + 1) * w * r) ≤ value A x z a p) := by
  simp only [value_eq, Δ.greenAt_eq_green_map, G_unit] at l ⊢
  exact (C.ge _ _ _ t l).imp ENNReal.ofReal_le_ofReal fun k l => ENNReal.ofReal_le_ofReal (k l)

omit C in
theorem _root_.QuaternionForms.Stepanov.ball_trans {x z a : Point d} {p s} (k : s ≤ Δ.GAt (unit D) x z p) (l : s ≤ Δ.GAt (unit D) z a p) : s ≤ Δ.GAt (unit D) x a p := by
  simp only [Δ.greenAt_eq_green_map, G_unit] at *; exact overlap_trans Δ k l

include H

omit C in
theorem _root_.QuaternionForms.Stepanov.Sudden.ae_tube (t : o.depthAt y = 1) (p : 0 < h') (n) : ∀ᵐ q ∂Δ.zeros V y (cap Δ V (bump ℓ n) o (r * (bump ℓ n).mass + ε + h')),
    q ∈ V.space y ∧ V.t q = 1 ∧ .ofReal r ≤ Ram.pot Δ V (unit D) o q ∧ Ram.pot Δ V (bump ℓ n) o q = .ofReal (r * (bump ℓ n).mass + ε + h') := by
  have := V.hasConst; have := H.pos; have := H.gap; have := (bump ℓ n).mass_nonneg
  filter_upwards [ae_cap Δ (by positivity : 0 < r * (bump ℓ n).mass + ε + h')] with q ⟨m, e⟩
  have l : .ofReal r < Ram.pot Δ V (unit D) o q := lt_of_not_ge fun l => by
    simp only [Δ.greenAt_eq_green_map, G_unit] at l e
    have := e.ge.trans ((H.G_eq (subset_of_le bump_le) ((depthAt_of_mem_space m).trans t) l).trans_le (mul_le_mul_right l _))
    rw [← ENNReal.ofReal_mul (by simp), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this; linarith
  exact ⟨m, depthAt_eq_one Δ ((depthAt_of_mem_space m).trans t) (lt_of_le_of_lt (by simpa using H.one) l), l.le, e⟩

set_option maxHeartbeats 500000 in
theorem bezout (V : Vars c d Unit) (W : Vars d d' Unit) (ta : a.depthAt y = 1) (tb : b.depthAt y = 1) (to' : o.depthAt y = 1)
    (bo : .ofReal r ≤ Δ.GAt (unit D) b o y) (oa : .ofReal r ≤ Δ.GAt (unit D) o a y) (pN : 0 ≤ N) (pw : 0 ≤ w) (ph : 0 < h') (hh : h' ≤ h)
    (gen : ∀ᶠ τ in 𝓝 1, ∫⁻ σ, value A (S.move τ b) (S.move σ o) a y ∂(bump ℓ 4).measure ≤ .ofReal ((bump ℓ 4).mass * ((N + 1) * w * r) + 2 * ε)) :
    let m := (bump ℓ 1).mass
    r * m ^ 2 * ((N + 1) * w * r + h) ≤ (r + ε + h) *
      (m ^ 2 * ((N + 1) * w * r) + (ε + h') / r * r * (bump ℓ 4).mass * w + 2 * ε * (m + (ε + h') / r) + m * (ε / r) * ((N + 1) * w * r + h)) := by
  have := V.hasConst; have pr := H.pos; have pε := H.gap; have ph' := ph.trans_le hh
  have p₁ := (bump ℓ 1).mass_nonneg; have p₄ := (bump ℓ 4).mass_nonneg
  have p₁₄ := sub_nonneg.2 (Profile.mass_mono (bump_mono (ℓ := ℓ) (show (1 : ℝ) ≤ 4 by norm_num)))
  have pc (n) : 0 < r * (bump ℓ n).mass + ε + h' := by have := (bump ℓ n).mass_nonneg; positivity
  have zo := to'.trans_ne one_ne_zero
  let U := value A (W.old (V.var ())) (W.var ()) (W.old (V.old a))
  let T (n x p) := ∫⁻ q, U q ∂Δ.zeros W p (cap Δ W (bump ℓ n) x (r * (bump ℓ n).mass + ε + h'))
  have deligne (n) (x : Point d) : IsPot {p | p.comap V.alg = y ∧ x.depthAt p = 1} (T n x) :=
    Δ.isPot_zeros ((x.anchored one_pos).mono (by simp)) ((isClosed_eq (by fun_prop) (by fun_prop)).and (isClosed_eq (by fun_prop) (by fun_prop)))
      ((Δ.hasMass_greenFunctionAt W one_pos (by simp +contextual)).min_const (pc n)) (C.isPot _ _ _ _)
  have low {p q} (m : p ∈ V.space y) (n : q ∈ W.space p) (l : .ofReal r ≤ Ram.pot Δ W (unit D) (V.old o) q) :=
    C.le_value (x := W.old (V.var ())) ((depthAt_of_mem_space n).trans ((depthAt_of_mem_space m).trans ta)) (ball_trans l (by rwa [GAt_extendedPoint Δ n, GAt_extendedPoint Δ m]))
  have high (q) : U q ≤ .ofReal ((N + 1) * w * r + h) := ENNReal.ofReal_le_ofReal (C.le _)
  have mR := hasMass_cap Δ (V := V) (P := unit D) zo pr
  have mT := hasMass_cap Δ (V := V) (P := bump ℓ 1) zo (pc 1)
  have tube := H.ae_tube (V := V) (ℓ := ℓ) to' ph 1
  have one {a s} (t : a.depthAt y = 1) (l : 1 ≤ s) : ∀ᵐ p ∂omega Δ V y a s, p.comap V.alg = y ∧ V.t p = 1 := by
    obtain ⟨p, g⟩ := exists_generic Δ V (t.trans_ne one_ne_zero) (one_pos.trans_le l)
    rw [← g.eq, orbit, ae_map_iff (continuous_mv g.mem).aemeasurable ((isClosed_eq (by fun_prop) (by fun_prop)).and (isClosed_eq (by fun_prop) (by fun_prop))).measurableSet]
    exact (ae_prob isCompact_inertia).mono fun σ m => ⟨(mv_mem g.mem).1, (g.move ⟨σ, m⟩).depth_one t l⟩
  have mX := hasMass_cap Δ (V := V) (P := unit D) (s := r + ε + h) (ta.trans_ne one_ne_zero) (by positivity)
  have e₁ := le_mean (Δ := Δ) (u := T 1 (V.var ())) (k := ((N + 1) * w * r + h) * (bump ℓ 1).mass) mX <| by
    filter_upwards [ae_cap Δ (by positivity : 0 < r + ε + h), one ta (by linarith [H.one] : 1 ≤ r + ε + h)] with p ⟨m, e⟩ ⟨_, t⟩
    have := V.isAnchored m
    rw [ENNReal.ofReal_mul' p₁]
    refine le_mean (hasMass_cap Δ (m.2 ()).ne' (pc 1)) ((H.ae_tube t ph 1).mono fun q ⟨n, tz, _, g⟩ => ?_)
    rw [Ram.pot, ← GAt_extendedPoint Δ n] at e
    simp only [Δ.greenAt_eq_green_map, G_unit] at e g
    have tx := (depthAt_of_mem_space n).trans t; have ty := (depthAt_of_mem_space n).trans ((depthAt_of_mem_space m).trans ta)
    have e : excess Δ r ε _ _ = .ofReal h := (congrArg (· - _) e).trans (by simp [← ENNReal.ofReal_sub _ (add_pos pr pε).le])
    obtain ⟨l, z, γ, x₁, k⟩ := H.tube tx ph g
    obtain ⟨γ', x₂⟩ := H.exists_overlapExcessRule ((W.old (V.var ())).map q.hom) ty
    obtain ⟨γ'', x₃⟩ := H.exists_overlapExcessRule ((W.var ()).map q.hom) ty
    have z' := e.trans_ne (ENNReal.ofReal_pos.2 ph').ne'
    obtain ⟨σ, k', c⟩ := C.zero γ'
    refine (ENNReal.ofReal_le_ofReal (c _ _ _ tx tz ty (H.ball z').le (overlap_trans Δ (H.ball z).le (H.ball z').le) (H.le_shift x₂ ph' e.ge (by linarith))
      (H.le_shift x₃ ph (excess_trans l ((ENNReal.ofReal_le_ofReal hh).trans e.ge)) ?_))).trans (value_eq ..).ge
    rw [H.mul tx x₁ x₂ x₃ z z', mul_assoc]; linarith [ℓ.mul γ (γ' * σ⁻¹)]
  have e₂ := mean_mono (Δ := Δ) (k' := r + ε + h) (deligne 1 (V.var ())) mX mR pr.le (by positivity) (one ta (by linarith [H.one])) (one to' H.one) fun q m => by
    rw [← GAt_extendedPoint Δ m] at oa
    simp only [cap, Δ.greenAt_eq_green_map, G_unit] at oa ⊢
    rw [min_overlap Δ oa, mul_min, mul_min, mul_comm (ENNReal.ofReal r) (.ofReal _)]; gcongr; linarith
  have e₃ := mean_mono (Δ := Δ) (deligne 1 (V.var ())) mR mT p₁ zero_le_one (one to' H.one) (tube.mono fun _ m => ⟨m.1.1, m.2.1⟩) fun q m => by
    simp only [cap, Δ.greenAt_eq_green_map, G_unit, ENNReal.ofReal_one, one_mul]
    refine le_min (H.le_G (subset_of_le bump_le) ((depthAt_of_mem_space m).trans (by simpa)) le_rfl) ?_
    grw [min_le_right, ← ENNReal.ofReal_mul p₁]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have e₄ := lintegral_mono_ae (f := fun p => T 1 (V.var ()) p + .ofReal ((bump ℓ 4).mass - (bump ℓ 1).mass) * .ofReal ((N + 1) * w * r))
    (g := fun p => T 4 (V.old o) p + .ofReal (ε / r) * .ofReal ((N + 1) * w * r + h)) <| tube.mono fun p ⟨m, t, l, g⟩ => by
    have := V.isAnchored m
    have zo := (depthAt_of_mem_space m).trans_ne zo
    have mR := hasMass_cap Δ (V := W) (P := unit D) zo pr
    have := mean_add_mono (Δ := Δ) (u := U) (C.isPot _ _ _ _) (hasMass_cap Δ (P := bump ℓ 1) (m.2 ()).ne' (pc 1)) (hasMass_cap Δ (P := bump ℓ 4) zo (pc 4)) mR p₁₄
      (div_pos pε pr).le fun q n => by
      rw [Ram.pot, ← GAt_extendedPoint Δ n, Δ.greenAt_eq_green_map] at g
      simpa only [cap, Δ.greenAt_eq_green_map, G_unit] using H.tube_le ((depthAt_of_mem_space n).trans ((depthAt_of_mem_space m).trans to')) ph g _
    refine le_trans (add_le_add le_rfl (mul_le_mul_right ?_ _)) (this.trans (add_le_add le_rfl (mul_le_mul_right (by simpa using mean_le mR fun q _ => high q) _)))
    simpa using le_mean mR ((ae_cap Δ pr).mono fun q n => (low m n.1 n.2.ge).2 (by rw [GAt_extendedPoint Δ n.1]; exact ball_trans l (by rwa [GAt_extendedPoint Δ m])))
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const, lintegral_const, lintegral_const, Δ.zeros_univ mT] at e₄
  have bounds (p) (m : p ∈ V.space y) :
      .ofReal (N * w * r * (bump ℓ 4).mass) ≤ T 4 (V.old o) p ∧ T 4 (V.old o) p ≤ .ofReal ((N + 1) * w * r + h) * .ofReal (bump ℓ 4).mass :=
    have := V.isAnchored m; have k := hasMass_cap Δ (V := W) (P := bump ℓ 4) ((depthAt_of_mem_space m).trans_ne zo) (pc 4)
    ⟨(ENNReal.ofReal_mul' p₄).trans_le (le_mean k ((H.ae_tube ((depthAt_of_mem_space m).trans to') ph 4).mono fun q n => (low m n.1 n.2.2.1).1)), mean_le k fun q _ => high q⟩
  have i : Δ.Integrable V y (T 4 (V.old o)) := ⟨(deligne 4 _).mono fun p m => ⟨m.1, (depthAt_of_mem_space m).trans to'⟩,
    (lintegral_mono_ae ((Δ.zeros_min_t (V := V) (y := y) one_pos ▸ Δ.ae_zeros).mono fun p m => (bounds p m).2)).trans_lt (lintegral_const_lt_top (by finiteness))⟩
  have e₅ : ∫⁻ p, T 4 (V.old o) p ∂Δ.zeros V y (cap Δ V (bump ℓ 1) o (r * (bump ℓ 1).mass + ε + h')) + .ofReal ((ε + h') / r) * Δ.boundary V y (T 4 (V.old o)) ≤
      (.ofReal (bump ℓ 1).mass + .ofReal ((ε + h') / r)) * ∫⁻ p, T 4 (V.old o) p ∂omega Δ V y o r := by
    rw [Δ.reciprocity i mT, lintegral_omega Δ zo pr i, add_right_comm, mul_comm, ← add_mul, mul_add, ← lintegral_const_mul' _ _ (by finiteness)]
    refine add_le_add le_rfl (lintegral_mono_ae (Δ.ae_zeros.mono fun p m => ?_))
    simp only [cap, Δ.greenAt_eq_green_map, G_unit]
    obtain l | l := le_total (Δ.overlap ((V.var ()).map p.hom) ((V.old o).map p.hom)) (.ofReal r)
    · simp [l, H.G_eq (subset_of_le bump_le) ((depthAt_of_mem_space m).trans to') l, add_mul]
    · rw [min_eq_right l, ← ENNReal.ofReal_add p₁ (by positivity), ← ENNReal.ofReal_mul' pr.le]; exact min_le_of_right_le (le_of_eq (by congr 1; field_simp; ring))
  have e₆ := H.lintegral_le (V := V) to' i.isPot bo (by simpa) le_rfl <| gen.mono fun τ => le_trans <| by
    have m := point_mem (V := V) (y := y) (a := S.move τ b) (by simp [tb])
    have := V.isAnchored m
    have zo := (depthAt_of_mem_space m).trans_ne zo
    refine (Δ.lintegral_zeros_mono (hasMass_cap Δ zo (pc 4)) (hasMass_pot_of_depthAt_ne_zero Δ zo) (fun _ _ => min_le_left ..) (C.isPot _ _ _ _)).trans ?_
    grw [Δ.zeros_greenFunctionAt W zo, lintegral_map_le _ (by simpa only [mv_point] using (continuous_mv (S := S) (point_mem (V := W) zo)).aemeasurable)]
    refine lintegral_mono fun σ => ?_
    rw [point_eq, value_comap (V.var ()) (V.old (S.move σ o)) (V.old a) _, point_eq, value_comap (S.move τ b) (S.move σ o) a y]
  grw [e₆, ← le_boundary zo i (by finiteness) bounds] at e₅
  generalize ∫⁻ p, T 1 (V.var ()) p ∂Δ.zeros V y (cap Δ V (bump ℓ 1) o _) = X at e₃ e₄
  have e₇ := (add_le_add e₄ le_rfl).trans ((add_right_comm ..).trans_le (add_le_add e₅ le_rfl))
  have e₈ := (mul_le_mul_right ((mul_le_mul_right e₁ _).trans e₂) _).trans ((mul_left_comm ..).trans_le (mul_le_mul_right e₃ _))
  obtain ⟨X, _, rfl⟩ : ∃ x ≥ 0, .ofReal x = X :=
    ⟨_, X.toReal_nonneg, ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by finiteness) (le_self_add.trans (le_self_add.trans e₇)))⟩
  simp (disch := positivity) only [mass_unit, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ENNReal.ofReal_le_ofReal_iff] at e₇ e₈
  dsimp only; linear_combination e₈ + (r + ε + h) * e₇

theorem inequality (pN : 0 ≤ N) (pw : 0 ≤ w) (ph : 0 < h') (hh : h' ≤ h) : let m := (bump ℓ 1).mass
    r * m ^ 2 * ((N + 1) * w * r + h) ≤ (r + ε + h) *
      (m ^ 2 * ((N + 1) * w * r) + (ε + h') / r * r * (bump ℓ 4).mass * w + 2 * ε * (m + (ε + h') / r) + m * (ε / r) * ((N + 1) * w * r + h)) := by
  have pr := H.pos; have pε := H.gap
  obtain ⟨E, _, e, x, z, y, tx, tz, ty, xy, zy, l⟩ := C.small
  rw [← depthAt_ground] at tx tz ty
  rw [← G_unit, ← greenFunctionAt_ground] at xy zy
  let V := Vars.tensor e
  obtain ⟨p, g⟩ := exists_generic Δ V (ty.trans_ne one_ne_zero) pr
  have m := g.mem; have := V.isAnchored m
  rw [← GAt_extendedPoint Δ m] at xy
  refine C.bezout H (y := p) (.tensor _) (.tensor _) ((depthAt_of_mem_space m).trans ty) ((depthAt_of_mem_space m).trans tx) (g.depth_one ty H.one)
    (ball_trans xy ((greenFunctionAt_comm ..).trans g.overlap_self).ge) g.overlap_self.ge pN pw ph hh ?_
  have t := ((C.continuous (V.var ()) (V.old z) (V.old y)).comp (continuous_mv (S := S) (point_mem (V := V) (tx.trans_ne one_ne_zero)))).tendsto 1
  have e (x) : value A (V.var ()) (V.old z) (V.old y) (V.point (.ground E) x) = value A x z y (.ground E) := by rw [point_eq]; exact value_comap x z y _
  simp only [comp_def, mv_point, e, S.move_one] at t
  filter_upwards [t.eventually_le_const (u := .ofReal ((N + 1) * w * r + 2 * ε)) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (l.trans_lt (by linarith))),
    Scaled.Discrete.isOpen.mem_nhds (one_mem (inertia D))] with τ l k
  have i := C.isPot (V.old (S.move τ x)) (V.var ()) (V.old y) (V.space (.ground E))
  have := H.lintegral_le_of_le ty i zy (by simpa using tz) le_rfl (C.continuous _ _ _)
  have e (σ) : value A (V.old (S.move τ x)) (V.var ()) (V.old y) (mv S V σ p) = value A (S.move τ (V.old x)) (S.move σ (V.var ())) (V.old y) p := value_comap _ _ _ p
  obtain ⟨Q, q⟩ := exists_add_of_le (bump_le (ℓ := ℓ) (n := 4))
  rw [point_eq, value_comap (S.move τ x) z y _, ← g.eq, lintegral_orbit m i, ← measure_unit, q, Profile.measure_add, lintegral_add_measure] at this
  simp only [e] at this
  have low := lintegral_mono_ae <| Q.ae_pos.mono fun σ n => (C.le_value (x := S.move τ (V.old x)) (z := S.move σ (V.var ())) ((depthAt_of_mem_space m).trans ty)
    (by simpa [Δ.greenAt_eq_green_map, overlap_move_left Δ (subset_of_le (le_add_self.trans q.ge) (Q.mem_tsupport n))] using g.overlap_self.ge)).2
    (by simpa [Δ.greenAt_eq_green_map, overlap_move_left Δ k] using xy)
  grw [l, ← low, lintegral_const, Q.measure_univ, ← ENNReal.ofReal_mul' Q.mass_nonneg] at this
  refine (ENNReal.le_sub_of_add_le_right (by simp) this).trans_eq ?_
  rw [← ENNReal.ofReal_sub _ (mul_nonneg (by positivity) Q.mass_nonneg), eq_sub_of_add_eq' (by simpa using congr(($q).mass).symm : _ + Q.mass = 1)]
  congr 1; ring

end IsCurve

theorem Params.not_sudden {θ : D} {ϱ b ν : ℝ} (p : Params (expo θ) ϱ b ν ℓ) (c : ∀ σ ∈ inertia D, Commute θ σ) : ¬Sudden Δ r (b ^ 4 * ν / 4 * ν ^ 2 / 100) := fun H => by
  obtain ⟨pb, b1, N1⟩ := p.bounds
  have pr := H.pos; have r1 := H.one; have pν := p.pos; have pϱ := one_pos.trans_le p.one
  obtain ⟨A, C⟩ := exists_curve H.toWhole c p H.gap
  have k := C.inequality H (by simp) (by positivity) (by positivity) (mul_le_of_le_one_left (by positivity) (by linarith))
  have m₁ := mass_le_one (bump_le (ℓ := ℓ) (n := 1)); have m₄ := mass_le_one (bump_le (ℓ := ℓ) (n := 4)); have p₄ := (bump ℓ 4).mass_nonneg
  have small : b * (bump ℓ 4).mass * ((1 + 10 * b) * ϱ * ν) ≤ 0.011 * (bump ℓ 1).mass ^ 2 := by
    grw [bump_mono (show (4 : ℝ) ≤ 17 by norm_num), p.high, ← p.low, show 1 + 10 * b ≤ 1.1 by linarith]; linear_combination 1.1 * ν ^ 2 * p.small
  have pw : 0 < (1 + 10 * b) * ϱ * ν := by positivity
  have ph : 0 < b ^ 4 * ν / 4 := by positivity
  have h1 : b ^ 4 * ν / 4 ≤ 1 / 4 := by grw [b1, p.low.trans m₁]; norm_num
  have ε1 : b ^ 4 * ν / 4 * ν ^ 2 / 100 ≤ b ^ 4 * ν / 4 * (bump ℓ 1).mass ^ 2 / 100 := by gcongr; exact p.low
  have pε := H.gap; have pm := pν.trans_le p.low; have deg := p.degree
  clear C H p
  generalize b ^ 4 * ν / 4 = h, (1 + 10 * b) * ϱ * ν = w, (bump ℓ 1).mass = m, (bump ℓ 4).mass = n, expo θ = N at *
  generalize h * ν ^ 2 / 100 = ε at *
  have ε2 : ε ≤ h / 100 := by grw [ε1, m₁]; simp
  have x₁ : n * w ≤ 1 := by nlinarith
  have x₂ : (ε + b * h) / r ≤ 1 := (div_le_one pr).2 (by nlinarith)
  have x₃ : m * (ε / r) * ((N + 1) * w * r + h) ≤ ε := by grw [m₁, deg, show h ≤ r / 4 by linarith]; exact le_of_eq (by field_simp; norm_num)
  have k := k.trans (mul_le_mul_of_nonneg_left (c := m ^ 2 * ((N + 1) * w * r + h / 10)) (by
    rw [div_mul_cancel₀ _ pr.ne']; linear_combination ε * x₁ + 2 * ε * (x₂ + m₁) + x₃ + h * small + 6 * ε1 + 0.029 * m ^ 2 * ph) (by positivity))
  have x₄ : r + ε + h ≤ 2.325 * r := by linarith
  have : 0 < m ^ 2 * r * h := by positivity
  exact this.not_ge (by linear_combination 100 * (k + m ^ 2 * (r * (ε + h) * deg + 3 / 4 * r * ε2 + h / 10 * x₄)))

end QuaternionForms.Stepanov

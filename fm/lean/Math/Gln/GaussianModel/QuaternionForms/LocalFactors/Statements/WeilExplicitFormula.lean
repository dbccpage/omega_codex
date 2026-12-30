import Gln.GaussianModel.QuaternionForms.LocalFactors.Statements.LocalTheorems
import Gln.GaussianModel.QuaternionForms.Complements.Places.ExplicitFormula

noncomputable section
namespace QuaternionForms.Stated
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Cone Translations
open GaussianFoundations (Flow)
open GaussianFoundations.Statement (factorAt)
open GaussianFoundations.Zeros (URep Spectrum Irr tilde)
variable {K L G X : Type} [CField K] [CField L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {α : Translations K Flow.line}
  {β : Translations L (Flow.line × G)} {i : K →ₒ L} {Z : Flow} {κ : Measure Z} [MeasurableSpace X] {μ : Measure X} {F : X → ℂ} {φ : ℝ → ℝ}

def law (μ : Measure X) (F : X → ℂ) : Measure ℂ := (μ.map F).restrict {0}ᶜ

theorem integrable_law (m : Measurable F) : Integrable id (law μ F) ↔ Integrable F μ :=
  (integrableOn_iff_integrable_of_support_subset fun _ => id).trans (integrable_map_measure aestronglyMeasurable_id m.aemeasurable)

theorem integral_law (m : Measurable F) : ∫ z, z ∂law μ F = ∫ x, F x ∂μ :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (by simp)).trans (integral_map m.aemeasurable aestronglyMeasurable_id)

instance instBorelSpaceUnitsQuaternionReal : BorelSpace (Quaternion ℝ)ˣ := ⟨borel_comap.symm.trans (congrArg _ Units.isEmbedding_val₀.eq_induced.symm)⟩

theorem map_real {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {Y : Shape D} (l : Scaled.Line D) (bot : Y.H = ⊥) (w : D ≃ₜ* WeilReal)
    (u : ∀ σ, (w σ).1.1 = Y.u σ) : (Y.measure 1 1).map w = WeilReal.measure := by
  let e := w.toHomeomorph.toMeasurableEquiv
  have p : WeilReal.pos = pos ∘ e.symm := funext (w.surjective.forall.2 fun σ => .trans (by simp [WeilReal.pos, u]; ring) (congrArg pos (e.symm_apply_apply σ).symm))
  obtain ⟨_, k⟩ := Classical.epsilon_spec (p := fun μ : Measure WeilReal => μ.IsHaarMeasure ∧ μ.map WeilReal.pos = volume)
    ⟨(haar D).map e, w.isHaarMeasure_map _, by rw [p, ← Measure.map_map measurable_pos e.symm.measurable, e.map_symm_map, l.map_pos]⟩
  rw [WeilReal.measure]
  generalize Classical.epsilon (α := Measure WeilReal) _ = μ at *
  have : (μ.map e.symm).IsHaarMeasure := w.symm.isHaarMeasure_map μ
  have same := (μ.map e.symm).isMulLeftInvariant_eq_smul (haar D)
  generalize (μ.map e.symm).haarScalarFactor (haar D) = c at same
  rw [p, ← Measure.map_map measurable_pos e.symm.measurable, same, ← l.map_pos] at k
  obtain rfl : c = 1 := by
    have := congr($k (Icc 0 1))
    rw [Measure.map_apply measurable_pos measurableSet_Icc, Measure.smul_apply, ← Measure.map_apply measurable_pos measurableSet_Icc, l.map_pos] at this
    simpa using this
  rw [← e.map_map_symm (ν := μ), same, one_smul]
  ext s m
  rw [show (Y.measure 1 1).map w s = _ from e.map_apply s, Shape.measure, withDensity_apply _ m, withDensity_apply _ (e.measurable m), e.restrict_map, lintegral_map_equiv]
  refine lintegral_congr fun σ => ?_
  rw [show (e σ).1.1 = _ from u σ]
  rw [Shape.density, bot, newton_bot, one_mul, ← u, show 1 - (w σ).1.1⁻¹ = ((w σ).1.1 - 1) * (w σ).1.1⁻¹ by simp [sub_mul], enorm_mul, enorm_inv (by simp), enorm_sub_rev,
    mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.inv_div (by simp) (by simp)]

theorem pos_eq_deg {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {Y : Shape D} {p : Nat.Primes} {w : WeilGroup p × S3} {σ}
    (u : WeilGroup.weilToQuaternion w = Y.u σ) : pos σ = WeilGroup.deg w.1 * Real.log p := by
  have := congrArg (Real.log ‖·‖) u
  simp [WeilGroup.weilToQuaternion, norm_smul, Real.log_rpow (x := p) (mod_cast p.2.pos)] at this; linarith

open GaussianFoundations.Zeros GaussianFoundations.Zeros.Zeta GaussianFoundations.Zeros.LFun GaussianFoundations.Motives.Conductors in
theorem exists_terms {S : Spectrum Z} (h : IsCrossing κ S) {σ : URep Z} {ι : Type} [Fintype ι] {χ : ι → Z → ℂ} (irr : ∀ i, χ i ∈ Irr Z) (sum : σ.char = ∑ i, χ i) {r : ℕ}
    (hr : ∫ g, σ.char g ∂GaussianFoundations.Zeros.haar Z = r) : ∃ (a : _) (n : ℝ → ℕ), IsTerms κ σ a ∧ Formula a σ.dim r (n ·) ∧ ∀ t, n t = ∑ i, S.m (χ i) (-t) := by
  classical
  obtain ⟨a, ma, le, e⟩ := h.full.exists_local σ.continuous_char.measurable σ.norm_char_le
  have (i : ι) := Irr.continuous (irr i)
  obtain ⟨⟨𝓔, cr, G⟩, int⟩ := id h
  choose n hn using int
  refine (fun F => ⟨a, fun t => ∑ i, n (χ i) (-t), ⟨ma, le, fun {s} m p fin => ?_, r, _, hr, F⟩, F, by simp [hn]⟩)
    (Obeys.formula ⟨ma, le, ?_, fun {φ} d c p => ?_⟩ : Formula a σ.dim r fun t => (∑ i, n (χ i) (-t) : ℕ))
  rotate_right
  · have P : MeasurePreserving Z.pos _ _ := ⟨Z.measurable_pos, map_restrict h.full m p⟩
    have := isFiniteMeasure_restrict.2 fin
    have : IsFiniteMeasure (κ.restrict (Z.pos ⁻¹' s)) := ⟨(P.measure_preimage nullMeasurableSet_univ).trans_lt (measure_lt_top ..)⟩
    rw [integral_sub (.of_bound (by fun_prop) _ (.of_forall σ.norm_char_le)) 
      (.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) _ (.of_forall fun _ => le _)), sub_eq_zero,
      ← integral_map (by fun_prop) ma.aestronglyMeasurable, P.map_eq, ← integral_indicator m, ← integral_indicator (Z.measurable_pos m)]
    simpa [indicator_apply, apply_ite] using e (s.indicator fun _ => 1) (measurable_const.indicator m) ((integrableOn_const fin).integrable_indicator m)
      (support_indicator_subset.trans p)
  · simpa [← hn, Finset.sum_div] using summable_sum (s := .univ) fun i _ => (S.summable (χ i)).comp_injective neg_injective
  rw [← e φ d.continuous.measurable (integrable_right primeMeasure_lt_top d.continuous c p) ((subset_tsupport _).trans p), ← hr]
  convert hasSum_sum (s := .univ) fun i _ => explicit_irr cr G (irr i) d c p using 1
  · simp [hn, Finset.sum_mul]
  simp only [sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun i _ => integrable_haar (by fun_prop), Finset.sum_mul, integral_finsetSum _ fun i _ => ?_]
  exact integrable_crosses cr (by have := d.continuous; fun_prop) ((hasCompactSupport_comp_pos c).comp_left Complex.ofReal_zero).mul_right
    fun z m => p (tsupport_pos φ (tsupport_comp_subset Complex.ofReal_zero _ (tsupport_mul_subset_left m)))

open Complex GaussianFoundations.Zeros GaussianFoundations.Zeros.LFun in
theorem hasSum_zeros {S : Spectrum Z} {ρ : URep Z} {ι : Type} [Fintype ι] {χ : ι → Z → ℂ} {a gamma} {r : ℕ} {n : ℝ → ℕ} (t : IsTerms κ ρ a) (F : Formula a ρ.dim r (n ·))
    (hn : ∀ t, n t = ∑ i, S.m (χ i) (-t)) (arch : Arch a gamma) {Ξ : ℂ → ℂ} (d : Differentiable ℂ Ξ)
    (e : ∀ s : ℂ, 1 < s.re → ∃ P, HasProd (fun p : Nat.Primes => factorAt a p s) P ∧ Ξ s = (s * (s - 1)) ^ r * (gamma s * P))
    (smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (compact : HasCompactSupport φ) :
    HasSum (fun s => analyticOrderNatAt Ξ s * ∫ ξ, φ ξ * exp (s * ξ)) (∑ i, ∑' t, S.m (χ i) (-t) * tilde φ t) := by
  have c := GaussianFoundations.Motives.Conductors.completes_product F
  obtain ⟨⟨B, A, f⟩, B', A', g⟩ := And.intro c.eq arch.eq
  obtain rfl : Ξ = fun s => exp ((B' - B) * s + (A' - A)) * product (n ·) (up s) :=
    (analyticOnNhd_univ_iff_differentiable.2 d).eq_of_eventuallyEq (z₀ := 2) (analyticOnNhd_univ_iff_differentiable.2 (.fun_mul (by fun_prop) c.entire)) <|
      (continuous_re.continuousAt.eventually_const_lt (u := 1) (by simp)).mono fun s l => by
        obtain ⟨P, p, e⟩ := e s l
        dsimp only
        rw [e, p.unique (hasSum_loc t.bound l).cexp, show product _ (up s) = _ from f s l, g s (by linarith)]
        simp only [mul_assoc (_ ^ r), mul_left_comm _ (_ ^ r), ← exp_add, GaussianFoundations.Motives.Conductors.logLocalFactorProduct]; congr 2; ring
  have order (s) : analyticOrderAt (fun s => exp ((B' - B) * s + (A' - A)) * product (n ·) (up s)) s =
      analyticOrderAt (product (n ·)) (up s) :=
    (analyticOrderAt_mul (f := fun s => exp ((B' - B) * s + (A' - A))) (by fun_prop) (c.entire.analyticAt s)).trans (by
      rw [(analyticOrderAt_eq_zero (f := fun s => exp ((B' - B) * s + (A' - A)))).2 (.inr (exp_ne_zero _)), zero_add]
      exact analyticOrderAt_comp_of_deriv_ne_zero (g := up) (z₀ := s) (f := product (n ·)) (by unfold up; fun_prop) (by unfold up; simp))
  refine (Injective.hasSum_iff (g := fun t : ℝ => 1 / 2 + t * I) (fun _ _ => by simp) fun s no => ?_).1
    ((hasSum_sum fun i _ => (Text.Places.summable_zeros S (χ i) smooth compact).hasSum).congr_fun fun t => ?_)
  · rw [analyticOrderNatAt, order, analyticOrderAt_eq_zero.2 (.inr ?_)]; simp
    rw [Sparse.product_eq_exp F.sparse fun e => no ⟨s.im, by simp [up] at e; simp [Complex.ext_iff]; linarith⟩]; exact exp_ne_zero _
  rw [comp_apply, analyticOrderNatAt, order, show up _ = t by simp [up, Complex.ext_iff], F.sparse.order_product, ENat.toNat_natCast, ← ofReal_natCast, hn]; simp [tilde, Finset.sum_mul]

theorem exists_reps (x : β.Extends α i (.fst _ G)) {ι j n} (T : Fin n → TestFunctionTerm (G := G) ι j) : ∃ (Z : Flow) (q : _ →ₜ* Z) (_ : Level α β i q), IsOpenMap q ∧ ∀ k, ∃ ρ : URep Z,
    (∀ σ, ρ.char (q σ) = ((T k).π σ.2).trace ℂ _) ∧ ∫ g, ρ.char g ∂GaussianFoundations.Zeros.haar Z = Module.finrank ℂ (T k).π.invariants := by
  borelize G
  choose d m H _ _ _ _ _ f r _ eq using fun k => (T k).unitary.exists_matrices
  let p := MonoidHom.pi fun k => (f k).1
  have c : Continuous p := continuous_pi (f · |>.2)
  have : CompactSpace p.range := isCompact_iff_compactSpace.1 (isCompact_range c)
  have : TopologicalSpace.MetrizableSpace p.range := IsEmbedding.subtypeVal.metrizableSpace
  let Z := Flow.prod p.range
  let q : Flow.line × G →ₜ* Z := .prodMap (.id _) ⟨p.rangeRestrict, c.subtype_mk _⟩
  refine ⟨Z, q, (x.exists_fixed q (surjective_id.prodMap p.rangeRestrict_surjective) fun _ => rfl).choose, IsOpenMap.id.prodMap
    (MonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := p.rangeRestrict) (.of_surjective_continuous p.rangeRestrict_surjective (c.subtype_mk _))).isOpenMap, fun k => ?_⟩
  let π := (r k).comp (.comp ⟨(Pi.evalMonoidHom H k).comp p.range.subtype, (continuous_apply k).comp continuous_subtype_val⟩ (Flow.snd p.range))
  let ρ : URep Z := ⟨Fin (d k), (Submonoid.subtype _).comp π.1, continuous_subtype_val.comp π.2, fun z => congrArg Subtype.val (map_inv π z),
    fun _ => congrArg Subtype.val (map_one (r k))⟩
  have tr (σ) : ρ.char (q σ) = ((T k).π σ.2).trace ℂ _ := (congrArg Matrix.trace (eq k σ.2)).trans
    ((Matrix.trace_toLin'_eq _).symm.trans (LinearMap.trace_map ((m k).trans Matrix.toLinAlgEquiv') _))
  have : IsProbabilityMeasure (Measure.haarMeasure (G := G) ⊤) := ⟨Measure.haarMeasure_self⟩
  have P := ((q.1.comp (.inr _ G)).codRestrict Z.ker fun _ => rfl).measurePreserving (μ := .haarMeasure ⊤) (ν := GaussianFoundations.Zeros.haar Z)
    ((q.2.comp (.prodMk_right 1)).subtype_mk _) (fun z => (p.rangeRestrict_surjective z.1.2).imp fun _ e => Subtype.ext (Prod.ext z.2.symm e)) (by simp)
  refine ⟨ρ, tr, ?_⟩
  rw [← (T k).unitary.integral_trace (.haarMeasure ⊤), ← P.map_eq, integral_map P.aemeasurable (by fun_prop)]
  exact congrArg _ (funext fun g => tr (1, g))

variable [α.Integral]

set_option maxHeartbeats 600000 in
theorem explicit (x : β.Extends α i (.fst _ G)) {o : Spot → α.Place} (h : ∀ v, (o v).IsOver v) {C : ∀ v, (o v).Completion} {T : ∀ v, Largest (C v)}
    (f : ∀ v, Embedding β i (T v)) (w₀ : (T none).M.G ≃ₜ* WeilReal) (im : (T none).Y.image (inertia _) = Spin.pin) (u₀ : ∀ σ, (w₀ σ).1.1 = (T none).Y.u σ)
    (w : ∀ p : Nat.Primes, (T p).M.G ≃ₜ* WeilGroup p × S3) (rot : ∀ p σ, (w p σ).2 = (T p).Y.rot σ) (u : ∀ p σ, WeilGroup.weilToQuaternion (w p σ) = (T p).Y.u σ)
    (weil : ∀ p : Nat.Primes, (ENNReal.ofReal (Real.log p) • (T p).disc.crossing).map (w p) = WeilGroup.measure p) :
    Explicit (.comp ⟨(f none).ι, (f none).continuous x⟩ (w₀.symm : _ →ₜ* _)) fun p => .comp ⟨(f p).ι, (f p).continuous x⟩ ((w p).symm : _ →ₜ* _) := fun n t φ eq one => by
  obtain ⟨Z, q, l, opens, reps⟩ := exists_reps x t
  choose ρ char dim using reps
  obtain ⟨κ, A⟩ := Integral.out l.X
  obtain ⟨Sp, cr⟩ := A.crossing
  have m (v : Spot) := (T v).localisation l.X
  have S := A.splits (fun v => (m v).above.isOver.2 (h v)) fun v => (m v).B
  choose I _ χ irr sum using fun k => (ρ k).char_eq_sum
  let e := (Fintype.equivFin (Σ k, I k)).symm
  let F : Text.Places.Test Z := ⟨_, fun a => (t (e a).1).c, fun a => (t (e a).1).φ, fun a => (χ _ (e a).2).char, fun _ => (t _).smooth, fun _ => (t _).compact,
    fun _ => ⟨_, irr .., rfl⟩⟩
  have all (g : (Σ k, I k) → ℂ) := (e.sum_comp g).trans (Fintype.sum_sigma g)
  have val (z) : F.f z = ∑ k, (t k).φ (Z.pos z) * ((t k).c * (ρ k).char z) :=
    (all fun a => (t a.1).φ (Z.pos z) * ((t a.1).c * (χ _ a.2).char z)).trans (by simp [sum, Finset.mul_sum])
  obtain rfl : φ = F.f ∘ q := funext fun σ => by
    have := eq_of_apply α (σ := lineHom Z (q σ)) (τ := σ.1) fun a => i.injective (by simpa [← l.base, l.equivariant, l.X.out.apply_map] using x.apply_map σ a)
    exact (eq σ).trans (.trans (by simp only [char, show Z.pos (q σ) = _ from congrArg Flow.line.pos this]) (val (q σ)).symm)
  rw [notMem_tsupport_iff_eventuallyEq] at one
  replace one : F.f =ᶠ[𝓝 1] 0 := map_one q ▸ opens.nhds_le 1 one
  obtain ⟨int, formula⟩ := Text.Places.explicit cr F (notMem_tsupport_iff_eventuallyEq.2 one)
  have conj (g z) : F.f (g * z * g⁻¹) = F.f z := by simp [val, URep.char_comm _ (g * z)]
  have meas := F.continuous.measurable
  have meas' (v) : Measurable (F.f ∘ q ∘ (f v).ι) := (F.continuous.comp (q.continuous.comp ((f v).continuous x))).measurable
  have split : law κ F.f = .sum fun v : Spot => law (ENNReal.ofReal v.vol • (T v).disc.crossing) (F.f ∘ q ∘ (f v).ι) := by
    have := S.sigmaFinite
    rw [law, S.sum, Measure.map_sum meas.aemeasurable, Measure.restrict_sum_of_countable]
    congr 1; ext v s k
    obtain ⟨g, -, e⟩ := (f v).level l (m v)
    have k' := k.inter (MeasurableSet.singleton 0).compl
    rw [conjMean, Measure.map_map meas (by fun_prop), show F.f ∘ _ = F.f ∘ Prod.snd from funext fun _ => conj .., ← Measure.map_map meas measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, law, Measure.restrict_apply k, Measure.restrict_apply k, Measure.map_apply meas k', Measure.map_apply (meas' v) k',
      Place.Completion.measure, Measure.smul_apply, Measure.smul_apply, Measure.map_apply measurable_subtype_coe (meas k'), (m v).crossing (T v).disc,
      Measure.restrict_eq_self _ (s := Subtype.val ⁻¹' (F.f ⁻¹' (s ∩ {0}ᶜ))) (t := {(1 : (m v).o.D)}ᶜ) (by rintro _ a rfl; exact a.2 one.self_of_nhds),
      Measure.map_apply (m v).r.continuous.measurable (measurable_subtype_coe (meas k'))]
    congr 2; ext; simp [e, conj]
  rw [← integrable_law meas, split] at int
  have total := hasSum_integral_measure int
  replace int (v : Spot) := (integrable_law (μ := ENNReal.ofReal v.vol • (T v).disc.crossing) (meas' v)).1 
    (int.mono_measure (Measure.le_sum (fun v : Spot => law (ENNReal.ofReal v.vol • (T v).disc.crossing) (F.f ∘ q ∘ (f v).ι)) v))
  simp only [← split, id, integral_law meas, integral_law (meas' _), formula] at total
  have push (v) {W : Type} [Group W] [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] (w : (T v).M.G ≃ₜ* W) {ν}
      (e : (ENNReal.ofReal v.vol • (T v).disc.crossing).map w = ν) : Integrable (fun a => F.f (q ((f v).ι (w.symm a)))) ν ∧
        ∫ a, F.f (q ((f v).ι (w.symm a))) ∂ν = ∫ σ, (F.f ∘ q ∘ (f v).ι) σ ∂ENNReal.ofReal v.vol • (T v).disc.crossing := by
    have : MeasurableEmbedding w := w.toHomeomorph.measurableEmbedding
    simpa only [← e, this.integrable_map_iff, this.integral_map, comp_def, w.symm_apply_apply, and_true] using int v
  have real := push none w₀ (ν := WeilReal.measure) (by
    simpa [Spot.vol, (T none).obeys.crossing_eq ((T _).line (h _)) ((T _).ne_top (h _))] using map_real ((T _).line (h _)) (T _).bot w₀ u₀)
  have eq (k) (v : Spot) {W : Type} [Group W] [TopologicalSpace W] (w : (T v).M.G ≃ₜ* W) (σ) : (ρ k).char ((m v).r σ) = ((t k).π ((f v).ι (w.symm (w σ))).2).trace ℂ _ := by
    obtain ⟨g, -, e⟩ := (f v).level l (m v)
    simp only [w.symm_apply_apply, ← char, e, (ρ k).char_comm _ g⁻¹, inv_mul_cancel_left]
  refine ⟨real.1, fun p => (push p (w p) (weil p)).1, fun k => ∑ a, ∑' s, Sp.m (χ k a).char (-s) * tilde (t k).φ s, fun k => ?_, ?_⟩
  · obtain ⟨c, _, terms, F, count⟩ := exists_terms cr (fun _ => ⟨_, irr .., rfl⟩) (sum k) (dim k)
    obtain ⟨d, gamma, M, a, b, prod⟩ := (t k).completed
    exact hasSum_zeros terms F count (Factors.arch_real terms S A.full (T none).bot ((m none).local (h _) (T _).obeys) u₀ im a (eq k none w₀))
      d (fun s z => (prod s z).imp fun _ => And.imp_left (·.congr_fun fun p => (Factors.factor_prime terms S A.full (T p).bot ((m p).local (h _) (T _).obeys)
        (w p) (rot p) (pos_eq_deg <| u p ·) (b p) (eq k p (w p)) (by linarith)).symm)) (t k).smooth (t k).compact
  convert ((Option.some_injective _).hasSum_iff (by rintro (_ | _) <;> simp)).2 (total.update none 0) using 1
  · exact funext fun p => (push p (w p) (weil p)).2.trans (by simp)
  have poles : F.poles = _ := all fun a => (∫ ξ, (t a.1).φ ξ * (1 + Real.exp ξ) : ℝ) * ((t a.1).c * ∫ g : Z.ker, (χ a.1 a.2).char g ∂GaussianFoundations.Zeros.haar Z)
  have zeros : ∑ i, F.c i * ∑' s : ℝ, Sp.m (F.χ i) (-s) * tilde (F.φ i) s = _ := all fun a => (t a.1).c * ∑' s : ℝ, Sp.m (χ a.1 a.2).char (-s) * tilde (t a.1).φ s
  have mean (k) : ∑ a, ∫ g : Z.ker, (χ k a).char g ∂GaussianFoundations.Zeros.haar Z = Module.finrank ℂ (t k).π.invariants :=
    (integral_finsetSum _ fun i _ => GaussianFoundations.Zeros.integrable_haar (by fun_prop)).symm.trans (by simpa only [sum, Finset.sum_apply] using dim k)
  simp only [zero_sub, neg_add_eq_sub, poles, zeros, ← Finset.mul_sum, mean, ← real.2]
  refine sub_left_inj.2 ((Finset.sum_congr rfl fun k _ => ?_).trans (Finset.sum_sub_distrib ..))
  ring

theorem exists_explicit (H : α.Hypothesis) (spin : ∀ p : Nat.Primes, α.HasSpin p) [AlgClosed L] (x : β.Extends α i (.fst _ G)) :
    ∃ ι j, α.Decomposes β i ι j ∧ Injective ι ∧ (∀ p, Injective (j p)) ∧ Explicit ι j := by
  obtain ⟨κ, A⟩ := α.arithmetic
  choose o h using A.exists_place
  have C (v : Spot) := (A.nonempty_completion (o v)).some
  obtain ⟨T₀, w₀, im, u₀⟩ := exists_largest_infinity (C none) H.infinity (h none)
  obtain ⟨T, rfl⟩ : ∃ T : ∀ v, Largest (C v), T none = T₀ := ⟨Option.rec T₀ fun p => (H.largest _ (h p)).some, rfl⟩
  obtain ⟨E, numbers : E.IsNumbers⟩ := H.numbers
  choose w _ rot u _ weil using fun p : Nat.Primes => numbers.exists_product (T p) ((T p).localisation E) (h p)
  have f (v : Spot) := (x.nonempty_embedding (T v)).some
  let ι (v : Spot) : (T v).M.G →ₜ* _ := ⟨(f v).ι, (f v).continuous x⟩
  have map (v : Spot) {W : Type} [Group W] [TopologicalSpace W] (w : (T v).M.G ≃ₜ* W) (u) (e : ∀ σ, u (w σ) = (T v).Y.u σ) :
      α.IsLocalMap β i v.periods u ((ι v).comp w.symm) :=
    ⟨_, C v, _, w, (f v).e, h v, (T v).top, ⟨_, _, (T v).obeys, (T v).bot, e⟩, (f v).base, fun σ a =>
      ((f v).equivariant σ a).trans (congrArg (fun σ => (f v).e (β ((f v).ι σ) a)) (w.symm_apply_apply σ).symm)⟩
  have stab (v : Spot) {W : Type} [Group W] [TopologicalSpace W] (w : (T v).M.G ≃ₜ* W) (g) :
      range (g * (ι v).comp (w.symm : W →ₜ* _) · * g⁻¹) = β.periods (β.shift g ((f v).place x)) :=
    (w.symm.surjective.range_comp (g * (f v).ι · * g⁻¹)).trans ((f v).periods_shift x g).symm
  refine ⟨_, _, ⟨map none w₀ _ u₀, fun p => map p (w p) _ (u p), fun D => ?_, fun {V} _ _ _ π un => ?_⟩,
    (H.injective (f none) (h _) H.infinity).comp w₀.symm.injective, fun p => (H.injective (f p) (h _) (spin p)).comp (w p).symm.injective,
    explicit x h f w₀ im u₀ w rot u weil⟩
  · simp only [stab, SetLike.coe_set_eq]
    refine Iff.trans ?_ (exists_congr fun g => Option.exists (p := fun v => β.periods (β.shift g ((f v).place x)) = D))
    refine ⟨fun ⟨n, E, _, z, e⟩ => ?_, fun ⟨g, v, e⟩ => ⟨fun z => ?_, _, _, _, e⟩⟩
    · have := A.closed
      obtain ⟨o', k⟩ := A.curve.some.exists_place (x.periods_restrict (e ▸ n))
      obtain ⟨v, a⟩ := o'.exists_spot
      obtain ⟨t, rfl⟩ := A.conjugate (h v) a
      obtain ⟨g, c⟩ := x.exists_conj ((f v).restrict_place x) ((congrArg Special.finite k.symm).trans (Special.finite_map ..))
      exact ⟨g, v, c.symm.trans e⟩
    obtain ⟨σ, p⟩ := Scaled.exists_pos (D := (T v).M.G)
    have : (f v).ι σ = 1 := by simpa [e, z] using ((f v).periods_shift x g).ge ⟨σ, rfl⟩
    rw [← (T v).M.π.pos_map, ← Cocompact.pos_coe, ← (f v).fst, this] at p; simp at p
  have pull {W : Type} [Group W] [TopologicalSpace W] (j : W →ₜ* Flow.line × G) : IsUnitaryRep (π.comp ((MonoidHom.snd _ _).comp j.1)) :=
    ⟨fun _ => un.norm _, fun y => (un.continuous y).comp j.2.snd⟩
  have deg (p : Nat.Primes) (σ) := pos_eq_deg (u p σ)
  refine ⟨?_, fun gamma M ⟨a, b⟩ => ?_⟩
  · choose θ e using fun p : Nat.Primes => (Spot.cyclic ((T p).holds (eventually_image _ (h p))).1).exists_frobenius
    choose M b using fun p : Nat.Primes => Factors.exists_prime (pull ((ι p).comp (w p).symm)) (θ := (w p (θ p)).1)
      (Int.cast_eq_one.1 ((mul_eq_right₀ (log_prime_pos p).ne').1 ((deg p _).symm.trans (e p))))
    exact (Factors.exists_real (pull (W := WeilReal) ((ι none).comp w₀.symm))).imp fun _ a => ⟨M, a, b⟩
  obtain ⟨Z, q, l, ρ, char, dim⟩ := x.exists_rep un
  obtain ⟨κ, B⟩ := Integral.out l.X
  obtain ⟨c, t⟩ := B.crossing.choose_spec.exists_terms ρ
  have m (v : Spot) := (T v).localisation l.X
  have S := B.splits (fun v => (m v).above.isOver.2 (h v)) fun v => (m v).B
  have eq (v : Spot) {W : Type} [Group W] [TopologicalSpace W] (w : (T v).M.G ≃ₜ* W) (σ) : ρ.char ((m v).r σ) = (π ((f v).ι (w.symm (w σ))).2).trace ℂ V := by
    obtain ⟨g, -, e⟩ := (f v).level l (m v)
    rw [w.symm_apply_apply, ← char, e, ρ.char_comm, inv_mul_cancel_left]
  obtain ⟨r, e, k⟩ := Factors.hasEquation (M := M) t (Factors.arch_real t S B.full (T none).bot ((m none).local (h _) (T _).obeys) u₀ im a (eq none w₀))
    fun p s z => Factors.factor_prime t S B.full (T p).bot ((m p).local (h _) (T _).obeys) (w p) (rot p) (deg p) (b p) (eq p (w p)) (by linarith)
  exact Nat.cast_injective (e.symm.trans dim) ▸ k

theorem theorem222 (H : α.Hypothesis) (spin : ∀ p : Nat.Primes, α.HasSpin p) : α.TestFunctionDecomposition := fun L G _ _ _ _ _ _ β i x => by
  obtain ⟨ι, j, d, a, b, e⟩ := exists_explicit H spin x
  refine ⟨ι, j, d, a, b, e, fun V _ _ _ π u => ?_⟩
  obtain ⟨⟨gamma, M, usual⟩, h⟩ := d.factors u
  obtain ⟨Q, -, Ξ, p, -, d, -, -, e⟩ := h _ _ usual
  refine ⟨fun s => Ξ s / (Q : ℂ) ^ s, d.div (differentiable_id.const_cpow (by simp [p.ne'])) (by simp [p.ne']), gamma, M, usual.1, usual.2,
    fun s l => (e s l).imp fun P => And.imp_right fun e => div_eq_of_eq_mul (by simp [p.ne']) (by rw [e]; ring)⟩

end QuaternionForms.Stated

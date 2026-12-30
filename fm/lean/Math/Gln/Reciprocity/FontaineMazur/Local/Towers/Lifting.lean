import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Kakutani

noncomputable section

open MeasureTheory Set Filter Topology
open scoped CompactlySupported

namespace FontaineMazurTheory.Local

variable {Λ : DepthSpace} {δ η e : Λ}

structure Lifting (P : PrimeDepths Λ) where
  Place : Type
  [measureSpace : MeasureSpace Place]
  [sigmaFinite : SigmaFinite (volume : Measure Place)]
  chart : Chart Λ (volume : Measure Place)
  prime : Place → ℕ
  measurable_prime : Measurable prime
  prime_or : ∀ v, prime v = 0 ∨ (prime v).Prime
  dom : Submodule ℝ Λ
  mem_of_le : ∀ {δ η}, η ∈ dom → 0 ≤ δ → δ ≤ η → δ ∈ dom
  prime_mem : ∀ p, P p ∈ dom
  ev : Λ →ₗ[ℝ] Place → ℝ
  measurable : ∀ δ, Measurable (ev δ)
  integrable : ∀ δ, Integrable (ev δ)
  chart_ev : ∀ {δ}, δ ∈ dom → chart (ev δ) = δ
  ev_inf : ∀ {δ η}, δ ∈ dom → η ∈ dom → ∀ v, ev (δ ⊓ η) v = min (ev δ v) (ev η v)
  ev_prime : ∀ {p : ℕ}, p.Prime → ev (P p) = {v | prime v = p}.indicator 1
  solid : ∀ {f δ}, Integrable f → 0 ≤ δ → δ ≤ chart f → ∃ g, Integrable g ∧ chart g = δ

namespace Lifting

open Depth.Spectrum

attribute [instance] measureSpace sigmaFinite

theorem isClosed_range {X : Type} [MeasurableSpace X] {μ : Measure X} (c : Chart Λ μ) :
    IsClosed {δ | ∃ g, Integrable g μ ∧ c g = δ} := by
  have : Isometry fun F : Lp ℝ 1 μ => c F := .of_dist_eq fun F G => by
    rw [dist_eq_norm, c.norm_sub_eq (L1.integrable_coeFn F) (L1.integrable_coeFn G), L1.dist_eq_integral_dist]; rfl
  convert this.isClosedEmbedding.isClosed_range
  exact Set.ext fun δ => ⟨fun ⟨g, h, e⟩ => ⟨h.toL1, (c.congr_ae h h.coeFn_toL1.symm).symm.trans e⟩,
    fun ⟨F, e⟩ => ⟨F, L1.integrable_coeFn F, e⟩⟩

theorem exists_values (he : 0 ≤ e) : ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (c : Chart Λ μ)
    (ev : Λ →ₗ[ℝ] X → ℝ), IsFiniteMeasure μ ∧ c 1 = e ∧ (∀ δ, Measurable (ev δ)) ∧ (∀ δ, Integrable (ev δ) μ) ∧
      (∀ δ ∈ bounded e, c (ev δ) = δ) ∧ ∀ δ ∈ bounded e, ∀ η ∈ bounded e, ∀ v, ev (δ ⊓ η) v = min (ev δ v) (ev η v) := by
  classical
  obtain ⟨Φ, inf, eq⟩ := exists_inverse he
  let m : MeasurableSpace (points he) := borel _
  have : BorelSpace (points he) := ⟨rfl⟩
  let I : C_c(points he, ℝ) →ₚ[ℝ] ℝ :=
    { toFun f := size (Φ f.1)
      map_add' f g := by rw [← size_add, ← map_add]; rfl
      map_smul' a f := by rw [smul_eq_mul, ← size_smul, ← map_smul]; rfl
      monotone' f g le := size_mono (Monotone.of_map_inf inf (show f.1 ≤ g.1 from le)) }
  let φ (f : points he → ℝ) : Λ := if h : Continuous f then Φ ⟨f, h⟩ else 0
  have hφ {f : points he → ℝ} (h : Continuous f) : φ f = Φ ⟨f, h⟩ := dif_pos h
  have lattice : Chart.IsLatticeMap φ :=
    ⟨fun {f g} hf _ hg _ => by rw [hφ hf, hφ hg, hφ (f := f + g) (hf.add hg), ← map_add]; rfl,
      fun a f hf _ => by rw [hφ hf, hφ (f := a • f) (hf.const_smul a), ← map_smul]; rfl,
      fun {f g} hf _ hg _ => by rw [hφ hf, hφ hg, hφ (f := f ⊓ g) (hf.inf hg), ← inf]; rfl⟩
  obtain ⟨c, hc⟩ := lattice.exists_chart (μ := RealRMK.rieszMeasure I) fun f cont supp => by
    rw [hφ cont]; exact (RealRMK.integral_rieszMeasure I ⟨⟨f, cont⟩, supp⟩).symm
  have key (δ : bounded e) : c (eval he δ) = δ :=
    (hc _ (map_continuous _) (.of_compactSpace _)).trans ((hφ (map_continuous _)).trans (eq δ))
  obtain ⟨E, ext⟩ := (Depth.Spectrum.eval he).exists_extend
  have ext (δ : bounded e) : E δ = eval he δ := DFunLike.congr_fun ext δ
  refine ⟨points he, m, _, c, ContinuousMap.coeFnLinearMap ℝ ∘ₗ E, inferInstance, Eq.trans (by simp) (key (one he)),
    fun δ => (E δ).continuous.measurable, fun δ => (E δ).continuous.integrable_of_hasCompactSupport (.of_compactSpace _),
    fun δ h => (ext ⟨δ, h⟩ ▸ key ⟨δ, h⟩ :), fun δ h η k v => ?_⟩
  have := eval_meet he ⟨δ, h⟩ ⟨η, k⟩
  simp only [← ext] at this
  exact DFunLike.congr_fun this v

theorem exists_bound (d : ℕ → Λ) : ∃ e, 0 ≤ e ∧ ∀ n, d n ∈ bounded e := by
  let c (n : ℕ) : ℝ := (1 / 2) ^ n / (1 + ‖d n‖)
  have pos n : 0 < c n := by positivity
  have nonneg n : 0 ≤ c n • |d n| := smul_nonneg (pos n).le (abs_nonneg _)
  obtain ⟨e, h⟩ : Summable fun n => c n • |d n| := summable_geometric_two.of_norm_bounded fun n => by
    rw [norm_smul, norm_abs_eq_norm, Real.norm_of_nonneg (pos n).le, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr; simp
  exact ⟨e, h.nonneg nonneg, fun n => ⟨(c n)⁻¹, by positivity,
    (le_inv_smul_iff_of_pos (pos n)).2 (le_hasSum h n fun _ _ => nonneg _)⟩⟩

theorem exists_mem (P : PrimeDepths Λ) (d : ℕ → Λ) : ∃ L : Lifting P, ∀ n, d n ∈ L.dom := by
  classical
  obtain ⟨e, he, mem⟩ := exists_bound (Sum.elim d P ∘ Equiv.natSumNatEquivNat.symm)
  have memP p : P p ∈ bounded e := by simpa only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] using mem (Equiv.natSumNatEquivNat (.inr p))
  have memd n : d n ∈ bounded e := by simpa only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl] using mem (Equiv.natSumNatEquivNat (.inl n))
  have below {δ η} (m : η ∈ bounded e) (h : 0 ≤ δ) (le : δ ≤ η) : δ ∈ bounded e :=
    Depth.Spectrum.mem_of_le (zero_mem _) m (inf_le_of_left_le h) le
  obtain ⟨X, _, μ, c, ev, _, c1, meas, int, key, inf⟩ := exists_values he
  have solid {f δ} (hf : Integrable f μ) (h : 0 ≤ δ) (le : δ ≤ c f) : ∃ g, Integrable g μ ∧ c g = δ := by
    have i (n : ℕ) : Integrable (fun x => min |f x| n) μ := hf.abs.inf (integrable_const _)
    have lim := c.tendsto_of_dominated (l := atTop) (.of_forall fun n => (i n).1) hf.abs hf.abs
      (.of_forall fun n => .of_forall fun x => by rw [abs_of_nonneg (by positivity)]; exact min_le_left ..)
      (.of_forall fun x => tendsto_const_nhds.congr' <|
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop |f x|).mono fun n h => (min_eq_left h).symm)
    rw [← inf_eq_left.2 (le.trans (c.mono hf hf.abs fun _ => le_abs_self _))]
    refine (isClosed_range c).mem_of_tendsto (tendsto_const_nhds.inf_nhds lim) (.of_forall fun n => ⟨_, int _, key _ ?_⟩)
    refine below ((n : ℝ) • one he).2 (le_inf h (c.nonneg (i n) fun x => le_min (abs_nonneg _) n.cast_nonneg)) (inf_le_of_right_le ?_)
    change _ ≤ (n : ℝ) • e
    rw [← c1, ← c.map_smul _ (f := 1) (integrable_const _)]
    exact c.mono (i n) ((integrable_const 1).smul _) fun x => by simp
  have apart {p q} (ne : p ≠ q) x : min (ev (P p) x) (ev (P q) x) = 0 := by
    rw [← inf _ (memP p) _ (memP q), P.disjoint ne, map_zero]; rfl
  have ex x : ∃ p, 0 < ev (P p) x ∨ p = 0 ∧ ∀ q, ev (P q) x ≤ 0 := by
    by_cases! h : ∃ p, 0 < ev (P p) x
    exacts [h.imp fun _ => .inl, ⟨0, .inr ⟨rfl, h⟩⟩]
  obtain ⟨prime, mp, spec⟩ : ∃ prime : X → ℕ, Measurable prime ∧
      ∀ x, 0 < ev (P (prime x)) x ∨ prime x = 0 ∧ ∀ q, ev (P q) x ≤ 0 :=
    ⟨_, measurable_find ex fun p => measurableSet_setOf.2 (by fun_prop), fun x => Nat.find_spec (ex x)⟩
  let w x := if prime x = 0 then 1 else ev (P (prime x)) x
  have pos x : 0 < w x := by have := spec x; grind
  have mw : Measurable w := .ite (mp (.singleton 0)) measurable_const <|
    (measurable_from_prod_countable_left (f := fun z : X × ℕ => ev (P z.2) z.1) fun p => meas (P p)).comp (measurable_id.prodMk mp)
  let ν := μ.withDensity fun x => .ofReal (w x)
  have real x : (ENNReal.ofReal (w x)).toReal = w x := ENNReal.toReal_ofReal (pos x).le
  have iff (f : X → ℝ) : Integrable f ν ↔ Integrable (fun x => w x * f x) μ := by
    simp [ν, integrable_withDensity_iff_integrable_smul' mw.ennreal_ofReal, real]
  have cancel (g : X → ℝ) : (fun x => w x * ((w x)⁻¹ * g x)) = g := funext fun x => mul_inv_cancel_left₀ (pos x).ne' _
  exact ⟨{
    Place := X
    measureSpace := ⟨ν⟩
    sigmaFinite := SigmaFinite.withDensity_ofReal w
    chart := c.push (ν := ν) id w (fun x => (pos x).le) fun f h => ⟨(iff f).1 h, by
      simp [ν, integral_withDensity_eq_integral_toReal_smul mw.ennreal_ofReal, real]⟩
    prime
    measurable_prime := mp
    prime_or x := (spec x).symm.imp (·.1) fun h => by_contra fun n => by simp [P.eq_zero n] at h
    dom := bounded e
    mem_of_le := below
    prime_mem := memP
    ev := LinearMap.mulLeft ℝ w⁻¹ ∘ₗ ev
    measurable δ := mw.inv.mul (meas δ)
    integrable δ := (iff fun x => (w x)⁻¹ * ev δ x).2 (by rw [cancel]; exact int δ)
    chart_ev h := (congrArg c (cancel _)).trans (key _ h)
    ev_inf h k x := (congrArg ((w x)⁻¹ * ·) (inf _ h _ k x)).trans (mul_min_of_nonneg _ _ (inv_pos.2 (pos x)).le)
    ev_prime {p} hp := funext fun x => by
      change (w x)⁻¹ * ev (P p) x = _
      rw [inv_mul_eq_iff_eq_mul₀ (pos x).ne']
      by_cases h : prime x = p
      · simp [w, h, hp.ne_zero]
      · have := apart h x
        have := (spec x).imp_right (·.2 p)
        simp [h]; grind
    solid h ge le :=
      have ⟨g, hg, e⟩ := solid ((iff _).1 h) ge le
      ⟨fun x => (w x)⁻¹ * g x, (iff _).2 (by rwa [cancel]), (congrArg c (cancel g)).trans e⟩ }, memd⟩

variable {P : PrimeDepths Λ} (L : Lifting P) {p : ℕ}

theorem ev_mono (hδ : δ ∈ L.dom) (hη : η ∈ L.dom) (le : δ ≤ η) (v : L.Place) : L.ev δ v ≤ L.ev η v := by
  rw [← min_eq_left_iff, ← L.ev_inf hδ hη, inf_eq_left.2 le]

theorem ev_nonneg (m : δ ∈ L.dom) (h : 0 ≤ δ) (v : L.Place) : 0 ≤ L.ev δ v := by
  simpa using L.ev_mono (zero_mem _) m h v

theorem integral_ev (m : δ ∈ L.dom) : ∫ v, L.ev δ v = size δ := by rw [← L.chart.size_eq (L.integrable δ), L.chart_ev m]

theorem volume_prime (hp : p.Prime) : volume {v | L.prime v = p} = .ofReal (Real.log p) := by
  have h := L.integral_ev (L.prime_mem p)
  rw [L.ev_prime hp, integral_indicator_one (s := {v | L.prime v = p}) (L.measurable_prime (.singleton p)), P.size_eq hp] at h
  rw [← h, ofReal_measureReal (ENNReal.toReal_pos_iff.1 ((Real.log_pos (mod_cast hp.one_lt)).trans_eq h.symm)).2.ne]

end Lifting

end FontaineMazurTheory.Local

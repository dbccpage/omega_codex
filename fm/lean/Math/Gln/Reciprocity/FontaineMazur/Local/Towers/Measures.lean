import Gln.Reciprocity.FontaineMazur.Local.Towers.Quotient
import Gln.Reciprocity.FontaineMazur.Local.Towers.Lifting
import Gln.Reciprocity.FontaineMazur.Local.Kernel.Main

noncomputable section

open MeasureTheory Set Filter Topology

namespace FontaineMazurTheory.Local

open Cover Kernel

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ}

namespace Lifting

variable (L : Lifting P)

variable (K) in
structure Measures where
  kernel : L.Place → Measure (Pt K)
  measurable : Measurable kernel
  isLocalKernel : ∀ v, IsLocalKernel (kernel v)
  integrable : ∀ {f}, IsOff f → Integrable fun v => ∫ φ, f φ ∂kernel v
  one_le : ∀ {p j : ℕ}, p.Prime → 0 < j → ∀ v, L.prime v = p → 1 ≤ kernel v {φ | φ.u = j * Real.log p}

@[reducible] def sites {s : L.Place → K} (hs : Measurable s) (M : L.Measures K) : Sites K Λ :=
  { L with
    volume_prime := L.volume_prime
    primes := P
    chart_prime hp := by rw [← L.ev_prime hp, L.chart_ev (L.prime_mem _)]
    sheet := s
    measurable_sheet := hs
    kernel := M.kernel
    measurable_kernel := M.measurable
    isLocalKernel := M.isLocalKernel
    integrable_kernel := M.integrable }

theorem exists_ev_le {d : ℕ → Λ} {e : Λ} (mem : ∀ i, d i ∈ L.dom) (nonneg : ∀ i, 0 ≤ d i) (me : e ∈ L.dom) {n : ℕ}
    (h : ∀ q, (∀ i ≤ n, q ≤ d i) → q ≤ e) (v : L.Place) : ∃ i ≤ n, L.ev (d i) v ≤ L.ev e v := by
  have key n : ∃ q ∈ L.dom, 0 ≤ q ∧ (∀ i ≤ n, q ≤ d i) ∧ ∃ i ≤ n, L.ev (d i) v ≤ L.ev q v := by
    induction n with
    | zero => exact ⟨d 0, mem 0, nonneg 0, by simp⟩
    | succ n ih =>
      obtain ⟨q, m, pos, le, i, hi, ge⟩ := ih
      have pos' := le_inf pos (nonneg (n + 1))
      refine ⟨_, L.mem_of_le m pos' inf_le_left, pos', fun j hj => ?_, ?_⟩
      · rcases Nat.of_le_succ hj with k | rfl
        exacts [inf_le_of_left_le (le j k), inf_le_right]
      rw [L.ev_inf m (mem _)]
      rcases le_total (L.ev q v) (L.ev (d (n + 1)) v) with k | k
      exacts [⟨i, by omega, le_min ge (ge.trans k)⟩, ⟨_, le_rfl, le_min k le_rfl⟩]
  obtain ⟨q, m, -, le, i, hi, ge⟩ := key n
  exact ⟨i, hi, ge.trans (L.ev_mono m me (h q le) v)⟩

end Lifting

namespace LieCover

def Fits (c : LieCover K G P) (L : Lifting P) (s : L.Place → K) : Prop :=
  ∀ {p}, c.law.Good p → ∀ {f}, Integrable f (c.law.weighted p) →
    c.V.chart p f = L.chart ({v | L.prime v = p}.indicator fun v => f (c.π (s v)))

def Measured (c : LieCover K G P) {L : Lifting P} (M : L.Measures K) : Prop :=
  IsKernel G c.V c.Q fun f => L.chart fun v => ∫ φ, f (project c.π φ) ∂M.kernel v

variable {L : Lifting P} {s : L.Place → K}

theorem Fits.isCover {c : LieCover K G P} (h : c.Fits L s) (hs : Measurable s) {M : L.Measures K} (k : c.Measured M) :
    (L.sites hs M).IsCover G c.π c.V c.Q where
  continuous := c.continuous
  surjective := c.surjective
  chart_eq := h
  hasCurve := c.hasCurve
  isKernel := k
  total_le {f} t off :=
    have o : Off f := off_mk t.nonneg t.continuous t.hasCompactSupport (notMem_tsupport_iff_eventuallyEq.1 off)
    (L.chart.size_eq (M.integrable (c.isOff o))).ge.trans (IsKernel.size_le k o t.toIsTest)
  map_eq {p} good := by
    have above : MeasurableSet {v | L.prime v = p} := L.measurable_prime (.singleton p)
    have : IsFiniteMeasure (volume.restrict {v | L.prime v = p}) := isFiniteMeasure_restrict.2 (by simp [L.volume_prime good.1])
    have m := c.continuous.measurable.comp hs
    change (volume.restrict {v | L.prime v = p}).map (c.π ∘ s) = _
    refine Measure.ext fun A hA => (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    have int (μ : Measure c.H) [IsFiniteMeasure μ] : Integrable (A.indicator (1 : c.H → ℝ)) μ := (integrable_const _).indicator hA
    rw [← integral_indicator_one hA, ← integral_indicator_one hA, ← (c.V.chart p).size_eq (int _), h good (int _),
      integral_map m.aemeasurable (int _).1]
    exact (L.chart.size_indicator ((int _).comp_measurable m) above).symm

theorem Fits.agree {c d : LieCover K G P} (h : c.Fits L s) (k : d.Fits L s) {q : c.H →* d.H} (cont : Continuous q)
    (e : ∀ k, q (c.π k) = d.π k) : ∀ᶠ p in atTop, ∀ A, MeasurableSet A → d.V.above p A = c.V.above p (q ⁻¹' A) := by
  have zero (c : LieCover K G P) {p : ℕ} (np : ¬p.Prime) A : c.V.above p A = 0 := by
    have z : c.law.weighted p = 0 := by
      simp [FrobeniusLaw.weighted, Measure.measure_univ_eq_zero.1 ((c.law.measure_univ p).trans (by simp [np]))]
    exact ((c.V.chart p).congr_ae (g := 0) (by simp [z]) (by simp [z, EventuallyEq])).trans (Chart.map_zero _)
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [c.law.bad.eventually_cofinite_notMem, d.law.bad.eventually_cofinite_notMem] with p a b A hA
  by_cases hp : p.Prime
  · refine (k ⟨hp, b⟩ ((integrable_const 1).indicator hA)).trans
      (.trans ?_ (h ⟨hp, a⟩ ((integrable_const 1).indicator (cont.measurable hA))).symm)
    simp only [← e]; rfl
  · rw [zero c hp, zero d hp]

variable {ι : Type} {c : ι → LieCover K G P}

theorem IsCofinal.exists_depths [G.SplitPlaces] (h : IsCofinal c) (fits : ∀ i, (c i).Fits L s) :
    ∃ k : (Pt K → ℝ) → Λ, ∀ i, IsKernel G (c i).V (c i).Q fun f => k (f ∘ project (c i).π) := by
  choose κ hκ using fun i => exists_isKernel (c i).hasCurve
  have up {i j f} (le : (c j).π.ker ≤ (c i).π.ker) (o : Off f) :
      ∃ g, g ∘ project (c j).π = f ∘ project (c i).π ∧ κ j g = κ i f := by
    obtain ⟨q, cont, onto, e⟩ := (c j).exists_hom (c i) le
    exact ⟨fun x => f ⟨x.u, q x.sheet⟩, funext fun x => congrArg f (Pt.ext rfl (e _)),
      (hκ j).comap (hκ i) q cont onto (Fits.agree (fits j) (fits i) cont e) o⟩
  have fac : Function.FactorsThrough (fun z : Σ i, {f : Pt (c i).H → ℝ // Off f} => κ z.1 z.2)
      fun z => z.2.1 ∘ project (c z.1).π := by
    rintro ⟨i, f, o⟩ ⟨j, g, o'⟩ e
    obtain ⟨k, a, b⟩ := h.directed i j
    obtain ⟨f', ef, kf⟩ := up a o
    obtain ⟨g', eg, kg⟩ := up b o'
    obtain rfl : f' = g' := (c k).onto.injective_comp_right (ef.trans (e.trans eg.symm))
    exact kf.symm.trans kg
  exact ⟨_, fun i => isKernel_congr (hκ i) fun o => fac.extend_apply 0 ⟨i, _, o⟩⟩

theorem one_le_measure (c : LieCover K G P) {κ : Measure (Pt K)} (r : Riesz.IsRadon κ) {a : ℝ} (pos : 0 < a)
    (h : ∀ f, Off f → (∀ k, 1 ≤ f ⟨a, k⟩) → 1 ≤ ∫ φ, f (project c.π φ) ∂κ) : 1 ≤ κ {φ | φ.u = a} := by
  let t (n : ℕ) (u : ℝ) := max (1 - (n + 2 / a) * |u - a|) 0
  have le n u : t n u ≤ t 0 u := by simp only [t]; gcongr; simp
  have zero n u (far : a / 2 ≤ |u - a|) : t n u = 0 := max_eq_right <| sub_nonpos.2 <|
    calc (1 : ℝ) = (0 + 2 / a) * (a / 2) := by field_simp; simp
      _ ≤ _ := by gcongr; simp
  have o n : Off fun x : Pt c.H => t n x.u := by
    refine off_mk (fun _ => le_max_right ..) ((show Continuous (t n) by fun_prop).comp Pt.continuous_u) ?_ ?_
    · exact hasCompactSupport_comp (f := t n) (isProperMap_fst_of_compactSpace.comp (Pt.isometryProd (K := c.H)).toHomeomorph.isProperMap) <|
        .intro (isCompact_closedBall a (a / 2)) fun u m => zero n u (not_le.1 m).le
    · exact ((Pt.continuous_u.tendsto (1 : Pt c.H)).eventually_le_const (half_pos pos)).mono fun x k =>
        zero n _ (le_abs.2 (.inr (by linarith)))
  have lim : Tendsto (fun n => ∫ φ, t n φ.u ∂κ) atTop (𝓝 (∫ φ, {φ : Pt K | φ.u = a}.indicator 1 φ ∂κ)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (c.isOff (o n)).continuous.aestronglyMeasurable)
      (r.integrable (c.isOff (o 0))) (fun n => .of_forall fun x => (abs_of_nonneg (le_max_right ..)).trans_le (le n _)) <|
      .of_forall fun x => tendsto_const_nhds.congr' <| by
        by_cases e : x.u = a
        · simp [t, e]
        filter_upwards [((tendsto_atTop_add_const_right _ (2 / a) tendsto_natCast_atTop_atTop).atTop_mul_const
          (abs_sub_pos.2 e)).eventually_ge_atTop 1] with n k
        simpa [t, e] using k
  have := ge_of_tendsto' lim fun n => h _ (o n) (by simp [t])
  rw [integral_indicator_one (isClosed_eq TowerGroup.continuous_u continuous_const).measurableSet] at this
  simpa using ENNReal.ofReal_le_of_le_toReal this

theorem IsCofinal.exists_measures [G.SplitPlaces] (h : IsCofinal c) (fits : ∀ i, (c i).Fits L s) :
    ∃ d : ℕ → Λ, ∀ L : Lifting P, (∀ n, d n ∈ L.dom) → ∃ M : L.Measures K, ∀ i, (c i).Measured M := by
  obtain ⟨k, hk⟩ := h.exists_depths fits
  have dense := h.isDense
  have nonneg : ∀ F ∈ cone c, 0 ≤ k F := by rintro _ ⟨i, f, o, rfl⟩; exact (hk i).nonneg o
  have add : ∀ F ∈ cone c, ∀ F' ∈ cone c, k (F + F') = k F + k F' := fun F m F' m' => by
    obtain ⟨i, ⟨f, o, rfl⟩, g, o', rfl⟩ := h.exists_has₂ m m'
    exact (hk i).map_add o o'
  have smul : ∀ a ≥ (0 : ℝ), ∀ F ∈ cone c, k (a • F) = a • k F := by rintro a ha _ ⟨i, f, o, rfl⟩; exact (hk i).map_smul o ha
  have mono : MonotoneOn k (cone c) := fun F m F' m' le => by
    have : F' - F ∈ cone c := by
      obtain ⟨i, ⟨f, o, rfl⟩, g, o', rfl⟩ := h.exists_has₂ m m'
      exact ⟨i, _, off_sub o' o ((c i).onto.forall.2 le), rfl⟩
    rw [← add_sub_cancel F F', add _ m _ this]; exact le_add_of_nonneg_right (nonneg _ this)
  obtain ⟨g, mg, bound⟩ := dense.exists_seq
  refine ⟨fun n => k (g n), fun L mem => ?_⟩
  replace mem F (m : F ∈ cone c) : k F ∈ L.dom :=
    have ⟨n, a, ha, le⟩ := bound F (dense.isOff m)
    L.mem_of_le (L.dom.smul_mem a (mem n)) (nonneg F m) ((mono m (dense.smul ha (mg n)) le).trans (smul a ha _ (mg n)).le)
  choose κ r eq using fun v => dense.exists_measure (ℓ := fun F => L.ev (k F) v) (fun F m F' m' => by simp [add F m F' m'])
    (fun a ha F m => by simp [smul a ha F m]) fun F m F' m' le => L.ev_mono (mem F m) (mem F' m') (mono m m' le) v
  have eq' F (m : F ∈ cone c) : (fun v => ∫ x, F x ∂κ v) = L.ev (k F) := funext (eq · F m)
  have meas F (m : F ∈ cone c) : Measurable fun v => ∫ x, F x ∂κ v := eq' F m ▸ L.measurable _
  refine ⟨⟨κ, dense.measurable r meas, fun v => dense.isLocalKernel (r v) ?_ ?_, fun {F} o => ?_, fun {p j} hp hj v e => ?_⟩,
    fun i => isKernel_congr (hk i) fun {f} o => (congrArg L.chart (eq' _ ⟨i, f, o, rfl⟩)).trans (L.chart_ev (mem _ ⟨i, f, o, rfl⟩))⟩
  · rintro _ ⟨i, f, o, rfl⟩
    have e : reflect (f ∘ project (c i).π) = reflect f ∘ project (c i).π := funext fun x => by
      simp only [reflect, Function.comp_apply, map_inv]; rfl
    rw [e, eq v _ ⟨i, _, off_reflect o, rfl⟩, eq v _ ⟨i, f, o, rfl⟩, (hk i).map_reflect o]
  · intro n E f D mE mf mD anti inc last first sw
    suffices ∀ q, (∀ i ≤ n, q ≤ k (D i) + k (f (i + 1))) → q ≤ k E by
      simpa only [eq v _ mE, eq v _ (mf _), eq v _ (mD _), map_add, Pi.add_apply] using
        L.exists_ev_le (fun i => add_mem (mem _ (mD i)) (mem _ (mf (i + 1))))
          (fun i => add_nonneg (nonneg _ (mD i)) (nonneg _ (mf _))) (mem E mE) this v
    obtain ⟨j, has⟩ := h.exists_has ((((finite_Iic (n + 1)).image f).union ((finite_Iic (n + 1)).image D)).insert E)
      (insert_subset mE (union_subset (image_subset_iff.2 fun i _ => mf i) (image_subset_iff.2 fun i _ => mD i)))
    choose f' of ef using fun i => has _ (.inr (.inl ⟨min i (n + 1), min_le_right i _, rfl⟩))
    choose D' oD eD using fun i => has _ (.inr (.inr ⟨min i (n + 1), min_le_right i _, rfl⟩))
    obtain ⟨E, oE, rfl⟩ := has E (.inl rfl)
    refine fun q le => (hk j).triangle n oE of oD
      (fun a b l => (c j).onto.forall.2 ((ef b).trans_le ((anti (min_le_min_right _ l)).trans (ef a).ge)))
      (fun a b l => (c j).onto.forall.2 ((eD a).trans_le ((inc (min_le_min_right _ l)).trans (eD b).ge)))
      ((c j).onto.injective_comp_right ((ef _).trans (by simpa using last)))
      ((c j).onto.injective_comp_right ((eD _).trans (by simpa using first))) (fun i φ hφ x hx => ?_) fun i hi => ?_
    · obtain ⟨φ, hφ', rfl⟩ := (c j).tsupport_subset _ hφ
      obtain ⟨x, hx', rfl⟩ := (c j).tsupport_subset _ hx
      have := sw (min i (n + 1))
      rw [← ef, ← eD] at this
      rw [← map_mul]; exact this φ hφ' x hx'
    · rw [ef, eD, min_eq_left (by omega), min_eq_left (by omega)]; exact le i hi
  · obtain ⟨F', m, le⟩ := dense.exists_ge o
    refine (L.integrable (k F')).mono' (dense.measurable_integral r meas o).aestronglyMeasurable (.of_forall fun v => ?_)
    rw [← eq v _ m, Real.norm_of_nonneg (integral_nonneg o.nonneg)]
    exact integral_mono ((r v).integrable o) ((r v).integrable (dense.isOff m)) le
  · obtain ⟨i⟩ := h.nonempty
    refine (c i).one_le_measure (r v) (mul_pos (mod_cast hj) (Real.log_pos (mod_cast hp.one_lt))) fun f o le => ?_
    refine le_trans ?_ ((L.ev_mono (L.dom.smul_mem (1 : ℝ) (L.prime_mem p)) (mem _ ⟨i, f, o, rfl⟩)
      ((hk i).fermat o hp hj le) v).trans (eq v _ ⟨i, f, o, rfl⟩).ge)
    simp [L.ev_prime hp, e]

end LieCover

end FontaineMazurTheory.Local

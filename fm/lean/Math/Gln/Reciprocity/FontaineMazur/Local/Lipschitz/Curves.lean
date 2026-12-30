import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.LieQuotientDivisors
import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.ThinJets
import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.WholeContact
import Gln.Reciprocity.FontaineMazur.Local.Fibres.PlaceSums
import Gln.Reciprocity.FontaineMazur.Local.Kernel.Main

noncomputable section

open MeasureTheory Set Filter Topology MetricLattice Function

namespace FontaineMazurTheory.Local.Lipschitz

open Cover Principle

variable {K K' : Type} [Group K] [TowerGroup K] [Group K'] [SheetGroup K'] {g : Gauge K} {π : K →* K'} {D E : Pt K → ℝ}
  {A B M d : ℝ} {Λ : DepthSpace} {G : Ground Λ} {T : Sites K Λ} {law : FrobeniusLaw K'} {V : Cover.Places T.primes law}
  {Q : Form K'} (c : T.IsCover G π V Q) (f : Descends g π) (m : Modest (down π g.len) Q M)

def form : g.Form where
  toFun D x := Lipschitz.extend (down π g.len) Q (down π D) (project π x)
  map_add' h h' _ := have ⟨_, _, a⟩ := f.exists_approx h; have ⟨_, _, b⟩ := f.exists_approx h'; m.extend_add a b _
  map_smul' h _ ha _ := have ⟨_, _, a⟩ := f.exists_approx h; m.extend_smul a ha _
  continuous' h := have ⟨_, _, a⟩ := f.exists_approx h; (m.continuous_extend a).comp f.continuous_project
  congr' _ _ _ zero := by rw [f.dist_eq_zero.1 zero]
  map_base' h nonneg _ := m.extend_base h nonneg _

theorem continuousOn_of_tendsto_size {X : Set (Pt K)} {q : Pt K → Λ} {w : Pt K → ℝ} {δ : Λ} (cont : ContinuousOn q X)
    (lim : ∀ x ∈ X, Tendsto (fun t : ℝ => size (t • δ ⊓ q x)) atTop (𝓝 (w x))) : ContinuousOn w X := fun x hx =>
  have le y (hy : y ∈ X) : |w y - w x| ≤ ‖q y - q x‖ :=
    le_of_tendsto' ((lim y hy).sub (lim x hx)).abs fun t => abs_size_inf_sub_le (t • δ) (q y) (q x)
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (eventually_nhdsWithin_of_forall le) (tendsto_iff_norm_sub_tendsto_zero.1 (cont x hx)))

theorem green_nonneg (h : 0 ≤ E) (x : Pt K) (v : T.Place) : 0 ≤ T.green E x v := by
  have : ∀ y, 0 ≤ E y := h
  unfold Sites.green
  exact mul_nonneg x.frequency_pos₂.le (integral_nonneg (f := fun φ => E (φ * x)) fun φ => this _)

theorem isLip_mono (h : IsLip g A D) (le : A ≤ B) : IsLip g B D := ⟨h.1, h.2, h.3.mono le⟩

include c in
theorem depth_le_above {p : ℕ} (good : law.Good p) {X : Set T.Place} {Y : Set K'} (hX : MeasurableSet X)
    (hY : MeasurableSet Y) (mem : ∀ v ∈ X, T.prime v = p ∧ π (T.sheet v) ∈ Y) : T.depth X ≤ V.above p Y := by
  have fin : volume {v | T.prime v = p ∧ π (T.sheet v) ∈ Y} ≠ ⊤ :=
    measure_ne_top_of_subset (s := {v | T.prime v = p}) (fun _ h => h.1) (by simp [T.volume_prime good.1])
  rw [Cover.Places.above, c.chart_eq good (f := Y.indicator 1) ((integrable_const 1).indicator hY)]
  refine (T.chart.mono (integrable_indicator_one T hX (measure_ne_top_of_subset mem fin))
    (integrable_indicator_one T ((T.measurable_prime (measurableSet_singleton p)).inter
      (c.continuous.measurable.comp T.measurable_sheet hY)) fin)
    (indicator_le_indicator_of_subset mem fun _ => zero_le_one)).trans_eq (congrArg _ ?_)
  ext v
  by_cases a : T.prime v = p <;> by_cases b : π (T.sheet v) ∈ Y <;> simp [a, b]

include f in
theorem green_eq (lip : g.Lipschitz A E) (x : Pt K) :
    (fun v => ∫ φ, right (project π x) (down π E) (project π φ) ∂T.kernel v) = T.green E x := by
  ext v
  simp only [right_apply, ← map_mul, f.down_project lip, integral_const_mul]
  rfl

include c f

theorem isCurve {S : (Pt K' → ℝ) → G.Sub} (h : Cover.IsCurve V Q d S) :
    T.IsCurve law.bad (form f m) d fun D => S (down π D) where
  pos := h.pos
  dim_eq := h.dim_eq
  map_sup a b := h.map_sup (f.isBump a).isDivisor (f.isBump b).isDivisor
  val_eq a := f.deg_down a ▸ h.val_eq (f.isBump a).isDivisor
  fermat {p j δ X L D D'} hp good hj hδ hX hL hD hD' adm dom := by
    obtain ⟨A, lip, lip'⟩ := hD.exists_lipschitz hD'
    have cont := f.continuous_down lip
    have closed : IsClosed {k | Dominates (Pt.frob p k ^ j) δ (down π D) (down π D')} := by
      simp only [Dominates, setOf_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le
        (continuous_const.add (continuous_const.div (by fun_prop) fun _ => by positivity)) (by fun_prop)
    refine Bundle.Sub.red_le_of_depth_le (h.fermat ⟨hp, good⟩ hj hδ closed.measurableSet (f.isBump hL).isDivisor
      (f.isBump hD).isDivisor (f.isBump hD').isDivisor (admissible_down adm) fun _ => id)
      (smul_le_smul_of_nonneg_left (depth_le_above c ⟨hp, good⟩ hX closed.measurableSet fun v hv =>
        ⟨(dom v hv).1, f.onto.forall.2 fun x => ?_⟩) hδ.le)
    obtain ⟨rfl, here⟩ := dom v hv
    rw [show Pt.frob (T.prime v) (π (T.sheet v)) = project π (T.frob v) from rfl, ← map_zpow, ← map_mul,
      f.down_project lip, f.down_project lip']
    exact here x
  slopesLE hL hD adm le := by
    obtain ⟨_, _, a⟩ := f.exists_approx hL
    obtain ⟨_, _, b⟩ := f.exists_approx hD
    obtain ⟨_, lip⟩ := hD.lipschitz
    exact m.slopesLE h a b (admissible_down adm) fun t ht => f.onto.forall.2 fun x hx =>
      le t ht x (hx.trans_eq (f.down_project lip x))
  le_deg hL hD adm le := by
    obtain ⟨_, _, a⟩ := f.exists_approx hL
    obtain ⟨_, _, b⟩ := f.exists_approx hD
    obtain ⟨_, lip⟩ := hD.lipschitz
    rw [← f.deg_down hD]
    exact m.le_deg h a b (admissible_down adm) fun t ht => f.onto.forall.2 fun x hx =>
      le t ht x (hx.trans_eq (f.down_project lip x))
  deg_base test nonneg lt := h.toIsPrecurve.deg_base test.isSmooth nonneg lt
  slopesLE_base test nonneg _ := h.slopesLE_sections_base test.regular nonneg

theorem frobeniusSum_eq (hD : g.IsDivisor D) :
    ∀ᶠ u in atTop, frobeniusSum law.measure (down π D) (.central u) = ∫ v, T.weight D (.central u) v := by
  obtain ⟨a, b, _, -, mem⟩ := hD.isWeight.exists_bound
  obtain ⟨_, lip⟩ := hD.lipschitz
  have cont := f.continuous_down lip
  filter_upwards [law.bad.eventually_all.2 fun p _ => eventually_gt_atTop (b + Real.log p)] with u large
  have meas (p : ℕ) : MeasurableSet {v | T.prime v = p} := T.measurable_prime (measurableSet_singleton p)
  rw [← setIntegral_univ, show (univ : Set T.Place) = ⋃ p, {v | T.prime v = p} by ext; simp,
    integral_iUnion meas (pairwise_disjoint_fiber T.prime) (hD.isWeight.integrable_weight ..).integrableOn]
  refine tsum_congr fun p => ?_
  by_cases good : law.Good p
  · rw [div_mul_eq_mul_div, ← law.integral_weighted, ← c.map_eq good,
      integral_map (c.continuous.measurable.comp T.measurable_sheet).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)), ← integral_div]
    refine setIntegral_congr_fun (meas p) ?_
    rintro v rfl
    rw [Sites.weight, ← f.down_project lip, map_mul, map_inv, show project π (.central u) = .central u by ext <;> simp]
    rfl
  · rw [law.measure_eq_zero good, integral_zero_measure, mul_zero, setIntegral_eq_zero_of_forall_eq_zero]
    rintro v rfl
    refine div_eq_zero_iff.2 ((T.prime_or v).symm.imp (fun hp => by_contra fun no => ?_) fun z => by simp [z])
    have : _ ≤ b := (mem _ no).2
    rw [T.u_frob_inv_mul] at this
    exact (large _ (by_contra fun h => good ⟨hp, h⟩)).not_ge (sub_le_iff_le_add.1 this)

theorem continuousAt_green (hE : IsLip g A E) {x : Pt K} (hx : x ∉ tsupport E) :
    ContinuousAt (fun y => T.chart (T.green E y)) x := by
  have cont := (continuousAt_right c.isKernel (f.isBump (isDivisor_of_isLip hE)) (mt (f.mem_tsupport hE.3).1 hx)).tendsto.comp
    (f.continuous_project.tendsto x)
  simp only [comp_def, green_eq f hE.3] at cont
  exact cont

include m

theorem thin_tower (hD : IsLip g A D) (hE : IsLip g A E) (apart : Disjoint (tsupport D) (tsupport E)) (le : A ≤ B) :
    ∀ᶠ d in atTop, ∀ {S : (Pt K' → ℝ) → G.Sub}, Cover.IsCurve V Q d S → ∀ ε > (0 : ℝ), ∃ θ > 0, ∀ {L ξ x},
      IsLip g B L → IsLip g B ξ → (∀ y, ξ y ≤ θ) → support ξ ⊆ g.ball x θ → L + ξ ≤ D → x ∈ tsupport D → ∀ δ : Λ, 0 ≤ δ →
      |d * contact δ (S (down π (L + E))) (S (down π (L + ξ))) - (∫ y, ξ y) * size (δ ⊓ T.chart (T.green E x))| ≤
        ε * ∫ y, ξ y := by
  have bump {A D} (h : IsLip g A D) := f.isBump (isDivisor_of_isLip h)
  rw [← f.preimage_tsupport hD.3, ← f.preimage_tsupport hE.3] at apart
  filter_upwards [thin_uniform c.isKernel m (bump hD) (bump hE) (f.lip (hE.3.mono le)) (apart.of_preimage f.onto)]
    with d thin S h ε pos
  obtain ⟨r, hr, thin⟩ := (thin h ε pos).exists_gt
  obtain ⟨θ, hθ, θr, near⟩ := f.exists_dist_le hr
  refine ⟨θ, hθ, fun {L ξ x} hL hξ small sub sum hx => ?_⟩
  rw [← f.deg_down (isDivisor_of_isLip hξ), ← green_eq f hE.3]
  exact thin _ ((f.mem_tsupport hD.3).2 hx) (bump hL) (bump hξ) (f.lip hL.3) (f.lip hξ.3) (fun _ => sum _)
    ⟨fun _ => (small _).trans θr, f.onto.forall.2 fun y hy => near _ _ (sub ((f.down_project hξ.3 y).symm.trans_ne hy))⟩

theorem thick_tower {S : ℝ → (Pt K' → ℝ) → G.Sub} (h : ∀ d, 0 < d → Cover.IsCurve V Q d (S d)) (hD : IsLip g A D)
    (hE : IsLip g A E) (apart : Disjoint (tsupport D) (tsupport E)) :
    ∀ᶠ d in atTop, ∀ {𝒱 : Set T.Place}, MeasurableSet 𝒱 → volume 𝒱 ≠ ⊤ →
      Tendsto (fun t : ℝ => d * contact (t • T.depth 𝒱) (S d (down π D)) (S d (down π E))) atTop
        (𝓝 (∫ x, D x * ∫ v in 𝒱, T.green E x v)) := by
  have le : A ≤ max A 1 + max A 1 := by linarith [le_max_left A 1, le_max_right A 1]
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (∫ x, (D + E) x), thin_tower c f m hD hE apart le]
    with d pos large thin 𝒱 meas fin
  have dE := isDivisor_of_isLip hE
  have lim x (hx : x ∈ tsupport D) :=
    tendsto_size_inf T meas fin (integrable_green T dE (disjoint_left.1 apart hx)) (green_nonneg hE.nonneg x)
  have cont : ContinuousOn (fun y => T.chart (T.green E y)) (tsupport D) := fun x hx =>
    (continuousAt_green c f hE (disjoint_left.1 apart hx)).continuousWithinAt
  have nonneg : 0 ≤ T.depth 𝒱 := T.chart.nonneg (integrable_indicator_one T meas fin) (indicator_nonneg (by simp))
  have := tendsto_contact (isCurve c f m (h d pos)) (isLip_mono hD (le_max_left A 1)) (le_max_right ..) dE apart large
    nonneg lim (continuousOn_of_tendsto_size cont lim) (thin (h d pos))
  exact this

theorem hasMeasures {S : ℝ → (Pt K' → ℝ) → G.Sub} (h : ∀ d, 0 < d → Cover.IsCurve V Q d (S d)) :
    HasMeasures T g fun d D => S d (down π D) where
  map_sup pos a b := (isCurve c f m (h _ pos)).map_sup (isDivisor_of_isLip a) (isDivisor_of_isLip b)
  val_eq pos a := mul_left_cancel₀ pos.ne' (((isCurve c f m (h _ pos)).val_eq (isDivisor_of_isLip a)).trans (by
    rw [mul_max_of_nonneg _ _ pos.le, mul_zero, mul_one_sub, mul_div_cancel₀ _ pos.ne']))
  schwarz {A E φ D} hE hφ hD off lt := by
    have bump {A D} (h : IsLip g A D) := f.isBump (isDivisor_of_isLip h)
    have exceeds : Kernel.Exceeds (down π E) (down π φ) (down π D) := f.onto.forall.2 fun y hy => f.onto.forall.2 fun x hx => by
      rw [← map_mul, f.down_project hE.3, f.down_project hφ.3, f.down_project hD.3]
      exact lt y ((f.mem_tsupport hφ.3).1 hy) x ((f.mem_tsupport hD.3).1 hx)
    filter_upwards [eventually_gt_atTop 0, c.isKernel.schwarz (bump hE)
      ⟨bump hφ, by rw [← map_one (project π), f.mem_tsupport hφ.3]; exact off.one_notMem⟩ (bump hD) exceeds Q] with d pos le
    rw [← green_eq f hφ.3, map_one, right_one]
    exact le (h d pos)
  thin {A D E} hD hE apart := by
    filter_upwards [eventually_gt_atTop 0, thin_tower c f m hD hE apart (le_max_left A 1)] with d pos thin ε hε
    obtain ⟨θ, hθ, thin⟩ := thin (h d pos) ε hε
    refine ⟨min θ 1, by positivity, fun {L ξ x} hL hξ => ?_⟩
    have sub : support ξ ⊆ g.ball x θ := fun y hy =>
      (show g.dist x y < min θ 1 from hξ.support_subset hy).trans_le (min_le_left θ 1)
    exact thin (isLip_mono hL (le_max_left ..)) (isLip_mono hξ.toIsLip (by simp))
      (fun y => (hξ.le y).trans (min_le_left ..)) sub
  thick hD hE apart := thick_tower c f m h hD hE apart

theorem exists_curves
    (equi : ∀ {D}, IsBump D → Tendsto (fun u => frobeniusSum law.measure D (.central u)) atTop (𝓝 (deg D))) :
    ∃ C : T.Curves G g, HasMeasures T g C.curve ∧ C.bad = law.bad ∧ ∀ B, M ≤ B → C.form.ConductorLE B := by
  choose! S h using fun d (pos : 0 < d) => c.hasCurve.exists_curve pos
  refine ⟨⟨law.bad, form f m, fun d D => S d (down π D), fun pos => isCurve c f m (h _ pos),
    fun hD => f.deg_down hD ▸ (equi (f.isBump hD)).congr' (frobeniusSum_eq c f hD)⟩, hasMeasures c f m h, rfl,
    fun B le D hD one lip x => ?_⟩
  obtain ⟨F, a⟩ := exists_approx (f.isBump hD) (f.lip lip)
  exact (neg_le_neg (mul_le_mul_of_nonneg_right le x.frequency_pos₂.le)).trans (m.le_extend a (fun _ => one _) (project π x))

end FontaineMazurTheory.Local.Lipschitz

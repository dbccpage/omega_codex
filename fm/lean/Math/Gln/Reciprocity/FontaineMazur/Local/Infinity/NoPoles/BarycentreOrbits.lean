import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.SpanningTraceForms
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Orbits

noncomputable section

open Real NumberField Filter MeasureTheory CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Boxes FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : Rep T B ι} {σ : InfinitePlace B.E} {bad : Finset ℕ}

open Principle

variable (V bad) in
def HasSpanningTraceSystems (c : ℕ) : Prop :=
  ∃ a : ℝ, ∀ (n h : ℕ) (u l : ℝ), n ≤ h → u ≤ l →
    ∃ (W : Type) (_ : Fintype W) (C : Probe T.toSites W), IsSpanningTraceSystem V bad n (fineGauge V c h) u l (a * log (h + 2)) C

variable (V) in
def OnOrbit (g : Gauge K) (v : T.Place) (k x : K) : Prop :=
  ∃ φ ∈ localGroup (V.sub.comap T.gal) v, g.len ⟨0, (φ.sheet * k)⁻¹ * x⟩ < 1

variable (V bad) in
def HasOrbits (𝒱 : Set T.Place) (c : ℕ) : Prop :=
  ∃ a : ℝ, ∀ (n h : ℕ) (u l : ℝ), n ≤ h → u ≤ l → ∀ (A : Type) [Finite A] [Nonempty A], log (Nat.card A) ≤ c * (h + 1) →
    ∀ {α J : Type} (κ : K → A → α) (cell : SimpleFunc T.Place J), MostPlaces 𝒱 (h + 1)⁻¹ fun 𝒲 =>
      ∃ v ∈ 𝒲, (∀ v' ∈ 𝒲, cell v' = cell v) ∧ ∃ k, T.gal k ∈ V.sub ∧ ∀ t : G.points.Point A,
        ∃ (W : Type) (_ : Fintype W) (C C' : Probe T.toSites W) (x x' : K),
          OnOrbit V (fineGauge V c h) v k x ∧ OnOrbit V (fineGauge V c h) v k x' ∧
          IsSpanningTraceSystem V bad n (fineGauge V c h) u u (a * log (h + 2)) C ∧ IsSpanningTraceSystem V bad n (fineGauge V c h) u l (a * log (h + 2)) C' ∧
          ⟪t, upper G C'.apart (Fintype.card (ι × ι)) fun w => κ (x'⁻¹ * (C'.rep w).sheet)⟫ ≤
            (G.pairingAt (exp u • T.depth 𝒲)).pair t (upper G C.apart (Fintype.card (ι × ι)) fun w => κ (x⁻¹ * (C.rep w).sheet)) + a * ‖t‖

theorem IsWeightZero.eventually_hasProbes_of_isWeightZero (hV : IsWeightZero V σ bad) : ∀ᶠ c in atTop, HasSpanningTraceSystems V bad c := by
  obtain ⟨Q, t, -, tilings⟩ := BarycentreOrbits.exists_tilings hV
  filter_upwards [tilings] with c tilings
  obtain ⟨a, tilings⟩ := tilings.exists
  obtain ⟨k, hk⟩ := BarycentreOrbits.exists_pow_ge a
  refine ⟨32 * k, fun n h u l hn le => ?_⟩
  obtain ⟨-, τ, -, -, one, -, probes⟩ := tilings h _ (hk h)
  rw [mul_assoc, ← log_pow]
  exact ⟨_, _, _, (probes n hn ⟨l + 30 * log ((h + 2) ^ k), 1⟩ u l _ (by simp) (add_le_add le le_rfl)
    (abs_le.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩)).1⟩

omit [Registers G] [Nonempty ι] in
theorem BarycentreOrbits.onOrbit {c h : ℕ} {v : T.Place} {k : K} {x : Pt K} {r : ℝ} (le : r ≤ 1)
    (mem : x ∈ tube (fineGauge V c h) (localGroup (V.sub.comap T.gal) v) r k) : OnOrbit V (fineGauge V c h) v k x.sheet := by
  obtain ⟨φ, hφ, lt⟩ := mem
  refine ⟨φ, hφ, lt_of_le_of_lt ?_ (lt.trans_le le)⟩
  rw [Gauge.dist, Tower.gauge_len, Tower.gauge_len]
  exact add_le_add (add_le_add (by rw [abs_zero, mul_zero]; positivity) le_rfl) le_rfl

theorem BarycentreOrbits.inner_le {A : Type} [Finite A] [Nonempty A] {δ : Λ} (pos : 0 < δ) {t y y' : G.points.Point A} {η η' : RealFiltration G.Sub}
    {ε a : ℝ} (near : dist (Registers.Point.filt (y ∔ G.points.neg A)) η ≤ 1) (near' : dist (Registers.Point.filt (y' ∔ G.points.neg A)) η' ≤ 1)
    (le : ⟪t.filt, η'⟫ ≤ pairing δ t.filt η / size δ + ε * ‖t.filt‖) (ha : ε + 2 ≤ a) : ⟪t, y'⟫ ≤ (G.pairingAt δ).pair t y + a * ‖t‖ := by
  have t0 := EuclideanCone.norm_nonneg t
  have s0 := size_pos pos
  have h₁ := inner_sub_inner_le t.filt (Registers.Point.filt (y' ∔ G.points.neg A)) η'
  have h₂ : |pairing δ t.filt (Registers.Point.filt (y ∔ G.points.neg A)) - pairing δ t.filt η| ≤ _ := abs_pairing_sub_le pos.le ..
  rw [show ‖t.filt‖ = ‖t‖ from Registers.Point.norm_filt ..] at h₁ h₂ le
  rw [Registers.Point.inner_filt] at h₁
  grw [dist_self, mul_zero, zero_add, near, mul_one] at h₂
  have h₃ : pairing δ t.filt η / size δ - (G.pairingAt δ).pair t (y ∔ G.points.neg A) ≤ ‖t‖ := by
    rw [Ground.pairingAt_pair pos, ← sub_div, div_le_iff₀ s0]; exact (abs_sub_le_iff.1 h₂).2
  linarith [G.points.inner_coneAdd_neg y' t, (G.pairingAt δ).pair_coneAdd_neg t y, mul_le_of_le_one_right t0 near',
    mul_le_mul_of_nonneg_right ha t0]

set_option maxHeartbeats 800000 in
theorem IsWeightZero.eventually_hasOrbits (hV : IsWeightZero V σ bad) {𝒱 : Set T.Place} (band : IsBand 𝒱) {m : ℝ} (pos : 0 < m)
    (spread : ∀ v ∈ 𝒱, Principle.IsSpread (V.sub.comap T.gal) m v) : ∀ᶠ c in atTop, HasOrbits V bad 𝒱 c := by
  obtain ⟨Q, t, ht, tilings⟩ := BarycentreOrbits.exists_tilings hV
  obtain ⟨M₀, C, principle⟩ := moderate
  obtain ⟨a₁, -, value⟩ := Scheme.isMarkValue_datum G (Fintype.card (ι × ι)) (exp_pos t)
  have gap c h : HasGap (fineGauge V c h) (V.sub.comap T.gal) := fun _ lt => (V.of_mem (of_len_lt lt).1).1
  have vol : 0 < volume.real (V.sub.comap T.gal : Set K) :=
    ENNReal.toReal_pos ((gap 0 0).isOpen.measure_ne_zero _ ⟨1, one_mem _⟩) (measure_ne_top _ _)
  filter_upwards [tilings, eventually_gt_atTop 0] with c tilings c0
  obtain ⟨a, tilings, big⟩ := (tilings.and (eventually_ge_atTop (68 ⊔ M₀ ⊔ (volume.real (V.sub.comap T.gal : Set K))⁻¹ ⊔ volume.real 𝒱 ⊔
    m⁻¹ ⊔ a₁ * c ⊔ (2 * Fintype.card (ι × ι)) ^ 2 * c))).exists
  simp only [max_le_iff, and_assoc] at big
  obtain ⟨b₀, b₁, b₂, b₃, b₄, b₅, b₆⟩ := big
  obtain ⟨p, hp⟩ := BarycentreOrbits.exists_pow_ge a
  refine ⟨(3 * C + 36) * p + 3, fun n h u l hn hl A _ _ card α J κ cell => ?_⟩
  have h0 := h.cast_nonneg (α := ℝ)
  obtain ⟨Y, hY, error⟩ : ∃ Y, a * (h + 1) ≤ Y ∧ (3 * C + 36) * log Y ≤ ((3 * C + 36) * p + 3) * log (h + 2) :=
    ⟨_, hp h, by rw [log_pow]; linarith [log_nonneg (x := h + 2) (by linarith)]⟩
  obtain ⟨𝒞, τ, measures, bounded, l₁, l₂, probes⟩ := tilings h Y hY
  have aY : a ≤ Y := (le_mul_of_one_le_right (by linarith) (by linarith)).trans hY
  have one : 1 ≤ Y := by linarith
  have Y0 : 0 < Y := by linarith
  have up := le_self_pow₀ (n := 3) one (by norm_num)
  have inv : (Y ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one.trans up)
  have CY : 0 ≤ C * log Y := by positivity
  let z w := datum G.points (Fintype.card (ι × ι)) false (G.points.noise (κ (τ.pt w).sheet))
  have coded w : ∃ f : A → ℕ, z w = datum G.points (Fintype.card (ι × ι)) false (G.points.noise f) := by
    obtain ⟨f, inj⟩ := exists_injective_nat (Set.range (κ (τ.pt w).sheet))
    refine ⟨fun x => f ⟨_, Set.mem_range_self x⟩, congrArg (datum G.points _ false) ?_⟩
    exact G.points.noise_infoSubWhole_congr fun _ _ => by rw [inj.eq_iff, Subtype.mk.injEq]
  choose f hf using coded
  let mark := τ.marking (.central u * .central (-t)) fun w => Registers.Point.filt ((exp t).toNNReal • z w)
  have step : IsStepMarking (fineGauge V c h) (u + -t) (Y ^ 3) mark := by
    have v : a₁ * (c * (h + 1)) ≤ Y ^ 3 := by grw [← mul_assoc, b₅]; exact hY.trans up
    refine τ.isStepMarking (.central u * .central (-t)) ?_ (one.trans up) ?_ fun w => ?_
    · linarith [mul_le_mul_of_nonneg_right (b₀.trans aY) (sq_nonneg Y), one_le_pow₀ (n := 2) one]
    · simpa [EuclideanCone.zero_smul] using (value (by positivity) card (c := 0) (exp_nonneg t) false 0 (u + -t)).mono v
    · rw [hf]; exact (value (by positivity) card (by simp [exp_nonneg]) ..).mono v
  have near {l l' : ℝ} (x : Pt K) (mem : x ∈ shell (V.sub.comap T.gal) l' (Y ^ 3)⁻¹) (le : u ≤ l) (lo : l + 31 * log Y ≤ l')
      (hi : l' ≤ l + (3 * C + 32) * log Y) : ∃ P : Probe T.toSites τ.Cell,
      IsSpanningTraceSystem V bad n (fineGauge V c h) u l (((3 * C + 36) * p + 3) * log (h + 2)) P ∧ dist (Registers.Point.filt
        ((upper G P.apart (Fintype.card (ι × ι)) fun w => κ (x.sheet⁻¹ * (P.rep w).sheet)) ∔ G.points.neg A)) (T.stepEta mark x) ≤ 1 := by
    obtain ⟨mem, u₁, u₂⟩ := mem
    obtain ⟨probe, total⟩ := probes n hn ⟨x.u + t, x.sheet⟩ u l ((3 * C + 36) * log Y) mem (by dsimp only; linarith)
      (abs_le.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩)
    have eq := τ.dist_stepEta T.toSites ⟨x.u + t, x.sheet⟩ (.central u) z t (show u + log Y < x.u + t by linarith) probe.pos
    rw [show (⟨x.u + t, x.sheet⟩ : Pt K) * .central (-t) = x by ext <;> simp] at eq
    have sheet w : x.sheet⁻¹ * ((τ.probe T.toSites (log Y) ⟨x.u + t, x.sheet⟩ (.central u)).rep w).sheet = (τ.pt w).sheet := by simp
    refine ⟨_, probe.mono error, ?_⟩
    rw [← BarycentreOrbits.bary_datum _ probe.pos]
    simp only [sheet]
    refine eq.trans_le ((mul_le_mul total (Scheme.norm_bary_le _ Y0.le fun w => le_of_sq_le_sq ?_ Y0.le)
      (EuclideanCone.norm_nonneg _) (by positivity)).trans (inv_mul_cancel₀ Y0.ne').le)
    rw [hf]
    refine (norm_datum_sq_le G.points _ false Fintype.card_pos (f w)).trans ?_
    grw [card, ← mul_assoc, b₆, hY]
    exact le_self_pow₀ one two_ne_zero
  have deep {u' : ℝ} (le : u' ≤ u) : (Y ^ 3) ^ C * exp u' ≤ exp (u + (3 * C + 31) * log Y) := by
    rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity), log_pow, log_pow, log_exp]
    push_cast; linarith
  have aM := aY.trans up
  obtain ⟨I, s, 𝒲, apart, each, total⟩ := principle (Z := .univ) (l' := l + (3 * C + 32) * log Y) cell (b₁.trans aM)
    (Scheme.boundedBy_of_le bounded up) measures step (gap c h) (inv_le_of_inv_le₀ vol (b₂.trans aM)) band (b₃.trans aM)
    (fun v hv => (spread v hv).mono (inv_le_of_inv_le₀ pos (b₄.trans aM))) (deep (by linarith)) (by linarith) (exp_pos u) (deep le_rfl) (by simp)
  refine ⟨I, s, 𝒲, apart, fun i hi => ?_, total.trans (add_le_add le_rfl (inv_anti₀ (by positivity)
    ((le_mul_of_one_le_left (by positivity) (by linarith)).trans (hY.trans up))))⟩
  obtain ⟨band, sub, v, hv, same, k, orbit⟩ := each i hi
  refine ⟨band, sub, v, hv, same, k, ?_, fun test => ?_⟩
  · obtain ⟨x, ⟨⟨mem, -⟩, φ, hφ, lt⟩, -⟩ := orbit 0
    exact ((V.sub.comap T.gal).mul_mem_cancel_left (x := φ.sheet) hφ.2).1 (((gap c h).mem (lt.trans_le inv)).2 mem.1)
  obtain ⟨x', ⟨⟨high, -⟩, o'⟩, x, ⟨⟨low, -⟩, o⟩, le⟩ := orbit test.filt
  obtain ⟨P, probe, close⟩ := near x low le_rfl (by linarith) (by linarith)
  obtain ⟨P', obj588, close'⟩ := near x' high hl (by linarith) le_rfl
  exact ⟨_, _, P, P', _, _, BarycentreOrbits.onOrbit inv o, BarycentreOrbits.onOrbit inv o', probe, obj588,
    BarycentreOrbits.inner_le (smul_depth_pos (exp_pos u) band.depth_pos) close close' le (le_add_of_nonneg_of_le (by positivity) (by linarith))⟩

end FontaineMazurTheory.Local.Infinity.NoPoles

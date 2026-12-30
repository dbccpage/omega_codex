import Gln.Reciprocity.FontaineMazur.Local.Fibres.MarkingBarycentre
import Gln.Reciprocity.FontaineMazur.Fibres.MapsToJets
import Gln.Reciprocity.FontaineMazur.Local.Fibres.Gauge
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Basic
import Gln.Reciprocity.FontaineMazur.WeilPairing.ExplicitFormula

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration

namespace FontaineMazurTheory.Local

open Cover FontaineMazurTheory.Fibres

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ}
  {bad : Finset ℕ} {Q : g.Form} {d τ A r s γ θ e : ℝ} {S : (Pt K → ℝ) → G.Sub} {z : Marking G g} {V : G.Sub}
  {L D D' : Pt K → ℝ} {X : Pt K}

theorem Sites.IsCurve.red_le (h : T.IsCurve bad Q d S) {f : T.Place → ℝ} (hf : Integrable f) (hL : g.IsDivisor L)
    (hD : g.IsDivisor D) (hD' : g.IsDivisor D') (adm : Admissible d (L + D'))
    (dom : ∀ v, 0 < f v → (T.prime v).Prime ∧ T.prime v ∉ bad ∧ ∃ j : ℤ, j ≠ 0 ∧ Dominates (T.frob v ^ j) (f v) D D') :
    (S (L + D)).red (T.chart f) ≤ (S (L + D')).red (T.chart f) := by
  have frob : Measurable T.frob := TowerGroup.measurableProd.measurable.comp
    (((measurable_from_nat (f := fun n : ℕ => log n)).comp T.measurable_prime).prodMk T.measurable_sheet)
  have closed (a : ℝ) : IsClosed {φ | Dominates φ a D D'} := by
    have := hD.continuous
    simp only [Dominates, setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le
      (continuous_const.add (continuous_const.div (by fun_prop) fun _ => by positivity)) (by fun_prop)
  let I := {i : ℕ × ℤ × ℚ // i.1.Prime ∧ i.1 ∉ bad ∧ i.2.1 ≠ 0 ∧ (0 : ℝ) < i.2.2}
  let B (i : I) := {v | T.prime v = i.1.1 ∧ Dominates (T.frob v ^ i.1.2.1) i.1.2.2 D D'}
  have meas i : MeasurableSet (B i) := (T.measurable_prime (measurableSet_singleton _)).inter
    (frob.pow_const _ (closed _).measurableSet)
  have fin i : volume (B i) ≠ ⊤ :=
    measure_ne_top_of_subset (s := {v | T.prime v = i.1.1}) (fun _ h => h.1) (by simp [T.volume_prime i.2.1])
  refine T.chart.mem_of_cover (Bundle.Sub.isClosedIdeal_red_le _ _) (F := fun i => (B i).indicator fun _ => (i.1.2.2 : ℝ))
    (fun i => (integrableOn_const (fin i)).integrable_indicator (meas i)) (fun i => ?_) hf (.of_forall fun v a pos lt => ?_)
  · rw [T.chart.indicator_const (meas i) (fin i)]
    exact h.fermat i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 (meas i) hL hD hD' adm fun _ h => h
  · obtain ⟨prime, good, j, ne, dom⟩ := dom v (pos.trans lt)
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn lt
    refine ⟨⟨(_, j, q), prime, good, ne, pos.trans h₁⟩, ?_⟩
    rw [indicator_of_mem]
    exacts [h₁.le, ⟨rfl, fun x hx => le_trans (by gcongr) (dom x hx)⟩]

open Bundle in
theorem maps_vadd_filtLat {B : G.Sub} {y : RealFiltration G.Sub} {δ η : Λ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hy : y.IsBounded 1) (h : ∀ a ∈ Icc (0 : ℝ) 1, Maps G.tensor V B (η +ᵥ (y.step (-a)).red (a • δ))) :
    Maps G.tensor V B (η +ᵥ filtLat δ y) := by
  have mem : G.o ∈ Ici (filtLat δ y ⊓ G.o) ∩ (η +ᵥ ·) ⁻¹' {Y | Maps G.tensor V B Y} :=
    ⟨inf_le_right, (maps_o _).mono (Lat.le_vadd hη _)⟩
  obtain ⟨Z, hZ, least⟩ := Lat.exists_isGLB_mem_closure ⟨_, mem⟩ ⟨_, fun _ h => h.1⟩
    fun Y hY Z hZ => ⟨Y ⊓ Z, ⟨le_inf hY.1 hZ.1, Maps.vadd_inf hY.2 hZ.2⟩, inf_le_left, inf_le_right⟩
  rw [(isClosed_Ici.inter ((isClosed_maps _ V B).preimage (continuous_const_vadd η))).closure_eq] at hZ
  suffices Z ≤ filtLat δ y from Maps.mono hZ.2 (by dsimp only; gcongr)
  refine (le_filtLat_iff hδ hy).2 fun a => ?_
  rcases le_total 0 a with ha | ha
  · exact ((least.1 mem).trans (Lat.le_vadd (smul_nonneg ha hδ) _)).trans (Sub.le_cut _ _ _)
  rcases le_total a (-1) with low | low
  · simp [hy.top a low]
  have maps := h (-a) ⟨by linarith, by linarith⟩
  rw [Sub.red, neg_neg, neg_smul, neg_neg] at maps
  have le_o : a • δ +ᵥ G.o ≤ G.o := by simpa using Lat.neg_vadd_le (smul_nonneg (neg_nonneg.2 ha) hδ) G.o
  have : Z ≤ (y.step a).cut G.o (a • δ +ᵥ G.o) := least.1 ⟨by
    refine (inf_le_inf_right _ ((le_filtLat_iff hδ hy).1 le_rfl a)).trans ?_
    rw [Sub.cut_inf _ _ le_o]
    exact Sub.cut_mono le_rfl inf_le_right le_rfl, maps⟩
  refine (le_inf this (le_sup_left (b := a • δ +ᵥ G.o))).trans ?_
  rw [Sub.cut_inf _ _ le_sup_right]
  exact Sub.cut_mono le_rfl inf_le_right le_rfl

open Bundle in
theorem red_le_vadd_red (Y : G.Sub) {δ δ' η : Λ} (hη : 0 ≤ η) (le : δ' - η ≤ δ) : Y.red δ ≤ η +ᵥ Y.red δ' := by
  rw [Sub.red, Sub.red, Sub.vadd_cut, vadd_vadd]
  refine Sub.cut_mono le_rfl (Lat.le_vadd hη _) ?_
  gcongr
  rwa [← sub_eq_add_neg, neg_le, neg_sub]

theorem Marking.IsSections.mono {V' : G.Sub} (h : z.IsSections S V) (le : V' ≤ V) : z.IsSections S V' :=
  fun i σ hσ => le.trans (h i σ hσ)

theorem Marking.Avoids.map_add (avoids : z.Avoids L) (h : T.IsCurve bad Q d S) (hL : g.IsDivisor L) (i : z.Cell)
    {σ : ℝ} (hσ : 0 ≤ σ) : S (L + σ • z.divisor i) = S L ⊓ S (σ • z.divisor i) :=
  h.map_add hL ((z.isDivisor i).smul hσ) fun x => (avoids i x).imp_left fun e => by simp [e]

theorem Marking.IsSections.maps (hV : z.IsSections S V) (h : T.IsCurve bad Q d S) (order : z.HasOrder τ A)
    (hL : g.IsDivisor L) (avoids : z.Avoids L) (le : V ≤ G.tensor.left (S L)) (hD : g.IsDivisor D)
    (adm : Admissible d (L + D)) (clears : z.Clears bad X) (hr : r ∈ Icc (0 : ℝ) 1) (hs : ∀ x, D x ≤ s)
    (near : ∀ x, 0 < D x → g.dist X x ≤ r) :
    Maps G.tensor V (S (L + D)) ((s + (τ + A) * r) • z.rangeDepth T X +ᵥ z.lat T X) := by
  have s0 : 0 ≤ s := (hD.nonneg X).trans (hs X)
  have τ0 := order.nonneg; have A0 := order.lipschitz_nonneg; have r0 := hr.1
  have β0 : 0 ≤ s + (τ + A) * r := by positivity
  generalize hβ : s + (τ + A) * r = β at β0 ⊢
  have hη := smul_nonneg β0 (z.rangeDepth_nonneg T X)
  have meet_le : meet Finset.univ (fun i => filtLat (T.markDepth (z.divisor i) X) (z.value i)) ≤ z.lat T X :=
    (le_dataLat_iff (z.apart T X) (fun i _ => z.isBounded_value i) fun i _ => (z.le_const i).trans fun a => by
      simp only [step_const, step_zero]; grind [bot_le]).2 (le_meet_iff.1 le_rfl)
  refine Maps.mono (maps_vadd_meet (s := Finset.univ) hη fun i _ => maps_vadd_filtLat
    ((z.apart T X).nonneg i (by simp)) hη (z.isBounded_value i) fun a ha => ?_) (by gcongr)
  have i₁ := T.integrable_weight (z.isDivisor i) X
  have i₂ := T.integrable_weight_strip (z.low - 1) (z.high + 1) X
  have int := ((i₁.const_mul X.freq).const_mul a).sub ((i₂.const_mul X.freq).const_mul β)
  refine (maps_red (A := S (L + a • z.divisor i)) (X := (z.value i).step (-a))
    (T.chart.nonneg int.pos_part fun _ => le_max_right ..) ?_
    (h.red_le int.pos_part hL ((z.isDivisor i).smul ha.1) hD adm fun v pos => ?_)).mono (red_le_vadd_red _ hη ?_)
  · rw [avoids.map_add h hL i ha.1, G.tensor.left_inf_sup_right]
    exact le_inf (le_sup_of_le_left le) (hV i a ha)
  swap
  · refine le_of_eq_of_le ?_ (T.chart.mono int int.pos_part fun _ => le_max_left ..)
    rw [T.chart.map_sub (by fun_prop) (by fun_prop), T.chart.fun_const_mul _ (by fun_prop),
      T.chart.fun_const_mul β (by fun_prop), T.chart.fun_const_mul _ i₁, T.chart.fun_const_mul _ i₂]
    rfl
  replace pos := (lt_max_iff.1 pos).resolve_right (lt_irrefl _)
  rw [max_eq_left pos.le]
  simp only [Pi.sub_apply, Sites.weight] at pos ⊢
  have prime : (T.prime v).Prime := (T.prime_or v).resolve_left fun e => by simp [e] at pos
  have p1 : (1 : ℝ) ≤ T.prime v := mod_cast prime.pos
  have freq (x : Pt K) : x.freq = T.prime v * ((T.frob v)⁻¹ * x).freq := by
    simp [Pt.freq, Sites.frob, exp_add, exp_neg, exp_log (one_pos.trans_le p1), prime.ne_zero]
  generalize hy : (T.frob v)⁻¹ * X = y at pos ⊢
  have hX := hy ▸ freq X
  have range := z.mem_range (i := i) (x := y) fun e => by
    have : 0 ≤ (strip (z.low - 1) (z.high + 1)).indicator (1 : Pt K → ℝ) y := indicator_nonneg (by simp) _
    simp only [e, zero_div, mul_zero, zero_sub, Left.neg_pos_iff] at pos
    exact pos.not_ge (by positivity)
  have eq : a * (X.freq * (z.divisor i y / T.prime v)) -
      β * (X.freq * ((strip (z.low - 1) (z.high + 1)).indicator 1 y / T.prime v)) = (a * z.divisor i y - β) * y.freq := by
    rw [indicator_of_mem (by exact ⟨by linarith [range.1], by linarith [range.2]⟩), hX, Pi.one_apply]
    field_simp
  rw [eq] at pos ⊢
  replace pos := pos_of_mul_pos_left pos y.frequency_pos₂.le
  refine ⟨prime, fun mem => (clears _ mem).not_ge (by grw [hX, Pt.freq, range.2]), -1, by simp, fun x hx => ?_⟩
  have close : g.dist y ((T.frob v)⁻¹ * x) ≤ r := by simpa [← hy] using near x hx
  rw [zpow_neg_one, min_eq_right (by rw [freq x]; exact le_mul_of_one_le_left (by positivity) p1)]
  generalize (T.frob v)⁻¹ * x = y' at close
  have lip : z.divisor i y - z.divisor i y' ≤ A * r := by grw [← close, ← order.lipschitz i y y', ← le_abs_self]
  have Ar : 0 ≤ A * r := by positivity
  have top : a * z.divisor i y ≤ τ := (mul_le_of_le_one_left ((z.isDivisor i).nonneg y) ha.2).trans (order.le i y)
  have m0 : 0 ≤ a * z.divisor i y - s - A * r := by nlinarith
  have : (a * z.divisor i y - β) * y.freq / y'.freq ≤ a * z.divisor i y - s - A * r := by
    grw [div_le_iff₀ y'.frequency_pos₂, ← Gauge.le_frequency_of_dist_le close, ← mul_assoc]
    gcongr ?_ * _
    nlinarith
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith [hs x, ha.1, ha.2]

theorem Sites.IsCurve.slopesLE_base_add (h : T.IsCurve bad Q d S) (conductor : Q.ConductorLE γ) (hγ : 0 ≤ γ) (hθ : 0 ≤ θ)
    {N : ℝ → ℝ} (hN : Weil.IsTest N) (nonneg : 0 ≤ N) (null : ∀ u, Weil.zeroTerm N u ≤ θ * exp u + e)
    (deg_le : Weil.deg N ≤ d) (hD : g.IsDivisor D) (le : ∀ x, D x ≤ A) (lip : g.Lipschitz A D)
    (adm : Admissible d (base N + D)) {F : ℝ} (hF : ∀ x, 0 < D x → x.freq ≤ F) :
    SlopesLE Bundle.Sub.deg (S (base N + D)) (S (base N)) ((d - Weil.deg N + θ + γ * A) * F + e - Weil.wt N) := by
  refine h.slopesLE (Gauge.isDivisor_base hN nonneg) hD adm fun t ht x hx => ?_
  have A0 := hx.le.trans (le x)
  have d0 := sub_nonneg.2 deg_le
  have h₁ := conductor.le hD le lip x
  have h₂ : 0 ≤ γ * A * x.freq := by positivity
  grw [← hF x hx, Q.map_base' hN nonneg, hN.pairing_eq, null]
  simp only [Pt.freq] at *
  nlinarith [ht.1, ht.2]

theorem admissible_base_add_plateau {N : ℝ → ℝ} (hN : Weil.IsTest N) (hr : 0 < r) (hs : 0 ≤ s)
    (room : 4 * r * s < d - Weil.deg N) : Admissible d (base N + s • g.plateau X r) := by
  rw [← add_sub_cancel (Weil.deg N) d]
  refine Admissible.base_add ⟨(Icc (X.u - 2 * r) (X.u + 2 * r)).indicator fun _ => s,
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc, fun x => ?_, ?_⟩
    (hN.contDiff.continuous.integrable_of_hasCompactSupport hN.hasCompactSupport)
  · by_cases e : g.plateau X r x = 0
    · simpa [e, base] using indicator_nonneg (fun _ _ => hs) _
    · rw [base, indicator_of_mem (Gauge.u_mem_of_dist_le (Gauge.dist_lt_of_plateau_ne hr e).le)]
      exact mul_le_of_le_one_right hs Gauge.plateau_le_one
  · rw [Weil.deg, integral_indicator_const _ measurableSet_Icc, volume_real_Icc_of_le (by linarith), smul_eq_mul]
    linarith

theorem dist_le_of_smul_plateau_pos (hr : 0 < r) (x : Pt K) (h : 0 < (s • g.plateau X r) x) : g.dist X x ≤ 2 * r :=
  (Gauge.dist_lt_of_plateau_ne hr (right_ne_zero_of_mul h.ne')).le

theorem smul_plateau_le (hs : 0 ≤ s) (x : Pt K) : (s • g.plateau X r) x ≤ s :=
  mul_le_of_le_one_right hs Gauge.plateau_le_one

variable (z S V) in
structure Marking.IsLevel (N : ℝ → ℝ) (θ e : ℝ) : Prop where
  isTest : Weil.IsTest N
  nonneg : 0 ≤ N
  avoids : z.Avoids (base N)
  zeroTerm_le : ∀ u, Weil.zeroTerm N u ≤ θ * exp u + e
  isSections : z.IsSections S V
  le : V ≤ G.tensor.left (S (base N))
  slopesGE : SlopesGE Bundle.Sub.deg ⊥ V (-Weil.wt N - e)

theorem Marking.IsLevel.le_step_harderNarasimhan_of_plateau {N : ℝ → ℝ} (hV : z.IsLevel S V N θ e) (h : T.IsCurve bad Q d S)
    (conductor : Q.ConductorLE γ) (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) (hr : r ∈ Ioc (0 : ℝ) (1 / 4)) (hs : 0 ≤ s)
    (room : 4 * r * s < d - Weil.deg N) {Y : G.Lat} (maps : Maps G.tensor V (S (base N + s • g.plateau X r)) Y) :
    V ≤ G.tensor.left (S (base N + s • g.plateau X r)) ⊔ G.tensor.right
      (Y.hn.step (-(((d - Weil.deg N) * (1 + 4 * r) + 2 * (θ + γ * s / r)) * X.freq + 2 * e))) := by
  obtain ⟨r0, r1⟩ := hr
  refine le_sup_step (maps.le_left_sup_right_step_harderNarasimhan hV.le hV.slopesGE (h.slopesLE_base_add conductor hγ hθ hV.isTest hV.nonneg
    hV.zeroTerm_le (by nlinarith) ((Gauge.isDivisor_plateau r0).smul hs)
    (fun x => (smul_plateau_le hs x).trans (le_div_self hs r0 (by linarith))) ((Gauge.lipschitz_plateau r0).smul hs)
    (admissible_base_add_plateau hV.isTest r0 hs room)
    fun x hx => Gauge.frequency_le_of_dist_le₂ (dist_le_of_smul_plateau_pos r0 x hx) (by linarith))) ?_
  have : 0 ≤ (θ + γ * s / r) * X.freq := by positivity
  rw [← mul_div_assoc]
  nlinarith

theorem Marking.IsLevel.maps {N : ℝ → ℝ} (hV : z.IsLevel S V N θ e) (h : T.IsCurve bad Q d S) (order : z.HasOrder τ A)
    (clears : z.Clears bad X) (hr : r ∈ Ioc (0 : ℝ) (1 / 4)) (hs : 0 ≤ s) (room : 4 * r * s < d - Weil.deg N) :
    Maps G.tensor V (S (base N + s • g.plateau X r)) ((s + (τ + A) * (2 * r)) • z.rangeDepth T X +ᵥ z.lat T X) :=
  hV.isSections.maps h order (Gauge.isDivisor_base hV.isTest hV.nonneg) hV.avoids hV.le
    ((Gauge.isDivisor_plateau hr.1).smul hs) (admissible_base_add_plateau hV.isTest hr.1 hs room) clears
    ⟨by linarith [hr.1], by linarith [hr.2]⟩ (smul_plateau_le hs) (dist_le_of_smul_plateau_pos hr.1)

theorem Marking.IsLevel.le_step_eta {N : ℝ → ℝ} (hV : z.IsLevel S V N θ e) (h : T.IsCurve bad Q d S)
    (conductor : Q.ConductorLE γ) (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) (order : z.HasOrder τ A) (clears : z.Clears bad X)
    (hr : r ∈ Ioc (0 : ℝ) (1 / 4)) (room : 4 * r * s < d - Weil.deg N) (hD : g.IsDivisor D) (hs : ∀ x, D x ≤ s)
    (near : ∀ x, 0 < D x → g.dist X x ≤ r) :
    V ≤ G.tensor.left (S (base N + D)) ⊔ G.tensor.right ((z.eta T X).step
      (-((d - Weil.deg N) * (1 + 4 * r) + 2 * (θ + γ * s / r + e / X.freq) + (s + (τ + A) * (2 * r)) * z.span))) := by
  have s0 : 0 ≤ s := (hD.nonneg X).trans (hs X)
  have τ0 := order.nonneg; have A0 := order.lipschitz_nonneg; have r0 := hr.1
  have hN : g.IsDivisor (base N) := Gauge.isDivisor_base hV.isTest hV.nonneg
  have key := hV.le_step_harderNarasimhan_of_plateau h conductor hγ hθ hr s0 room (hV.maps h order clears hr s0 room)
  rw [Bundle.Lat.harderNarasimhan_vadd, step_translate, size_smul] at key
  rw [z.step_eta]
  refine (le_sup_step key ?_).trans (sup_le_sup_right (G.tensor.left_mono
    (h.anti (hN.add hD) (hN.add ((Gauge.isDivisor_plateau r0).smul s0)) (add_le_add le_rfl fun x => ?_))) _)
  · grw [z.size_rangeDepth_le]
    have := X.frequency_pos₂
    apply le_of_eq; field_simp; ring
  · rcases le_or_gt (D x) 0 with hx | hx
    · exact hx.trans (mul_nonneg s0 Gauge.plateau_nonneg)
    · simpa [Gauge.plateau_eq_one r0 (near x hx)] using hs x

end FontaineMazurTheory.Local

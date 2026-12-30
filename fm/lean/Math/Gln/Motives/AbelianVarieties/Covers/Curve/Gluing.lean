import Gln.Motives.AbelianVarieties.Covers.Curve.Basic

noncomputable section
namespace AbelianMotives.Cloth.Glue
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter Topology Metric
open GaussianFoundations.Motives (Onto constIndicatorProfile)
variable {L : Lin} [World L] [Sheaves L] [Places L] {𝒵 𝒵' : Flow} {c : Curve L 𝒵} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {π : Onto 𝒵 𝒵'} {J J' : L.Place → ℝ} {B C : 𝒵 → ℝ} {v : L.Place} {a b d h r t x ξ : ℝ} {T U V : Set 𝒵'} {p : Nat.Primes}

theorem kills_mono (k : Kills c J C v d) (b : IsProfile B) (q : IsProfile C) (l : B ≤ C) : Kills c J B v d :=
  .of_le b tendsto_const_nhds (k.eventually.mono fun j z => (excTo_mono le_rfl (c.K_anti b q l j)).trans z.le)

theorem kills_anti (k : Kills c J B v d) (r : c.Regular J) (r' : c.Regular J') (l : J ≤ᵐ[volume] J') : Kills c J' B v d :=
  fun j m => le_antisymm ((excTo_mono (c.σ.van_anti r r' l j) le_rfl).trans (k j m).le) (excessUpToDepth_nonneg ..)

theorem kills_of_inner (b : IsProfile B) (n : 0 ≤ d) (h : ∀ ε > 0, ∃ C, IsProfile C ∧ C ≤ B ∧ mass B ≤ mass C + ε ∧ Kills c J C v d) :
    Kills c J B v d := by
  refine fun k m => le_antisymm (le_of_forall_pos_le_add fun ε p => ?_) (excessUpToDepth_nonneg ..)
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt p d
  obtain ⟨C, f, l, near, z⟩ := h δ q
  have le := mass_mono f b l
  have e : exc (c.K k C) (c.K k B) ≤ δ := by
    rw [exc, sup_eq_left.2 (c.K_anti f b l k), c.rk_K f, c.rk_K b, ← mass, ← mass, max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
  have := excessUpToDepth_le (c.σ.van k J) (c.K k B) (c.σ.van k J) (c.K k C) v n
  rw [z k (le.trans_lt m), excess_self₃] at this
  nlinarith

theorem volume_ne_top (o : ∀ z ∈ U, 𝒵'.pos z ∈ Icc a b) : volume U ≠ ⊤ :=
  measure_ne_top_of_subset (s := {z | a ≤ 𝒵'.pos z ∧ 𝒵'.pos z ≤ b}) o (𝒵'.isCompact_setOf_pos_mem_Icc a b).measure_ne_top

theorem kills_lift_of_inner (m : MeasurableSet U) (o : ∀ z ∈ U, 𝒵'.pos z ∈ Icc a b) (n : 0 ≤ h) (n' : 0 ≤ d)
    (k : ∀ ε ≠ 0, ∃ T ⊆ U, MeasurableSet T ∧ volume (U \ T) < ε ∧ Kills c J (lift π h T) v d) : Kills c J (lift π h U) v d := by
  refine kills_of_inner (profile_lift m o n) n' fun ε p => ?_
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt p h
  obtain ⟨T, s, m', near, z⟩ := k (.ofReal δ) (by simpa)
  refine ⟨_, profile_lift m' (fun z i => o z (s i)) n, lift_mono s n le_rfl, ?_, z⟩
  have l : volume.real (U \ T) ≤ δ := ENNReal.toReal_le_of_le_ofReal q.le near.le
  have u := measureReal_union_le (μ := volume) T (U \ T)
  rw [show T ∪ U \ T = U by simpa] at u
  rw [mass_lift m, mass_lift m']; nlinarith

theorem mem_of_lift {z} (n : lift π h U z ≠ 0) : π z ∈ U := mem_of_indicator_ne_zero (s := π ⁻¹' U) (f := fun _ => h) n

theorem kills_union (short : ∀ u ∈ c.stab v, |𝒵.pos u| < r → π u = 1) (n : 0 ≤ h) (n' : 0 ≤ d) (o : IsOpen U) (o' : IsOpen V)
    (s : ∀ z ∈ U, 𝒵'.pos z ∈ Ioo ξ (ξ + r)) (s' : ∀ z ∈ V, 𝒵'.pos z ∈ Ioo ξ (ξ + r)) (k : Kills c J (lift π h U) v d) (k' : Kills c J (lift π h V) v d) :
    Kills c J (lift π h (U ∪ V)) v d := by
  have i z (m : z ∈ U) := Ioo_subset_Icc_self (s z m); have i' z (m : z ∈ V) := Ioo_subset_Icc_self (s' z m)
  refine kills_lift_of_inner (o.union o').measurableSet (fun z m => m.elim (i z) (i' z)) n n' fun ε p => ?_
  obtain ⟨K, sub, cpt, lt⟩ := o.measurableSet.exists_isCompact_sdiff_lt (volume_ne_top i) p
  obtain ⟨M, cM, int, sub'⟩ := exists_compact_between cpt o sub
  have oV := o'.sdiff cM.isClosed
  have sU := interior_subset.trans sub'
  refine ⟨interior M ∪ V \ M, union_subset_union sU sdiff_subset, (isOpen_interior.union oV).measurableSet,
    lt.trans_le' (measure_mono fun z m => ⟨m.1.elim id fun j => sub' (by_contra fun no => m.2 (.inr ⟨j, no⟩)), fun j => m.2 (.inl (int j))⟩), ?_⟩
  have b := open_lift (π := π) isOpen_interior (fun z m => i z (sU m)) n
  have q := open_lift (π := π) oV (fun z m => i' z m.1) n
  have ap x y (p : 0 < lift π h (interior M) x) (q : 0 < lift π h (V \ M) y) : x⁻¹ * y ∉ c.stab v := fun m => by
    have mx := mem_of_lift p.ne'; have my := mem_of_lift q.ne'
    have px := s _ (sU mx); have py := s' _ my.1
    rw [π.pos_hom] at px py
    have e := short _ m (by rw [𝒵.pos_mul, 𝒵.pos_inv]; grind)
    rw [map_mul, map_inv, inv_mul_eq_one] at e
    exact my.2 (e ▸ interior_subset mx)
  rw [lift_union n]
  refine .of_le (b.sup q).profile tendsto_const_nhds ?_
  filter_upwards [(kills_mono k b.profile (open_lift o i n).profile (lift_mono sU n le_rfl)).eventually,
    (kills_mono k' q.profile (open_lift o' i' n).profile (lift_mono sdiff_subset n le_rfl)).eventually, clean_of_apart b q ap] with j h₁ h₂ cl
  grw [c.K_sup b.profile q.profile, cl.excTo_inf, h₁, h₂, add_zero]

theorem kills_compact (short : ∀ u ∈ c.stab v, |𝒵.pos u| < r → π u = 1) (n : 0 ≤ h) (n' : 0 ≤ d) (k : IsCompact T)
    (s : ∀ z ∈ T, 𝒵'.pos z ∈ Ioo ξ (ξ + r)) (near : ∀ z ∈ T, ∃ δ > 0, Kills c J (lift π h (ball z δ)) v d) : Kills c J (lift π h T) v d := by
  suffices ∃ U, IsOpen U ∧ T ⊆ U ∧ (∀ z ∈ U, 𝒵'.pos z ∈ Ioo ξ (ξ + r)) ∧ Kills c J (lift π h U) v d by
    obtain ⟨U, o, sub, s', z⟩ := this
    exact kills_mono z (profile_lift k.measurableSet (fun z m => Ioo_subset_Icc_self (s z m)) n)
      (profile_lift o.measurableSet (fun z m => Ioo_subset_Icc_self (s' z m)) n) (lift_mono sub n le_rfl)
  refine k.induction_on (p := fun T => ∃ U, IsOpen U ∧ T ⊆ U ∧ (∀ z ∈ U, 𝒵'.pos z ∈ Ioo ξ (ξ + r)) ∧ Kills c J (lift π h U) v d)
    ⟨∅, isOpen_empty, subset_rfl, by simp, fun j _ => excTo_of_le ?_⟩ (fun _ _ l ⟨U, o, sub, z⟩ => ⟨U, o, l.trans sub, z⟩)
    (fun _ _ ⟨U, o, sub, i, z⟩ ⟨V, o', sub', i', z'⟩ => ⟨U ∪ V, o.union o', union_subset_union sub sub', fun z m => m.elim (i z) (i' z),
      kills_union short n n' o o' i i' z z'⟩) fun z m => ?_
  · rw [show lift π h ∅ = 0 from funext fun z => by_contra fun e => mem_of_lift e, c.K_zero]; exact le_top
  obtain ⟨δ, q, e⟩ := near z m
  have o : IsOpen (ball z δ ∩ 𝒵'.pos ⁻¹' Ioo ξ (ξ + r)) := isOpen_ball.inter (isOpen_Ioo.preimage 𝒵'.continuous_pos)
  refine ⟨_, nhdsWithin_le_nhds (o.mem_nhds ⟨mem_ball_self q, s z m⟩), _, o, subset_rfl, fun _ m => m.2, kills_mono e
    (profile_lift o.measurableSet (fun z m => Ioo_subset_Icc_self m.2) n)
    (profile_lift (a := 𝒵'.pos z - δ) (b := 𝒵'.pos z + δ) measurableSet_ball (fun y m => ?_) n) (lift_mono inter_subset_left n le_rfl)⟩
  have := abs_lt.1 ((𝒵'.abs_pos_sub_le y z).trans_lt m)
  constructor <;> linarith

theorem near_fibre (co : Continuous B) {w : 𝒵'} (l : ∀ z, π z = w → 0 < B z) : ∀ᶠ δ in 𝓝 0, ∀ z, dist (π z) w ≤ 4 * δ → δ ≤ B z := by
  obtain ⟨m, lt, le⟩ := (π.isProperMap.isCompact_preimage (isCompact_singleton (x := w))).exists_forall_le' co.continuousOn l
  obtain ⟨m', lt, lt'⟩ := exists_between lt
  have := (π.isProperMap.isClosedMap _ (isClosed_le co (continuous_const (y := m')))).compl_mem_nhds (x := w)
    fun ⟨z, h, e⟩ => lt'.not_ge ((le z e).trans h)
  filter_upwards [(Continuous.tendsto' (f := fun δ : ℝ => 4 * δ) (by fun_prop) 0 0 (by simp)).eventually (eventually_closedBall_subset this),
    ge_mem_nhds lt] with δ s l z d
  exact l.trans (le_of_not_ge fun h => s d ⟨z, h, rfl⟩)

variable [Arith c]

variable (c) in
theorem exists_plateau {K S : Set 𝒵} (k : IsCompact K) (o : IsOpen S) (s : K ⊆ S) (n : 0 ≤ h) :
    ∃ C, c.square.Fin C ∧ (∀ z, C z ≤ h) ∧ (∀ z ∈ K, h ≤ C z) ∧ ∀ z, C z ≠ 0 → z ∈ S := by
  obtain ⟨A, t, sub, one⟩ := c.square.energy.exists_one_le k o s
  obtain ⟨R, bd⟩ := (k.image 𝒵.continuous_pos).isBounded.subset_ball 0
  refine ⟨_, ((square_finite_band c (a := -R) (b := R) n).lattice (t.smul n).1).2.1, fun z => inf_le_left.trans (intervalSlab_le n), fun z m => le_inf ?_ ?_,
    fun z e => by_contra fun m => e ?_⟩
  · rw [intervalSlab_apply, ite_eq_left (by simpa [abs_lt] using bd ⟨z, m, rfl⟩)]
  · exact le_mul_of_one_le_right n (one z m)
  · simpa [image_eq_zero_of_notMem_tsupport (mt (sub ·) m)] using (isOpenProfile_band n).1 z

theorem kills_near (o : Over c p v) (pt : 0 < t) (n : 0 ≤ h) (l : h ≤ x) {y z₀ : 𝒵'} (py : 𝒵'.pos y = t)
    (fr : ∀ u ∈ c.stab v, 𝒵.pos u = t → π u = y) {G : 𝒵 → ℝ} (g : Zeros.Within {1}ᶜ G) (lt : ξ < 𝒵'.pos z₀)
    (big : ∀ b, π b = z₀ * y⁻¹ * z₀⁻¹ → h + x * Real.exp t < G b) :
    ∃ δ > 0, Kills c (fun v => ∫ z, G z ∂c.κ v) (lift π h (ball z₀ δ)) v ((x - h) * Real.exp ξ * (c.κ v).real (level 𝒵 t)) := by
  have nx := n.trans l; have := sub_nonneg.2 l
  have nd : 0 ≤ (x - h) * Real.exp ξ * (c.κ v).real (level 𝒵 t) := by positivity
  have cpt {K : Set 𝒵'} (k : IsCompact K) := π.isProperMap.isCompact_preimage k
  have opn {K : Set 𝒵'} (k : IsOpen K) : IsOpen (π ⁻¹' K) := k.preimage π.hom.continuous
  have e₁ {a} (e : π a = 1) : 𝒵.exp a = 1 := by rw [← π.exp_hom, e, 𝒵'.exp_one]
  obtain ⟨A, P, a, k, l₁, l₂, z, hid, bound⟩ := Inside.bound (c := c) (B := fun _ => h) (C := fun _ => x * Real.exp t)
    ⟨g.isOpen, ⟨cpt (isCompact_singleton (x := 1)), continuous_const, fun _ => n⟩,
      ⟨cpt (isCompact_singleton (x := z₀ * y⁻¹ * z₀⁻¹)), continuous_const, fun _ => by dsimp; positivity⟩,
      fun a (e : _ = _) b (m : _ = _) => (binomial c).below n (div_nonneg (by positivity) (𝒵.exp_pos a).le) (by
        rw [e₁ e, div_one]; exact big _ (by rw [map_mul, e, m, one_mul]))⟩ (g.4 · rfl)
  have ci : Continuous fun σ => (𝒵.exp σ)⁻¹ * h := (𝒵.continuous_exp.inv₀ fun σ => (𝒵.exp_pos σ).ne').mul continuous_const
  obtain ⟨δ, pδ, h₁, h₂⟩ := ((near_fibre (π := π) (w := z₀ * z₀⁻¹) (a.2.sub ci) fun z e => by
      rw [mul_inv_cancel] at e
      simpa [Flow.adj, e₁ e] using l₁ z⁻¹ (show π z⁻¹ = 1 by rw [map_inv, e, inv_one])).and
    (near_fibre (π := π) (w := z₀ * y⁻¹ * z₀⁻¹) ((k.2.sub ci).sub (continuous_const (y := (x - h) * Real.exp t))) fun z e => by
      have : (𝒵.exp z)⁻¹ = Real.exp t := by rw [← π.exp_hom, e, ← 𝒵'.exp_inv, Flow.exp]; simp [py]
      have := l₂ z e
      simp only [Pi.sub_apply, *]; linarith)).exists_gt
  have n₂ : 0 ≤ δ + (x - h) * Real.exp t := by positivity
  have sub w : π ⁻¹' closedBall w δ ⊆ π ⁻¹' ball w (2 * δ) := preimage_mono (closedBall_subset_ball (by linarith))
  obtain ⟨z₀, rfl⟩ := π.surjective z₀
  obtain ⟨B, fB, uB, lB, sB⟩ := exists_plateau c (cpt (isCompact_closedBall (π z₀) δ)) (opn isOpen_ball) (sub _) n
  obtain ⟨C₂, f₂, u₂, m₂, s₂⟩ := exists_plateau c (cpt (isCompact_closedBall (π z₀ * y⁻¹) δ)) (opn isOpen_ball) (sub _) n₂
  obtain ⟨C₁, f₁, u₁, m₁, s₁⟩ := exists_plateau c (isCompact_singleton (x := z₀))
    (opn ((isOpen_ball (x := π z₀) (ε := δ)).inter (isOpen_Ioi.preimage 𝒵'.continuous_pos))) (singleton_subset_iff.2 ⟨mem_ball_self pδ, lt⟩) pδ.le
  have fits {P C : 𝒵 → ℝ} {η w} (f : c.square.Fin C) (u : ∀ z, C z ≤ η) (s : ∀ z, C z ≠ 0 → dist (π z) w < 2 * δ)
      (k : ∀ σ, dist (π σ) (w * (π z₀)⁻¹) ≤ 4 * δ → η + (𝒵.exp σ)⁻¹ * h ≤ P σ) : Fits c.square.box P C B := fun σ ϑ => by
    by_cases e : C (σ * ϑ) = 0; · simp [e]
    by_cases e' : B ϑ = 0; · simp [e']
    have ip := (inv_pos.2 (𝒵.exp_pos σ)).le
    refine (binomial c).box (f.1.1 _) (mul_nonneg ip (fB.1.1 _)) ((add_le_add (u _) (mul_le_mul_of_nonneg_left (uB _) ip)).trans (k σ ?_))
    have := 𝒵'.dist_mul_mul_le (π (σ * ϑ)) (π ϑ)⁻¹ w (π z₀)⁻¹
    rw [dist_inv_inv] at this; nth_rw 1 [map_mul] at this; rw [mul_inv_cancel_right] at this
    linarith [s _ e, mem_ball.1 (sB _ e')]
  have pos : 0 < mass C₁ := (integral_pos_iff_support_of_nonneg f₁.1.1 f₁.profile.integrable).2
    (((f₁.1.2.isOpen_preimage 0).measure_pos _ ⟨z₀, pδ.trans_le (m₁ _ rfl)⟩).trans_le (measure_mono fun _ m => ne_of_gt m))
  refine ⟨δ, pδ, kills_mono (kills_of_crossing ⟨.zero, a.1, k.1, z⟩ hid ⟨_, regular_within g⟩ (c.isLocal.mono (bound · _ ·.1)) fB f₁ f₂ pos
    (fits f₁ u₁ (fun z e => by linarith [mem_ball.1 (s₁ z e).1]) fun σ m => le_sub_iff_add_le.1 (h₁ σ m))
    (fits f₂ u₂ s₂ fun σ m => le_sub_iff_add_le.1 (le_sub_iff_add_le.1 (h₂ σ m))) nd
    ((o.crosses (h := (x - h) * Real.exp t * Real.exp ξ) f₁.1 f₂.1 pt.ne' (by positivity) fun θ m e z p => le_trans ?_ (m₂ _ ?_)).of_le
      (by apply le_of_eq; field_simp)))
    (profile_lift (a := 𝒵'.pos (π z₀) - δ) (b := 𝒵'.pos (π z₀) + δ) measurableSet_ball (fun y m => ?_) n) fB.profile fun z => ?_⟩
  · have : ξ < 𝒵.pos z := π.pos_hom z ▸ (s₁ z p.ne').2
    grw [u₁, add_le_add_iff_left, div_le_iff₀ (𝒵.exp_pos z), Flow.exp]; gcongr
  · rw [mem_preimage, map_mul, map_inv, fr θ m e, mem_closedBall, dist_mul_right]; exact le_of_lt (s₁ z p.ne').1
  · have := abs_lt.1 ((𝒵'.abs_pos_sub_le y _).trans_lt m)
    constructor <;> linarith
  · exact indicator_apply_le' (s := π ⁻¹' ball (π z₀) δ) (f := fun _ => h) (fun m => lB z (ball_subset_closedBall m)) fun _ => fB.1.1 z

theorem kills_part (o : Over c p v) (pt : 0 < t) (n : 0 ≤ h) (l : h ≤ x) (lt : x + h / Real.exp t < r) {y : 𝒵'} (py : 𝒵'.pos y = t)
    (un : ∀ u ∈ c.stab v, 𝒵.pos u = 0 → π u = 1) (fr : ∀ u ∈ c.stab v, 𝒵.pos u = t → π u = y) (k : IsCompact T)
    (s : ∀ z ∈ T, 𝒵'.pos z ∈ Ioo ξ (ξ + Real.log p)) {S : Set 𝒵} (cS : IsCompact S) (lev : S ⊆ level 𝒵 t)
    (mem : ∀ z ∈ T, ∀ b, π b = z * y * z⁻¹ → b ∈ S) :
    Kills c (fun v => (c.κ v).real S * r) (lift π h T) v ((x - h) * Real.exp ξ * (c.κ v).real (level 𝒵 t)) := by
  have nx := n.trans l; have nr : 0 < r := lt.trans_le' (by positivity); have := sub_nonneg.2 l
  have nd : 0 ≤ (x - h) * Real.exp ξ * (c.κ v).real (level 𝒵 t) := by positivity
  have one : S⁻¹ ⊆ {1}ᶜ := subset_compl_singleton_iff.2 fun m => one_notMem_level pt.ne' (lev (by simpa using m))
  obtain ⟨g, w, lim⟩ := exists_outer cS.inv one
  have q i := (w i).1.smul (t := Real.exp t * r) (by positivity)
  have key i : Kills c (fun v => ∫ z, ((Real.exp t * r) • g i) z ∂c.κ v) (lift π h T) v ((x - h) * Real.exp ξ * (c.κ v).real (level 𝒵 t)) :=
    kills_compact (fun u m e => un u m (o.length.short u m e)) n nd k s fun z m => kills_near o pt n l py fr (q i) (s z m).1 fun b e => by
      rw [Pi.smul_apply, (w i).2 b (mem z m b⁻¹ (by rw [map_inv, e]; group)), smul_eq_mul]; field_simp at lt; linarith
  intro k m
  have j := regular_real c cS.measurableSet (measure_ne_top_of_subset lev (c.crosses_total.radon.level pt.ne')) nr.le
  have e : ∫ v, (c.κ v).real S * r = Real.exp t * r * c.κTotal.real S⁻¹ := by
    rw [← integral_real c cS.inv.measurableSet (c.crosses_total.radon.finite cS.inv one).ne, ← integral_const_mul]
    exact integral_congr_ae (c.isLocal.mono fun v h => by dsimp only; rw [← h.real_inv lev]; ring)
  have to0 := (((lim _ c.crosses_total.radon).const_mul (Real.exp t * r)).sub_const (Real.exp t * r * c.κTotal.real S⁻¹)).mul_const
    ((x - h) * Real.exp ξ * (c.κ v).real (level 𝒵 t))
  rw [sub_self, zero_mul] at to0
  refine le_antisymm (ge_of_tendsto' to0 fun i => ?_) (excessUpToDepth_nonneg ..)
  have j' := regular_within (c := c) (q i)
  refine (excessUpToDepth_le _ _ _ (c.K k (lift π h T)) v nd).trans ((congrArg (· + _) (key i k m)).trans_le ?_)
  grw [excess_self₃, zero_add, add_zero, c.σ.vanLaws.exc_le j j', ← e, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_right (le_of_eq ((integral_congr_ae ?_).trans ((integral_sub j'.integrable j.integrable).trans
    (congrArg (· - _) (integral_total (c.crosses_total.radon.integrable (q i))).2.2.symm)))) nd
  filter_upwards [c.isLocal] with v h
  refine max_eq_left (sub_nonneg.2 (le_trans ?_ (setIntegral_le_integral (s := S⁻¹) (h.radon.integrable (q i)) (.of_forall (q i).3))))
  rw [setIntegral_congr_fun (g := fun _ => Real.exp t * r) cS.inv.measurableSet fun z m => by simp [(w i).2 z m], ← h.real_inv lev]
  simp [mul_assoc]

end AbelianMotives.Cloth.Glue

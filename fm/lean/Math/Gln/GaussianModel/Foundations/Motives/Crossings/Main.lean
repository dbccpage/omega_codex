import Gln.GaussianModel.Foundations.Motives.Crossings.Uniqueness
import Gln.GaussianModel.Foundations.Motives.Crossings.Equidistribution
import Gln.GaussianModel.Foundations.Motives.Crossings.Strips
import Gln.GaussianModel.Foundations.RiemannHypothesisAndCodes

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square Graphs Places MeasureTheory Set
open Motives (Onto constIndicatorProfile)
open Integers (placesOver)
variable {Z Z' : Flow} {L : Lin} [World L] [Sheaves L] [Places L] (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c] (q : Onto Z Z')
  {h ε : ℝ} {B C : Z → ℝ} {w : ℕ} {v : L.Place}

theorem exists_smooth {φ : Z' → ℝ} (o : IsOpenProfile φ) (co : Continuous φ) (p : 0 < ε) :
    ∃ ψ, IsOpenProfile ψ ∧ Continuous ψ ∧ c.square.Fin (ψ ∘ q) ∧ ∀ z, ψ z ∈ Icc (φ z - ε) (φ z) := by
  obtain ⟨A, a, lo, hi⟩ := c.square.energy.exists_tame_le (co.comp q.hom.continuous) (q.isOpenProfile o).4 (q.isOpenProfile o).1 p
  let N := q.hom.toMonoidHom.ker
  have k : IsCompact (N : Set Z) := q.isProperMap.isCompact_preimage isCompact_singleton
  have : CompactSpace N := isCompact_iff_compactSpace.1 k
  let μ : Measure N := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have one (n : N) : q n = 1 := n.2
  have := a.2
  obtain ⟨ψ, e⟩ := (Function.factorsThrough_iff (f := q) fun z => ∫ n, A (z * n) ∂μ).1 fun x y e => by
    simpa [mul_assoc] using integral_mul_left_eq_self (μ := μ) (fun n => A (y * n)) ⟨y⁻¹ * x, show q _ = 1 by simp [e]⟩
  have co' : Continuous (ψ ∘ q) := e ▸ by simpa using continuous_parametric_integral_of_continuous (μ := μ) (f := fun z n => A (z * n)) (by fun_prop) isCompact_univ
  have cψ := q.isOpenQuotientMap.continuous_comp_iff.1 co'
  have le : ∀ z, 0 ≤ ψ z ∧ ψ z ∈ Icc (φ z - ε) (φ z) := q.surjective.forall.2 fun z => by
    rw [show ψ _ = _ from (congrFun e z).symm]
    exact ⟨integral_nonneg fun _ => a.nonneg _, (convex_Icc ..).integral_mem isClosed_Icc (.of_forall fun n => by simpa [one] using And.intro (hi (z * n)) (lo (z * n)))
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))⟩
  refine ⟨ψ, .of_continuous (.of_continuous cψ (o.4.mono fun z n => (((le z).1.lt_of_ne' n).trans_le (le z).2.2).ne') (le · |>.1)) cψ, cψ, ?_, (le · |>.2)⟩
  exact (Zeros.Formula.average (μ := μ) (p := fun n => (1, (n⁻¹ : N))) a.1 (isCompact_singleton.prod k) (integrable_const 1) (by simp) (by fun_prop)
    (fun n _ => ⟨rfl, n⁻¹.2⟩) co' fun z => by rw [← e]; simp [Zeros.Formula.move, Zeros.Formula.half, ← q.pos_hom, one]).1.1

theorem energy_ne_top : c.energy B ≠ ⊤ ↔ c.square.Fin B := by simp [Curve.energy]

theorem energy_smul (p : 0 < h) (u) : c.energy (h • Z.shift u B) = .ofReal (h ^ 2 * Z.exp u) * c.energy B := by
  have := Z.exp_pos u
  by_cases f : c.square.Fin B
  · simp only [Curve.energy, f, (f.shift u).1.smul p.le, f.shift u, ite_true, ← mul_assoc]; exact ENNReal.ofReal_mul (by positivity)
  · rw [Curve.energy, Curve.energy, ite_eq_right f, ENNReal.mul_top (by positivity), ite_eq_right fun k => f ?_]
    simpa [p.ne', Flow.shift_shift] using ((k.smul (inv_pos.2 p).le).1.shift u⁻¹).1

variable [Arith c]

theorem fin_strip (p : 0 < h) (a b : ℝ) {U : Set Z} (k : IsClopen U) : c.square.Fin (constIndicatorProfile h (Z.pos ⁻¹' Ioo a b ∩ U)) := by
  obtain ⟨A, t, s, one⟩ := c.square.energy.exists_one_le ((Z.isCompact_setOf_pos_mem_Icc a b).inter_right k.1) k.2 inter_subset_right
  convert ((square_finite_band c (a := a) (b := b) p.le).lattice (t.smul p.le).1).2.1 using 1
  ext z; simp only [Pi.inf_apply, intervalSlab, constIndicatorProfile, Pi.smul_apply, smul_eq_mul]
  by_cases m : z ∈ Z.pos ⁻¹' Ioo a b; swap; simpa [-mem_preimage, m, p] using t.nonneg z
  by_cases u : z ∈ U
  · simpa [-mem_preimage, m, u, p] using one z ⟨⟨m.1.le, m.2.le⟩, u⟩
  · simp [-mem_preimage, m, u, image_eq_zero_of_notMem_tsupport (mt (s ·) u), p.le]

theorem exists_chain (p : Nat.Primes) (pos : 0 < w) : ∃ T : ℝ → L.Sub Unit, Antitone T ∧ (∀ a, Neutral (T a) ∧ On (c.factor w).sites (T a)) ∧
    (∀ a ∈ Icc (0 : ℝ) w, rk (T a) = 1 - a / w) ∧ ∀ᵐ v, 0 < c.ord p v → ∀ a h ξ α, IsProfile α → mass α < w → 0 ≤ h →
      α ≤ intervalSlab Z h ξ (ξ + Real.log p) → h * Real.log p < a → Motives.ReductionLE v ((a - h * Real.log p) * Real.exp ξ * c.ord p v) (T a) (c.kernel w α) := by
  obtain ⟨f, rfl, e⟩ := c.exists_frame_eq pos
  have reg a := regular_ord c p (le_max_right a 0)
  simp only [Curve.kernel, e]
  refine ⟨fun a => f.factor.van ⟨_, reg a⟩, fun a b l => pack_mono (c.σ.van_anti (reg a) (reg b) (.of_forall fun v =>
    mul_le_mul_of_nonneg_right (max_le_max_right 0 l) (ord_nonneg ..)) _), fun a => ⟨Factor.neutral_van .., Factor.on_van ..⟩, fun a m => ?_, ?_⟩
  · have : f.k * _ = max (f.k - ∫ v, max a 0 * c.ord p v) 0 := f.factor.rk_van ⟨_, reg a⟩
    rw [one_sub_div f.pos.ne', eq_div_iff f.pos.ne', mul_comm, this]; simp [integral_const_mul, integral_ord, m.1, m.2]
  filter_upwards [ae_kills c p] with v kills o a h ξ α b m n le lt
  have pa := (mul_nonneg n (log_pos p).le).trans lt.le
  have : Kills c (max a 0 • c.ord p) α v _ := .of_le b tendsto_const_nhds ((kills o a h ξ _ n lt le_rfl).eventually.mono fun k z =>
    (excTo_mono (by rw [max_eq_left pa]) (c.K_anti b (isProfile_band n) le k)).trans z.le)
  refine redLE_of_excTo (by have := sub_pos.2 lt; positivity) (excTo_eq_zero.2 fun d l => ?_)
  obtain ⟨g, x, fin⟩ := exists_approx c.square b
  refine (tendsto_nhds_unique ((tendsto_excAt tendsto_const_nhds (x.K f.factor) v d).congr fun i =>
    excAt_const f (c.σ.vanLaws.const ..) (c.σ.vanLaws.on ..) (fin i) v d) ((tendsto_excAt tendsto_const_nhds (x.curve f.k) v d).div_const _)).trans ?_
  rw [excTo_eq_zero.1 (this _ m) d l, zero_div]

theorem ae_apart (p : Nat.Primes) : ∀ᵐ v, 0 < c.ord p v → ∀ (w : ℕ) ξ B C, IsOpenProfile B → IsOpenProfile C → mass (B ⊔ C) < w →
    (∀ z, 0 < (B ⊔ C) z → Z.pos z ∈ Ioo ξ (ξ + Real.log p)) → (∀ u ∈ c.stab v, Z.pos u = 0 → ∀ z, min (B z) (C (z * u)) = 0) →
      val v (c.kernel w B) ⊔ val v (c.kernel w C) = ⊤ := by
  filter_upwards [ae_over c p, ae_all_iff.2 fun w => ae_excAt_val (c.factor w).isSeparable_K] with v o ex pos w ξ B C b k m near z
  have ap x y (p : 0 < B x) (q : 0 < C y) : x⁻¹ * y ∉ c.stab v := fun m => (lt_min p q).ne' <| by
    have := near x (lt_max_of_lt_left p); have := near y (lt_max_of_lt_right q)
    simpa using z _ m ((o pos).length.short _ m (by rw [Z.pos_mul, Z.pos_inv]; grind)) x
  rw [← c.width_factor (w := w) (mod_cast (mass_nonneg (b.sup k).profile).trans_lt m)] at m
  have := excAt_kernel _ b.profile k.profile m.le v 0
  rw [crossTail_of_apart b k ap, ex w _ _ k.profile b.profile, exc, sup_comm, Spec.rk_eq] at this
  refine eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left ?_ (c.factor w).width_pos)
  rw [rk_top, Nat.card_unique, Nat.cast_one]; linarith [rk_K_eq _ b.profile ((mass_mono b.profile (b.sup k).profile le_sup_left).trans m.le)]

theorem exists_curve {D : PrimeDivisors L Nat.Primes} (e : ∀ p, D.ord p =ᵐ[volume] c.ord p) (lie : Z'.Lie) :
    ∃ M : Motives.FullCurve D Z', (∀ w ψ, M.K w ψ = c.kernel w (ψ ∘ q)) ∧ (∀ ψ, M.energy ψ = c.energy (ψ ∘ q)) ∧
      (∀ p, p ∈ M.good ↔ ∀ᵐ v ∂placesOver D p, ∀ u ∈ c.stab v, Z.pos u = 0 → q u = 1) ∧
      ∀ p ∈ M.good, ∀ᵐ v ∂placesOver D p, q '' c.stab v = Subgroup.zpowers (M.frob (p, v)) := by
  choose θ me pos frob using exists_frob c q
  have law p : placesOver D p = volume.withDensity fun v => .ofReal (c.ord p v) := withDensity_congr_ae ((e p).fun_comp ENNReal.ofReal)
  have ae {p} {Q : L.Place → Prop} : (∀ᵐ v ∂placesOver D p, Q v) ↔ ∀ᵐ v, 0 < c.ord p v → Q v := by simp [law, ae_withDensity_iff (measurable_ord c p).ennreal_ofReal]
  have ms {ψ} (o : IsOpenProfile ψ) := q.mass_comp o.2.measurable; have cs {ψ} (o : IsOpenProfile ψ) := q.comass_comp o.2.measurable
  have wd {ψ : Z' → ℝ} {w : ℕ} (o : IsOpenProfile ψ) (m : mass ψ < w) := c.width_factor (w := w) (mod_cast (mass_nonneg o.profile).trans_lt m)
  have lt {ψ : Z' → ℝ} {w : ℕ} (o : IsOpenProfile ψ) (m : mass ψ < w) : mass (ψ ∘ q) < (c.factor w).width := by rwa [ms o, wd o m]
  have op {ψ : Z' → ℝ} (o : IsOpenProfile ψ) := q.isOpenProfile o
  have rk_K {w : ℕ} {ψ : Z' → ℝ} (o : IsOpenProfile ψ) (m : mass ψ < w) : rk (c.kernel w (ψ ∘ q)) = 1 - mass ψ / w := by
    rw [← wd o m, one_sub_div (Factor.width_pos _).ne', ← ms o, ← rk_K_eq _ (op o).profile (lt o m).le, mul_div_cancel_left₀ _ (Factor.width_pos _).ne']
  have clopen {h : ℝ} (a b : ℝ) {U : Set Z'} (p : 0 < h) (k : IsClopen U) : c.energy (constIndicatorProfile h (Z'.pos ⁻¹' Ioo a b ∩ U) ∘ q) ≠ ⊤ := (energy_ne_top c).2 (by
    convert fin_strip c p a b (k.preimage q.hom.continuous) using 1; ext
    rw [← funext q.pos_hom]; rfl)
  refine (fun crossing_all chain_all apart_all => ⟨{
    rk_K, chain_all, apart_all
    good := {p | Unramified c q p}
    eventually_good := eventually_unramified c q lie
    frob x := θ x.1 x.2
    measurable_frob := measurable_from_prod_countable_right me
    pos_frob x := pos ..
    sites := ⋃ w, (c.factor w).sites
    countable := countable_iUnion fun _ => Factor.countable _
    K w ψ := c.kernel w (ψ ∘ q)
    on_K w ψ := On.mono (Factor.on_K ..) (subset_iUnion (fun w => (c.factor w).sites) w)
    K_sup o o' _ := Factor.K_sup _ (op o).profile (op o').profile
    energy ψ := c.energy (ψ ∘ q)
    energy_smul u _ p := by
      obtain ⟨u, rfl⟩ := q.surjective u
      rw [q.exp_hom, ← energy_smul c p]; congr 1; ext; simp [Flow.shift]
    energy_clopen := clopen
    energy_band a b p := by simpa using clopen a b p isClopen_univ
    energy_strip ξ g p _ := clopen _ _ p (Motives.FullCurveStrips.isClopen_phase g)
    exists_smooth o k p := by simpa only [energy_ne_top] using exists_smooth c q o k p
    bdl_K o m := .trans ⟨fun b => Factor.finite_of_bundle₂ _ (op o) (lt o m) le_rfl (by simpa [Factor.T_width]), Factor.bundle_kernel_of_finite _⟩ (energy_ne_top c).symm
    ht_K o m f := by
      rw [energy_ne_top] at f
      have := Factor.ht_K_T _ f (lt o m) le_rfl
      rw [Factor.T_width] at this; simpa [Curve.energy, f, f.nonneg, wd o m, ms o, cs o] using this
    slopes_K o _ b l := cs o ▸ Factor.comass_mul_le _ (op o) b l
    crossing_all
    crossing p good := (crossing_all p good).mono fun _ h w ψ α o o' _ => h w ψ α o o'
    conj_frob p good := law p ▸ (frob p good).conj
    equidistributed f co k := by simpa only [law] using equidistributed pos ((eventually_unramified c q lie).mono frob) co k
    chain p good w n := (chain_all p good w n).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono fun _ => Motives.FullCurveStrips.vanishes⟩
    apart p good := (apart_all p good).mono fun _ h w => Motives.FullCurveStrips.apart (K := fun ψ => c.kernel w (ψ ∘ q)) rk_K
      (fun o o' _ => Factor.K_sup _ (op o).profile (op o').profile) (h w)
    one_class p good := ((frob p good).one_class good).imp fun _ => ae.2 },
    fun _ _ => rfl, fun _ => rfl, fun p => (unramified_iff c q).trans ae.symm, fun p good => ae.2 (frob p good).image_stab⟩)
    (fun p good => ae.2 ?_) (fun p _ w n => ?_) fun p good => ae.2 ?_
  · filter_upwards [ae_over c p, (frob p good).2, e p] with v ov f e pos w ψ α o o' m h n l
    rw [e]; exact (ov pos).redLE (op o) (op o') (ms o ▸ m) n fun u m e z p => by simpa [f pos u m e] using l _ p
  · obtain ⟨T, anti, const, rank, h⟩ := exists_chain c p n
    refine ⟨T, anti, fun a => ⟨(const a).1, On.mono (const a).2 (subset_iUnion (fun w => (c.factor w).sites) w)⟩, rank, ae.2 ?_⟩
    filter_upwards [h, e p] with v k e pos a h ξ α o m n le l
    rw [e]; refine k pos a h ξ _ (op o).profile (ms o ▸ m) n.le (fun z => (le _).trans (show intervalSlab Z' .. ≤ _ from ?_)) l.1
    have := Real.log_two_gt_d9.trans_le (Real.log_le_log two_pos (two_le p))
    simp only [intervalSlab_apply, q.pos_hom]; grind
  · filter_upwards [ae_apart c p, (unramified_iff c q).1 good] with v h u pos w ξ φ ψ o o' m z near
    exact h pos w ξ _ _ (op o) (op o') ((ms (o.sup o')).trans_lt m) (fun z p => q.pos_hom z ▸ near _ p) fun x m e y => by simpa [u pos x m e] using congrFun z (q y)

instance : PrimeCrossings c where
  measurable_ord := measurable_ord c
  ord_nonneg := ord_nonneg c
  integral_ord := integral_ord c
  regular_ord p _ := regular_ord c p
  ord_disjoint {p r} ne := by
    filter_upwards [ae_over c p, ae_over c r] with v h k
    by_contra! z
    exact ne (prime_eq (n := 1) one_ne_zero (by
      simpa using hasLength_unique (h ((ord_nonneg ..).lt_of_ne' z.1)).length (k ((ord_nonneg ..).lt_of_ne' z.2)).length))
  ord_pos_iff p := by filter_upwards [ae_over c p, c.isLocal] with v o h using ⟨(o · |>.length), h.ord_pos⟩
  kernel_le p := (ae_over c p).mono fun _ o pos _ _ _ q b m _ => (o pos).redLE q b m
  exists_steady p _ := exists_steady c p
  ord_eq := ord_eq
  exists_curve q := exists_curve c q

end Crossings

theorem Curve.Arithmetic.primeCrossings {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c]
    [GraphBoxes c] (h : c.Arithmetic) : PrimeCrossings c :=
  have := GaussianFoundations.Zeros.riemann Main.riemann; have := Crossings.arith h; inferInstance

end GaussianFoundations

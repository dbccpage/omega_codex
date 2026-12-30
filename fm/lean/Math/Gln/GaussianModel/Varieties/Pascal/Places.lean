import Gln.GaussianModel.Varieties.Pascal.Germs

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Motives.Fields Filter Topology MeasureTheory Setting Ground Real
open Maass (ulim HasLim)
open GaussianFoundations.Motives (GalQ)
open RankTwoForms.Planes (Width Frame Adm Entries)

variable [Ground] {α β J C I : Type} [Fintype α] [Fintype β] [Finite J] {f : Filter I} {v : I → L.Place}

local notation "𝓕" => formulas (constants L) (lines matrices)

instance instHasLimToFunVal {ι : Type} [Finite ι] (X : L.Sub ι) : HasLim fun i => val (v i) X := .point (X := fun _ => X) (point <| v ·)

theorem Lossless.exists_limit {N : SubField L} (h : Lossless f (fun i => val (v i)) N.toClass) {𝒰 : Ultrafilter I} (le : 𝒰 ≤ f) :
    ∃ σ : PartialFieldEmb N (Maass.FieldUltraproduct 𝒰 (Fib <| v ·)), ∀ {ι : Type} [Finite ι] (X : L.Sub ι), σ X = ulim 𝒰 fun i => val (v i) X := by
  let x := Point.ulim 𝒰 (point <| v ·)
  refine ⟨(x.toPPoint N).toPartialFieldEmb fun _ _ X Y a b => ?_, fun _ => rfl⟩
  have : dist (x X) (x Y) = _ := tendsto_nhds_unique (Maass.tendsto_dist_ultralimit 𝒰 (fun i => val (v i) X) fun i => val (v i) Y) ((h a b).mono_left le)
  simp [rk_sup_eq_dist, this]

theorem Lossless.closure (h : Lossless f (fun i => val (v i)) 𝓕) : Lossless f (fun i => val (v i)) Kbar.toClass := by
  refine fun ι _ X Y x y => (tendsto_iff_ultrafilter ..).2 fun 𝒰 le => ?_
  obtain ⟨σ, lim⟩ := Lossless.exists_limit (v := v) (N := Θ.field) (fun _ _ X Y a b => by
    simpa only [map_along (f := (val _ ·)) (val_perm _ · _), Emb.dist_eq] using h (theta_le a) (theta_le b)) le
  obtain ⟨_, _, _, ⟨i⟩⟩ := Moduli.Tripod.exists_complete (Maass.FieldUltraproduct 𝒰 (Fib <| v ·))
  obtain ⟨Ω, _, _, j, τ, e⟩ := ((Theory.out L).facts galExt (rich Θ.constants_le)).extend ((i.toPartialFieldEmb ⊤).comp σ fun _ _ _ _ => trivial)
  obtain ⟨g, k⟩ := galExt.action.conjugate τ.toSitedFieldEmbedding.toPoint (((j.comp i).toPoint.comp (.ulim 𝒰 (point <| v ·))).after Kbar.incl)
    fun _ _ X m => ((e (galExt.fixed_action.le m)).trans (congrArg (j <| i ·) (lim _))).symm
  obtain ⟨X, rfl⟩ := Kbar.exists_incl x; obtain ⟨Y, rfl⟩ := Kbar.exists_incl y
  convert Maass.tendsto_dist_ultralimit 𝒰 (fun i => val (v i) (Kbar.incl X)) fun i => val (v i) (Kbar.incl Y) using 2
  exact .symm (((j.comp i).dist_eq ..).symm.trans ((congrArg₂ dist (k X) (k Y)).trans (by simp [-PartialFieldEmb.toFEmb_apply])))

theorem Lossless.tendsto_formRank (h : Lossless f (fun i => val (v i)) 𝓕) (A : Matrix α β (J ⊕ C)) (l) (y : C → F) (ξ) (m : J × Bool → Mark) :
    Tendsto (fun i => formRank A l (fun j => val (v i) (line matrices ξ (m j))) fun c => val (v i) (graphIn (y c))) f
      (𝓝 (formRank A l (line matrices ξ <| m ·) (graphIn <| y ·))) := (tendsto_iff_ultrafilter ..).2 fun 𝒰 le => by
  obtain ⟨σ, e⟩ := h.closure.exists_limit le
  rw [← formRank_of_models σ A l y (B := fun j => ulim 𝒰 fun i => val (v i) (line matrices ξ (m j))) fun _ M k => by
    simpa only [e, point_apply] using Alike.ulim 𝒰 (A := fun i j => val (v i) (M j)) (le (k.alike_point (point <| v ·) h))]
  simp only [e]; exact Pascal.tendsto_formRank A l 𝒰 _ _

theorem value_zero (v) : value v 0 = (0 : (Fib v).Map Unit Unit).graph := Maass.Reduction.ValuationRanks.Valuations.HasValue.zero

theorem vanishesAt_iff {v x} (h : Adm x) : VanishesAt v (number x) ↔ HasValue (val v) (num matrices x) 0 := by
  rw [VanishesAt, value_zero, number_eq (anyFrame matrices (.N τ)) h, value, toMap_rows]; simp [HasValue, num]

theorem actsAt_of {v O} (h : ∀ ⦃Q⦄ (𝔉 : Frame matrices Q) ⦃a⦄, Entries Adm a → (∀ᶠ i in τ.𝒰, ∀ r s, a i r s ∈ O) → ∃ u, HasValue (val v) (𝔉.act a) u) : ActsAt v O :=
  fun _ 𝔉 _ a m => by simpa only [IntegralAt, value, toMap_rows] using! h 𝔉 a.transpose (m.mono fun _ m _ _ => m _ _)

theorem isGood_of {l : Filter (L.Place × Z)} (calm : Lossless l (fun x => val x.1) 𝓕) (fixes : ∀ᶠ x in l, Fixes x.2 x.1 ∧ 1 ≤ modulus x.2)
    (acts : ∀ d ≠ 0, ∀ᶠ x in l, ActsAt x.1 (away d) ∧ ∃ m : τ → ℕ, Adm (fun i => (m i : Qbar)) ∧ (∀ᶠ i in τ.𝒰, 0 < m i ∧ (m i).Coprime d) ∧ HasValue (val x.1) (num matrices (m ·)) 0)
    (period : ∀ ξ m, ∀ᶠ x in l, val x.1 (line matrices (ξ + x.2.1.toAdd) (conj (galOf x.2) m)) = val x.1 (line matrices ξ m)) : IsGood germsOf (galOf ·) l := by
  refine ⟨fixes.mono fun _ => And.left, fixes.mono fun _ => And.right, fun n => (acts _ n).mono fun _ => And.left, fun {d} n => (acts _ n).mono fun x ⟨_, m, a, c, z⟩ => ?_,
    fun a b => calm.closure a b, fun {Λ α β} _ _ _ _ A u b ε pos e => ?_⟩
  · have e : ∀ᶠ i in τ.𝒰, (m i : Qbar) = (if 0 < m i ∧ (m i).Coprime d then m i else 1 : ℕ) := c.mono fun _ c => by rw [ite_eq_left c]
    exact ⟨_, a.congr e, fun i => by split; exacts [‹_›, by simp], (vanishesAt_iff (a.congr e)).2 (num_congr (W := matrices) a e ▸ z)⟩
  obtain ⟨J, _, s, A, rfl⟩ := exists_finite A
  rw [lineRank_eq A s id pos]
  filter_upwards [Metric.tendsto_nhds.1 (calm.tendsto_formRank A (fun j => name (s j).1) id (log b) (markOf s)) ε e,
    eventually_all.2 fun j => period (log b) (markOf s j)] with ⟨v, w⟩ near period
  intro z n P ratio off
  refine near.le.trans_eq' (congrArg (dist · _) (.symm (.trans ?_ ((relRank_legs A (fun j => ((s j).1, galOf (z (s j).1) (s j).2.1, (s j).2.2)) (point v) (exact_val v)
    (toMap <| toOps ·) P (fun k => log b + (z k).1.toAdd) (fun k => by rw [exp_add, exp_log pos]; exact ratio k)
    fun p q c e => by rw [graph_toOps, ← Ground.lies_iff]; exact off p q c (by simp [e])).trans ?_))))
  · unfold rankAt; congr! 3 with p q; simp only [Matrix.map_apply]; cases A p q <;> rfl
  simp only [point_apply, graph_toOps, id]; congr! 2 with j
  obtain ⟨j, _ | _⟩ := j <;> by_cases h : (s j).1 ∈ u <;> simp only [markOf, z, h, ↓reduceIte]
  exacts [period (j, false), by simp, period (j, true), by simp]

theorem exists_lossless_remote_places : ∃ (I : Type) (f : Filter I) (_ : f.NeBot) (v : I → L.Place), Lossless f (fun i => val (v i)) 𝓕 ∧
    ∀ i, Remote matrices (v i) ∧ ∃ t > 0, Between matrices (v i) t 2⁻¹ := by
  classical
  choose x large v remote band near using fun i : Finset (ℝ × Mark) × ℕ =>
    ((eventually_ge_atTop (i.2 : ℝ)).and (eventually_place matrices i.1 (Nat.one_div_pos_of_nat (α := ℝ) (n := i.2)))).exists
  refine ⟨_, atTop ×ˢ atTop, inferInstance, v, lossless_formulas (fun _ => exact_val _) fun α _ l m K k => ?_, fun i => ⟨remote i, band i⟩⟩
  have lim := ((tendsto_finiteLine matrices (fun a => part (l a) (site (m a).1)) scaleOf (m · |>.2) k).comp
    (tendsto_atTop_mono large (tendsto_natCast_atTop_atTop.comp (tendsto_snd (f := atTop))))).congr_dist <| squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (((eventually_all.2 fun a => eventually_ge_atTop {m a}).prod_inl _).mono fun i h => near i _ scaleOf _ k (by simpa using h))
      (by simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_snd (f := (atTop : Filter (Finset (ℝ × Mark)))))).const_mul (Nat.card α : ℝ))
  have e v := meet_point (l := l) (A := (lines matrices <| m ·)) (K := K) (point v)
  simp only [point_apply] at e; simp only [loss, ← e, tendsto_sub_nhds_zero_iff]
  simpa only [lines, map_along (f := (val _ ·)) (val_perm _ · _), meet_leg, scaleOf_part] using lim

theorem Remote.actsAt {v} (h : Remote matrices v) (O) : ActsAt v O := actsAt_of fun _ 𝔉 _ a _ => h (.act 𝔉 a)

theorem isGood_of_lossless_remote (calm : Lossless f (fun i => val (v i)) 𝓕) (h : ∀ i, Remote matrices (v i) ∧ ∃ t > 0, Between matrices (v i) t 2⁻¹) :
    IsGood germsOf (galOf ·) (f.map (v ·, 1)) := by
  refine isGood_of (fun _ _ _ _ a b => tendsto_map' (calm a b)) (by simp [fixes_one]) (fun d n => eventually_map.2 (.of_forall fun i => ?_)) (by simp)
  obtain ⟨r, t, pos, z⟩ := h i
  refine ⟨r.actsAt _, _, admissible_primeIntervalProduct, (eventually_large pos (eventually_coprime n.bot_lt)).mono fun _ c => ⟨Finset.prod_pos fun _ m => (Finset.mem_filter.1 m).2.pos, ?_⟩, z⟩
  exact .prod_left fun p m => have m := Finset.mem_filter.1 m; (c p (Nat.lt_of_floor_lt (Finset.mem_Ioc.1 m.1).1) m.2).symm

theorem lossless_likely : Lossless (likely Θ.primes) (fun x => val x.2) 𝓕 := lossless_formulas (fun _ => exact_val _) fun α _ l m K k => by
  have e v l A := meet_point (l := l) (A := A) (K := K) (point v)
  have := tendsto_loss matrices (fun a => part (l a) (site (m a).1)) scaleOf (m · |>.2) k
  simp only [point_apply] at e; simp only [loss, ← e] at this ⊢
  simpa only [primes_eq, lines, map_along (f := (val _ ·)) (val_perm _ · _), meet_leg, scaleOf_part] using this

theorem tendsto_place : Tendsto Prod.fst Ground.frobenius (likely Θ.primes) := tendsto_inf_left tendsto_comap

theorem eventually_frobenius : ∀ᶠ x in Ground.frobenius, x.2.1.toAdd = log x.1.1 ∧ Fixes x.2 x.1.2 :=
  eventually_inf_principal.2 (.of_forall fun _ => .imp_left fun h => by rw [← h, modulus_apply, log_exp])

theorem tendsto_gal {θ} (s : matrices.splitting.Selects θ) : Tendsto (fun x => galOf x.2 * Flow.snd GalQ (θ.cls x.1)) Ground.frobenius (𝓝 1) := by
  refine tendsto_one fun X x => (tendsto_iff_ultrafilter ..).2 fun 𝒰 le => ?_
  have lim := ((continuous_translate x).tendsto _).comp (𝒰.map fun x => galOf x.2 * Flow.snd GalQ (θ.cls x.1)).le_nhds_lim
  have mem σ := field_le (translate_mem x 0 σ)
  generalize Ultrafilter.lim (X := GalQ) _ = σ at lim
  suffices dist X (translate matrices 0 σ X) ≤ 0 + 0 by rwa [← dist_le_zero.1 (this.trans_eq (add_zero 0))] at lim
  have place := tendsto_place.mono_left le
  refine le_of_tendsto_of_tendsto ((lossless_likely.closure (field_le x) (mem σ)).comp place)
    (((sharp_orbit x s).tendsto.comp (primes_eq ▸ place)).add (tendsto_iff_dist_tendsto_zero.1 lim)) (le (eventually_frobenius.mono fun y ⟨pos, fix⟩ => ?_))
  refine (dist_triangle ..).trans (add_le_add (le_of_eq ?_) ((val y.1.2).dist_le ..))
  simp only [Function.comp, orbit]
  rw [← fix (field_le (translate_mem x (Flow.pos _ (θ.cls y.1)⁻¹) _)), act_eq _ (translate_mem x _ _), translate_translate x]; simp [translate_zero x, θ.pos_cls, pos]

theorem eventually_part (s : Finset Qbar) {Q : Nat.Primes → L.Div → Subring Qbar → L.Place → Prop}
    (h : ∀ ⦃p V O⦄, Part matrices p V O → ∀ᵐ v, 0 < order V v → Q p V O v) : ∀ᶠ x in Ground.frobenius, ∃ V O, Q x.1.1 V O x.1.2 ∧
      ∀ a ∈ s, ∀ j, Raises O x.1.1 j a (galOf (x.2 ^ j) a) := by
  obtain ⟨θ, selects⟩ := matrices.splitting.exists_selects
  obtain ⟨n, rel, same⟩ := ((s.eventually_all.2 fun a _ => eventually_conj (f := atTop.curry cofinite) (P := fun (x : ℕ × Nat.Primes) m => ∀ 𝔭 φ,
    IsFrob x.2 𝔭 (GalQ.res (layer x.1) φ) → ∀ j, Option.Rel (Raises (localRing 𝔭) x.2 j) (conj (φ ^ j) m).1 m.1) eventually_rel (a, 0)) |> eventually_curry_iff.1).and
      (s.eventually_all.2 fun a _ => eventually_conj_eq (a, 0)) |>.exists
  have above : ∀ᶠ x in likely Θ.primes, ∃ 𝔭, IsFrob x.1 𝔭 (GalQ.res (layer n) (Flow.snd GalQ (θ.cls x))) ∧ Q x.1 (matrices.splitting.part n 𝔭) (localRing 𝔭) x.2 := by
    rw [primes_eq]; refine likely_order_pos.mp (likely_of_ae ((selects.above n).mono fun p above => ?_))
    filter_upwards [above, (withDensity_absolutelyContinuous ..).ae_le (ae_all_iff.2 fun 𝔭 : Ideles.Place (layer n) =>
      eventually_imp_distrib_left.2 fun m => h (part_localRing (p := p) (𝔭 := 𝔭) matrices m))] with v ⟨𝔭, f, le⟩ q pos using ⟨𝔭, f, q 𝔭 f.mem (pos.trans_le le)⟩
  filter_upwards [tendsto_place.eventually (above.and (tendsto_fst_likely.eventually rel)), (tendsto_gal selects).eventually (eventually_res n)] with x ⟨⟨𝔭, f, q⟩, rel⟩ one
  refine ⟨_, _, q, fun a m j => ?_⟩
  have := rel a m (galOf (x.2 ^ j)) 𝔭 _ f j
  rw [map_mul, mul_eq_one_iff_eq_inv] at one
  rw [← conj_mul, same a m _ 1 (by simp [one]), conj_one] at this
  exact Option.rel_some_some.1 this

theorem part_away {p : Nat.Primes} {d : ℕ} (co : d.Coprime p) : Part matrices p (matrices.splitting.div p) (away d) := by
  refine ⟨⟨matrices.splitting.div_nonneg p, matrices.splitting.divisorDegree_div p ▸ one_pos⟩, le_rfl, fun {x} adm mem => ?_⟩
  have ⟨K, _, _, e, _, box⟩ := adm
  obtain ⟨n, f, rfl⟩ := (RankTwoForms.Planes.Adm.eventually_layer e).exists
  obtain ⟨T, all⟩ := (Ideal.finite_factors (I := .span {(p.1 : NumberField.RingOfIntegers (layer n))}) (by simpa using p.2.ne_zero)).exists_finset
  simp only [Set.mem_ofPred, Ideal.dvd_span_singleton] at all
  rw [← matrices.splitting.sum_part T all]
  refine Finset.sum_induction_nonempty _ (matrices.Integral · x) (fun V V' a b => (a.union b).mono_on (fun z (h : V.1 z + V'.1 z ≠ 0) => not_and_or.1 fun e => h (by rw [e.1, e.2, add_zero])) (by simp))
    (Finset.nonempty_iff_ne_empty.2 fun e => by simpa [e, -Maass.AllFields.splitting_div, matrices.splitting.divisorDegree_div] using congrArg ddeg (matrices.splitting.sum_part T all)) fun 𝔭 m =>
    (part_localRing matrices ((all _).1 m)).integral adm ?_
  filter_upwards [box, mem] with i ⟨y, e, _⟩ (int : IsIntegral _ _)
  have unit : 𝔭.valuation (layer n) d = 1 := by
    obtain ⟨a, b, e⟩ := co.cast (R := NumberField.RingOfIntegers (layer n))
    rw [← map_natCast (algebraMap (NumberField.RingOfIntegers (layer n)) _), 𝔭.valuation_eq_one_iff_notMem]
    exact fun h => 𝔭.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ ((all _).1 m)))
  have le : Algebra.adjoin ℤ {(d : Qbar)⁻¹} ≤ subalgebraOfSubring (localRing 𝔭) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨(d : layer n)⁻¹, by simp [Valuation.mem_integer_iff, unit], by simp⟩)
  let iso := (𝔭.valuation (layer n)).integer.equivMapOfInjective (algebraMap _ Qbar) (RingHom.injective _)
  refine ⟨f y, (Valuation.integer.integers _).mem_of_integral ((isIntegral_algebraMap_iff (B := Qbar)).1 ?_), e⟩
  rw [← e] at int
  exact int.map_of_comp_eq (iso.symm.toRingHom.comp (Subalgebra.inclusion le).toRingHom) (.id _) (RingHom.ext fun _ => congrArg Subtype.val (iso.apply_symm_apply _))

theorem ae_vanishes (p : Nat.Primes) : ∀ᵐ v, 0 < order (matrices.splitting.div p) v → HasValue (val v) (num matrices fun i => (p.1 ^ τ.N i : ℕ)) 0 := by
  have z : 0 ≤ log p • matrices.splitting.div p := fun z => mul_nonneg (log_prime_pos p).le (matrices.splitting.div_nonneg p z)
  have z' : 0 ≤ log p • matrices.infty := fun z => mul_nonneg (log_prime_pos p).le (matrices.infty_nonneg z)
  filter_upwards [ae_tail_zero (Sheaf.ideal (log p • matrices.splitting.div p)), law_ideal z, order_smul (matrices.splitting.div_nonneg p) (log_prime_pos p).le] with v zero law e pos
  have : image v (Sheaf.ideal (log p • matrices.splitting.div p)) = ⊥ := by
    simpa [-Maass.AllFields.splitting_div, Places.tail, law, e, mul_pos (log_prime_pos p) pos, share] using zero.symm
  refine hasValue_zero (Frame.mor_act _ (entries_smul ?_)) z' z ?_ this
  · simpa [matrices.size_prime, smul_sub] using Maass.AllFields.SizeOn.pow (W := matrices) (Z := .univ) (p.1 : Qbar) (Width.N τ).ratio_self
  have e := congrArg (image v ·) (Sheaf.ideal_inf z' z)
  rw [show log p • matrices.infty ⊓ log p • matrices.splitting.div p = 0 from Subtype.ext (funext fun z =>
    (mul_min_of_nonneg _ _ (log_prime_pos p).le).symm.trans (mul_eq_zero_of_right _ congr($(matrices.infty_inf_div p).1 z))), image_sup, this] at e
  simpa using e.symm

theorem isGood_frobenius : IsGood germsOf (galOf ·) ((Ground.frobenius ×ˢ ⊤).map fun x : _ × ℕ => (x.1.1.2, x.1.2 ^ x.2)) := by
  have lift {P : L.Place × Z → Prop} (h : ∀ᶠ x in Ground.frobenius, ∀ j : ℕ, P (x.1.2, x.2 ^ j)) :
      ∀ᶠ x in (Ground.frobenius ×ˢ ⊤).map fun x : _ × ℕ => (x.1.1.2, x.1.2 ^ x.2), P x := by
    rw [eventually_map]; filter_upwards [h.prod_inl ⊤] with x h using h x.2
  refine isGood_of (fun _ _ _ _ a b => tendsto_map' ((lossless_likely a b).comp (tendsto_place.comp tendsto_fst)))
    (lift (eventually_frobenius.mono fun x h j => ⟨h.2.pow j, one_le_exp (by simp [h.1]; positivity)⟩)) (fun d n => lift ?_) fun ξ ⟨o, t⟩ => lift ?_
  · have : ∀ᶠ x in likely Θ.primes, d.Coprime x.1 ∧ ActsAt x.2 (away d) ∧ HasValue (val x.2) (num matrices fun i => (x.1.1 ^ τ.N i : ℕ)) 0 := by
      rw [primes_eq]; refine likely_order_pos.mp (likely_of_ae ((Motives.eventually_primes_iff.2 (eventually_coprime n.bot_lt)).mono fun p co => ?_))
      exact (withDensity_absolutelyContinuous ..).ae_le (((part_away co).ae_value.and (ae_vanishes p)).mono fun v h pos => ⟨co, actsAt_of (h.1 pos), h.2 pos⟩)
    filter_upwards [tendsto_place.eventually this] with x h j
    exact ⟨h.2.1, _, by simpa only [one_mul] using (Grows.pow (τ := τ) x.1.1.2.pos 1).adm, .of_forall fun _ => ⟨pow_pos x.1.1.2.pos _, h.1.symm.pow_left _⟩, h.2.2⟩
  have : Countable Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x)
  filter_upwards [eventually_frobenius, eventually_part o.toFinset
    (Q := fun p _ O v => ∀ (j : ℕ) o', Option.Rel (Raises O p j) o o' → val v (line matrices ξ (o, t)) = val v (line matrices (ξ + j * log p) (o', t))) fun _ _ _ h =>
      (ae_all_iff.2 fun j : ℕ => ae_all_iff.2 fun o' => eventually_imp_distrib_left.2 fun r => h.ae_val_eq (j := j) o o' r ξ t).mono fun _ h pos j o' r => h j o' r pos]
    with x ⟨pos, _⟩ ⟨_, O, h, r⟩ j
  simpa [pos, conj] using (h j (o.map (galOf (x.2 ^ j))) (by cases o; exacts [.none, .some (r _ (by simp) j)])).symm

end GaussianVarieties.Pascal

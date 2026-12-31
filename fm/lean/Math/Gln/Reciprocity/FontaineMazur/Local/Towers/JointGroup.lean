import Gln.Reciprocity.FontaineMazur.Local.Towers.Points
import Gln.Reciprocity.FontaineMazur.Local.Towers.Frobenius
import Gln.Reciprocity.FontaineMazur.Local.Towers.Independent
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.ReadingTheorem

noncomputable section

open MeasureTheory Set Filter Topology Function FontaineMazurTheory.Monodromy FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ p : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} {σ : PadicAlgCl ℓ →+* ℂ}
  {w : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → ℕ} {list : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)} {Λ : DepthSpace} {G : Ground Λ} {V : Places Λ}
  {K J : Type} [Group K] [CompactGroup K] [Group J] [CompactGroup J] {F : Frobenius V.primes K}
  {π : ∀ U : OpenNormalSubgroup Gal(Ω/ℚ), K →* Gal(Ω/ℚ) ⧸ U.toSubgroup} {f : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → K → ℂ}

variable (bad F π) in
structure IsJoint (a : J →* K) (b : J →* Gal(Ω/ℚ)) (F' : Frobenius V.primes J) : Prop where
  embedding : IsClosedEmbedding (a.prod b)
  onto_left : Surjective a
  onto_right : Surjective b
  commutes : ∀ j (U : Level Ω), inertiaOutside Ω bad ≤ U.toSubgroup → π U (a j) = b j
  left : ∀ p, p.Prime → p ∉ bad → ∀ C, MeasurableSet C → F'.above p (a ⁻¹' C) = F.above p C
  right : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] [Algebra E Ω],
    LiesOver F' (AlgEquiv.restrictNormalHom E ∘ b) (V.galoisIn Ω E).toPlaces
  conj : ∀ p, p.Prime → ∀ᵐ j ∂F'.law p, ∃ τ, τ * Primes.frob Ω p * τ⁻¹ = b j

namespace Joint

theorem continuous_of_isOpen {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group B] [TopologicalSpace B]
    [ContinuousMul B] (q : A →* B) (h : IsOpen (q.ker : Set A)) : Continuous q :=
  continuous_of_tendsto_nhds_one _ <| tendsto_const_nhds.congr' <| eventually_of_mem (h.mem_nhds q.ker.one_mem) fun _ => Eq.symm

omit [IsGalois ℚ Ω] in
theorem continuous_restrict (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] [Algebra E Ω] :
    Continuous (AlgEquiv.restrictNormalHom E : Gal(Ω/ℚ) → _) := continuous_of_isOpen _ (Level.ofField Ω E).isOpen

theorem ae_over [MeasurableSpace Gal(Ω/ℚ)] [BorelSpace Gal(Ω/ℚ)] {L : Lifting V.primes} {s t} (gives : L.Gives s F)
    (meas : Measurable t) (fr : L.IsFrobeniusMap (Boxes.toClosure Ω) t) (hp : p.Prime) (good : p ∉ bad) {U : Level Ω}
    (le : inertiaOutside Ω bad ≤ U.toSubgroup) (h : ∀ ε > 0, Fine.Usually bad F (pure p) ε fun _ k (φ : Gal(Ω/ℚ)) => π U k = φ) :
    ∀ᵐ v ∂volume.restrict {v | L.prime v = p}, π U (s v) = t v := by
  have := L.isFiniteMeasure hp
  have log := Real.log_pos (Nat.one_lt_cast.2 hp.one_lt)
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_) measureReal_nonneg
  obtain ⟨N, ⟨C, mC, small, spec⟩, level, sub⟩ := ((h _ (div_pos pos log) hp good).and
    (show ∀ᶠ N in Fine.deepLevels Ω bad, Boxes.IsLevel bad N ∧ N ≤ U.toSubgroup from
      ⟨_, ⟨inferInstance, U.isOpen, le⟩, fun _ => .intro⟩)).exists
  have unram := level.notMem_ramified good
  let B (γ : Fine.Spot N p) := (AlgEquiv.restrictNormalHom (Boxes.fieldOf N) ∘ t) ⁻¹' {γ.1}
  have mB γ : MeasurableSet (B γ) := meas ((isOpen_discrete {γ.1}).preimage (continuous_restrict _)).measurableSet
  have int {A} (m : MeasurableSet A) : Integrable (A.indicator (1 : L.Place → ℝ)) (volume.restrict {v | L.prime v = p}) :=
    (integrable_const _).indicator m
  rw [div_mul_cancel₀ _ log.ne'] at small
  refine le_trans (le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_iUnion_fintype_le fun γ => s ⁻¹' C γ ∩ B γ).trans (Finset.sum_le_sum fun γ _ => le_of_eq ?_))) small
  · filter_upwards [ae_restrict_mem (L.measurableSet_prime p)] with v (e : _ = _) (ne : ¬_)
    subst e
    have pos := (fr.isFrobenius v hp).law_pos (Boxes.fieldOf N) hp
    refine mem_iUnion.2 ⟨⟨AlgEquiv.restrictNormalHom _ (t v), by simp [Registers.frobenii, pos, hp, unram]⟩,
      by_contra fun out => ne ((spec _ _ out).trans (QuotientGroup.eq.2 (sub (level.ker.le ?_)))), rfl⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact Boxes.restrict_liftFrob ..
  have e : Fine.spotDepth V γ = L.chartAt p ((B γ).indicator 1) :=
    (PlaceDepths.toPlaces_above_singleton ..).symm.trans (fr.chart_eq (Boxes.fieldOf N) hp unram _)
  have m := gives.1 (mC γ)
  beta_reduce
  rw [e, gives.2 hp (mC γ), ← Chart.map_inf _ (int m) (int (mB γ)), Chart.size_eq _ ((int m).inf (int (mB γ))),
    ← integral_indicator_one (m.inter (mB γ))]
  congr with v
  by_cases x : v ∈ s ⁻¹' C γ <;> by_cases y : v ∈ B γ <;> simp [-mem_preimage, x, y]

theorem exists_fibreProduct (R : ReadsList σ bad w list G F π f) :
    ∃ (J : Type) (_ : Group J) (_ : CompactGroup J) (a : J →* K) (b : J →* Gal(Ω/ℚ)), IsClosedEmbedding (a.prod b) ∧
      Surjective a ∧ Surjective b ∧
      ∀ x, x ∈ range (a.prod b) ↔ ∀ U : Level Ω, inertiaOutside Ω bad ≤ U.toSubgroup → π U x.1 = x.2 := by
  let ι := {U : Level Ω // inertiaOutside Ω bad ≤ U.toSubgroup}
  have : Nonempty ι := ⟨default, le_top⟩
  let Z (U : ι) := ((π U).comp (.fst K Gal(Ω/ℚ))).eqLocus ((QuotientGroup.mk' U.1.toSubgroup).comp (.snd K _))
  have closed U : IsClosed (Z U : Set (K × Gal(Ω/ℚ))) :=
    have := QuotientGroup.discreteTopology U.1.isOpen
    isClosed_eq (continuous_of_isOpen _ (R.isOpen U.1 U.2)).fst' QuotientGroup.continuous_mk.snd'
  have meets {C : Set (K × Gal(Ω/ℚ))} (hC : IsClosed C) (ne : ∀ U, (C ∩ Z U).Nonempty) : ∃ x : ↥(⨅ U, Z U), x.1 ∈ C := by
    have mono {U U' : ι} (le : U.1 ≤ U'.1) : C ∩ Z U ⊆ C ∩ Z U' := fun x => .imp_right (R.compatible _ _ U.2 le x.1 x.2)
    obtain ⟨x, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun U => C ∩ Z U)
      (fun U U' => ⟨⟨U.1 ⊓ U'.1, le_inf U.2 U'.2⟩, mono inf_le_left, mono inf_le_right⟩) ne
      (fun U => (hC.inter (closed U)).isCompact) fun U => hC.inter (closed U)
    exact ⟨⟨x, Subgroup.mem_iInf.2 fun U => (mem_iInter.1 h U).2⟩, (mem_iInter.1 h this.some).1⟩
  have all : IsClosed ((⨅ U, Z U : Subgroup _) : Set (K × Gal(Ω/ℚ))) := by rw [Subgroup.coe_iInf]; exact isClosed_iInter closed
  have : CompactSpace ↥(⨅ U, Z U) := isCompact_iff_compactSpace.1 all.isCompact
  have := all.isClosedEmbedding_subtypeVal.metrizableSpace
  borelize ↥(⨅ U, Z U)
  let T := TowerGroup.ofCompact ↥(⨅ U, Z U)
  refine ⟨↥(⨅ U, Z U), _, { T with }, (MonoidHom.fst ..).comp (Subgroup.subtype _), (MonoidHom.snd ..).comp (Subgroup.subtype _),
    all.isClosedEmbedding_subtypeVal, fun k => ?_, fun γ => ?_, fun x => ⟨?_, fun h => ⟨⟨x, Subgroup.mem_iInf.2 fun U => h U.1 U.2⟩, rfl⟩⟩⟩
  · exact meets (isClosed_eq continuous_fst continuous_const) fun U => ⟨(k, (π U k).out), rfl, (QuotientGroup.out_eq' _).symm⟩
  · exact meets (isClosed_eq continuous_snd continuous_const) fun U => (R.onto U.1 U.2 γ).elim fun k e => ⟨(k, γ), rfl, e⟩
  · rintro ⟨j, rfl⟩ U le; exact Subgroup.mem_iInf.1 j.2 ⟨U, le⟩

theorem exists_isJoint (R : ReadsList σ bad w list G F π f) (h : ∀ p, p.Prime → p ∉ bad → ∀ U : Level Ω,
      inertiaOutside Ω bad ≤ U.toSubgroup → ∀ ε > 0, Fine.Usually bad F (pure p) ε fun _ k (φ : Gal(Ω/ℚ)) => π U k = φ) :
    ∃ (J : Type) (_ : Group J) (_ : CompactGroup J) (a : J →* K) (b : J →* Gal(Ω/ℚ)) (F' : _), IsJoint bad F π a b F' := by
  classical
  borelize Gal(Ω/ℚ)
  obtain ⟨J, _, _, a, b, emb, sa, sb, iff⟩ := exists_fibreProduct R
  have ca : Continuous a := emb.continuous.fst
  have cb : Continuous b := emb.continuous.snd
  obtain ⟨L, -⟩ := Lifting.exists_mem V.primes 0
  obtain ⟨s, gives, -⟩ := L.exists_gives F (A := fun _ _ => True) fun _ _ => .of_forall fun _ => trivial
  obtain ⟨t, meas, fr⟩ := L.exists_isFrobeniusMap (Boxes.toClosure Ω)
  obtain ⟨u, mu, eb, ea⟩ : ∃ u : L.Place → J, Measurable u ∧ b ∘ u = t ∧ ∀ v, (s v, t v) ∈ range (a.prod b) → a (u v) = s v := by
    obtain ⟨c, mc, hc⟩ := exists_borel_section emb.continuous
    obtain ⟨d, md, hd⟩ := exists_borel_section cb
    have m := gives.1.prodMk meas
    refine ⟨fun v => if (s v, t v) ∈ range (a.prod b) then c (s v, t v) else d (t v),
      .ite (m emb.isClosed_range.measurableSet) (mc.comp m) (md.comp meas), funext fun v => ?_, fun v k => ?_⟩
    · simp only [comp_apply]; split_ifs with k
      exacts [congrArg Prod.snd (hc _ k), hd _ (sb _)]
    · simp only [if_pos k]; exact congrArg Prod.fst (hc _ k)
  obtain ⟨F', gives'⟩ := L.exists_frobenius mu
  refine ⟨J, _, _, a, b, F', emb, sa, sb, fun j => (iff _).1 ⟨j, rfl⟩, fun p hp good C m => ?_, fun E _ _ _ _ p good C m => ?_, fun p hp => ?_⟩
  · have := L.isFiniteMeasure hp
    rw [gives.2 hp m, gives'.2 hp (ca.measurable m)]
    refine Chart.congr_ae _ ((integrable_const _).indicator (mu (ca.measurable m))) ?_
    have each (U : Level Ω) (le : inertiaOutside Ω bad ≤ U.toSubgroup) := ae_over (π := π) gives meas fr hp good le (h p hp good U le)
    filter_upwards [ae_all_iff.2 fun U => eventually_imp_distrib_left.2 (each U)] with v k
    simp [indicator_apply, ea v ((iff _).2 k)]
  · subst eb
    exact (fr.chart_eq E good.1 good.2 _).trans (gives'.2 good.1 (((continuous_restrict E).comp cb).measurable m)).symm
  · subst eb
    refine (gives'.ae_iff hp (cb.measurable (isCompact_range (f := fun τ => τ * Primes.frob Ω p * τ⁻¹) (by fun_prop)).measurableSet)).2 ?_
    filter_upwards [ae_restrict_mem (L.measurableSet_prime p)] with v (e : _ = _)
    subst e
    exact fr.conj v hp

theorem eventually_notMem (bad : Finset ℕ) : ∀ᶠ p in atTop, p ∉ bad := Nat.cofinite_eq_atTop ▸ bad.eventually_cofinite_notMem

open Real in
theorem isThick [IsAlgClosed Ω] {Q : Type} [Group Q] {q : Gal(Ω/ℚ) →* Q} (h : IsList bad q w list) :
    IsThick (nearOne σ bad w list ⊓ comap (Primes.frob Ω) (𝓝 1)) := by
  refine ⟨?_⟩
  rintro _ ⟨s, ⟨U, _, ε, pos, sub⟩, t, ⟨O, hO, sub'⟩, rfl⟩
  have := h.finite.to_subtype
  choose H _ ar _ using fun τ : list => h.member τ τ.2
  obtain ⟨δ, hδ, share⟩ := exists_share ar σ (inter_mem U.mem_nhds_one hO) pos
  refine ⟨δ, hδ, fun c hc => ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually (share _ (one_lt_exp_iff.2 hc)),
    (eventually_all_finset bad).2 fun p _ => tendsto_exp_atTop.eventually_gt_atTop (p : ℝ)] with x hx large
  rw [log_exp, ← exp_add, add_comm, Finset.sum_filter] at hx
  refine hx.trans (Finset.sum_le_sum fun p hp => ?_)
  obtain ⟨prime, ge, -⟩ := Primes.mem_between.1 hp
  split_ifs with near
  · rw [indicator_of_mem (mem_inter (sub ⟨prime, fun mem => (large p mem).not_ge ge,
      fun φ hφ => (near φ hφ.3).imp (·.1) fun h τ hτ => h ⟨τ, hτ⟩⟩) (sub' (near _ (Primes.isFrobenius_frob Ω prime)).1.2)),
      Pi.one_apply, mul_one]
  · exact mul_nonneg (Primes.weight_nonneg p) (indicator_nonneg (fun _ _ => zero_le_one) p)

end Joint

namespace IsJoint

variable {a : J →* K} {b : J →* Gal(Ω/ℚ)} {F' : Frobenius V.primes J} (j : IsJoint bad F π a b F')
include j

theorem continuous_left : Continuous a := j.embedding.continuous.fst

theorem continuous_right : Continuous b := j.embedding.continuous.snd

theorem law_left (good : p ∉ bad) {C : Set K} (m : MeasurableSet C) : (F'.law p).real (a ⁻¹' C) = (F.law p).real C := by
  by_cases hp : p.Prime
  · rw [← F.size_above_div p m, ← F'.size_above_div p (j.continuous_left.measurable m), j.left p hp good C m]
  · simp [Frobenius.law_eq_zero _ hp]

theorem ae_left (good : p ∉ bad) {A : K → Prop} (h : ∀ᵐ k ∂F.law p, A k) : ∀ᵐ x ∂F'.law p, A (a x) := by
  obtain ⟨C, sub, m, null⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine measure_mono_null (preimage_mono (f := a) sub) ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 ?_)
  simp [j.law_left good m, measureReal_eq_zero_iff, null]

theorem ae_isFrobenius (hp : p.Prime) : ∀ᵐ x ∂F'.law p, Primes.IsFrobenius p (b x) :=
  (j.conj p hp).mono fun _ ⟨τ, e⟩ => e ▸ (Primes.isFrobenius_frob Ω hp).conj τ

theorem le_law (N : Level Ω) (hp : p.Prime) (good : p ∉ Primes.ramified N.Fixed) {φ} (fr : Primes.IsFrobenius p φ) :
    (Fintype.card Gal(N.Fixed/ℚ) : ℝ)⁻¹ ≤ (F'.law p).real (N.res ∘ b ⁻¹' {N.res φ}) := by
  have pos := fr.law_pos N.Fixed hp
  rw [← F'.size_above_div p ((N.continuous_res.comp j.continuous_right).measurable (.singleton _)),
    ← j.right N.Fixed p ⟨hp, good⟩ _ (.singleton _), PlaceDepths.toPlaces_above_singleton, PlaceDepths.size_eq _ hp good,
    mul_div_cancel_left₀ _ (Real.log_pos (Nat.one_lt_cast.2 hp.one_lt)).ne', inv_le_iff_one_le_mul₀' (by positivity),
    ← Primes.sum_law N.Fixed hp, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun g _ => (le_or_gt _ 0).elim (·.trans pos.le) fun k => ?_
  obtain ⟨c, rfl⟩ := isConj_iff.1 (Primes.isConj_of_law_pos good pos k)
  exact (Primes.law_conj ..).le

variable [IsAlgClosed Ω] {Q : Type} [Group Q] {q : Gal(Ω/ℚ) →* Q} (h : IsList bad q w list) (gen : F.Generates (nearOne σ bad w list))
include h gen

theorem eq_top {S : Subgroup J} (closed : IsClosed (S : Set J)) (sub : F'.support ⊆ S) : S = ⊤ := by
  have ca := j.continuous_left
  have cb := j.continuous_right
  have null {C} (hC : IsClosed C) (out : ∀ x ∈ C, x ∉ S) := F'.tendsto_law_of_disjoint hC (disjoint_left.2 fun x m k => out x m (sub k))
  have onto k : k ∈ S.map a := by
    refine closure_minimal ((Subgroup.closure_le (S.map a)).2 fun k m => by_contra fun out => ?_) (ca.isClosedMap _ closed) (gen.dense k)
    obtain ⟨U, hU, cl, le⟩ := exists_mem_nhds_isClosed_subset ((ca.isClosedMap _ closed).compl_mem_nhds out)
    exact m U hU ((null (cl.preimage ca) fun x m k => le m ⟨x, k, rfl⟩).congr' <|
      (Joint.eventually_notMem bad).mono fun p good => j.law_left good cl.measurableSet)
  suffices a.ker ≤ S from top_unique fun x _ => (Subgroup.comap_map_eq_self this).le (onto _)
  intro x (one : a x = 1)
  by_contra out
  let B := (S ⊓ a.ker).map b
  have notMem : b x ∉ B := fun ⟨y, m, e⟩ => out (j.embedding.injective (Prod.ext (m.2.trans one.symm) e) ▸ m.1)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((cb.isClosedMap _ (closed.inter (isClosed_singleton (x := 1).preimage ca))).isOpen_compl.preimage (continuous_const_mul (b x)))
    (by rw [mem_preimage, mul_one]; exact notMem)
  let B' := B ⊔ N.toSubgroup
  have clopen : IsClosed (b ⁻¹' (B' : Set _)ᶜ) := (Subgroup.isOpen_mono le_sup_right N.isOpen).isClosed_compl.preimage cb
  let M : Level Ω := ⟨⟨B'.normalCore, Subgroup.isOpen_mono (Subgroup.normal_le_normalCore.2 le_sup_right) N.isOpen⟩, B'.normalCore_normal⟩
  suffices inertiaOutside Ω bad ≤ M.toSubgroup by
    have e := j.commutes x M this
    rw [one, map_one] at e
    obtain ⟨y, my, z, mz, e⟩ := Subgroup.mem_sup_of_normal_right.1 (B'.normalCore_le ((QuotientGroup.eq_one_iff _).1 e.symm))
    exact hN (inv_mem mz) (show b x * z⁻¹ ∈ B by rwa [← e, mul_inv_cancel_right])
  obtain ⟨U, hU, cl, le⟩ := exists_mem_nhds_isClosed_subset ((ca.isClosedMap _ (closed.inter clopen)).compl_mem_nhds (x := 1)
    fun ⟨y, m, e⟩ => m.2 (Subgroup.mem_sup_left ⟨y, ⟨m.1, e⟩, rfl⟩))
  have lim := ((null ((cl.preimage ca).inter clopen) fun y m k => le m.1 ⟨y, ⟨k, m.2⟩, rfl⟩).mono_left inf_le_right).add (gen.tendsto_one U hU)
  refine Independent.inertiaOutside_le_of_nearOne σ M h ?_
  filter_upwards [lim.eventually_lt_const (u := (Fintype.card Gal(Level.Fixed N/ℚ) : ℝ)⁻¹) (by rw [add_zero]; positivity),
    mem_inf_of_right (Joint.eventually_notMem bad), mem_inf_of_right (Joint.eventually_notMem (Primes.ramified (Level.Fixed N)))]
    with p lt good unram hp γ
  by_contra off
  rw [← j.law_left good cl.measurableSet.compl] at lt
  refine lt.not_ge ((j.le_law N hp unram ((Primes.isFrobenius_frob Ω hp).conj γ)).trans
    ((measureReal_mono (fun y (e : Level.res N (b y) = _) => ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)))
  refine (em (a y ∈ U)).imp_left fun m => ⟨m, fun k => off ((B'.mul_mem_cancel_left (inv_mem k)).1 (Subgroup.mem_sup_right ?_))⟩
  exact (Level.res_eq_one N).1 (by rw [map_mul, map_inv, e, inv_mul_cancel])

theorem generates : F'.Generates (nearOne σ bad w list ⊓ comap (Primes.frob Ω) (𝓝 1)) where
  thick := Joint.isThick h
  dense x := (j.eq_top h gen (Subgroup.isClosed_topologicalClosure _) (Subgroup.subset_closure.trans subset_closure)).ge trivial
  tendsto_one U hU := by
    rw [j.embedding.nhds_eq_comap, map_one] at hU
    obtain ⟨W, hW, sub⟩ := hU
    obtain ⟨A, B, oA, mA, oB, mB, le⟩ := (mem_nhds_prod_iff' (x := (1 : K)) (y := (1 : Gal(Ω/ℚ)))).1 hW
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oB mB
    refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_
      ((gen.tendsto_one A (oA.mem_nhds mA)).mono_left (inf_le_inf_right _ inf_le_left))
    filter_upwards [mem_inf_of_right (Joint.eventually_notMem bad),
      mem_inf_of_left (mem_inf_of_right (preimage_mem_comap N.mem_nhds_one))] with p good split
    by_cases hp : p.Prime
    swap; · simp [Frobenius.law_eq_zero _ hp]
    rw [← j.law_left good oA.measurableSet.compl]
    exact ENNReal.toReal_mono (measure_ne_top _ _) <| measure_mono_ae <| (j.conj p hp).mono fun x ⟨τ, e⟩ out m =>
      out (sub (le ⟨m, hN (show b x ∈ N.toSubgroup from e ▸ N.isNormal'.conj_mem _ split τ)⟩))

end IsJoint

end FontaineMazurTheory.Local

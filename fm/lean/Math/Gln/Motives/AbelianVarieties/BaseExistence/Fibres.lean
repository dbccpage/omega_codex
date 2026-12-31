import Gln.Motives.AbelianVarieties.BaseExistence.PlacesBelow

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open ShtukaTheory (AlgebraicPrime)
open scoped Pointwise
variable {n : ℕ} {f : AlgebraicPrime → ℝ}

theorem eq_of_forall_below {u u' : AlgebraicPrime} (h : ∀ n, below n u = below n u') : u = u' :=
  AlgebraicPrime.ext (p_eq_of_below (h 0)) (AbsoluteValue.ext fun x =>
    let ⟨n, m⟩ := exists_mem_layer x; abs_eq_of_below (h n) ⟨x, m⟩)

theorem eventually_congr (h : AlgebraicPrime.LocConst f) (b : AlgebraicPrime) :
    ∀ᶠ n in atTop, ∀ g g' : ShtukaTheory.GalQ, below n (g • b) = below n (g' • b) → f (g • b) = f (g' • b) := by
  let C (n : ℕ) : Set (ShtukaTheory.GalQ × ShtukaTheory.GalQ) := {x | below n (x.1 • b) = below n (x.2 • b) ∧ f (x.1 • b) ≠ f (x.2 • b)}
  have anti {n m} (l : n ≤ m) : C m ⊆ C n := fun x hx => ⟨below_eq_of_le l hx.1, hx.2⟩
  have closed n : IsClosed (C n) := by
    have a := ((locConst_below n).map₂ h Prod.mk).isLocallyConstant b
    have c := (a.comp_continuous continuous_fst).prodMk (a.comp_continuous continuous_snd)
    exact ⟨c {y | y.1.1 = y.2.1 ∧ y.1.2 ≠ y.2.2}ᶜ⟩
  obtain ⟨N, hN⟩ : ∃ N, ¬ (C N).Nonempty := by
    by_contra! ne
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun n => anti n.le_succ) ne (closed 0).isCompact closed
    rw [Set.mem_iInter] at hx
    exact (hx 0).2 (congrArg f (eq_of_forall_below fun n => (hx n).1))
  filter_upwards [eventually_ge_atTop N] with m l g g' e
  by_contra ne
  exact hN ⟨(g, g'), anti l ⟨e, ne⟩⟩

theorem up_below_p (u : AlgebraicPrime) : (up n (below n u)).p = u.p := p_eq_of_below (below_up _)

theorem eventually_factors (h : AlgebraicPrime.Simple f) : ∀ᶠ n in atTop, ∀ u, f (up n (below n u)) = f u := by
  obtain ⟨S, hS⟩ := h.supp
  filter_upwards [(Filter.eventually_all_finset S).2 fun p _ => eventually_congr h.loc (AlgebraicPrime.base p)] with n hn u
  by_cases m : u.p ∈ S
  · obtain ⟨g, e⟩ := (up n (below n u)).exists_smul_base
    obtain ⟨g', e'⟩ := u.exists_smul_base
    rw [up_below_p] at e
    have := hn _ m g g'
    rw [e, e'] at this
    exact this (below_up _)
  · rw [hS u m, hS _ (by rwa [up_below_p])]

theorem measurableSet_fibre (s : LayerPlace₂ n) : MeasurableSet {u : AlgebraicPrime | below n u = s} :=
  ((locConst_below n).map (· = s)).measurableSet

theorem fibre_subset (s : LayerPlace₂ n) : {u : AlgebraicPrime | below n u = s} ⊆ {u | u.p = (up n s).p} :=
  fun _ e => p_eq_of_below (Eq.trans e (below_up s).symm)

theorem volume_fibre_eq_haar (s : LayerPlace₂ n) :
    volume {u : AlgebraicPrime | below n u = s} = ShtukaTheory.haar {g | below n (g • up n s) = s} := by
  rw [← Measure.restrict_eq_self _ (fibre_subset s), AlgebraicPrime.volume_restrict (up n s).zero_or_prime, ← AlgebraicPrime.map_haar,
    Measure.map_apply (AlgebraicPrime.measurable_smul_const _) (measurableSet_fibre s)]
  rfl

theorem res_surjective (n) : Function.Surjective (GalQ.res (layer n)) := AlgEquiv.restrictNormalHom_surjective _

theorem haar_comap (D : Subgroup Gal(layer n/ℚ)) (o : IsOpen (D.comap (GalQ.res (layer n)) : Set ShtukaTheory.GalQ)) :
    ShtukaTheory.haar.real (D.comap (GalQ.res (layer n)) : Set ShtukaTheory.GalQ) = Nat.card D / Module.finrank ℚ (layer n) := by
  have a : (Nat.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [ShtukaTheory.haar_subgroup o, Subgroup.index_comap_of_surjective _ (res_surjective n), ← IsGalois.card_aut_eq_finrank,
    ← D.card_mul_index, Nat.cast_mul, div_mul_cancel_left₀ a]

theorem smul_abs_layer (g : ShtukaTheory.GalQ) (u : AlgebraicPrime) (x : layer n) :
    (g • u).abs (algebraMap (layer n) Qbar x) = u.abs (algebraMap (layer n) Qbar ((GalQ.res (layer n) g)⁻¹ x)) := by
  rw [← map_inv]
  exact congrArg u.abs (AlgEquiv.restrictNormal_commutes g⁻¹ (layer n) x).symm

theorem above_smul_inl {u : AlgebraicPrime} {w : InfinitePlace (layer n)} (h : Above u (.inl w)) (g : ShtukaTheory.GalQ) :
    Above (g • u) (.inl w) ↔ GalQ.res (layer n) g • w = w := by
  have e x : (g • u).abs (algebraMap (layer n) Qbar x) = (GalQ.res (layer n) g • w) x := (smul_abs_layer g u x).trans (h.2 _)
  exact ⟨fun a => DFunLike.ext _ _ fun x => (e x).symm.trans (a.2 x), fun a => ⟨h.1, fun x => by rw [e, a]⟩⟩

theorem lies_smul {u : AlgebraicPrime} {𝔭 : Ideles.Place (layer n)} (h : Lies u 𝔭) (g : ShtukaTheory.GalQ) :
    Lies (g • u) 𝔭 ↔ GalQ.res (layer n) g • 𝔭.asIdeal = 𝔭.asIdeal := by
  have e (x : 𝓞 (layer n)) : x ∈ GalQ.res (layer n) g • 𝔭.asIdeal ↔ (g • u).abs (algebraMap (layer n) Qbar x) < 1 := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, h.2, smul_abs_layer]
    rfl
  exact ⟨fun a => Ideal.ext fun x => (e x).trans (a.2 x).symm, fun a => ⟨h.1, fun x => by rw [← e, a]⟩⟩

theorem card_stabilizer_infinite {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (w : InfinitePlace K) :
    Nat.card (MulAction.stabilizer Gal(K/ℚ) w) = w.mult := by
  have r : (w.comap (algebraMap ℚ K)).IsReal := IsTotallyReal.isReal _
  have e : w.IsUnramified ℚ ↔ w.IsReal := by
    rw [InfinitePlace.isUnramified_iff, or_iff_left (InfinitePlace.not_isComplex_iff_isReal.2 r)]
  rw [InfinitePlace.card_stabilizer, InfinitePlace.mult]
  by_cases c : w.IsReal <;> simp [e, c]

theorem card_stabilizer_finite {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (P : Ideal (𝓞 K)) [P.IsMaximal] :
    Nat.card (MulAction.stabilizer Gal(K/ℚ) P) = P.ramificationIdx ℤ * P.inertiaDeg ℤ := by
  rw [Ideal.card_stabilizer_eq (P.under ℤ), Ideal.ramificationIdxIn_eq_ramificationIdx _ P Gal(K/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg _ P Gal(K/ℚ)]

theorem exists_decomposition (s : LayerPlace₂ n) : ∃ D : Subgroup Gal(layer n/ℚ), Nat.card D = s.degree ∧
    ∀ u, Above u s → ∀ g : ShtukaTheory.GalQ, Above (g • u) s ↔ GalQ.res (layer n) g ∈ D := by
  obtain w | 𝔭 := s
  · exact ⟨_, card_stabilizer_infinite w, fun u h g => above_smul_inl h g⟩
  · have := 𝔭.isMaximal
    exact ⟨_, card_stabilizer_finite 𝔭.asIdeal, fun u h g => lies_smul h g⟩

theorem volume_fibre (s : LayerPlace₂ n) : volume.real {u : AlgebraicPrime | below n u = s} = s.degree / Module.finrank ℚ (layer n) := by
  obtain ⟨D, c, h⟩ := exists_decomposition s
  have e : {g : ShtukaTheory.GalQ | below n (g • up n s) = s} = (D.comap (GalQ.res (layer n)) : Set ShtukaTheory.GalQ) :=
    Set.ext fun g => below_eq_iff.trans (h _ (below_eq_iff.1 (below_up s)) g)
  have o : IsOpen {g : ShtukaTheory.GalQ | below n (g • up n s) = s} := ((locConst_below n).isLocallyConstant (up n s)).isOpen_fiber s
  rw [← c, ← haar_comap D (e ▸ o), ← e, Measure.real, volume_fibre_eq_haar, Measure.real]

theorem integral_eq_finsum (h : AlgebraicPrime.Simple f) (e : ∀ u, f (up n (below n u)) = f u) :
    ∫ u, f u = ∑ᶠ s : LayerPlace₂ n, f (up n s) * (s.degree / Module.finrank ℚ (layer n)) := by
  classical
  obtain ⟨S, hS⟩ := h.supp
  let T := (finite_up n S).toFinset
  have out s (m : s ∉ T) : f (up n s) = 0 := hS _ fun a => m ((finite_up n S).mem_toFinset.2 a)
  have sum u : f u = ∑ s ∈ T, {u : AlgebraicPrime | below n u = s}.indicator (fun _ => f (up n s)) u := by
    rw [Finset.sum_eq_single (below n u), Set.indicator_of_mem (by rfl), e]
    · exact fun s _ ne => Set.indicator_of_notMem (s := {u : AlgebraicPrime | below n u = s}) (a := u) (Ne.symm ne) _
    · exact fun m => (Set.indicator_of_mem (by rfl) _).trans (out _ m)
  have fin (s : LayerPlace₂ n) : volume {u : AlgebraicPrime | below n u = s} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (fibre_subset s)).trans (AlgebraicPrime.volume_over_le _))
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun s hs => by_contra fun m => hs (by simp only [out s m, zero_mul]),
    integral_congr_ae (.of_forall sum),
    integral_finsetSum _ fun s _ => (integrableOn_const (fin s)).integrable_indicator (measurableSet_fibre s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_indicator_const _ (measurableSet_fibre s), volume_fibre, smul_eq_mul, mul_comm]

end AbelianMotives.BaseExistence₄

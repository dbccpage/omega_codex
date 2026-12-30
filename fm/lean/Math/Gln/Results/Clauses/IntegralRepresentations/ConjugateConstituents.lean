import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField Polynomial Filter Topology Matrix
open scoped Classical

namespace ConjugateConstituents₂

theorem exists_add {G F : Type} [Group G] [Field F] {a b : ℕ} (A : G →* Mat a F) (B : G →* Mat b F) :
    ∃ C : G →* Mat (a + b) F, ∀ g, (C g).trace = (A g).trace + (B g).trace := by
  refine ⟨⟨⟨fun g => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (A g) 0 0 (B g)), by simp⟩,
    fun g h => by simp [fromBlocks_multiply]⟩, fun g => ?_⟩
  simp [Matrix.trace, Fin.sum_univ_add]

theorem exists_split (hser : St_series) (hflag : St_flag_charpoly) {G F : Type} [Group G] [Field F] {n : ℕ} (ρ : G →* Mat n F) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (U : ∀ i, G →* Mat (d i) F), (∀ i, Irred (U i)) ∧ (∀ g, (ρ g).trace = ∑ i, (U i g).trace) ∧
      ∀ i, ∃ (P : Matrix (Fin (d i)) (Fin n) F) (Q : Matrix (Fin n) (Fin (d i)) F), ∀ g, U i g = P * ρ g * Q := by
  obtain ⟨r, V, d, U, P, Q, h0, h1, h⟩ := hser G F n ρ
  refine ⟨r, d, U, fun i => (h i).1, fun g => ?_, fun i => ⟨P i, Q i, (h i).2.1⟩⟩
  refine (hflag F n r (ρ g) V d (fun i => U i g) (fun i => (P i).mulVecLin) h0 h1 fun i => ?_).2
  obtain ⟨-, -, a, b, c, e⟩ := h i
  exact ⟨a g, b, c g, e⟩

theorem exists_sum {G F I : Type} [Group G] [Field F] {d : I → ℕ} (U : ∀ i, G →* Mat (d i) F) {b : ℕ} (B : G →* Mat b F)
    (s : Finset I) : ∃ (e : ℕ) (C : G →* Mat e F), ∀ g, (C g).trace = ∑ i ∈ s, (U i g).trace + (B g).trace := by
  induction s using Finset.induction with
  | empty => exact ⟨b, B, by simp⟩
  | insert i s hi ih =>
    obtain ⟨e, C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := exists_add (U i) C
    exact ⟨_, C', fun g => by rw [hC', hC, Finset.sum_insert hi, add_assoc]⟩

variable {ℓ r d : ℕ} [Fact ℓ.Prime]

theorem exists_continuous (hser : St_series) (hflag : St_flag_charpoly) (hmap : St_irred_map) (huniq : St_split_unique)
    (hiso : St_iso_charpoly) (D : Datum) {R : D.G →ₜ* Mat r ℚ_[ℓ]} {ι : PadicAlgCl ℓ →+* ℂ} {T : D.G →* Mat d ℂ}
    (hT : D.Occurs R (ι.comp (algebraMap _ _)) T) : ∃ f : D.G → PadicAlgCl ℓ, Continuous f ∧ ∀ g, (T g).trace = ι (f g) := by
  obtain ⟨hT, e, B, hB⟩ := hT
  let ρ : D.G →* Mat r (PadicAlgCl ℓ) := (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).mapMatrix.toMonoidHom.comp R.toMonoidHom
  have hρ : Continuous ρ := R.continuous.matrix_map (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
  obtain ⟨a, m, U, hU, hsum, hlin⟩ := exists_split hser hflag ρ
  obtain ⟨b, n, W, hW, hDerivationWord_sum, -⟩ := exists_split hser hflag B
  let U' (i) : D.G →* Mat (m i) ℂ := ι.mapMatrix.toMonoidHom.comp (U i)
  have hU' (i g) : (U' i g).trace = ι (U i g).trace := (AddMonoidHom.map_trace ι _).symm
  let W' : ∀ o : Option (Fin b), D.G →* Mat (o.elim d n) ℂ := fun o => Option.rec T W o
  obtain ⟨ε, hε⟩ := huniq D.G ℂ _ _ _ _ W' U' (by rintro (_ | i); exacts [hT, hW i]) (fun i => hmap _ _ _ ι _ _ (hU i)) fun g => by
    rw [Fintype.sum_option]
    change (T g).trace + ∑ i, (W i g).trace = _
    simp only [hU']
    rw [← hDerivationWord_sum, ← hB, ← map_sum, ← hsum]
    exact congrArg ι (AddMonoidHom.map_trace (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) _)
  refine ⟨fun g => (U (ε none) g).trace, ?_, fun g => ((hiso _ _ _ _ _ _ (hε none)).2.1 g).2.trans (hU' _ g)⟩
  obtain ⟨P, Q, h⟩ := hlin (ε none)
  simp only [h]
  exact ((continuous_const.matrix_mul hρ).matrix_mul continuous_const).matrix_trace

theorem exists_restrict (hser : St_series) (hflag : St_flag_charpoly) (D D' : Datum) (φ : D'.G →ₜ* D.G) {R : D.G →ₜ* Mat r ℚ_[ℓ]}
    {ι : ℚ_[ℓ] →+* ℂ} {T : D.G →* Mat d ℂ} (hT : D.Occurs R ι T) : ∃ (a : ℕ) (m : Fin a → ℕ) (U : ∀ i, D'.G →* Mat (m i) ℂ),
      (∀ i, D'.Occurs (R.comp φ) ι (U i)) ∧ ∀ g, (T (φ g)).trace = ∑ i, (U i g).trace := by
  obtain ⟨-, e, B, hB⟩ := hT
  obtain ⟨a, m, U, hU, hsum, -⟩ := exists_split hser hflag (T.comp φ.toMonoidHom)
  refine ⟨a, m, U, fun i => ⟨hU i, ?_⟩, hsum⟩
  obtain ⟨c, C, hC⟩ := exists_sum U (B.comp φ.toMonoidHom) (Finset.univ.erase i)
  refine ⟨c, C, fun g => ?_⟩
  rw [hC, ← add_assoc, Finset.add_sum_erase _ (fun i => (U i g).trace) (Finset.mem_univ i), ← hsum]
  exact hB (φ g)

def toAlgebraic (E : Subfield ℂ) [NumberField E] : E →+* algebraicClosure ℚ ℂ :=
  E.subtype.codRestrict (algebraicClosure ℚ ℂ) fun x =>
    mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map E.subtype.toRatAlgHom)

theorem exists_extension (E : Subfield ℂ) [NumberField E] (μ : E →+* ℂ) :
    ∃ τ : algebraicClosure ℚ ℂ →+* ℂ, τ.comp (toAlgebraic E) = μ := by
  let _ := (toAlgebraic E).toAlgebra
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
  have : Algebra.IsAlgebraic E (algebraicClosure ℚ ℂ) := .tower_top (K := ℚ) E
  exact ⟨_, ComplexEmbedding.lift_comp_algebraMap (K := algebraicClosure ℚ ℂ) μ⟩

theorem mem_range_of_fixed (E : Subfield ℂ) [NumberField E] (x : algebraicClosure ℚ ℂ)
    (h : ∀ τ : algebraicClosure ℚ ℂ →+* ℂ, (∀ y, τ (toAlgebraic E y) = y) → τ x = x) : x ∈ Set.range (toAlgebraic E) := by
  let _ := (toAlgebraic E).toAlgebra
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
  have : IsAlgClosure E (algebraicClosure ℚ ℂ) := ⟨(algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed, .tower_top (K := ℚ) E⟩
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) x).2 fun g => Subtype.ext ?_
  exact h ((algebraMap _ ℂ).comp g.toRingHom) fun y => congrArg Subtype.val (g.commutes y)

theorem eq_of_powerSums (hnewton : St_newton) {s t : Multiset ℂ} (hs : ∀ z ∈ s, z ≠ 0) (ht : ∀ z ∈ t, z ≠ 0)
    (h : ∀ j : ℕ, 0 < j → (s.map (· ^ j)).sum = (t.map (· ^ j)).sum) : s = t := by
  have key := hnewton ℂ (s + .replicate t.card 0) (t + .replicate s.card 0) fun j => by
    rcases j.eq_zero_or_pos with rfl | hj
    · simp [add_comm]
    · simp [h j hj, hj.ne']
  have h0 (n : ℕ) : (Multiset.replicate n (0 : ℂ)).filter (· ≠ 0) = 0 :=
    Multiset.filter_eq_nil.2 fun z hz => not_not.2 (Multiset.eq_of_mem_replicate hz)
  have := congrArg (Multiset.filter (· ≠ 0)) key
  rwa [Multiset.filter_add, Multiset.filter_add, h0, h0, add_zero, add_zero, Multiset.filter_eq_self.2 hs,
    Multiset.filter_eq_self.2 ht] at this

theorem root_ne_zero {G : Type} [Group G] (T : G →* Mat d ℂ) (g : G) : ∀ z ∈ (T g).charpoly.roots, z ≠ 0 := by
  rintro _ hz rfl
  refine ((isUnit_iff_isUnit_det _).1 ((Group.isUnit g).map T)).ne_zero ?_
  rw [det_eq_prod_roots_charpoly, Multiset.prod_eq_zero hz]

theorem charpoly_eq_prod (A : Mat d ℂ) : A.charpoly = (A.charpoly.roots.map fun z => X - C z).prod :=
  (IsAlgClosed.splits _).eq_prod_roots_of_monic A.charpoly_monic

theorem exists_polynomial (hnewton : St_newton) (hpow : St_trace_pow) {G : Type} [Group G] (T : G →* Mat d ℂ) (g : G)
    (halg : ∀ z ∈ (T g).charpoly.roots, z ∈ algebraicClosure ℚ ℂ) :
    ∃ P : (algebraicClosure ℚ ℂ)[X], ∀ (τ : algebraicClosure ℚ ℂ →+* ℂ) (d' : ℕ) (T' : G →* Mat d' ℂ),
      (∀ j : ℕ, 0 < j → ∀ t : algebraicClosure ℚ ℂ, t = (T (g ^ j)).trace → τ t = (T' (g ^ j)).trace) → (T' g).charpoly = P.map τ := by
  obtain ⟨s, hs⟩ : ∃ s : Multiset (algebraicClosure ℚ ℂ), s.map Subtype.val = (T g).charpoly.roots := CanLift.prf _ halg
  refine ⟨(s.map fun z => X - C z).prod, fun τ d' T' h => ?_⟩
  have hsum (φ : algebraicClosure ℚ ℂ →+* ℂ) (j : ℕ) : φ (s.map (· ^ j)).sum = ((s.map φ).map (· ^ j)).sum := by
    simp [map_multiset_sum]
  have : s.map τ = (T' g).charpoly.roots := by
    refine eq_of_powerSums hnewton ?_ (root_ne_zero T' g) fun j hj => ?_
    · refine Multiset.forall_mem_map_iff.2 fun z hz => ?_
      simpa using root_ne_zero T g z (hs ▸ Multiset.mem_map_of_mem _ hz)
    · rw [← hsum, ← hpow, ← map_pow]
      refine h j hj _ ?_
      rw [map_pow, hpow, ← hs]
      exact hsum (algebraMap _ ℂ) j
  rw [charpoly_eq_prod, ← this]
  simp [Polynomial.map_multiset_prod]

theorem charpoly_frobenius (D : Datum) (hpure : D.FrobeniusEigenvaluesWeilNumbers) (hunit : D.RiemannUnitary) {R : D.G →ₜ* Mat r ℚ_[ℓ]} {ι : ℚ_[ℓ] →+* ℂ}
    {T : D.G →* Mat d ℂ} (hR : D.Admissible R) (hT : D.Occurs R ι T) (hbad : {v | ¬ D.Good R v}.Finite) {v : D.P} (hv : D.Good R v)
    {σ σ' : D.G} (hσ : D.Frob v σ) (hσ' : D.Frob v σ') : (T σ).charpoly = (T σ').charpoly := by
  obtain ⟨w, hw⟩ := hpure ℓ r d R ι T hR hT
  obtain ⟨α, -, hα, -⟩ := hunit ℓ r d R ι T _ hR hT hbad fun v hv => not_not.1 hv
  have key (σ) (hσ : D.Frob v σ) : (α v).map (· * (((D.norm v : ℝ) ^ ((w : ℝ) / 2) : ℝ) : ℂ)) = (T σ).charpoly.roots := by
    rw [hα v (not_not.2 hv) σ hσ, Multiset.map_map]
    refine (Multiset.map_congr rfl fun z hz => ?_).trans (Multiset.map_id _)
    rw [← (hw v σ hv hσ z hz).1]
    exact div_mul_cancel₀ _ (by simpa using root_ne_zero T σ z hz)
  rw [charpoly_eq_prod (T σ), ← key σ hσ, key σ' hσ', ← charpoly_eq_prod]

end ConjugateConstituents₂

open ConjugateConstituents₂ in
theorem conjugate_powers (hraw : IntegerTracesPurityOverSubfields) (hsub : St_sub_facts) (hcyc : St_cyclotomic_place) (hemb : St_embedding) (hplaces : St_places)
    (hser : St_series) (hflag : St_flag_charpoly) (hmap : St_irred_map) (huniq : St_split_unique) (hiso : St_iso_charpoly) :
    St_conjugate_powers := by
  intro k _ ℓ r d d' _ R ι T T' τ hR hT hT' hτ v σ j hv hσ hj t ht
  obtain ⟨ι, rfl⟩ := (hemb ℓ).2 ι
  obtain ⟨p, hp, hvp, hpℓ, hunr, hinert⟩ := hv
  obtain ⟨k', _, h, v', σ', hunr', hv'p, hσ', hσj⟩ := hcyc k v σ p j hp hvp hunr hσ hj
  have hR' := (hraw k).2.2.2.2.2 k' h ℓ r R hR
  obtain ⟨-, -, hfields, -, hcheb, -⟩ := hraw k'
  obtain ⟨a, m, U, hU, hsum⟩ := exists_restrict hser hflag (ofSub k) (ofSub k') (incl h) hT
  have hconj (i) : ∃ f : k'.fixingSubgroup → PadicAlgCl ℓ, Continuous f ∧ ∀ u g, (ofSub k').Good (R.comp (incl h)) u →
      (ofSub k').Frob u g → ∃ t : algebraicClosure ℚ ℂ, t = (U i g).trace ∧ τ t = ι (f g) := by
    obtain ⟨E, _, hE, hμ⟩ := hfields ℓ r _ _ _ _ hR' (hU i)
    obtain ⟨m', U', hU', hτU⟩ := hμ (τ.comp (toAlgebraic E))
    obtain ⟨f, hf, hfU⟩ := exists_continuous hser hflag hmap huniq hiso _ hU'
    exact ⟨f, hf, fun u g hu hg => ⟨toAlgebraic E ⟨_, hE u g hu hg⟩, rfl, (hτU u g hu hg _ rfl).trans (hfU g)⟩⟩
  choose f hf hfU using hconj
  have hfT (u g) (hu : (ofSub k').Good (R.comp (incl h)) u) (hg : (ofSub k').Frob u g) :
      ∃ t : algebraicClosure ℚ ℂ, t = (T (incl h g)).trace ∧ τ t = ι (∑ i, f i g) := by
    choose t h1 h2 using fun i => hfU i u g hu hg
    refine ⟨∑ i, t i, Eq.trans ?_ (hsum g).symm, by simp only [map_sum, h2]⟩
    simp only [IntermediateField.coe_sum, h1]
  obtain ⟨f', hf', hf'T⟩ := exists_continuous hser hflag hmap huniq hiso _ hT'
  obtain ⟨N, hN⟩ := (((hsub k).good R hR.1).image norm).bddAbove
  have hdense := hcheb ({u | ¬ (ofSub k').Good (R.comp (incl h)) u} ∪ {u : Place k' | norm u ≤ N})ᶜ
    ((hplaces k').cofinite (by rw [compl_compl]; exact ((hsub k').good _ hR'.1).union ((hplaces k').finite_le N)))
  have heq : (fun g => ∑ i, f i g) = fun g => f' (incl h g) := by
    refine Continuous.ext_on hdense (by fun_prop) (hf'.comp (incl h).continuous) ?_
    rintro g ⟨u, hu, hprime, hg⟩
    obtain ⟨u₀, hnorm, hg₀, -⟩ := (hsub k).degree_one h u g hprime hg
    obtain ⟨t, h1, h2⟩ := hfT u g (not_not.1 fun hn => hu (.inl hn)) hg
    have hu₀ : (ofSub k).Good R u₀ := not_not.1 fun hn => hu (.inr (hN ⟨u₀, hn, hnorm⟩))
    exact ι.injective (h2.symm.trans ((hτ u₀ _ hu₀ hg₀ t h1).trans (hf'T _)))
  have hv' : (ofSub k').Good (R.comp (incl h)) v' := by
    refine ⟨p, hp, hv'p, hpℓ, hunr', fun u hu g hg => ?_⟩
    obtain ⟨u₀, hg₀, hover⟩ := (hsub k).inert h u g hg
    exact hinert u₀ ((hover p).2 hu) _ hg₀
  obtain ⟨t', h1, h2⟩ := hfT v' σ' hv' hσ'
  rw [← hσj] at ht ⊢
  obtain rfl : t = t' := Subtype.ext (ht.trans h1.symm)
  exact h2.trans ((congrArg ι (congrFun heq σ')).trans (hf'T _).symm)

open ConjugateConstituents₂ in
theorem polynomial_fields (hraw : IntegerTracesPurityOverSubfields) (hsub : St_sub_facts) (hnewton : St_newton) (hpow : St_trace_pow)
    (hconj : St_conjugate_powers) : St_polynomial_fields := by
  intro k _ ℓ r d _ R ι T hR hT
  obtain ⟨-, hpure, hfields, hunit, -⟩ := hraw k
  obtain ⟨E, _, hE, hμ⟩ := hfields ℓ r d R ι T hR hT
  obtain ⟨w, hw⟩ := hpure ℓ r d R ι T hR hT
  have key (v) (hv : (ofSub k).Good R v) : ∃ P : E[X], ∀ (μ : E →+* ℂ) (d' : ℕ) (T' : k.fixingSubgroup →* Mat d' ℂ),
      (ofSub k).Occurs R ι T' → (∀ u g, (ofSub k).Good R u → (ofSub k).Frob u g → ∀ t : E, t = (T g).trace → μ t = (T' g).trace) →
      ∀ σ, (ofSub k).Frob v σ → (T' σ).charpoly = P.map μ := by
    obtain ⟨σ₀, hσ₀⟩ := (hsub k).frob v
    obtain ⟨Q, hQ⟩ := exists_polynomial hnewton hpow T σ₀ fun z hz =>
      mem_algebraicClosure_iff'.2 (hw v σ₀ hv hσ₀ z hz).2.1.tower_top
    have hQ' (τ : algebraicClosure ℚ ℂ →+* ℂ) (d' : ℕ) (T' : k.fixingSubgroup →* Mat d' ℂ) (hT' : (ofSub k).Occurs R ι T')
        (h : ∀ u g, (ofSub k).Good R u → (ofSub k).Frob u g → ∀ t : E, t = (T g).trace → τ (toAlgebraic E t) = (T' g).trace) :
        (T' σ₀).charpoly = Q.map τ := by
      refine hQ τ d' T' fun j hj => hconj k ℓ r d d' R ι T T' τ hR hT hT' (fun u g hu hg t ht => ?_) v σ₀ j hv hσ₀ hj
      exact h u g hu hg ⟨t, ht ▸ hE u g hu hg⟩ ht
    obtain ⟨P, rfl⟩ : ∃ P : E[X], P.map (toAlgebraic E) = Q := by
      refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => mem_range_of_fixed E _ fun τ hτ => ?_)
      have h1 := hQ' τ d T hT fun _ _ _ _ t ht => (hτ t).trans ht
      have h2 := hQ (algebraMap _ ℂ) d T fun _ _ _ ht => ht
      simpa using congrArg (coeff · n) (h1.symm.trans h2)
    refine ⟨P, fun μ d' T' hT' h σ hσ => ?_⟩
    obtain ⟨τ, rfl⟩ := exists_extension E μ
    rw [← Polynomial.map_map, ← hQ' τ d' T' hT' h]
    exact charpoly_frobenius _ hpure hunit hR hT' ((hsub k).good R hR.1) hv hσ hσ₀
  choose! P hP using key
  refine ⟨E, P, ‹_›, fun v σ hv => hP v hv E.subtype d T hT (fun _ _ _ _ _ ht => ht) σ, fun μ => ?_⟩
  obtain ⟨d', T', hT', h⟩ := hμ μ
  exact ⟨d', T', hT', fun v σ hv => hP v hv μ d' T' hT' h σ⟩

end MainClauses.IntegralRep

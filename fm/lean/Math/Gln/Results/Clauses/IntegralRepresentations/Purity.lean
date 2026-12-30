import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField Polynomial Matrix

namespace LPurity

theorem one_le_of_conjugates {z : ℂ} (hz : IsIntegral ℤ z) {t : ℝ} (ht : 0 < t) (h : ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = t) : 1 ≤ t := by
  have hq : IsIntegral ℚ z := hz.tower_top
  have h0 := (IsAlgClosed.splits ((minpoly ℚ z).map (algebraMap ℚ ℂ))).coeff_zero_eq_prod_roots_of_monic ((minpoly.monic hq).map _)
  have h1 : ‖((minpoly ℚ z).map (algebraMap ℚ ℂ)).coeff 0‖ = t ^ (minpoly ℚ z).natDegree := by
    have : ‖((minpoly ℚ z).aroots ℂ).prod‖ = (((minpoly ℚ z).aroots ℂ).map fun x => ‖x‖).prod := map_multiset_prod (normHom (α := ℂ)) _
    rw [h0, norm_mul, this, Multiset.map_congr rfl h]
    simp [IsAlgClosed.card_aroots_eq_natDegree]
  have h2 : ((|(minpoly ℤ z).coeff 0| : ℤ) : ℝ) = t ^ (minpoly ℚ z).natDegree := by
    rw [← h1, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz]
    simp
  have h3 : 0 < |(minpoly ℤ z).coeff 0| := Int.cast_pos.1 (h2 ▸ pow_pos ht _)
  rw [← one_le_pow_iff_of_nonneg ht.le (minpoly.natDegree_pos hq).ne', ← h2]
  exact_mod_cast h3

section
variable {k : Type} [Field k] [CharZero k] (ι : k →+* ℂ)

theorem minpoly_embedding (z : k) : minpoly ℚ (ι z) = minpoly ℚ z := minpoly.algHom_eq ι.toRatAlgHom ι.injective z

theorem exists_preimage [IsAlgClosed k] {x : ℂ} (hx : IsIntegral ℚ x) : ∃ z, ι z = x := by
  have h : x ∈ (((minpoly ℚ x).map (algebraMap ℚ k)).map ι).roots := by
    rw [Polynomial.map_map, Subsingleton.elim (ι.comp (algebraMap ℚ k)) (algebraMap ℚ ℂ)]
    exact mem_aroots.2 ⟨minpoly.ne_zero hx, minpoly.aeval _ _⟩
  rw [(IsAlgClosed.splits _).roots_map] at h
  obtain ⟨z, -, hz⟩ := Multiset.mem_map.1 h
  exact ⟨z, hz⟩

theorem exists_subfield [IsAlgClosed k] (E : Subfield ℂ) [NumberField E] :
    ∃ (E' : Subfield k) (_ : NumberField E') (φ : E ≃+* E'), ∀ x, ι (φ x) = x := by
  let f : E.comap ι →+* E := ι.restrict (E.comap ι) E fun _ h => h
  have hf : Function.Surjective f := fun x => by
    obtain ⟨z, hz⟩ := exists_preimage ι ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map E.subtype.toRatAlgHom)
    exact ⟨⟨z, Subfield.mem_comap.2 (hz ▸ x.2)⟩, Subtype.ext hz⟩
  let φ := RingEquiv.ofBijective f ⟨f.injective, hf⟩
  exact ⟨E.comap ι, NumberField.of_ringEquiv _ _ φ.symm, φ.symm, fun x => congrArg Subtype.val (φ.apply_symm_apply x)⟩

end

theorem exists_lift {E k : Type} [Field E] [Field k] [IsAlgClosed k] (f : E →+* k) (P : E[X]) (hm : (P.map f).Monic)
    (h : ∀ z ∈ (P.map f).roots, IsIntegral ℤ z) : ∃ Q : (𝓞 E)[X], Q.map (algebraMap _ E) = P := by
  have hl : P.map f ∈ lifts (algebraMap (integralClosure ℤ k) k) :=
    (IsAlgClosed.splits _).mem_lift_of_roots_mem_range hm _ fun z hz => ⟨⟨z, h z hz⟩, rfl⟩
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  intro m
  obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 hl m
  have hi : IsIntegral ℤ (f (P.coeff m)) := by rw [← coeff_map, ← hy]; exact y.2
  exact ⟨⟨P.coeff m, (isIntegral_algHom_iff f.toIntAlgHom f.injective).1 hi⟩, rfl⟩

theorem exists_compositum {k I : Type} [Field k] [CharZero k] [Finite I] (E : I → Subfield k) [∀ i, NumberField (E i)] :
    ∃ (F : Subfield k) (_ : NumberField F), ∀ i, E i ≤ F := by
  let L (i : I) : IntermediateField ℚ k := (E i).subtype.toRatAlgHom.fieldRange
  have (i : I) : FiniteDimensional ℚ (L i) := (E i).subtype.toRatAlgHom.toLinearMap.finiteDimensional_range
  exact ⟨(⨆ i, L i).toSubfield, NumberField.of_module_finite ℚ ↥(⨆ i, L i), fun i x hx => le_iSup L i ⟨⟨x, hx⟩, rfl⟩⟩

variable {K : Type} [Field K] [NumberField K] {ℓ n d r e : ℕ} [Fact ℓ.Prime]

theorem norm_embedding (ι : PadicAlgCl ℓ →+* ℂ) {q w : ℕ} {z : PadicAlgCl ℓ} (h : IsWeilInteger q w z) : ‖ι z‖ = (q : ℝ) ^ ((w : ℝ) / 2) := by
  refine h.2 _ (mem_aroots.2 ⟨minpoly.ne_zero h.1.tower_top, ?_⟩)
  rw [← minpoly_embedding ι]
  exact minpoly.aeval _ _

theorem charpoly_complex (U : Rep K ℓ d) (ι : PadicAlgCl ℓ →+* ℂ) (σ : Gal K) : (U.complex ι σ).charpoly = (U.mat σ).charpoly.map ι :=
  Matrix.charpoly_map (U.mat σ) ι

omit [NumberField K] in
theorem factor_isConstituent {ρ : Rep K ℓ n} (c : ρ.Series) (i : Fin c.r) : (c.factor i).IsConstituent ρ :=
  let ⟨π, h, _⟩ := c.quotient i
  ⟨c.irreducible i, _, π, h⟩

omit [NumberField K] in
theorem isIso_of_irreducible {U : Rep K ℓ n} {T : Rep K ℓ d} (hU : U.IsIrreducible) (h : T.IsConstituent U) : U.IsIso T := by
  obtain ⟨⟨hd, -⟩, V, π, hs, ho, hc⟩ := h
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain rfl : V = ⊤ := (hU.2 V hs).resolve_left (by rintro rfl; simp at ho)
  have hk : U.IsStable (LinearMap.ker π) := fun σ x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hc σ x trivial, hx, mulVec_zero]
  have hi : LinearMap.ker π = ⊥ := (hU.2 _ hk).resolve_right fun h => by simp [LinearMap.ker_eq_top.1 h] at ho
  exact ⟨.ofBijective π ⟨LinearMap.ker_eq_bot.1 hi, LinearMap.range_eq_top.1 (by simpa using ho)⟩, fun σ x => hc σ x trivial⟩

theorem exists_frobenius (h : St_frobenius) (v : Place K) : ∃ σ, IsFrobenius v σ := by
  obtain ⟨⟨𝔓, h𝔓⟩, h, -⟩ := h K v
  obtain ⟨σ, hσ⟩ := h 𝔓 h𝔓
  exact ⟨σ, 𝔓, h𝔓, hσ⟩

variable {ρ : Rep K ℓ n} {R : Gal K →ₜ* Mat r ℚ_[ℓ]}

theorem mem_roots_iff (hS : SeriesFacts K ℓ) (c : ρ.Series) (σ : Gal K) (z : PadicAlgCl ℓ) :
    z ∈ (ρ.mat σ).charpoly.roots ↔ ∃ i, z ∈ ((c.factor i).mat σ).charpoly.roots := by
  simp only [mem_roots (charpoly_monic _).ne_zero]
  rw [(hS.charpoly ρ c σ).1, isRoot_prod]
  simp

theorem charpoly_pow (hM : IsModel ρ R e) {σ : Gal K} {Q : ℤ[X]} (h : (R σ).charpoly = Q.map (Int.castRingHom _)) :
    (ρ.mat σ).charpoly ^ e = Q.map (Int.castRingHom _) := by
  rw [← hM.charpoly, h, Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]

theorem exists_weight (hP : PlaceFacts K) (hs : (ofField K).FrobeniusEigenvaluesWeilNumbers) (hM : IsModel ρ R e) (ι : PadicAlgCl ℓ →+* ℂ) {U : Rep K ℓ d}
    (hU : U.IsConstituent ρ) : ∃ w, ρ.HasWeight U w := by
  obtain ⟨w, hw⟩ := hs ℓ r d R _ _ hM.admissible (hM.occurs ι U hU)
  refine ⟨w.toNat, fun v σ hv hσ z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hw v σ (hM.good v hv) hσ (ι z) (by
    rw [charpoly_complex, (IsAlgClosed.splits _).roots_map]
    exact Multiset.mem_map_of_mem _ hz)
  have hq : (1 : ℝ) < norm v := by exact_mod_cast hP.two_le v
  rw [h1] at h3
  have h4 : (0 : ℝ) ≤ w / 2 := by
    rw [← Real.rpow_le_rpow_left_iff hq, Real.rpow_zero]
    exact one_le_of_conjugates h2 (by positivity) h3
  lift w to ℕ using by exact_mod_cast (by linarith : (0 : ℝ) ≤ w)
  refine ⟨(isIntegral_algHom_iff ι.toIntAlgHom ι.injective).1 h2, fun z' hz' => ?_⟩
  rw [← minpoly_embedding ι] at hz'
  simpa using h3 z' hz'

theorem exists_field (hF : St_frobenius) (hI : St_iso_charpoly) (hs : (ofField K).PolynomialFields) (hM : IsModel ρ R e)
    (ι : PadicAlgCl ℓ →+* ℂ) (c : ρ.Series) {U : Rep K ℓ d} (hU : U.IsConstituent ρ) {w : ℕ} (hw : ρ.HasWeight U w) :
    ∃ (E : Subfield (PadicAlgCl ℓ)) (_ : NumberField E) (P : Place K → (𝓞 E)[X]),
      (∀ v σ, ρ.IsGood v → IsFrobenius v σ → (U.mat σ).charpoly = (P v).map (E.subtype.comp (algebraMap (𝓞 E) E))) ∧
      ∀ μ : E →+* PadicAlgCl ℓ, ∃ j, ∀ v σ, ρ.IsGood v → IsFrobenius v σ →
        ((c.factor j).mat σ).charpoly = (P v).map (μ.comp (algebraMap (𝓞 E) E)) := by
  obtain ⟨E₀, P₀, _, hP₀, hτ⟩ := hs ℓ r d R _ _ hM.admissible (hM.occurs ι U hU)
  obtain ⟨E, hE, φ, hφ⟩ := exists_subfield ι E₀
  have h1 : ∀ v σ, ρ.IsGood v → IsFrobenius v σ → (U.mat σ).charpoly = ((P₀ v).map φ.toRingHom).map E.subtype := fun v σ hv hσ => by
    apply Polynomial.map_injective ι ι.injective
    rw [← charpoly_complex, hP₀ v σ (hM.good v hv) hσ]
    ext m
    simp [hφ]
  have h2 : ∀ v, ρ.IsGood v → ∃ Q : (𝓞 E)[X], Q.map (algebraMap _ E) = (P₀ v).map φ.toRingHom := fun v hv => by
    obtain ⟨σ, hσ⟩ := exists_frobenius hF v
    apply exists_lift E.subtype <;> rw [← h1 v σ hv hσ]
    exacts [charpoly_monic _, fun z hz => (hw v σ hv hσ z hz).1]
  choose! P hP using h2
  refine ⟨E, hE, P, fun v σ hv hσ => by rw [← Polynomial.map_map, hP v hv, h1 v σ hv hσ], fun μ => ?_⟩
  obtain ⟨d', T, hT, h3⟩ := hτ ((ι.comp μ).comp φ.toRingHom)
  obtain ⟨j, hj⟩ := hM.of_occurs ι c T hT
  refine ⟨j, fun v σ hv hσ => Polynomial.map_injective ι ι.injective ?_⟩
  rw [← Polynomial.map_map, hP v hv, ← charpoly_complex, ← ((hI _ _ _ _ _ _ hj).2.1 σ).1, h3 v σ (hM.good v hv) hσ, Polynomial.map_map,
    Polynomial.map_map]

theorem exists_common_field (hF : St_frobenius) (hI : St_iso_charpoly) (hs : (ofField K).PolynomialFields) (hM : IsModel ρ R e)
    (ι : PadicAlgCl ℓ →+* ℂ) (c : ρ.Series) {w : Fin c.r → ℕ} (hw : ∀ i, ρ.HasWeight (c.factor i) (w i)) :
    ∃ (E : Subfield (PadicAlgCl ℓ)) (_ : NumberField E) (P : Fin c.r → Place K → (𝓞 E)[X]), ∀ i,
      (∀ v σ, ρ.IsGood v → IsFrobenius v σ → ((c.factor i).mat σ).charpoly = (P i v).map (E.subtype.comp (algebraMap (𝓞 E) E))) ∧
      ∀ μ : E →+* PadicAlgCl ℓ, ∃ j, ∀ v σ, ρ.IsGood v → IsFrobenius v σ →
        ((c.factor j).mat σ).charpoly = (P i v).map (μ.comp (algebraMap (𝓞 E) E)) := by
  choose F _ P hP hμ using fun i => exists_field hF hI hs hM ι c (factor_isConstituent c i) (hw i)
  obtain ⟨E, hE, hle⟩ := exists_compositum F
  refine ⟨E, hE, fun i v => (P i v).map (RingOfIntegers.mapRingHom (Subfield.inclusion (hle i))), fun i => ?_⟩
  simp only [Polynomial.map_map]
  exact ⟨hP i, fun μ => hμ i (μ.comp (Subfield.inclusion (hle i)))⟩

theorem isPiece (hI : St_iso_charpoly) (hS : SeriesFacts K ℓ) (c : ρ.Series) {w : Fin c.r → ℕ} (hw : ∀ i, ρ.HasWeight (c.factor i) (w i))
    {j : ℕ} {U : Rep K ℓ d} (hU : U.IsDirectSum fun i : {i // w i = j} => c.factor i) : U.IsPiece ρ j := by
  intro m T hT
  obtain ⟨⟨i, rfl⟩, hi⟩ := ((hS.of_directSum _ U hU).2 T).1 hT
  obtain ⟨-, h1, -, h2, -⟩ := hI _ _ _ _ (c.factor i).mat T.mat (isIso_of_irreducible (c.irreducible i) hi)
  refine ⟨(hS.constituent ρ c T).2 ⟨i, h2⟩, fun v σ hv hσ => ?_⟩
  rw [← (h1 σ).1]
  exact hw i v σ hv hσ

theorem hasExponent (hP : PlaceFacts K) (hS : SeriesFacts K ℓ) (ι : PadicAlgCl ℓ →+* ℂ) (c : ρ.Series) {w : Fin c.r → ℕ}
    (hw : ∀ i, ρ.HasWeight (c.factor i) (w i)) {W : ℕ} (hW : ∀ i, w i ≤ W)
    (ha : ∀ v σ, ρ.IsGood v → IsFrobenius v σ → ∃ P : ℤ[X], (ρ.mat σ).charpoly = P.map (Int.castRingHom _)) :
    ρ.HasExponent ((W : ℝ) / 2) := by
  refine ⟨n, hP.mono (s := {v | ρ.IsGood v}) (fun v hv σ hσ => ?_) (hP.cofinite (hP.good ℓ ρ))⟩
  obtain ⟨P, h⟩ := ha v σ hv hσ
  obtain ⟨a, ht⟩ : ∃ a : ℤ, (ρ.mat σ).trace = a :=
    ⟨-P.nextCoeff, by rw [trace_eq_neg_charpoly_nextCoeff, h, nextCoeff_map (RingHom.injective_int _)]; simp⟩
  have hq : (1 : ℝ) < norm v := by exact_mod_cast hP.two_le v
  refine ⟨a, ht, ?_⟩
  calc |(a : ℝ)| = ‖((ρ.mat σ).charpoly.roots.map ι).sum‖ := by rw [← map_multiset_sum, ← trace_eq_sum_roots_charpoly, ht]; simp
    _ ≤ ((ρ.mat σ).charpoly.roots.map fun z => ‖ι z‖).sum := (norm_multiset_sum_le _).trans (by simp)
    _ ≤ ((ρ.mat σ).charpoly.roots.map fun _ => (norm v : ℝ) ^ ((W : ℝ) / 2)).sum := Multiset.sum_map_le_sum_map _ _ fun z hz => by
      obtain ⟨i, hi⟩ := (mem_roots_iff hS c σ z).1 hz
      rw [norm_embedding ι (hw i v σ hv hσ z hi), Real.rpow_le_rpow_left_iff hq]
      gcongr
      exact hW i
    _ = _ := by simp [IsAlgClosed.card_roots_eq_natDegree]

theorem weight_le (hF : St_frobenius) (hP : PlaceFacts K) (hS : SeriesFacts K ℓ) (hs : (ofField K).IntegerTraces) (hM : IsModel ρ R e)
    (ι : PadicAlgCl ℓ →+* ℂ) (c : ρ.Series) {i : Fin c.r} {w : ℕ} (hw : ρ.HasWeight (c.factor i) w) {θ : ℝ} (hθ : ρ.HasExponent θ) :
    (w : ℝ) / 2 ≤ θ := by
  have := hP.infinite
  obtain ⟨v, hv⟩ : ∃ v, ρ.IsGood v := (Filter.eventually_cofinite.2 (hP.good ℓ ρ)).exists
  obtain ⟨σ, hσ⟩ := exists_frobenius hF v
  obtain ⟨Q, hQ, hb⟩ := hs ℓ r R v hM.admissible (hM.good v hv)
  obtain ⟨z, hz⟩ : ∃ z, z ∈ ((c.factor i).mat σ).charpoly.roots :=
    Multiset.card_pos_iff_exists_mem.1 (by simpa [IsAlgClosed.card_roots_eq_natDegree] using (c.irreducible i).1)
  have hq : (1 : ℝ) < norm v := by exact_mod_cast hP.two_le v
  rw [← Real.rpow_le_rpow_left_iff hq, ← norm_embedding ι (hw v σ hv hσ z hz)]
  apply hb θ (hM.small θ hθ)
  rw [aroots_def, RingHom.ext_int (algebraMap ℤ ℂ) (ι.comp (Int.castRingHom _)), ← Polynomial.map_map, ← charpoly_pow hM (hQ σ hσ),
    (IsAlgClosed.splits _).roots_map, roots_pow]
  exact Multiset.mem_map_of_mem _ (Multiset.mem_nsmul.2 ⟨hM.pos.ne', (mem_roots_iff hS c σ z).2 ⟨i, hz⟩⟩)

omit [NumberField K] in
theorem series_pos (c : ρ.Series) (hn : 0 < n) : 0 < c.r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine Nat.pos_of_ne_zero fun h => bot_ne_top (c.first.symm.trans ?_)
  rw [← c.last, Fin.last_eq_zero_iff.2 h]

end LPurity

open LPurity in
theorem purity (h₁ : NumberFieldArithmeticProperties) (h₂ : St_model) (h₃ : St_series_facts) (h₄ : St_places) (h₅ : St_frobenius) (h₆ : St_embedding)
    (h₇ : St_iso_charpoly) (h₈ : St_int_root) (h₉ : St_weight_part) : St_purity := by
  intro K _ _ ℓ _ n ρ hρ c
  obtain ⟨r, R, e, hM⟩ := h₂ K ℓ n ρ hρ
  obtain ⟨ι⟩ := (h₆ ℓ).1
  have hS := h₃ K ℓ
  choose w hw using fun i => exists_weight (h₄ K) (h₁ K).pure hM ι (factor_isConstituent c i)
  have hE := exists_common_field h₅ h₇ (h₁ K).polynomialFields hM ι c hw
  have hc : ∀ v σ σ', ρ.IsGood v → IsFrobenius v σ → IsFrobenius v σ' → ∀ i,
      ((c.factor i).mat σ).charpoly = ((c.factor i).mat σ').charpoly := fun v σ σ' hv hσ hσ' i => by
    obtain ⟨E, _, P, h⟩ := hE
    rw [(h i).1 v σ hv hσ, (h i).1 v σ' hv hσ']
  have ha : ∀ v σ, ρ.IsGood v → IsFrobenius v σ → ∃ P : ℤ[X], (ρ.mat σ).charpoly = P.map (Int.castRingHom _) := fun v σ hv hσ => by
    obtain ⟨Q, hQ, -⟩ := (h₁ K).integerTraces ℓ r R v hM.admissible (hM.good v hv)
    exact h₈ _ _ Q e (charpoly_monic _) hM.pos (charpoly_pow hM (hQ σ hσ))
  refine ⟨w, fun v hv => ?_, hw, fun j d U hU => ⟨isPiece h₇ hS c hw hU, fun v hv => ⟨?_, ?_⟩⟩, fun hn => ⟨?_, fun θ hθ => ?_⟩, hE⟩
  · obtain ⟨σ₀, hσ₀⟩ := exists_frobenius h₅ v
    obtain ⟨P, hP⟩ := ha v σ₀ hv hσ₀
    refine ⟨P, fun σ hσ => ?_⟩
    rw [← hP, (hS.charpoly ρ c σ).1, (hS.charpoly ρ c σ₀).1]
    exact Finset.prod_congr rfl fun i _ => hc v σ σ₀ hv hσ hσ₀ i
  · obtain ⟨p, -, hp, -, -, hu⟩ := hv
    exact fun 𝔓 h𝔓 σ hσ => ((hS.of_directSum _ U hU).1 σ).2.2 fun i => (hS.charpoly ρ c σ).2.2 (hu v hp 𝔓 h𝔓 σ hσ) i
  · obtain ⟨σ₀, hσ₀⟩ := exists_frobenius h₅ v
    obtain ⟨Q, hQ⟩ := ha v σ₀ hv hσ₀
    obtain ⟨P, hP⟩ := h₉ ℓ (Fin c.r) (fun i => ((c.factor i).mat σ₀).charpoly) w Q (norm v) ((h₄ K).two_le v) (fun _ => charpoly_monic _)
      ((hS.charpoly ρ c σ₀).1.symm.trans hQ) (fun i => hw i v σ₀ hv hσ₀) j
    refine ⟨P, fun σ hσ => ?_⟩
    rw [← hP, ((hS.of_directSum _ U hU).1 σ).1, Finset.prod_subtype (p := fun i => w i = j) (Finset.univ.filter _) (by simp)]
    exact Finset.prod_congr rfl fun i _ => hc v σ σ₀ hv hσ hσ₀ i
  · exact hasExponent (h₄ K) hS ι c hw (fun i => Finset.le_sup (Finset.mem_univ i)) ha
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, series_pos c hn⟩, Finset.mem_univ _⟩ w
    rw [hi]
    exact weight_le h₅ (h₄ K) hS (h₁ K).integerTraces hM ι c (hw i) hθ

end MainClauses.IntegralRep

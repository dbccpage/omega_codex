import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix Asymptotics
open scoped Classical

namespace LRiemann

theorem isPartialLWithoutPole_congr {P : Type} {f g : P → ℂ → ℂ} {S : Set P} {W m : ℕ} {F : ℂ → ℂ} (h : IsPartialLForFactors f S W m F)
    (hfg : ∀ v ∉ S, ∀ s, g v s = f v s) : IsPartialLForFactors g S W m F :=
  ⟨fun s hs => (h.hasProd s hs).congr_fun fun v => hfg v v.2 s, h.holomorphic, h.riemann, h.count⟩

theorem factorOf_prod {I : Type} [Fintype I] (P : I → ℂ[X]) (hP : ∀ i, P i ≠ 0) (q : ℕ) (s : ℂ) :
    factorOf (∏ i, P i).roots q s = ∏ i, factorOf (P i).roots q s := by
  unfold factorOf
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => hP i), Multiset.map_bind, Multiset.prod_bind, Finset.prod_inv_distrib]
  rfl

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {n d : ℕ}

theorem exists_frobenius (hfr : St_frobenius) (v : Place K) : ∃ σ, IsFrobenius v σ := by
  obtain ⟨⟨𝔓, h𝔓⟩, h, -⟩ := hfr K v
  obtain ⟨σ, hσ⟩ := h 𝔓 h𝔓
  exact ⟨σ, 𝔓, h𝔓, hσ⟩

omit [NumberField K] in
theorem factor_isConstituent {ρ : Rep K ℓ n} (c : ρ.Series) (i : Fin c.r) : (c.factor i).IsConstituent ρ := by
  obtain ⟨π, h, -⟩ := c.quotient i
  exact ⟨c.irreducible i, _, π, h⟩

theorem eulerFactor_eq (hloc : St_local) (U : Rep K ℓ d) (ι : PadicAlgCl ℓ →+* ℂ) {v : Place K} {σ : Gal K}
    (hv : IsUnramifiedAt U.toHom v) (hσ : IsFrobenius v σ) (s : ℂ) :
    U.eulerFactor ι v s = factorOf ((U.mat σ).charpoly.map ι).roots (norm v) s := by
  rw [← (hloc K ℓ d U v).2 σ hv hσ]
  rfl

theorem eulerFactor_series (hser : St_series_facts) (hfr : St_frobenius) (hloc : St_local) {U : Rep K ℓ d} (c : U.Series)
    (ι : PadicAlgCl ℓ →+* ℂ) {v : Place K} (hv : IsUnramifiedAt U.toHom v) (s : ℂ) :
    U.eulerFactor ι v s = ∏ i, (c.factor i).eulerFactor ι v s := by
  obtain ⟨σ, hσ⟩ := exists_frobenius hfr v
  rw [eulerFactor_eq hloc U ι hv hσ, ((hser K ℓ).charpoly U c σ).1, Polynomial.map_prod,
    factorOf_prod _ fun i => ((charpoly_monic _).map ι).ne_zero]
  exact Finset.prod_congr rfl fun i _ =>
    (eulerFactor_eq hloc _ ι (fun 𝔓 h𝔓 τ hτ => ((hser K ℓ).charpoly U c τ).2.2 (hv 𝔓 h𝔓 τ hτ) i) hσ s).symm

theorem exists_isPartialLWithoutPole_eulerFactor (hone : St_one_constituent) (hser : St_series_facts) (hfr : St_frobenius) (hloc : St_local) (hprod : St_product)
    {ρ : Rep K ℓ n} (hρ : ρ.IsIntegral) {U : Rep K ℓ d} (c : U.Series) (w : Fin c.r → ℕ) {W : ℕ}
    (hc : ∀ i, (c.factor i).IsConstituent ρ ∧ ρ.HasWeight (c.factor i) (w i)) (hW : ∀ i, w i ≤ W) (ι : PadicAlgCl ℓ →+* ℂ)
    (S : Set (Place K)) (hS : ρ.IsOmitted U S) : ∃ F, IsPartialLForFactors (U.eulerFactor ι) S W (c.count (W / 2)) F := by
  choose hw F hF using fun i => hone K ℓ n _ (w i) ρ (c.factor i) ι S hρ (hc i).1 (hc i).2 hS.finite hS.good
  obtain ⟨F', hF'⟩ := hprod (Place K) (Fin c.r) (fun i => (c.factor i).eulerFactor ι) S w
    (fun i => if Even (w i) ∧ ∀ σ, (c.factor i).mat σ = cyclotomic ℓ σ ^ (w i / 2) • 1 then 1 else 0) F W
    fun i => ⟨hW i, fun h => by simp [Nat.not_even_iff_odd.2 h], hF i⟩
  refine ⟨F', isPartialLWithoutPole_congr ?_ fun v hv s => eulerFactor_series hser hfr hloc c ι (hS.unramified v hv) s⟩
  convert hF' using 1
  rw [Rep.Series.count, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w i = 2 * (W / 2)
  · simp [h]
  · simp only [h, mt (hw i (W / 2)) h, ↓reduceIte]

theorem isPartialLFunction_of_isPartialLWithoutPole {U : Rep K ℓ d} {ι : PadicAlgCl ℓ →+* ℂ} {S : Set (Place K)} {W m : ℕ} {F : ℂ → ℂ}
    (h : IsPartialLForFactors (U.eulerFactor ι) S W m F) : IsPartialLFunctionPoleCleared U ι S W m F := by
  refine ⟨h.hasProd, h.holomorphic, h.riemann, h.count, ?_⟩
  rintro ⟨k, rfl⟩ h0
  rw [show (k + k) / 2 = k by omega] at h0
  have := h.riemann _ (by simp) h0
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Nat.cast_add] at this
  linarith

theorem hasMeromorphicL (hpl : St_places) (hany : St_any_set) {ρ : Rep K ℓ n} {U : Rep K ℓ d} {ι : PadicAlgCl ℓ →+* ℂ} {W m : ℕ}
    (h : ∀ S, ρ.IsOmitted U S → ∃ F, IsPartialLForFactors (U.eulerFactor ι) S W m F) {S : Set (Place K)} (hS : S.Finite) :
    HasMeromorphicLFunction U ι S W := by
  have hS' : ρ.IsOmitted U (S ∪ ({v | ¬ ρ.IsGood v} ∪ {v | ¬ IsUnramifiedAt U.toHom v})) :=
    ⟨hS.union (((hpl K).good ℓ ρ).union (eventually_cofinite.1 U.unramified)),
      fun v hv => by_contra fun h => hv (.inr (.inl h)), fun v hv => by_contra fun h => hv (.inr (.inr h))⟩
  obtain ⟨F, hF⟩ := h _ hS'
  exact hany (Place K) norm (fun v => ((U.localPolynomial v).map ι).roots) S _ W m F Set.subset_union_left
    (hS'.finite.subset fun _ h => h.1) (fun v _ => (hpl K).two_le v) hF

theorem pos_of_isLeast (hpl : St_places) {ρ : Rep K ℓ n} {θ : ℝ} (h : IsLeast {θ : ℝ | ρ.HasExponent θ} θ) : 0 < n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨C, hC⟩ := h.1
    have : θ ≤ θ - 1 := h.2 ⟨0, (hpl K).mono (fun v _ σ _ => ⟨0, by simp, by simp⟩) hC⟩
    linarith
  · exact hn

theorem norm_of_isWeilInteger {q w : ℕ} {z : PadicAlgCl ℓ} (h : IsWeilInteger q w z) (ι : PadicAlgCl ℓ →+* ℂ) :
    ‖ι z‖ = (q : ℝ) ^ ((w : ℝ) / 2) := by
  refine h.2 _ (mem_aroots.2 ⟨minpoly.ne_zero h.1.tower_top, ?_⟩)
  exact minpoly.aeval_algHom ℚ ι.toRatAlgHom z

theorem norm_trace_le {q w : ℕ} (A : Mat d (PadicAlgCl ℓ)) (h : ∀ z ∈ A.charpoly.roots, IsWeilInteger q w z)
    (ι : PadicAlgCl ℓ →+* ℂ) : ‖ι A.trace‖ ≤ d * (q : ℝ) ^ ((w : ℝ) / 2) := by
  rw [trace_eq_sum_roots_charpoly, map_multiset_sum]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map, Multiset.map_congr (f := (‖·‖) ∘ ι) rfl fun z hz => norm_of_isWeilInteger (h z hz) ι]
  simp [IsAlgClosed.card_roots_eq_natDegree]

theorem exists_traces (hser : St_series_facts) (hpl : St_places) (hfr : St_frobenius) (ι : PadicAlgCl ℓ →+* ℂ) {ρ : Rep K ℓ n}
    {c : ρ.Series} {w : Fin c.r → ℕ} (hw : IsPure c w) {W : ℕ} (hW : ∀ i, w i ≤ W) : ∃ (a : Place K → ℤ) (C : ℝ),
      (∀ v σ, ρ.IsGood v → IsFrobenius v σ → (ρ.mat σ).trace = a v) ∧
      ∀ v, ρ.IsGood v → |(a v : ℝ)| ≤ C * (norm v : ℝ) ^ ((W : ℝ) / 2) := by
  choose! P hP using hw.integral
  obtain ⟨a, ha⟩ : ∃ a : Place K → ℤ, ∀ v σ, ρ.IsGood v → IsFrobenius v σ → (ρ.mat σ).trace = a v := by
    refine ⟨fun v => -(P v).nextCoeff, fun v σ hv hσ => ?_⟩
    rw [trace_eq_neg_charpoly_nextCoeff, hP v hv σ hσ, nextCoeff_map (RingHom.injective_int _)]
    simp
  refine ⟨a, ∑ i, (c.dim i : ℝ), ha, fun v hv => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_frobenius hfr v
  have h1 : (1 : ℝ) ≤ (norm v : ℝ) := by exact_mod_cast one_le_two.trans ((hpl K).two_le v)
  have h2 : |(a v : ℝ)| = ‖ι (ρ.mat σ).trace‖ := by simp [ha v σ hv hσ]
  rw [h2, ((hser K ℓ).charpoly ρ c σ).2.1, map_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => (norm_trace_le _ (hw.weight i v σ hv hσ) ι).trans ?_
  have := hW i
  gcongr

theorem complex_eq_smul_iff (U : Rep K ℓ d) (ι : PadicAlgCl ℓ →+* ℂ) (σ : Gal K) (z : PadicAlgCl ℓ) :
    U.complex ι σ = ι z • 1 ↔ U.mat σ = z • 1 := by
  have : (ι z • 1 : Mat d ℂ) = (z • 1 : Mat d (PadicAlgCl ℓ)).map ι := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [this]
  exact (Matrix.map_injective ι.injective).eq_iff

theorem primeSum (hnumberFieldArith : NumberFieldArithmeticProperties) (hmod : St_model) (hser : St_series_facts) (hpl : St_places) (ι : PadicAlgCl ℓ →+* ℂ)
    {ρ : Rep K ℓ n} (hρ : ρ.IsIntegral) (c : ρ.Series) {W : ℕ} {a : Place K → ℤ} {C : ℝ}
    (ha : ∀ v σ, ρ.IsGood v → IsFrobenius v σ → (ρ.mat σ).trace = a v)
    (hC : ∀ v, ρ.IsGood v → |(a v : ℝ)| ≤ C * (norm v : ℝ) ^ ((W : ℝ) / 2)) :
    (fun x : ℝ => (∑ᶠ v ∈ {v | ρ.IsGood v ∧ (norm v : ℝ) ≤ x}, a v * Real.log (norm v)) -
      c.count (W / 2) * x ^ (W / 2 + 1 : ℕ) / ((W / 2 : ℕ) + 1)) =O[atTop] fun x => x ^ (((W : ℝ) + 1) / 2) * Real.log x ^ 2 := by
  obtain ⟨r, R, e, hR⟩ := hmod K ℓ n ρ hρ
  have he : (e : ℝ) ≠ 0 := by exact_mod_cast hR.pos.ne'
  have hgood (v) (hv : ρ.IsGood v) : (ofField K).Good R v ∧ (∀ σ, IsFrobenius v σ → (R σ).trace = (e * a v : ℤ)) ∧
      |((e * a v : ℤ) : ℝ)| ≤ e * C * (norm v : ℝ) ^ ((W : ℝ) / 2) := by
    refine ⟨hR.good v hv, fun σ hσ => (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective ?_, ?_⟩
    · rw [hR.trace, ha v σ hv hσ, map_intCast, Int.cast_mul, Int.cast_natCast]
    · rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC v hv) e.cast_nonneg
  have htrace (σ) : ι.comp (algebraMap _ _) (R σ).trace = ∑ i : Fin e × Fin c.r, ((c.factor i.2).complex ι σ).trace := by
    have h (i) : ((c.factor i).complex ι σ).trace = ι ((c.factor i).mat σ).trace := (AddMonoidHom.map_trace ι _).symm
    rw [RingHom.comp_apply, hR.trace, ((hser K ℓ).charpoly ρ c σ).2.1]
    rw [Fintype.sum_prod_type' fun (_ : Fin e) i => ((c.factor i).complex ι σ).trace]
    simp [h]
  have hcard (k : ℕ) : Nat.card {i : Fin e × Fin c.r //
      ∀ σ, (c.factor i.2).complex ι σ = ι.comp (algebraMap _ _) ((ofField K).cyc ℓ σ) ^ k • 1} = e * c.count k := by
    have h (i σ) : (c.factor i).complex ι σ = ι (cyclotomic ℓ σ) ^ k • 1 ↔ (c.factor i).mat σ = cyclotomic ℓ σ ^ k • 1 := by
      rw [← map_pow, complex_eq_smul_iff]
    trans Nat.card (Fin e × {i // ∀ σ, (c.factor i).mat σ = cyclotomic ℓ σ ^ k • 1})
    · exact Nat.card_congr ⟨fun i => (i.1.1, ⟨i.1.2, fun σ => (h _ σ).1 (i.2 σ)⟩),
        fun i => ⟨(i.1, i.2.1), fun σ => (h _ σ).2 (i.2.2 σ)⟩, fun _ => rfl, fun _ => rfl⟩
    · rw [Nat.card_prod, Nat.card_fin, Rep.Series.count]
  have hfloor : ⌊(W : ℝ) / 2⌋₊ = W / 2 := by rw [Nat.floor_div_ofNat, Nat.floor_natCast]
  have h := (hnumberFieldArith K).primeSum ℓ r R (ι.comp (algebraMap _ _)) (W / 2) (e * C) (fun v => e * a v) {v | ¬ ρ.IsGood v} (Fin e × Fin c.r)
    (fun i => c.dim i.2) (fun i => (c.factor i.2).complex ι) (by positivity) ((hpl K).good ℓ ρ) (fun v hv => hgood v (not_not.1 hv))
    (fun i => (hR.occurs ι _ (factor_isConstituent c i.2)).1) htrace
  rw [hcard, hfloor] at h
  refine (isBigO_const_mul_left_iff he).1 (h.congr (fun x => ?_) fun x => by rw [add_div])
  rw [mul_sub, mul_finsum_mem]
  congr 1
  · exact finsum_mem_congr (by simp) fun v _ => by push_cast; ring
  · push_cast; ring

end LRiemann

open LRiemann

theorem pieces (hone : St_one_constituent) (hser : St_series_facts) (hpl : St_places) (hfr : St_frobenius) (hloc : St_local)
    (hprod : St_product) (hany : St_any_set) : St_pieces := by
  intro K _ _ ℓ _ n d ρ U w hρ hU c ι
  have hc (i) := hU _ _ (factor_isConstituent c i)
  have hL := exists_isPartialLWithoutPole_eulerFactor hone hser hfr hloc hprod hρ c (fun _ => w) hc (fun _ => le_rfl) ι
  refine ⟨fun ⟨k, hk⟩ => Nat.card_eq_zero.2 (.inl ⟨fun ⟨i, hi⟩ => ?_⟩), fun S hS => (hL S hS).imp fun _ => isPartialLFunction_of_isPartialLWithoutPole,
    fun S hS _ => hasMeromorphicL hpl hany hL hS⟩
  have := (hone K ℓ n _ w ρ (c.factor i) ι _ hρ (hc i).1 (hc i).2 ((hpl K).good ℓ ρ) fun _ => not_not.1).1 _ hi
  omega

theorem riemann (hnumberFieldArith : NumberFieldArithmeticProperties) (hmod : St_model) (hpur : St_purity) (hone : St_one_constituent) (hser : St_series_facts)
    (hpl : St_places) (hfr : St_frobenius) (hloc : St_local) (hemb : St_embedding) (hprod : St_product) (hany : St_any_set) :
    St_riemann := by
  intro K _ _ ℓ _ n ρ W hleast c
  have hρ : ρ.IsIntegral := ⟨_, hleast.1⟩
  obtain ⟨w, hw⟩ := hpur K ℓ n ρ hρ c
  obtain ⟨ι₀⟩ := (hemb ℓ).1
  have hsup : Finset.univ.sup w = W :=
    Nat.cast_injective (R := ℝ) (by linarith [(hw.exponent (pos_of_isLeast hpl hleast)).unique hleast])
  have hW (i) : w i ≤ W := hsup ▸ Finset.le_sup (Finset.mem_univ i)
  have hL := exists_isPartialLWithoutPole_eulerFactor hone hser hfr hloc hprod hρ c w (fun i => ⟨factor_isConstituent c i, hw.weight i⟩) hW
  obtain ⟨a, C, ha, hC⟩ := exists_traces hser hpl hfr ι₀ hw hW
  refine ⟨fun S hS => ?_, ⟨a, ha, primeSum hnumberFieldArith hmod hser hpl ι₀ hρ c ha hC⟩, fun S hS _ ι => hasMeromorphicL hpl hany (hL ι) hS⟩
  obtain ⟨F, hF⟩ := hL ι₀ S hS
  refine ⟨F, fun ι => isPartialLFunction_of_isPartialLWithoutPole (isPartialLWithoutPole_congr hF fun v hv s => ?_)⟩
  obtain ⟨σ, hσ⟩ := exists_frobenius hfr v
  obtain ⟨P, hP⟩ := hw.integral v (hS.good v hv)
  simp only [eulerFactor_eq hloc ρ _ (hS.unramified v hv) hσ, hP σ hσ, Polynomial.map_map]
  rw [RingHom.ext_int (ι.comp _) (ι₀.comp (Int.castRingHom _))]

end MainClauses.IntegralRep

import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Filter Matrix Polynomial
open scoped ComplexConjugate Classical

namespace PairCompatibleSystem
variable {K : Type} [Field K] [NumberField K]

theorem dimension (hc : St_constituent) (hu : St_constituent_unique) (P : Pair K ℂ) {d g : ℕ} (hd : P.Index d)
    (hg : topologicalKrullDim P.A.X.left = g) {ℓ : ℕ} [Fact ℓ.Prime] (ψ : P.E →+* PadicAlgCl ℓ) {n d' : ℕ} {t : Rep K ℓ n}
    (ht : Constituent P.A (fun e => ψ (P.toImageField e)) d' t) : d' = d ∧ 0 < d ∧ 2 * g = n * d * Module.finrank ℚ P.E := by
  obtain ⟨n', t', ht', hn'⟩ := hc K ℓ P ψ d hd
  obtain ⟨h1, j, -⟩ := (hu K ℓ P.A (P.lam ψ) n' n d t' t ht').1 d' ht
  have hn : n' = n := by simpa using j.finrank_eq
  exact ⟨h1, ht'.1, hn ▸ hn' g hg⟩

theorem one_dimension (hi : St_index) (hc : St_constituent) (hu : St_constituent_unique) (P : Pair K ℂ) :
    ∃ n₀ : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ψ : P.E →+* PadicAlgCl ℓ) (n d : ℕ) (t : Rep K ℓ n),
      Constituent P.A (fun e => ψ (P.toImageField e)) d t → n = n₀ := by
  obtain ⟨hE, ⟨d, hd, -⟩, h⟩ := hi K P
  obtain ⟨g, hg, -⟩ := h d hd
  refine ⟨2 * g / (d * Module.finrank ℚ P.E), fun ℓ _ ψ n d' t ht => ?_⟩
  obtain ⟨-, h0, h1⟩ := dimension hc hu P hd hg ψ ht
  rw [h1, Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.mul_pos h0 Module.finrank_pos)]

theorem exists_embedding (E : Subfield ℂ) [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (E →+* PadicAlgCl ℓ) :=
  ⟨(IsAlgClosed.lift (R := ℚ) (S := E) (M := PadicAlgCl ℓ)).toRingHom⟩

theorem exists_frobenius (hf : MainClauses.IntegralRep.St_frobenius) (v : Place K) : ∃ σ : GaloisGroup K, IsFrobeniusAt v σ ∧
    ∀ {n : ℕ} {k : Type} [Field k] (r : GaloisGroup K → GL (Fin n) k) (Q : k[X]), HasPolynomial r v Q → (r σ).val.charpoly = Q := by
  obtain ⟨⟨𝔓, h𝔓⟩, h, -⟩ := hf K v
  obtain ⟨σ, hσ⟩ := h 𝔓 h𝔓
  exact ⟨σ, ⟨𝔓, h𝔓.1, h𝔓.2, hσ⟩, fun r Q hr => (hr 𝔓 h𝔓.1 h𝔓.2 σ).2 hσ⟩

theorem natDegree_eq (hf : MainClauses.IntegralRep.St_frobenius) {v : Place K} {n : ℕ} {E k : Type} [Field E] [Field k] (ψ : E →+* k)
    (r : GaloisGroup K → GL (Fin n) k) (Q : E[X]) (h : HasPolynomial r v (Q.map ψ)) : Q.natDegree = n := by
  obtain ⟨σ, -, hσ⟩ := exists_frobenius hf v
  rw [← natDegree_map ψ, ← hσ r _ h, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

omit [NumberField K] in
theorem exists_prime (v : Place K) : ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : 𝓞 K) ∉ v.asIdeal := by
  by_cases h : ((2 : ℕ) : 𝓞 K) ∈ v.asIdeal
  · refine ⟨3, Nat.prime_three, fun h' => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
    have := v.asIdeal.sub_mem h' h
    norm_num at this ⊢
    exact this
  · exact ⟨2, Nat.prime_two, h⟩

theorem sqrt_pos (v : Place K) : 0 < √(v.asIdeal.absNorm : ℝ) :=
  Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

theorem polynomial_roots (R : Place K → ℂ[X]) (v : Place K) (h : (R v).Monic) :
    polynomial (fun v => (R v).roots.map (· / (√(v.asIdeal.absNorm : ℝ) : ℂ))) 1 v = R v := by
  have h0 : (√(v.asIdeal.absNorm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos v).ne'
  rw [polynomial, Multiset.map_map]
  conv_rhs => rw [(IsAlgClosed.splits (R v)).eq_prod_roots_of_monic h]
  congr 2
  funext z
  simp only [Function.comp, pow_one, mul_div_cancel₀ _ h0]

theorem weil_number {W : ℤ[X]} (hW : W.Monic) {q : ℕ} (h : ∀ z : ℂ, aeval z W = 0 → ‖z‖ ^ 2 = q) {z : ℂ} (hz : aeval z W = 0) :
    IsIntegral ℤ z ∧ ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = √(q : ℝ) ^ 1 := by
  refine ⟨⟨W, hW, hz⟩, fun z' hz' => ?_⟩
  have h1 : minpoly ℚ z ∣ W.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ z (by rwa [aeval_map_algebraMap])
  have h2 : aeval z' W = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero h1 (mem_aroots.1 hz').2
  rw [pow_one, ← h z' h2, Real.sqrt_sq (norm_nonneg _)]

theorem norm_eq_one {α : System K} (h : IsWeil α 1) : ∀ᶠ v in cofinite, ∀ z ∈ α v, ‖z‖ = 1 := by
  obtain ⟨E, -, h⟩ := h
  filter_upwards [h] with v hv z hz
  have hr : (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ 1 * z ∈ (polynomial α 1 v).roots := by
    have : polynomial α 1 v = (((α v).map fun z => (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ 1 * z).map fun w => X - C w).prod := by
      rw [Multiset.map_map]; rfl
    rw [this, roots_multiset_prod_X_sub_C]
    exact Multiset.mem_map_of_mem _ hz
  obtain ⟨h1, h2⟩ := hv.2 _ hr
  have h3 := h2 _ (mem_aroots.2 ⟨minpoly.ne_zero h1.tower_top, minpoly.aeval ℚ _⟩)
  rw [pow_one, pow_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h3
  exact mul_left_cancel₀ (sqrt_pos v).ne' (h3.trans (_root_.mul_one _).symm)

def conjugate (P : Pair K ℂ) : P.E →+* P.bar.E :=
  ((starRingEnd ℂ).comp P.E.subtype).codRestrict P.bar.E fun a => by
    have : P.E ≤ P.bar.E.comap (starRingEnd ℂ) :=
      Subfield.closure_le.2 (by rintro _ ⟨e, rfl⟩; exact (P.bar.toImageField e).2)
    exact this a.2

theorem matches_bar {P : Pair K ℂ} {α : System K} (h : MatchesSystem P α) : MatchesSystem P.bar fun v => (α v).map conj := by
  obtain ⟨Q, hQ, h⟩ := h
  refine ⟨fun v => (Q v).map (conjugate P), ?_, fun ℓ _ ψ => ?_⟩
  · filter_upwards [hQ] with v hv
    have : P.bar.E.subtype.comp (conjugate P) = (starRingEnd ℂ).comp P.E.subtype := rfl
    rw [Polynomial.map_map, this, ← Polynomial.map_map, hv, polynomial, polynomial, Polynomial.map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    congr 2
    funext z
    simp
  · obtain ⟨n, d, t, ht, hv⟩ := h ℓ (ψ.comp (conjugate P))
    exact ⟨n, d, t, ht, by simpa only [Polynomial.map_map] using hv⟩

end PairCompatibleSystem
open PairCompatibleSystem

theorem compatible (h₁ : St_power_traces) (h₂ : St_power_sums) (h₃ : St_index) (h₄ : St_constituent) (h₅ : St_constituent_unique) :
    St_compatible := by
  intro K _ _ P
  have hE := (h₃ K P).1
  obtain ⟨n₀, hn⟩ := one_dimension h₃ h₄ h₅ P
  choose R hR using h₂ P.E n₀
  obtain ⟨b, hb⟩ := Filter.skolem.1 (h₁ K P)
  refine ⟨fun v => R (b v), ?_⟩
  filter_upwards [hb] with v ⟨W, _, hv⟩ ℓ _ hℓ ψ n d t ht 𝔓 hp hl σ
  obtain ⟨hI, hF⟩ := hv ℓ hℓ ψ n d t ht
  obtain rfl := hn ℓ ψ n d t ht
  exact ⟨fun h => hI σ ⟨𝔓, hp, hl, h⟩, fun h => hR (b v) _ ψ _ (hF σ ⟨𝔓, hp, hl, h⟩).2.2⟩

theorem system (h₁ : St_compatible) (h₂ : St_power_traces) (h₃ : St_index) (h₄ : St_constituent) (h₅ : MainClauses.IntegralRep.St_places)
    (h₆ : MainClauses.IntegralRep.St_frobenius) : St_system := by
  intro K _ _ P
  obtain ⟨hE, ⟨d, hd, -⟩, h⟩ := h₃ K P
  obtain ⟨g, hg, -⟩ := h d hd
  obtain ⟨Q, hQ⟩ := h₁ K P
  have key : ∀ᶠ v : Place K in cofinite, (Q v).Monic ∧ ∃ W : ℤ[X], W.Monic ∧ (∀ z : ℂ, aeval z W = 0 → ‖z‖ ^ 2 = ResidueFieldCard₂ v) ∧
      Q v ∣ W.map (Int.castRingHom _) := by
    filter_upwards [hQ, h₂ K P] with v hv ⟨b, W, hW, hb⟩
    obtain ⟨ℓ, hℓ, hℓv⟩ := exists_prime v
    have := Fact.mk hℓ
    obtain ⟨ψ⟩ := exists_embedding P.E ℓ
    obtain ⟨n, t, ht, -⟩ := h₄ K ℓ P ψ d hd
    obtain ⟨σ, hσ, hp⟩ := exists_frobenius h₆ v
    have e := hp t _ (hv ℓ hℓv ψ n d t ht)
    obtain ⟨hm, hdvd, -⟩ := (hb ℓ hℓv ψ n d t ht).2 σ hσ
    refine ⟨monic_of_injective ψ.injective (e ▸ Matrix.charpoly_monic _), W, hm, hW, (map_dvd_map' ψ).1 ?_⟩
    rw [← e, Polynomial.map_map, Subsingleton.elim (ψ.comp (Int.castRingHom _)) (Int.castRingHom _)]
    exact hdvd
  have hpoly : ∀ᶠ v : Place K in cofinite, (Q v).map P.E.subtype =
      polynomial (fun v => ((Q v).map P.E.subtype).roots.map (· / (√(v.asIdeal.absNorm : ℝ) : ℂ))) 1 v :=
    key.mono fun v hv => (polynomial_roots (fun v => (Q v).map P.E.subtype) v (hv.1.map _)).symm
  have hrep : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ψ : P.E →+* PadicAlgCl ℓ), ∃ t : Rep K ℓ (2 * g / (d * Module.finrank ℚ P.E)),
      Constituent P.A (fun e => ψ (P.toImageField e)) d t ∧ ∀ᶠ v in cofinite, HasPolynomial t v ((Q v).map ψ) := by
    intro ℓ hℓ ψ
    obtain ⟨n, t, ht, hn⟩ := h₄ K ℓ P ψ d hd
    obtain rfl : n = 2 * g / (d * Module.finrank ℚ P.E) := by
      rw [hn g hg, Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.mul_pos ht.1 Module.finrank_pos)]
    refine ⟨t, ht, ?_⟩
    filter_upwards [hQ, ((h₅ K).finite_over ℓ hℓ.out).1.compl_mem_cofinite] with v hv hℓv
    exact hv ℓ hℓv ψ _ d t ht
  refine ⟨_, 2 * g / (d * Module.finrank ℚ P.E), ⟨Q, hpoly, fun ℓ _ ψ => ?_⟩, ⟨P.E, hE, ?_⟩, P.E, Q, hE, hpoly, fun ℓ _ ψ => ?_⟩
  · obtain ⟨t, ht⟩ := hrep ℓ ψ
    exact ⟨_, d, t, ht⟩
  · filter_upwards [key, hpoly] with v ⟨_, W, hW, hz, hdvd⟩ hv
    rw [← hv]
    refine ⟨fun i => by rw [coeff_map]; exact ((Q v).coeff i).2, fun z hr => weil_number hW hz ?_⟩
    have h1 := (isRoot_of_mem_roots hr).dvd (Polynomial.map_dvd P.E.subtype hdvd)
    rwa [Polynomial.map_map, Subsingleton.elim (P.E.subtype.comp (Int.castRingHom _)) (algebraMap ℤ ℂ), IsRoot.def,
      eval_map_algebraMap] at h1
  · obtain ⟨t, -, ht⟩ := hrep ℓ ψ
    exact ⟨t, ht⟩

theorem rank (h₁ : St_index) (h₂ : St_constituent) (h₃ : St_constituent_unique) (h₄ : MainClauses.IntegralRep.St_frobenius)
    (h₅ : MainClauses.IntegralRep.St_places) : St_rank := by
  intro K _ _ P α m d ⟨Q, hQ, hM⟩ ⟨E, R, hE', hR, hC⟩ hd
  obtain ⟨hE, -, h⟩ := h₁ K P
  obtain ⟨g, hg, hdvd⟩ := h d hd
  obtain ⟨n₀, hn⟩ := one_dimension h₁ h₂ h₃ P
  have := (h₅ K).infinite
  obtain ⟨ψ⟩ := exists_embedding P.E 2
  obtain ⟨ψ'⟩ := exists_embedding E 2
  obtain ⟨n, d', t, ht, htv⟩ := hM 2 ψ
  obtain ⟨r, hr⟩ := hC 2 ψ'
  obtain ⟨v, e₁, e₂, e₃, e₄⟩ := (hQ.and (hR.and (htv.and hr))).exists
  obtain rfl : n = m := by
    rw [← natDegree_eq h₄ ψ t _ e₃, ← natDegree_eq h₄ ψ' r _ e₄, ← natDegree_map P.E.subtype, ← natDegree_map E.subtype (p := R v), e₁, e₂]
  obtain ⟨-, h0, h2⟩ := dimension h₂ h₃ P hd hg ψ ht
  refine ⟨fun ℓ _ χ n' d'' s hs => ⟨(hn ℓ χ n' d'' s hs).trans (hn 2 ψ n d' t ht).symm, (dimension h₂ h₃ P hd hg χ hs).1⟩, ?_, g, hg, h2⟩
  rw [h2, pow_two] at hdvd
  exact Nat.dvd_of_mul_dvd_mul_right h0 (Nat.dvd_of_mul_dvd_mul_right Module.finrank_pos hdvd)

theorem dual (h₁ : St_system) (h₂ : St_system_unique) : St_dual := by
  intro K _ _ P α α' hα hα'
  obtain ⟨β, -, hβ, hW, -⟩ := h₁ K P
  filter_upwards [(h₂ K P α β hα).1 hβ, (h₂ K P.bar α' _ hα').1 (matches_bar hα), norm_eq_one hW] with v e₁ e₂ h
  rw [e₂]
  exact Multiset.map_congr rfl fun z hz => (Complex.inv_eq_conj (h z (e₁ ▸ hz))).symm

end MainClauses.AbelianCuspForms

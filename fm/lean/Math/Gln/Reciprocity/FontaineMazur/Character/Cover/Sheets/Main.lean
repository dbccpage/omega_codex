import Gln.Reciprocity.FontaineMazur.Character.Cover.PositiveDensity
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.SheetsExist
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.TraceFunction
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Cover.Filtration

open Filter FontaineMazurTheory.Fine

namespace FontaineMazurTheory.Character

theorem IsList.exists_readsList {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    {Q : Type} [Group Q] [Finite Q] {bad : Finset ℕ} {q : Gal(Ω/ℚ) →* Q} {w : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → ℕ}
    {list : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)} (h : IsList bad q w list) (σ : PadicAlgCl ℓ →+* ℂ) :
    ∃ (Λ : DepthSpace) (P : PrimeDepths Λ) (G : Ground Λ) (K : Type) (_ : Group K) (_ : Monodromy.CompactGroup K)
      (V : Monodromy.Frobenius P K) (π : _) (f : _), ReadsList σ bad w list G V π f := by
  obtain ⟨Λ, V, G, _, K, _, _, F, proj, Cov, base, cover, S, maps, galois, members⟩ := h.exists_isSteadyCoverFamily σ
  have (τ) (mem : τ ∈ list) : ∃ f : K → ℂ, Continuous f ∧
      Module.rank ℂ (translates f) ≤ Module.finrank (PadicAlgCl ℓ) (translates τ) ∧ f 1 = σ (τ 1) ∧
      (∀ ε > 0, ∀ η > 0, Usually bad F atTop η fun p k φ => ‖f k - σ (τ φ) / (√p : ℝ) ^ w τ‖ ≤ ε) ∧
      ∀ p, p.Prime → p ∉ bad → F.Separates G p
        {k | (∀ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup → proj U k = 1) ∧ f k⁻¹ ≠ f 1} ∧
        (F.Separates G p {1}ᶜ → ∀ (i : ℕ) (U : OpenNormalSubgroup _), inertiaOutside Ω bad ≤ U.toSubgroup → ∀ᵐ k ∂F.law p,
          ∃ φ, IsGoodFrobenius bad p φ ∧ proj U k = φ ∧ f (k ^ i) = σ (τ (φ ^ i)) / (√p : ℝ) ^ (i * w τ)) := by
    obtain ⟨W, B, ι, T, H, κ, frob, big, L, sheets⟩ := members τ mem
    have R (j) := (sheets.nonempty_sheetsAndForm S (fun t => (L.exists_level t).imp fun _ ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, (d t le_rfl).1⟩)
      (precision_pos j) (pow_le_one₀ (by norm_num) (by norm_num))).some
    obtain ⟨f, cont, rank, one, reads, large⟩ := TraceFunctionExistence.exists_function R S frob big base cover.isCover
    have value {p φ} (hφ : IsGoodFrobenius bad p φ) (i) :
        κ⁻¹ * T.normalised ι p i φ = σ (τ (φ ^ i)) / (√p : ℝ) ^ (i * w τ) := by
      rw [Member.normalised, L.emb_trace (p := p) (frob ▸ hφ), L.w_eq, mul_div_assoc, inv_mul_cancel_left₀ L.ne_zero]
    refine ⟨fun k => κ⁻¹ * f k, by fun_prop, ?_, ?_, fun ε pos η hη => ?_, fun p hp good => ⟨?_, fun sep i U hU => ?_⟩⟩
    · refine (Submodule.rank_mono (Submodule.span_le.2 ?_)).trans (L.rank_eq ▸ rank)
      rintro _ ⟨g, rfl⟩
      exact (translates f).smul_mem κ⁻¹ (translate_mem f g)
    · obtain ⟨p, hp, good⟩ := (frequently_good bad).exists
      simpa [Member.normalised, one] using value ⟨hp, good, Primes.isFrobenius_frob Ω hp⟩ 0
    · have κ0 := norm_pos_iff.2 L.ne_zero
      refine (large _ (mul_pos κ0 pos) η hη).mono le_rfl fun p k φ hφ le => ?_
      have := value hφ 1
      rw [pow_one, one_mul] at this
      rwa [← this, ← mul_sub, norm_mul, norm_inv, inv_mul_le_iff₀ κ0]
    · exact (TraceFunctionExistence.separates R S reads hp good).mono fun k hk => ⟨hk.1, fun e => hk.2 (by simp only [e, one])⟩
    · exact (TraceFunctionExistence.ae_eq R S frob reads hp good sep i U hU).mono fun k ⟨φ, hφ, a, e⟩ =>
        ⟨φ, hφ, a, by rw [← value hφ, ← e]⟩
  choose! f cont rank one large fixed using this
  have := h.finite.fintype
  refine ⟨Λ, _, G, K, _, _, F, proj, f, base, cover, fun U hU => (maps U hU).1, S.isOpen, fun U U' hU => (maps U hU).2 U',
    cont, rank, one, fun U hU ε pos => ?_, galois, fun p hp good => ?_, fun p hp good sep τ mem => (fixed τ mem p hp good).2 sep⟩
  · have share : 0 < ε / (Fintype.card list + 1) := by positivity
    have := ((S.large.above U hU _ share).and (Usually.all .univ fun (τ : list) _ => large τ τ.2 ε pos _ share)).mono (ε' := ε)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; apply le_of_eq; field_simp; ring) fun _ _ _ _ => id
    filter_upwards [this.law_le, eventually_notMem bad] with p le good
    by_cases hp : p.Prime
    · simpa only [Finset.mem_univ, forall_const, Subtype.forall] using le hp good
    · simp [F.law_eq_zero hp, pos.le]
  · exact (Monodromy.Frobenius.Separates.iUnion hp fun τ : list => (fixed τ τ.2 p hp good).1).mono
      fun k ⟨a, τ, mem, ne⟩ => Set.mem_iUnion.2 ⟨⟨τ, mem⟩, a, ne⟩

end FontaineMazurTheory.Character

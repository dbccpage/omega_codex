import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open NumberField Filter Matrix Polynomial
open scoped Classical

namespace FGeneration
variable {K : Type} [Field K] [NumberField K]

theorem polynomial_sum {r : ℕ} (β : Fin r → System K) (a : ℕ) (v : Place K) :
    polynomial (fun v => ∑ i, β i v) a v = ∏ i, polynomial (β i) a v := by
  unfold polynomial
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]

theorem polynomial_inj (α β : System K) (a : ℕ) (v : Place K) (h : polynomial α a v = polynomial β a v) : α v = β v := by
  have hN : v.asIdeal.absNorm ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hc : ((√(v.asIdeal.absNorm : ℝ) : ℝ) : ℂ) ^ a ≠ 0 := by
    refine pow_ne_zero _ ?_
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero (Nat.cast_nonneg _)]
    exact_mod_cast hN
  have key : ∀ γ : System K, (polynomial γ a v).roots = (γ v).map fun z => ((√(v.asIdeal.absNorm : ℝ) : ℝ) : ℂ) ^ a * z := fun γ => by
    rw [← roots_multiset_prod_X_sub_C ((γ v).map _), Multiset.map_map]
    rfl
  have := congrArg roots h
  rw [key, key] at this
  exact Multiset.map_injective (mul_right_injective₀ hc) this

end FGeneration

theorem occurs (hB : TheoremB 2) (h₁ : St_hypothesis) (h₂ : St_finite_part) (h₃ : St_coordinates) (h₄ : St_extend_semisimple) : St_occurs := by
  intro K _ _ N R hR
  obtain ⟨hG, hS⟩ := h₁ K 2 N R hR
  have hss : (toRep R.toMonoidHom).IsSemisimpleRepresentation :=
    (h₄ (GaloisGroup K) ℚ_[2] ℚ_[2] (RingHom.id _) N R.toMonoidHom).2.1 hR.semisimple
  obtain ⟨V₀, V₁, hc, hf, n, A, hn, ⟨S⟩⟩ := hB K (Fin N → ℚ_[2]) (toRep R.toMonoidHom) hG hss hS
  have h0 : V₀ = ⊥ := h₂ K 2 N R hR V₀ hf
  subst h0
  have h1 : V₁ = ⊤ := eq_top_of_bot_isCompl hc
  have hmem : ∀ x, x ∈ V₁.toSubmodule := fun x => by rw [h1]; trivial
  obtain ⟨T, e, -, he⟩ := (h₃ K 2 A).2 _ _ S
  refine ⟨A, T, e.toLinearMap ∘ₗ DirectSum.lof ℚ_[2] (Fin n) (fun _ => V₁.toSubmodule) ⟨0, hn⟩ ∘ₗ
    LinearMap.codRestrict V₁.toSubmodule LinearMap.id hmem, ?_, fun g x => ?_⟩
  · intro x y hxy
    exact congrArg Subtype.val (DirectSum.of_injective (β := fun _ : Fin n => V₁.toSubmodule) ⟨0, hn⟩ (e.injective hxy))
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← he, Representation.directSum_apply, DirectSum.lmap_lof]
    rfl

theorem generation (h₁ : St_pure) (h₂ : St_block_sum) (h₃ : St_embeds) (h₄ : St_model) (h₅ : St_occurs) (h₆ : St_decompose) (h₇ : St_simple_factor)
    (h₈ : St_simple_part) (h₉ : St_system) (h₁₀ : St_constituent_unique) (h₁₁ : St_section) (h₁₂ : St_schur)
    (h₁₃ : MainClauses.IntegralRep.St_embedding) (h₁₄ : MainClauses.IntegralRep.St_frobenius) : St_generation := by
  intro K _ _ α m hW hC
  obtain ⟨E, P, hE, hP, hr⟩ := hC
  obtain ⟨κ⟩ := (h₁₃ 2).1
  obtain ⟨ψ, hψ⟩ := h₁₁ 2 κ E hE
  obtain ⟨N, R, hR, hm⟩ := h₄ K 2 m E P ((h₁ K α E P hE hP).1 hW) (hr 2)
  obtain ⟨r, hrs, hrP, hrR⟩ := hm ψ
  obtain ⟨A, T, hT⟩ := h₅ K N R hR
  have hbar : Embeds (along (algebraMap _ (PadicAlgCl 2)) R) T.bar := (h₃ _ _ _ (algebraMap _ (PadicAlgCl 2)) _ _ _ R T.ρ T.ρ hT).1
  have hrT : Embeds r T.bar := (h₃ _ _ _ (RingHom.id _) _ _ _ r _ T.bar hrR).2 hbar
  obtain ⟨a, d, s, hs, hsum⟩ := (h₆ _ _ m r hrs).1
  obtain ⟨-, -, hemb, hchar⟩ := (h₂ (GaloisGroup K) (PadicAlgCl 2) (Fin a) d).2 m r _ hsum
  have key : ∀ i, ∃ (Pi : Pair K ℂ) (β : System K), MatchesSystem Pi β ∧ ∀ᶠ v : Place K in cofinite,
      ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal → ∀ σ : GaloisGroup K,
        (∀ x, σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓) → (s i σ).val.charpoly.map κ = polynomial β 1 v := fun i => by
    have hi : Embeds (s i) T.bar := (h₃ _ _ _ (RingHom.id _) _ _ _ (s i) r T.bar (hemb i)).2 hrT
    obtain ⟨B, S, hB, hiS⟩ := h₇ K 2 (d i) A T (s i) (hs i) hi
    obtain ⟨Pi, ψi, di, hψi, hcon⟩ := h₈ K 2 (d i) κ B S (s i) hB (hs i) hiS
    obtain ⟨β, _, hβ, -, -⟩ := h₉ K Pi
    refine ⟨Pi, β, hβ, ?_⟩
    obtain ⟨Q, hQ, ht⟩ := hβ
    obtain ⟨n, d', t, hcon', htQ⟩ := ht 2 ψi
    have heq : Equivalent (s i) t := ((h₁₀ K 2 Pi.A _ (d i) n di (s i) t hcon).1 d' hcon').2
    have hcp := ((h₁₂ _ _ _ _ (s i) t).2.2 heq).2.2.2
    filter_upwards [hQ, htQ] with v h1 h2 𝔓 hp hl σ hσ
    rw [(hcp σ).1, (h2 𝔓 hp hl σ).2 hσ, Polynomial.map_map, hψi, h1]
  choose Pi β hβ hpoly using key
  refine ⟨a, Pi, β, hβ, ?_⟩
  filter_upwards [hP, hrP, eventually_all.2 hpoly] with v h1 h2 h3
  obtain ⟨⟨𝔓, h𝔓⟩, hfr, -⟩ := h₁₄ K v
  obtain ⟨σ, hσ⟩ := hfr 𝔓 h𝔓
  refine FGeneration.polynomial_inj α (fun v => ∑ i, β i v) 1 v ?_
  rw [FGeneration.polynomial_sum, ← h1, ← hψ, ← Polynomial.map_map, ← (h2 𝔓 h𝔓.1 h𝔓.2 σ).2 hσ, (hchar σ).1, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun i _ => h3 i 𝔓 h𝔓.1 h𝔓.2 σ hσ

end MainClauses.AbelianCuspForms

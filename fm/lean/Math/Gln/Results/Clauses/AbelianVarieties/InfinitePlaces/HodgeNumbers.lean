import Gln.Results.Clauses.AbelianVarieties.Statements.InfinitePlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open NumberField IsDedekindDomain Filter Matrix Polynomial
open scoped Classical

namespace IHodge

theorem eventually_notMem (K : Type) [Field K] [NumberField K] (x : 𝓞 K) (hx : x ≠ 0) : ∀ᶠ v : Place K in cofinite, x ∉ v.asIdeal := by
  have h : Ideal.span {x} ≠ 0 := by simpa using hx
  refine (Ideal.finite_factors h).subset fun v hv => ?_
  simpa [Ideal.dvd_span_singleton] using hv

theorem sign_coeff_zero (s : Multiset ℂ) (f : ℂ → ℂ) :
    (-1) ^ s.card * (s.map fun z => X - C (f z)).prod.coeff 0 = (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_coeff_zero, ← ih, coeff_sub, coeff_X_zero, coeff_C_zero]
    ring

theorem natDegree_prod (s : Multiset ℂ) (f : ℂ → ℂ) : (s.map fun z => X - C (f z)).prod.natDegree = s.card := by
  have h := natDegree_multiset_prod_X_sub_C_eq_card (s.map f)
  rwa [Multiset.map_map, Multiset.card_map] at h

theorem pow_norm_injective (N : Type) [Field N] [NumberField N] (𝔓 : Place N) :
    Function.Injective fun a : ℕ => 𝔓.valuation N (ResidueFieldCard₂ 𝔓 : N) ^ a := by
  have h0 : ResidueFieldCard₂ 𝔓 ≠ 0 := fun h => 𝔓.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : 𝔓.valuation N (ResidueFieldCard₂ 𝔓 : N) < 1 := by
    have h := (𝔓.valuation_lt_one_iff_mem (K := N) (ResidueFieldCard₂ 𝔓 : 𝓞 N)).2 (Ideal.absNorm_mem _)
    simpa using h
  refine (pow_right_strictAnti₀ (zero_lt_iff.2 ?_) h1).injective
  simpa using h0

end IHodge

theorem hodge (h₁ : ShimuraTaniyamaFormula) (h₂ : Core) (h₃ : St_degree_one) (h₄ : St_closure) (h₅ : St_valuation) (h₆ : St_below)
    (h₇ : St_frobenius_exists) : St_hodge := by
  intro K _ _ P α k d τ hM hd hD
  obtain ⟨m, hm, hST⟩ := h₁ K P τ
  suffices h : d * k τ = m from h ▸ hm
  have hE : NumberField P.E := ((h₂ K).centre P).1
  obtain ⟨N, _, _, _, j, φ₀, hφ, hbij⟩ := h₄ K P.E hE
  obtain ⟨τ₀, hτ⟩ : ∃ τ₀ : K →+* N, j.comp τ₀ = τ := hbij.2 τ
  let ψ : P.E →+* PadicAlgCl 2 := (IsAlgClosed.lift : P.E →ₐ[ℚ] PadicAlgCl 2).toRingHom
  obtain ⟨Q, hQ, hψ⟩ := hM
  obtain ⟨n, d', t, hcon, polarization_condition⟩ := hψ 2 ψ
  obtain ⟨β, n', hβ, -, hcomp⟩ := (h₂ K).system P
  obtain rfl : d' = d := ((h₂ K).rank P β n' d hβ hcomp hd 2 ψ n d' t hcon).2
  obtain ⟨b, hb, hbv⟩ := h₆ K N τ₀
  have h2 := IHodge.eventually_notMem K ((2 : ℕ) : 𝓞 K) (Nat.cast_ne_zero.2 two_ne_zero)
  obtain ⟨𝔓, hp, hS, hV, hQv, hPv, h2v⟩ := ((h₃ N).frequently_cofinite.and_eventually
    ((hST N j τ₀ φ₀ hτ hφ).and ((h₅ K N j α k τ₀ hbij hD).and (hb.eventually (hQ.and (polarization_condition.and h2)))))).exists
  have hv := ((hbv 𝔓).1 (b 𝔓)).2 rfl
  obtain ⟨σ, hσ⟩ := h₇ K (b 𝔓)
  have hchar : (t σ).val.charpoly = (Q (b 𝔓)).map ψ := by
    obtain ⟨I, hI, hIv, hIσ⟩ := hσ
    exact (hPv I hI hIv σ).2 hIσ
  simp only [polynomial, pow_one] at hQv
  have hn : (α (b 𝔓)).card = n := by
    have a := congrArg natDegree hchar
    have c := congrArg natDegree hQv
    rw [Matrix.charpoly_natDegree_eq_dim, natDegree_map, Fintype.card_fin] at a
    rw [IHodge.natDegree_prod, natDegree_map] at c
    omega
  have hdet : (t σ).val.det = ψ ((-1) ^ n * (Q (b 𝔓)).coeff 0) := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hchar, Fintype.card_fin, coeff_map, map_mul, map_pow, map_neg, _root_.map_one]
  have hy : j (φ₀ ((-1) ^ n * (Q (b 𝔓)).coeff 0)) = ((α (b 𝔓)).map fun z => (√(ResidueFieldCard₂ (b 𝔓) : ℝ) : ℂ) * z).prod := by
    rw [← RingHom.comp_apply, hφ, map_mul, map_pow, map_neg, _root_.map_one, ← coeff_map, hQv, ← hn]
    exact IHodge.sign_coeff_zero _ _
  have e₁ := hS hp _ hv 2 h2v ψ n d' t σ _ hcon hσ hdet
  rw [hV hp _ hv _ hy, hτ, ← pow_mul, mul_comm] at e₁
  exact IHodge.pow_norm_injective N 𝔓 e₁

end MainClauses.AbelianCuspForms

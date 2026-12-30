import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.ArithmeticSteps
import Gln.Reciprocity.FontaineMazur.Traces.Purity.Main
import Gln.Reciprocity.FontaineMazur.WeightZeroFiniteImage

set_option autoImplicit false

noncomputable section

open Filter NumberField IsDedekindDomain Polynomial FontaineMazurTheory.SatoTate FontaineMazurTheory.Traces.Galois
open FontaineMazurTheory.Character (IsSummand IsTrace IsIrreducibleTrace)

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace Integral

section Groups

variable {k G G' : Type} [Field k] [Group G] [Group G'] (f : G →* G')

theorem isTrace_comp {T : G' → k} (h : IsTrace f.range T) : IsTrace ⊤ (T ∘ f) := by
  obtain ⟨n, ρ, e⟩ := h.exists_rep
  exact ⟨fun g hg => (hg trivial).elim, n, ρ.comp (f.rangeRestrict.comp (Subgroup.subtype ⊤)), fun g => e (f.rangeRestrict g)⟩

theorem isIrreducibleTrace_extend (hf : Function.Injective f) {θ : G → k} (h : IsIrreducibleTrace ⊤ θ) :
    IsIrreducibleTrace f.range (Function.extend f θ 0) := by
  obtain ⟨n, hn, ρ, span, e⟩ := h.exists_rep
  let u : f.range ≃* (⊤ : Subgroup G) := (MonoidHom.ofInjective hf).symm.trans Subgroup.topEquiv.symm
  refine ⟨fun g hg => Function.extend_apply' _ _ _ hg, n, hn, ρ.comp u.toMonoidHom, ?_, fun g => ?_⟩
  · rw [← span]
    exact congrArg _ (u.surjective.range_comp ρ)
  · have hg : g.val = f (u g).val := (MonoidHom.apply_ofInjective_symm hf g).symm
    rw [hg, hf.extend_apply]
    exact e (u g)

theorem extend_sub (hf : Function.Injective f) (τ θ : G → k) :
    Function.extend f τ 0 - Function.extend f θ 0 = Function.extend f (τ - θ) 0 := by
  funext g
  by_cases hg : ∃ a, f a = g
  · obtain ⟨a, rfl⟩ := hg
    simp only [Pi.sub_apply, hf.extend_apply]
  · simp [Function.extend_apply' _ _ _ hg]

end Groups

theorem isGalois (F Ω : Type) [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω] [IsAlgClosure F Ω] : IsGalois ℚ Ω := by
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ F Ω
  have : IsAlgClosure ℚ Ω := ⟨IsAlgClosure.isAlgClosed F, this⟩
  exact ⟨⟩

theorem tendsto_absNorm (F : Type) [Field F] [NumberField F] :
    Tendsto (fun 𝔭 : HeightOneSpectrum (𝓞 F) => (Ideal.absNorm 𝔭.asIdeal : ℝ)) cofinite atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun n => ?_)
  refine ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) n).preimage
    (f := fun 𝔭 : HeightOneSpectrum (𝓞 F) => 𝔭.asIdeal) fun a _ b _ h => HeightOneSpectrum.ext h).subset fun 𝔭 h => ?_
  have h' : ¬n ≤ Ideal.absNorm 𝔭.asIdeal := h
  exact (not_le.1 h').le

theorem eventually_le_exp (r C : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, r * x ^ C ≤ Real.exp (x ^ ε) := by
  filter_upwards [((tendsto_exp_div_rpow_atTop (C / ε)).comp (tendsto_rpow_atTop hε)).eventually_ge_atTop r, eventually_gt_atTop 0] with x h hx
  have e : (x ^ ε) ^ (C / ε) = x ^ C := by
    rw [← Real.rpow_mul hx.le, mul_div_cancel₀ _ hε.ne', Real.rpow_natCast]
  have h' : (r : ℝ) ≤ Real.exp (x ^ ε) / x ^ C := e ▸ h
  exact (le_div_iff₀ (pow_pos hx C)).1 h'

theorem exists_integer {E k : Type} [Field E] [NumberField E] [Field k] (j : E →+* k) {r : ℕ} {M : Matrix (Fin r) (Fin r) k} {P : E[X]} {B : ℝ}
    (hB : 0 ≤ B) (h : M.charpoly = P.map j) (int : ∀ n, IsIntegral ℤ (P.coeff n)) (le : ∀ e : E →+* ℂ, ∀ α ∈ (P.map e).roots, ‖α‖ ≤ B) :
    ∃ a : 𝓞 E, j a = M.trace ∧ house (a : E) ≤ r * B := by
  have monic : P.Monic := monic_of_injective j.injective (h ▸ M.charpoly_monic)
  have deg : P.natDegree = r := by
    rw [← natDegree_map j, ← h, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hi : IsIntegral ℤ (-P.nextCoeff) := by
    refine IsIntegral.neg ?_
    rw [nextCoeff]
    split_ifs
    exacts [isIntegral_zero, int _]
  refine ⟨⟨-P.nextCoeff, hi⟩, ?_, (canonicalEmbedding.norm_le_iff _ _).2 fun e => ?_⟩
  · change j (-P.nextCoeff) = _
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff, h, nextCoeff_map j.injective, map_neg]
  · change ‖e (-P.nextCoeff)‖ ≤ _
    rw [map_neg, norm_neg, ← nextCoeff_map e.injective,
      (IsAlgClosed.splits (P.map e)).nextCoeff_eq_neg_sum_roots_of_monic (monic.map e), norm_neg]
    refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ B fun x hx => ?_).trans ?_)
    · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hx
      exact le e α hα
    · rw [Multiset.card_map, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hB
      exact (card_roots' _).trans (by rw [natDegree_map, deg])

variable {F Ω E : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Field E] [NumberField E]
  {ℓ r : ℕ} [Fact ℓ.Prime] {j : E →+* PadicAlgCl ℓ} {ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)}

omit [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] in
theorem hasSmallTraces {C : ℕ} {S : Finset (HeightOneSpectrum (𝓞 F))} {P : HeightOneSpectrum (𝓞 F) → E[X]} (cont : Continuous ρ)
    (h : ∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → (∀ σ ∈ 𝔓.inertia Gal(Ω/F), ρ σ = 1) ∧
      ∀ σ : Gal(Ω/F), (∀ x : 𝓞 Ω, σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) → (ρ σ⁻¹).val.charpoly = (P 𝔭).map j)
    (int : ∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n))
    (le : ∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ C) :
    FontaineMazurTheory.Traces.Purity.HasSmallTraces ρ j ∅ := by
  refine ⟨cont, ?_, ⟨0, zero_lt_one, .of_forall fun X => by simp⟩, fun ε hε => ?_⟩
  · refine ((S.finite_toSet.image fun 𝔭 => 𝔭.asIdeal).insert ⊥).subset ?_
    rintro I ⟨𝔓, max, lies, σ, hσ, ne⟩
    by_cases hI : I = ⊥
    · exact Or.inl hI
    have prime : I.IsPrime := by
      rw [lies.over]
      infer_instance
    refine Or.inr ⟨⟨I, prime, hI⟩, ?_, rfl⟩
    by_contra hS
    exact ne ((h _ hS 𝔓 max lies).1 σ hσ)
  · filter_upwards [(tendsto_absNorm F).eventually (eventually_le_exp r C hε), S.eventually_cofinite_notMem] with 𝔭 big hS _ σ hσ
    obtain ⟨𝔓, max, lies, fr⟩ := hσ
    have e := (h 𝔭 hS 𝔓 max lies).2 σ⁻¹ fr
    rw [inv_inv] at e
    obtain ⟨a, ha, hb⟩ := exists_integer j (by positivity) e (int 𝔭 hS) (le 𝔭 hS)
    exact ⟨a, ha, hb.trans big⟩

theorem isMixed (h : FontaineMazurTheory.Traces.Purity.HasSmallTraces ρ j ∅) : (IsMixed fun σ => (ρ σ).val.trace) := by
  refine ⟨isTrace_trace ρ, fun θ irr sum => ?_⟩
  have inj : Function.Injective (inclusion Ω F) := FontaineMazurTheory.Character.Euler.inclusion_injective
  have right := isTrace_extend_inclusion sum.right
  rw [← extend_sub _ inj] at right
  obtain ⟨bad, w, T, hT, sum'⟩ := h.exists_isSummand FontaineMazurTheory.uPlus (isIrreducibleTrace_extend _ inj irr)
    ⟨isTrace_extend_inclusion sum.left, right⟩
  refine ⟨0, w, ?_⟩
  have e : ⇑(tate F Ω ℓ ^ 0) * θ = θ := by
    funext σ
    simp
  rw [e]
  refine (IsArithmeticTrace.of_subgroup hT).of_isSummand ⟨irr.isTrace, ?_⟩
  have e' : T ∘ inclusion Ω F - θ = (T - Function.extend (inclusion Ω F) θ 0) ∘ inclusion Ω F := by
    funext σ
    simp only [Pi.sub_apply, Function.comp_apply, inj.extend_apply]
  rw [e']
  exact isTrace_comp _ sum'.right

end Integral

theorem integral_of (law : St_Law) : FontaineMazurTheory.SatoTateForIntegralRepresentations := by
  intro F E _ _ _ _ ℓ _ j ι C r ρ S P cont h int le
  have := Integral.isGalois F (AlgebraicClosure F)
  exact law F (AlgebraicClosure F) ℓ r ι ρ (Integral.isMixed (Integral.hasSmallTraces cont h int le))

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

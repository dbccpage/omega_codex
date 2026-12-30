import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.ArithmeticSteps

set_option autoImplicit false

noncomputable section

open Matrix Filter NumberField IsDedekindDomain FontaineMazurTheory.SatoTate
open FontaineMazurTheory.Character (IsSummand IsTrace IsIrreducibleTrace eigenvalues isTrace_monoidHom isTrace_zero eigenvalues_eq eigenvalues_eq_roots)

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  {τ τ' : Gal(Ω/F) → PadicAlgCl ℓ}

namespace Arith

theorem tate_ne_zero (σ : Gal(Ω/F)) : tate F Ω ℓ σ ≠ 0 := ((Group.isUnit σ).map (tate F Ω ℓ)).ne_zero

theorem tate_inv (σ : Gal(Ω/F)) : tate F Ω ℓ σ⁻¹ = (tate F Ω ℓ σ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])

theorem eigenvalues_twist {G : Type} [Group G] {θ : G → ℂ} (h : IsTrace ⊤ θ) (χ : G →* ℂ) (g : G) :
    eigenvalues (⇑χ * θ) g = (eigenvalues θ g).map (χ g * ·) := by
  refine eigenvalues_eq fun i => ?_
  rw [Pi.mul_apply, h.apply_pow (Subgroup.mem_top g) i, map_pow, Multiset.map_map, ← Multiset.sum_map_mul_left]
  simp only [Function.comp_def, mul_pow]

end Arith

open Arith

theorem IsMixed.add (h : IsMixed τ) (h' : IsMixed τ') : IsMixed (τ + τ') :=
  ⟨h.1.add h'.1, fun θ irr s => (isSummand_or_isSummand irr h.1 h'.1 s).elim (h.2 θ irr) (h'.2 θ irr)⟩

theorem IsMixed.zero : IsMixed (0 : Gal(Ω/F) → PadicAlgCl ℓ) :=
  ⟨isTrace_zero, fun _ irr s => (not_isSummand_zero irr s).elim⟩

theorem IsMixed.sum {I : Type} (s : Finset I) {χ : I → Gal(Ω/F) → PadicAlgCl ℓ} (h : ∀ i ∈ s, IsMixed (χ i)) : IsMixed (∑ i ∈ s, χ i) :=
  Finset.sum_induction _ IsMixed (fun _ _ => IsMixed.add) IsMixed.zero h

theorem IsMixed.exists_eq_sum (h : IsMixed τ) : ∃ (n : ℕ) (χ : Fin n → Gal(Ω/F) → PadicAlgCl ℓ),
    (∀ i, IsIrreducibleTrace ⊤ (χ i) ∧ ∃ m w : ℕ, IsArithmeticTrace w (⇑(tate F Ω ℓ ^ m) * χ i)) ∧ τ = ∑ i, χ i := by
  obtain ⟨n, χ, hχ, e⟩ := h.1.exists_eq_sum
  exact ⟨n, χ, fun i => ⟨(hχ i).1, h.2 _ (hχ i).1 (hχ i).2⟩, e⟩

variable [IsGalois ℚ Ω] [IsAlgClosed Ω]

theorem IsMixed.of_arithmetic {m w : ℕ} (h : IsArithmeticTrace w (⇑(tate F Ω ℓ ^ m) * τ)) : IsMixed τ := by
  have ht := isTrace_monoidHom (tate F Ω ℓ ^ m)
  refine ⟨?_, fun θ _ s => ⟨m, w, h.of_isSummand ⟨ht.mul s.left, ?_⟩⟩⟩
  · have e : τ = (fun g => (tate F Ω ℓ ^ m) g⁻¹) * (⇑(tate F Ω ℓ ^ m) * τ) := by
      funext g
      rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rw [e]
    exact ht.dual.mul h.isTrace
  · rw [← mul_sub]
    exact ht.mul s.right

theorem IsMixed.mul (h : IsMixed τ) (h' : IsMixed τ') : IsMixed (τ * τ') := by
  obtain ⟨n, χ, hχ, rfl⟩ := h.exists_eq_sum
  obtain ⟨n', χ', hχ', rfl⟩ := h'.exists_eq_sum
  rw [Finset.sum_mul_sum]
  refine IsMixed.sum _ fun i _ => IsMixed.sum _ fun j _ => ?_
  obtain ⟨m, w, a⟩ := (hχ i).2
  obtain ⟨m', w', a'⟩ := (hχ' j).2
  refine IsMixed.of_arithmetic (m := m + m') (w := w + w') ?_
  have e : ⇑(tate F Ω ℓ ^ (m + m')) * (χ i * χ' j) = ⇑(tate F Ω ℓ ^ m) * χ i * (⇑(tate F Ω ℓ ^ m') * χ' j) := by
    funext g
    simp only [Pi.mul_apply, MonoidHom.pow_apply]
    ring
  rw [e]
  exact a.mul a'

theorem IsMixed.dual (h : IsMixed τ) : IsMixed fun g => τ g⁻¹ := by
  obtain ⟨n, χ, hχ, rfl⟩ := h.exists_eq_sum
  have e : (fun g : Gal(Ω/F) => (∑ i, χ i) g⁻¹) = ∑ i, fun g => χ i g⁻¹ := by
    funext g
    simp only [Finset.sum_apply]
  rw [e]
  refine IsMixed.sum _ fun i _ => ?_
  obtain ⟨m, w, a⟩ := (hχ i).2
  refine IsMixed.of_arithmetic (m := w) (w := 2 * m + w) ?_
  have e : (⇑(tate F Ω ℓ ^ w) * fun g => χ i g⁻¹) =
      ⇑(tate F Ω ℓ ^ m) * fun g => tate F Ω ℓ g ^ w * (⇑(tate F Ω ℓ ^ m) * χ i) g⁻¹ := by
    funext g
    have := tate_ne_zero (ℓ := ℓ) g
    simp only [Pi.mul_apply, MonoidHom.pow_apply, tate_inv, inv_pow]
    field_simp
  rw [e]
  exact (isArithmeticTrace_tate_pow F Ω ℓ m).mul a.dual

theorem IsMixed.one : IsMixed (1 : Gal(Ω/F) → PadicAlgCl ℓ) := by
  refine IsMixed.of_arithmetic (m := 0) (w := 2 * 0) ?_
  rw [mul_one]
  exact isArithmeticTrace_tate_pow F Ω ℓ 0

theorem IsMixed.pow (h : IsMixed τ) (a : ℕ) : IsMixed (τ ^ a) := by
  induction a with
  | zero => rw [pow_zero]; exact IsMixed.one
  | succ a ih => rw [pow_succ]; exact ih.mul h

theorem IsMixed.cyclotomic : IsMixed fun σ : Gal(Ω/F) => FontaineMazurTheory.SatoTate.cyclotomic ℓ σ := by
  refine IsMixed.of_arithmetic (m := 1) (w := 2 * 0) ?_
  have e : (⇑(tate F Ω ℓ ^ 1) * fun σ : Gal(Ω/F) => FontaineMazurTheory.SatoTate.cyclotomic ℓ σ) = ⇑(tate F Ω ℓ ^ 0) := by
    funext g
    simp only [Pi.mul_apply, MonoidHom.pow_apply, cyclotomic_eq, pow_one, pow_zero]
    exact mul_inv_cancel₀ (tate_ne_zero g)
  rw [e]
  exact isArithmeticTrace_tate_pow F Ω ℓ 0

theorem st_arith : St_Arith := by
  intro F Ω _ _ _ _ _ _ _ ℓ _ ι τ hτ a b d T span hs
  have h1 := hτ.add (IsMixed.cyclotomic (F := F) (Ω := Ω) (ℓ := ℓ))
  obtain ⟨n, χ, hχ, e⟩ := ((h1.pow a).mul (h1.dual.pow b)).exists_eq_sum
  have irr : IsIrreducibleTrace ⊤ fun σ => (T σ).trace := by
    refine ⟨fun g hg => (hg (Subgroup.mem_top g)).elim, d + 1, Nat.succ_pos d, T.comp (⊤ : Subgroup _).subtype, ?_, fun _ => rfl⟩
    rw [eq_top_iff, ← span]
    refine Submodule.span_mono ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩
  have e' : (fun σ => ι (τ σ + cyclotomic ℓ σ) ^ a * ι (τ σ⁻¹ + cyclotomic ℓ σ⁻¹) ^ b) = ∑ i, ⇑ι ∘ χ i := by
    funext σ
    have := congrArg ι (congrFun e σ)
    simpa only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Finset.sum_apply, map_mul, map_pow, map_sum, Function.comp_apply] using this
  rw [e'] at hs
  obtain ⟨i, hi⟩ := exists_eq_of_isSummand (fun i => isIrreducibleTrace_ringHom_comp (hχ i).1 ι) irr hs
  have hi' : ∀ σ, (T σ).trace = ι (χ i σ) := fun σ => congrFun hi σ
  obtain ⟨hirr, m, w, ar⟩ := hχ i
  have hN : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), Ideal.absNorm 𝔭.asIdeal ≠ 0 := fun 𝔭 h => 𝔭.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have ht : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite,
      ι ((tate F Ω ℓ ^ m) (frob Ω 𝔭)) = (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ m :=
    (eventually_natCast_notMem F ℓ).mono fun 𝔭 h => by
      rw [MonoidHom.pow_apply, (isFrobenius_frob Ω 𝔭).tate_eq h, map_pow, map_natCast]
  refine ⟨fun 𝔭 => √(Ideal.absNorm 𝔭.asIdeal) ^ w / (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ m, ?_, ?_⟩
  · filter_upwards [ar.pure ι, ht] with 𝔭 hp ht α hα
    have e1 : eigenvalues (fun σ => (T σ).trace) (frob Ω 𝔭) = (T (frob Ω 𝔭)).charpoly.roots :=
      eigenvalues_eq_roots (H := ⊤) (T.comp (⊤ : Subgroup _).subtype) (fun _ => rfl) ⟨frob Ω 𝔭, Subgroup.mem_top _⟩
    have e2 := eigenvalues_twist irr.isTrace (ι.toMonoidHom.comp (tate F Ω ℓ ^ m)) (frob Ω 𝔭)
    have e3 : (⇑(ι.toMonoidHom.comp (tate F Ω ℓ ^ m)) * fun σ => (T σ).trace) = ⇑ι ∘ (⇑(tate F Ω ℓ ^ m) * χ i) := by
      funext σ
      rw [Pi.mul_apply, hi', Function.comp_apply, Pi.mul_apply, map_mul]
      rfl
    rw [e3, eigenvalues_comp ar.isTrace, e1] at e2
    have hm : ι ((tate F Ω ℓ ^ m) (frob Ω 𝔭)) * α ∈ (eigenvalues (⇑(tate F Ω ℓ ^ m) * χ i) (frob Ω 𝔭)).map ι := by
      rw [e2]
      exact Multiset.mem_map.2 ⟨α, hα, rfl⟩
    obtain ⟨β, hβ, eβ⟩ := Multiset.mem_map.1 hm
    have := hp _ (isFrobenius_frob Ω 𝔭) β hβ
    rw [eβ, ht, norm_mul, norm_pow, Complex.norm_natCast] at this
    rw [eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.2 (hN 𝔭))), mul_comm]
    exact this
  · by_cases hk : ∃ k : ℕ, ⇑(tate F Ω ℓ ^ m) * χ i = ⇑(tate F Ω ℓ ^ k)
    · obtain ⟨k, hk⟩ := hk
      refine Or.inl ⟨k, m, fun σ => ?_⟩
      have h2 := congrFun hk σ
      have h3 := tate_ne_zero (ℓ := ℓ) σ
      rw [Pi.mul_apply, MonoidHom.pow_apply, MonoidHom.pow_apply] at h2
      rw [hi', ← map_pow, ← map_pow, ← map_mul, cyclotomic_eq, inv_pow, inv_pow, ← h2]
      have h4 : χ i σ ≠ 0 := fun h => pow_ne_zero k h3 (by rw [← h2, h, mul_zero])
      congr 1
      field_simp
    · refine Or.inr ((ar.hasNaturalMean_zero (isIrreducibleTrace_twist hirr _) (fun k h => hk ⟨k, h⟩) ι).congr ?_)
      filter_upwards [ht] with 𝔭 ht
      simp only [frobeniusTrace]
      rw [Pi.mul_apply, map_mul, ht, hi']
      push_cast
      rw [div_div_eq_mul_div, mul_comm]

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

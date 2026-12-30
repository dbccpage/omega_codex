import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Fontaine
import Gln.Reciprocity.FontaineMazur.Comparison.EulerFactors.Examples
import Gln.ForMathlib.Lattices.LatticeLemmas

open NumberField IsDedekindDomain Polynomial Matrix Filter
open FontaineMazurTheory.Checks.ArtinExamples (ramified)
open FontaineMazurTheory.Checks.TateTwistExamples (chi chi_frob exists_frob frob_iff NoSubspace Hypotheses)
open scoped FontaineMazurTheory.Checks.TateTwistExamples

noncomputable section

namespace FontaineMazurTheory.Checks.DeRhamExamples

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F : Type} [Field F] [NumberField F] {r : ℕ}
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))

def twist (k : ℤ) : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ) :=
  MonoidHom.toHomUnits
    { toFun := fun σ => ((chi F ℓ σ).val : ℚ_[ℓ]) ^ k • (ρ σ).val
      map_one' := by simp
      map_mul' := fun σ τ => by simp [mul_zpow, smul_smul, mul_comm] }

def Unramified (𝔭 : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
    ∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ σ = 1

def Geometric : Prop :=
  Continuous ρ ∧ (∀ᶠ 𝔭 in cofinite, Unramified ρ 𝔭) ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[ℓ] E) (_ : FiniteDimensional ℚ_[ℓ] E)
      (j : E →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (ρ₀ : Gal(AlgebraicClosure F/F) →* GL (Fin r) E),
      ρ = (GeneralLinearGroup.map j.toRingHom).comp ρ₀ ∧
      ∀ e : AlgebraicClosure F →+* PadicAlgCl ℓ, Fontaine (localField e) (localRep e ρ₀)

def Arithmetic : Prop :=
  Continuous ρ ∧ ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ) (w : ℤ),
    ∀ᶠ 𝔭 in cofinite, Unramified ρ 𝔭 ∧
      ∀ (𝔓 : Ideal (𝓞 (AlgebraicClosure F))) (σ : Gal(AlgebraicClosure F/F)), 𝔓.IsMaximal →
        𝔓.LiesOver 𝔭.asIdeal → IsArithFrobAt (𝓞 F) σ 𝔓 →
        (∀ n, ∃ a : 𝓞 E, (ρ σ⁻¹).val.charpoly.coeff n = j a) ∧
        ∀ α ∈ spectrum (PadicAlgCl ℓ) (ρ σ⁻¹).val, ∀ ι : PadicAlgCl ℓ →+* ℂ,
          ‖ι α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)

def Conclusion : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ) (m w : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      ∀ σ : Gal(AlgebraicClosure F/F),
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        ((Ideal.absNorm 𝔭.asIdeal : PadicAlgCl ℓ) ^ m • (ρ σ⁻¹).val).charpoly = (P 𝔭).map j) ∧
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
    ∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
      ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)

theorem statement_iff : GeometricRepresentationsAreArithmetic ↔
    ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
      (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ →
      NoSubspace (fun σ => (ρ σ).val) → (ramified ρ).Finite → IsDeRham ρ → Conclusion ρ := Iff.rfl

theorem twist_val (k : ℤ) (σ) : (twist ρ k σ).val = ((chi F ℓ σ).val : ℚ_[ℓ]) ^ k • (ρ σ).val := rfl

theorem finite_ramified_iff : (ramified ρ).Finite ↔ ∀ᶠ 𝔭 in cofinite, Unramified ρ 𝔭 := by
  rw [eventually_cofinite]
  constructor
  · refine fun h => (h.preimage (f := HeightOneSpectrum.asIdeal)
      fun _ _ _ _ => HeightOneSpectrum.ext).subset fun 𝔭 h𝔭 => ?_
    by_contra hno
    exact h𝔭 fun 𝔓 h1 h2 σ hσ => not_not.1 fun h => hno ⟨𝔓, h1, h2, σ, hσ, h⟩
  · refine fun h => ((h.image HeightOneSpectrum.asIdeal).insert ⊥).subset ?_
    rintro 𝔭 ⟨𝔓, h1, h2, σ, hσ, hne⟩
    exact or_iff_not_imp_left.2 fun h0 =>
      ⟨⟨𝔭, h2.over ▸ inferInstance, h0⟩, fun h => hne (h 𝔓 h1 h2 σ hσ), rfl⟩

theorem geometric_iff : Geometric ρ ↔ Continuous ρ ∧ (ramified ρ).Finite ∧ IsDeRham ρ := by
  refine and_congr_right fun hρ => and_congr (finite_ramified_iff ρ).symm ⟨?_, fun h => ?_⟩
  · rintro ⟨E, _, _, _, j, ρ₀, rfl, h⟩
    exact (isDeRham_iff_fontaine j ρ₀).2 h
  · obtain ⟨E, hE, hmem⟩ := LatticeLemmas.LatticeOfBounded.exists_finite_field ρ (Units.continuous_val.comp hρ)
    let M (σ : Gal(AlgebraicClosure F/F)) : Matrix (Fin r) (Fin r) E := .of fun a b => ⟨_, hmem σ a b⟩
    have hM (σ) : E.val.toRingHom.mapMatrix (M σ) = (ρ σ).val := rfl
    have hinj : Function.Injective (E.val.toRingHom.mapMatrix (m := Fin r)) :=
      Matrix.map_injective Subtype.val_injective
    let ρ₀ : Gal(AlgebraicClosure F/F) →* GL (Fin r) E := MonoidHom.toHomUnits
      ⟨⟨M, hinj (by simp only [hM, map_one, Units.val_one])⟩,
        fun σ τ => hinj (by simp only [hM, map_mul, Units.val_mul])⟩
    have h0 : ρ = (GeneralLinearGroup.map E.val.toRingHom).comp ρ₀ :=
      MonoidHom.ext fun σ => Units.ext rfl
    exact ⟨E, inferInstance, inferInstance, hE, E.val, ρ₀, h0, (isDeRham_iff_fontaine E.val ρ₀).1 (h0 ▸ h)⟩

variable (F ℓ) in
theorem eventually_notMem : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, (ℓ : 𝓞 F) ∉ 𝔭.asIdeal :=
  (Function.Injective.tendsto_cofinite fun _ _ => HeightOneSpectrum.ext).eventually
    (Ring.HasFiniteQuotients.finite_setOf_mem (ℓ : 𝓞 F)
      (Nat.cast_ne_zero.2 hℓ.out.ne_zero)).eventually_cofinite_notMem

theorem chi_inertia {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : (ℓ : 𝓞 F) ∉ 𝔭.asIdeal)
    {𝔓 : Ideal (𝓞 (AlgebraicClosure F))} (h1 : 𝔓.IsMaximal) (h2 : 𝔓.LiesOver 𝔭.asIdeal)
    {σ} (hσ : σ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F)) : chi F ℓ σ = 1 := by
  have h : ArtinExamples.cyc F (AlgebraicClosure F) ℓ σ = 1 :=
    not_not.1 fun h => h𝔭 (ArtinExamples.ramified_cyc F ℓ ⟨𝔓, h1, h2, σ, hσ, h⟩)
  have h' : algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (chi F ℓ σ).val = 1 := 
    congrArg (fun M : GL (Fin 1) (PadicAlgCl ℓ) => M.val 0 0) h
  exact Units.ext (Subtype.ext ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective (h'.trans (map_one _).symm)))

theorem continuous_chi : Continuous fun σ => (chi F ℓ σ).val :=
  Units.continuous_val.comp (cyclotomicCharacter.continuous ℓ F (AlgebraicClosure F))

variable {ρ}

theorem continuous_twist (h : Continuous ρ) (k : ℤ) : Continuous (twist ρ k) := by
  have h1 : Continuous fun σ => ((chi F ℓ σ).val : ℚ_[ℓ]) ^ k :=
    (continuous_subtype_val.comp continuous_chi).zpow₀ k fun σ =>
      .inl (PadicInt.coe_ne_zero.2 (chi F ℓ σ).ne_zero)
  exact Continuous.of_coeHom_comp (h1.smul (Units.continuous_val.comp h))

theorem Unramified.twist {𝔭 : HeightOneSpectrum (𝓞 F)} (h : Unramified ρ 𝔭)
    (h𝔭 : (ℓ : 𝓞 F) ∉ 𝔭.asIdeal) (k : ℤ) : Unramified (twist ρ k) 𝔭 := fun 𝔓 h1 h2 σ hσ =>
  Units.ext (by simp [twist_val, chi_inertia h𝔭 h1 h2 hσ, h 𝔓 h1 h2 σ hσ])

theorem twist_frob {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : (ℓ : 𝓞 F) ∉ 𝔭.asIdeal)
    {𝔓 : Ideal (𝓞 (AlgebraicClosure F))} [𝔓.IsMaximal] [𝔓.LiesOver 𝔭.asIdeal]
    {σ : Gal(AlgebraicClosure F/F)} (hσ : IsArithFrobAt (𝓞 F) σ 𝔓) (m : ℕ) :
    (twist ρ (-m) σ⁻¹).val = (Ideal.absNorm 𝔭.asIdeal : PadicAlgCl ℓ) ^ m • (ρ σ⁻¹).val := by
  have h : ((chi F ℓ σ⁻¹).val : ℚ_[ℓ]) = ((chi F ℓ σ).val : ℚ_[ℓ])⁻¹ := by
    rw [map_inv]; exact map_units_inv PadicInt.Coe.ringHom _
  rw [twist_val, h, chi_frob h𝔭 hσ, ← algebraMap_smul (PadicAlgCl ℓ)]
  congr 1
  simp

theorem conclusion_iff (hρ : Continuous ρ) (hram : (ramified ρ).Finite) : Conclusion ρ ↔
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ) (m w : ℕ), ∃ S P,
      Hypotheses j w (twist ρ (-m)) S P := by
  have key (S : Finset (HeightOneSpectrum (𝓞 F))) : ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ 𝔭 ∉ T, 𝔭 ∉ S ∧ (ℓ : 𝓞 F) ∉ 𝔭.asIdeal ∧ Unramified ρ 𝔭 := by
    have h := eventually_cofinite.1 (S.eventually_cofinite_notMem.and
      ((eventually_notMem ℓ F).and ((finite_ramified_iff ρ).1 hram)))
    exact ⟨h.toFinset, fun 𝔭 h𝔭 => not_not.1 fun h' => h𝔭 (h.mem_toFinset.2 h')⟩
  constructor
  · rintro ⟨E, _, hE, j, m, w, S, P, h1, h2, h3⟩
    obtain ⟨T, hT⟩ := key S
    refine ⟨E, _, hE, j, m, w, T, P, continuous_twist hρ _, fun 𝔭 h𝔭 𝔓 a b => ?_,
      fun 𝔭 h => h2 𝔭 (hT 𝔭 h).1, fun 𝔭 h => h3 𝔭 (hT 𝔭 h).1⟩
    obtain ⟨hS, hl, hu⟩ := hT 𝔭 h𝔭
    refine ⟨hu.twist hl _ 𝔓 a b, fun σ hσ => ?_⟩
    rw [twist_frob hl ((frob_iff 𝔭 𝔓 σ).1 hσ), h1 𝔭 hS 𝔓 a b σ hσ]
  · rintro ⟨E, _, hE, j, m, w, S, P, -, h1, h2, h3⟩
    obtain ⟨T, hT⟩ := key S
    refine ⟨E, _, hE, j, m, w, T, P, fun 𝔭 h𝔭 𝔓 a b σ hσ => ?_,
      fun 𝔭 h => h2 𝔭 (hT 𝔭 h).1, fun 𝔭 h => h3 𝔭 (hT 𝔭 h).1⟩
    obtain ⟨hS, hl, -⟩ := hT 𝔭 h𝔭
    rw [← twist_frob hl ((frob_iff 𝔭 𝔓 σ).1 hσ), (h1 𝔭 hS 𝔓 a b).2 σ hσ]

theorem arithmetic_of_hypotheses {E : Type} [Field E] [hE : NumberField E] {j : E →+* PadicAlgCl ℓ}
    {w S P} (h : Hypotheses j w ρ S P) : Arithmetic ρ := by
  obtain ⟨hρ, h1, h2, h3⟩ := h
  refine ⟨hρ, E, _, hE, j, w, S.eventually_cofinite_notMem.mono fun 𝔭 h𝔭 =>
    ⟨fun 𝔓 a b => (h1 𝔭 h𝔭 𝔓 a b).1, fun 𝔓 σ a b hσ => ?_⟩⟩
  have hP := (h1 𝔭 h𝔭 𝔓 a b).2 σ ((frob_iff 𝔭 𝔓 σ).2 hσ)
  refine ⟨fun n => ⟨⟨_, h2 𝔭 h𝔭 n⟩, by rw [hP, coeff_map]; rfl⟩, fun α hα ι => ?_⟩
  rw [Int.cast_natCast]
  refine h3 𝔭 h𝔭 (ι.comp j) _ ?_
  rw [← Polynomial.map_map, ← hP, mem_roots ((charpoly_monic _).map ι).ne_zero]
  exact (Matrix.mem_spectrum_iff_isRoot_charpoly.1 hα).map

theorem words (h : GeometricRepresentationsAreArithmetic) (hρ : Geometric ρ)
    (V : Representation (PadicAlgCl ℓ) Gal(AlgebraicClosure F/F) (Fin r → PadicAlgCl ℓ))
    (hV : ∀ σ v, V σ v = (ρ σ).val *ᵥ v) (hirr : V.IsIrreducible) : ∃ k, Arithmetic (twist ρ k) := by
  obtain ⟨h1, h2, h3⟩ := (geometric_iff ρ).1 hρ
  have h4 : NoSubspace fun σ => (ρ σ).val := by
    rcases r.eq_zero_or_pos with rfl | hr
    · exact fun W _ => .inl (Subsingleton.elim _ _)
    · exact (TateTwistExamples.noSubspace_iff hr ρ V hV).2 hirr
  obtain ⟨E, _, _, j, m, w, S, P, h5⟩ := (conclusion_iff h1 h2).1 (h F ℓ r ρ h1 h4 h2 h3)
  exact ⟨_, arithmetic_of_hypotheses h5⟩

end FontaineMazurTheory.Checks.DeRhamExamples

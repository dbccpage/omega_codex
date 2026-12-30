import Gln.Results.AllFields.Purity.Steps
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Main
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.AdicRepresentations
import Gln.Results.Clauses.IntegralRepresentations.Flags
import Gln.Results.Clauses.IntegralRepresentations.CompositionSeries
import Gln.Results.Clauses.IntegralRepresentations.Burnside
import Gln.Results.Clauses.IntegralRepresentations.PowerSums
import Gln.Results.Clauses.IntegralRepresentations.JordanHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Matrix Filter

namespace MainClauses.ArithmeticGeometry.Purity.Basic
open Model (Geometric)
open IntegralRep (Rep IsUnramifiedAt IsPrimeOver SeriesFacts)

section
variable {G E : Type} [Group G] [Field E] {n : ℕ} (τ : G →* GL (Fin n) E)

theorem charpoly_dual_inv (g : G) : (dual τ g⁻¹).val.charpoly = (τ g).val.charpoly := by
  rw [DualFunctionalEquation.dual_val_eq, inv_inv, charpoly_transpose]

theorem charpoly_dual (g : G) : (dual τ g).val.charpoly = (τ g⁻¹).val.charpoly := by
  rw [DualFunctionalEquation.dual_val_eq, charpoly_transpose]

variable {τ}

theorem dual_eq_one {g : G} (h : τ g = 1) : dual τ g = 1 := (congrArg (inverseTranspose E n) h).trans (map_one _)

theorem isSemisimple_of_isIrreducible (h : IsIrreducible τ) : IsSemisimple τ := fun W st => by
  obtain rfl | rfl := h.2 W st
  · exact ⟨⊤, fun _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
  · exact ⟨⊥, fun g v m => by rw [(Submodule.mem_bot E).1 m, mulVec_zero]; exact zero_mem _, isCompl_top_bot⟩
end

variable {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

omit [NumberField F] in
theorem continuous_of_val (h : Continuous fun g => (ρ g).val) : Continuous ρ := Units.continuous_iff.2 ⟨h, by
  simp only [← map_inv]
  exact h.comp continuous_inv⟩

omit [NumberField F] in
theorem continuous_dual (h : Continuous ρ) : Continuous (dual ρ) := continuous_of_val (by
  rw [funext (DualFunctionalEquation.dual_val_eq ρ)]
  exact (Units.continuous_val.comp (h.comp continuous_inv)).matrix_transpose)

variable (F ℓ) in
theorem exists_model : ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k) (θ : Gal(AlgebraicClosure k/k) ≃* Gal(AlgebraicClosure F/F)),
    ∀ (n : ℕ) (τ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), Geometric τ ↔ IsGeometric (τ.comp θ.toMonoidHom) := by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  obtain ⟨θ, t⟩ := Model.exists_transport σ
  exact ⟨k, ‹_›, θ, fun _ _ => (Model.geometric_iff t).trans ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩⟩

theorem geometric_dual (h : Geometric ρ) : Geometric (dual ρ) := by
  obtain ⟨k, _, θ, e⟩ := exists_model F ℓ
  exact (e _ _).2 (DualFunctionalEquation.st_geometric k ℓ r _ ((e _ _).1 h))

theorem geometric_dual_iff : Geometric (dual ρ) ↔ Geometric ρ := ⟨fun h => Dict.dual_dual ρ ▸ geometric_dual h, geometric_dual⟩

theorem geometric_of_sum {I : Type} [Fintype I] {n : I → ℕ} {τ : ∀ i, Gal(AlgebraicClosure F/F) →* GL (Fin (n i)) (PadicAlgCl ℓ)}
    (X : ∀ i, Matrix (Fin r) (Fin (n i)) (PadicAlgCl ℓ)) (Y : ∀ i, Matrix (Fin (n i)) (Fin r) (PadicAlgCl ℓ)) (sum : ∑ i, X i * Y i = 1)
    (comm : ∀ i g, (ρ g).val * X i = X i * (τ i g).val) (h : ∀ i, Geometric (τ i)) : Geometric ρ := by
  obtain ⟨k, _, θ, e⟩ := exists_model F ℓ
  exact (e _ _).2 (IsobaricReciprocityDirectSums.SemiGeo.isGeometric_of_sum (τ := fun i => (τ i).comp θ.toMonoidHom) X Y sum (fun i g => comm i (θ g)) fun i => (e _ _).1 (h i))

theorem geometric_split {c : ℕ} {n : Fin c → ℕ} {D : IsobaricReciprocityDirectSums.Split (PadicAlgCl ℓ) r n} {τ : ∀ i, Gal(AlgebraicClosure F/F) →* GL (Fin (n i)) (PadicAlgCl ℓ)}
    (h : D.Rep ρ τ) : Geometric ρ ↔ ∀ i, Geometric (τ i) := by
  obtain ⟨k, _, θ, e⟩ := exists_model F ℓ
  simp only [e]
  exact IsobaricReciprocityDirectSums.st_geometric k ℓ r c n D _ _ fun g => h (θ g)

theorem geometric_conj {ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {T} (e : ∀ g, ρ' g = T * ρ g * T⁻¹) (h : Geometric ρ) : Geometric ρ' :=
  geometric_of_sum (I := Unit) (τ := fun _ => ρ) (fun _ => T.val) (fun _ => T⁻¹.val) ((Fintype.sum_unique _).trans T.mul_inv)
    (fun _ g => by rw [e, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]) fun _ => h

theorem isPrimeOver_iff {v : HeightOneSpectrum (𝓞 F)} {𝔓 : Ideal (𝓞 (AlgebraicClosure F))} : IsPrimeOver 𝔓 v ↔ 𝔓.IsMaximal ∧ 𝔓.LiesOver v.asIdeal :=
  ⟨fun ⟨_, lies⟩ => have := v.isMaximal; ⟨Ideal.IsMaximal.of_liesOver_isMaximal 𝔓 v.asIdeal, lies⟩, fun h => ⟨h.1.isPrime, h.2⟩⟩

theorem finite_ramified : (∀ᶠ v in cofinite, IsUnramifiedAt ρ v) ↔ {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
    ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite := by
  refine ⟨fun h => ((eventually_cofinite.1 h).image HeightOneSpectrum.asIdeal).subset fun 𝔭 ⟨𝔓, max, lies, g, hg, ne⟩ => ?_, fun h => ?_⟩
  · have : 𝔭.IsMaximal := lies.over ▸ Ideal.isMaximal_under_of_isIntegral_of_isMaximal 𝔓
    exact ⟨⟨𝔭, this.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField this (RingOfIntegers.not_isField F)⟩, fun u => ne (u 𝔓 ⟨max.isPrime, lies⟩ g hg), rfl⟩
  · filter_upwards [(h.preimage (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext).compl_mem_cofinite] with v no 𝔓 o g i
    exact by_contra fun ne => no ⟨𝔓, (isPrimeOver_iff.1 o).1, o.2, g, i, ne⟩

theorem geometric_rep (U : Rep F ℓ r) : Geometric U.toHom.toMonoidHom ↔ FontaineMazurTheory.IsDeRham U.toHom.toMonoidHom :=
  ⟨fun h => h.deRham, fun h => ⟨U.toHom.continuous, finite_ramified.1 U.unramified, h⟩⟩

theorem exists_rep (h : Geometric ρ) : ∃ U : Rep F ℓ r, U.toHom.toMonoidHom = ρ := ⟨⟨⟨ρ, h.continuous⟩, finite_ramified.2 h.ramified⟩, rfl⟩

omit [NumberField F] in
theorem exists_dual (U : Rep F ℓ r) : ∃ V : Rep F ℓ r, V.toHom.toMonoidHom = dual U.toHom.toMonoidHom :=
  ⟨⟨⟨_, continuous_dual U.toHom.continuous⟩, U.unramified.mono fun _ h 𝔓 o g i => dual_eq_one (h 𝔓 o g i)⟩, rfl⟩

theorem geometric_dual_rep (U : Rep F ℓ r) : Geometric (dual U.toHom.toMonoidHom) ↔ FontaineMazurTheory.IsDeRham (dual U.toHom.toMonoidHom) := by
  obtain ⟨V, e⟩ := exists_dual U
  exact e ▸ geometric_rep V

omit [NumberField F] in
theorem exists_split (U : Rep F ℓ r) (h : IsSemisimple U.toHom.toMonoidHom) : ∃ (c : ℕ) (n : Fin c → ℕ) (D : IsobaricReciprocityDirectSums.Split (PadicAlgCl ℓ) r n) (T : ∀ i, Rep F ℓ (n i)),
    D.Rep U.toHom.toMonoidHom (fun i => (T i).toHom.toMonoidHom) ∧ ∀ i, (T i).IsConstituent U := by
  obtain ⟨c, n, D, τ, e, irr⟩ := IsobaricReciprocityDirectSums.st_decompose _ _ r _ h
  have val (i g) : (τ i g).val = D.p i * U.mat g * D.s i :=
    ((congrArg (· * D.s i) (e g i).1).trans (by rw [Matrix.mul_assoc, D.one, Matrix.mul_one])).symm
  refine ⟨c, n, D, fun i => ⟨⟨τ i, continuous_of_val ?_⟩, U.unramified.mono fun _ u 𝔓 o g m => Units.ext ((val i g).trans ?_)⟩, e,
    fun i => ⟨irr i, ⊤, (D.p i).mulVecLin, fun _ _ _ => Submodule.mem_top, ?_, fun g x _ => ?_⟩⟩
  · rw [funext (val i)]
    exact (continuous_const.matrix_mul (Units.continuous_val.comp U.toHom.continuous)).matrix_mul continuous_const
  · rw [(IntegralRep.AdicJordanHolder.toHom_eq_one U g).1 (u 𝔓 o g m), Matrix.mul_one, D.one, Units.val_one]
  · exact Submodule.eq_top_iff'.2 fun y => ⟨D.s i *ᵥ y, Submodule.mem_top, by rw [mulVecLin_apply, mulVec_mulVec, D.one, one_mulVec]⟩
  · exact (mulVec_mulVec ..).trans ((congrArg (· *ᵥ x) (e g i).1).trans (mulVec_mulVec ..).symm)

theorem geometric_of_constituents (U : Rep F ℓ r) (ss : IsSemisimple U.toHom.toMonoidHom)
    (h : ∀ (d : ℕ) (T : Rep F ℓ d), T.IsConstituent U → Geometric T.toHom.toMonoidHom) : Geometric U.toHom.toMonoidHom := by
  obtain ⟨c, n, D, T, e, con⟩ := exists_split U ss
  exact (geometric_split e).2 fun i => h _ _ (con i)

variable (F ℓ) in
open IntegralRep in
theorem seriesFacts : SeriesFacts F ℓ :=
  series_facts series flag_charpoly split_unique iso_charpoly subquotient charpoly_of_traces F ℓ

end MainClauses.ArithmeticGeometry.Purity.Basic

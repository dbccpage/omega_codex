import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.FieldHypotheses
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.IrreducibleGeometric

open Filter Matrix
open NumberField hiding Place

namespace ReciprocityAllWeights.AdmissibleFields₃

open ReciprocityAllWeights.GaloisAwayFromEll FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) {P : AutomorphicRepresentationsGL.Cusp F (Fin r)}

theorem At.automorphic (here : At F) : PureRepresentationsAreAutomorphic F RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces :=
  Completion.automorphic_of_irreducible (Ω := CharactersWithLocalConditions.Qb) F fun ℓ _ σ bad w τ => here.form ℓ σ bad w τ

open FontaineMazurTheory.Traces.Galois in
theorem At.exists_isAttached (here : At F) {w : ℕ} {bad : Finset ℕ} (σ : PadicAlgCl ℓ ≃+* ℂ) {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ}
    (h : IsArithmetic bad (galois F) w τ) (irr : IsIrreducibleTrace (galois F) τ) : ∃ π : AutomorphicRepresentationsGL.UC F, IsAttached σ.toRingHom w τ π := by
  obtain ⟨f, Z, hZ, sat⟩ := here.form ℓ σ bad w τ h irr
  obtain ⟨π, α, unitary, hα⟩ := Bridges.exists_cusp f.pos f.cusp
  exact ⟨⟨⟨f.n, π⟩, f.pos, unitary⟩, Z, hZ, sat.mono fun v k => ⟨α v, hα v _ k⟩⟩

theorem At.exists_irreducible (here : At F) (existence : AlgebraicFormsHaveRepresentations F)
    (σ : PadicAlgCl ℓ ≃+* ℂ) (u : 0 < r ∧ P.Unitary) {x : ℝ} (algebraic : ∀ e : F →+* ℂ, ∀ z ∈ P.inf e, ∃ a : ℤ, z + x = a) :
    ∃ (w : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ ∧
      (∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
        ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite ∧
      IsAttached σ.toRingHom w (extendedTrace (ρ.comp i.autCongr.toMonoidHom)) (⟨⟨r, P⟩, u⟩ : AutomorphicRepresentationsGL.UC F) ∧
      (ArithmeticRepresentationsAreDeRham → IsDeRham ρ) := by
  obtain ⟨⟨n, pos, φ, cusp⟩, (rfl : n = r), up, inf⟩ := RamanujanSelberg.up F ⟨⟨r, P⟩, u⟩
  have spherical : ∀ᶠ v in cofinite, (P.loc v).Sph := (LocalHarmonicAnalysis.flathAll _ _ P).unr.mono fun v k => k _ (LocalCoefficients.locF_holds _ _ P v).1
  obtain ⟨E, _, _, j, w, ρ, S, Q, cont, polynomials, integral, pure, sat⟩ :=
    existence ⟨n, pos, φ, cusp⟩ x (spherical.mono fun v k => ⟨_, up v k⟩) (fun e => ⟨_, inf e, algebraic e⟩) ℓ σ
  obtain ⟨π, unitary, tempered, satπ, one⟩ := here.automorphic E ℓ j (σ.toRingHom.comp j) w n ρ S Q cont
    polynomials integral pure
  have irr := (one.1 (one_term (g := ⟨n, pos, φ, cusp⟩) unitary tempered satπ (S.eventually_cofinite_notMem.mono fun v out =>
    ⟨sat v out, Multiset.forall_mem_map_iff.2 fun α hα => by
      have q : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ ((w : ℝ) / 2) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot))) _
      rw [norm_div, pure v out _ α hα, Complex.norm_real, Real.norm_of_nonneg q.le, div_self q.ne']⟩))).2
  have ramified := finite_of_notMem (S := S) (Q := fun 𝔓 => ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1)
    fun 𝔭 out 𝔓 max lies ⟨g, mem, ne⟩ => ne ((polynomials 𝔭 out 𝔓 max lies).1 g mem)
  refine ⟨w, ρ, cont, irr, ramified, ?_, fun deRham => deRham F E ℓ j w n ρ S Q cont polynomials integral pure fun W stable => (irr W stable).elim
    (fun e => ⟨⊤, fun _ _ _ => trivial, e ▸ isCompl_bot_top⟩) fun e => ⟨⊥, fun g v mem => by simp [(Submodule.mem_bot _).1 mem], e ▸ isCompl_top_bot⟩⟩
  simp only [absNorm_rpow] at pure sat
  have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
  replace polynomials := HasPolynomials.comp polynomials i
  refine ⟨fun v => ((Q v).map (σ.toRingHom.comp j)).roots.map fun α : ℂ => α / (√v.residueChar ^ (Euler.residueDegree v * w) : ℝ),
    ⟨⟨_, polynomials.isArithmetic (cont.comp (Euler.continuous_autCongr i)) integral pure⟩, ?_⟩, ?_⟩
  · filter_upwards [Completion.tendsto_residueChar.eventually (badPrimes ℓ S).eventually_cofinite_notMem] with v good ψ hψ k
    rw [← Polynomial.map_map, (IsAlgClosed.splits _).roots_map, Complex.ofReal_pow, powerSum_map_div _ (residueDegree_pos v),
      ← polynomials.extendedTrace_pow good hψ]
  · filter_upwards [spherical, S.eventually_cofinite_notMem] with v k out
    obtain ⟨α, hecke⟩ := (RamanujanSelberg.satakeLocalComponentProperties_holds F n P v).2.2.1.1 k
    exact ⟨α, hecke, ((RamanujanSelberg.satakeLocalComponentProperties_holds F n P v).2.2.2 α hecke).symm.trans
      ((Completion.Descent.satake_eq (f := ⟨n, pos, φ, cusp⟩) (up v k)).symm.trans (Completion.Descent.satake_eq (sat v out)))⟩

theorem At.exists_geometric (here : At F) (existence : AlgebraicFormsHaveRepresentations F)
    (deRham : ArithmeticRepresentationsAreDeRham)
    (σ : PadicAlgCl ℓ ≃+* ℂ) (u : 0 < r ∧ P.Unitary) {x : ℝ} (algebraic : ∀ e : F →+* ℂ, ∀ z ∈ P.inf e, ∃ a : ℤ, z + x = a) :
    ∃ (w : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsIrreducibleGeometric ρ ∧
      IsAttached σ.toRingHom w (extendedTrace (ρ.comp i.autCongr.toMonoidHom)) (⟨⟨r, P⟩, u⟩ : AutomorphicRepresentationsGL.UC F) :=
  let ⟨w, ρ, cont, irr, ramified, attached, h⟩ := here.exists_irreducible i existence σ u algebraic
  ⟨w, ρ, ⟨cont, irr, ramified, h deRham⟩, attached⟩

end ReciprocityAllWeights.AdmissibleFields₃

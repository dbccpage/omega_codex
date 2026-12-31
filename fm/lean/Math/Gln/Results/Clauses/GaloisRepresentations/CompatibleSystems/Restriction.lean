import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.OperationsStatement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.IrreducibleGeometric
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Uniqueness
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FormParameters
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.SpectralMapping
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Reciprocity.FontaineMazur.DeRham.Purity.FrobeniusPolynomials

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise

namespace MainClauses.ArithmeticGeometry.System

theorem pow_smul_sub_mem {B Γ : Type} [CommRing B] [Group Γ] [MulSemiringAction Γ B] {𝔓 : Ideal B} {g : Γ} {q : ℕ}
    (h : ∀ x, g • x - x ^ q ∈ 𝔓) (n : ℕ) (x : B) : g ^ n • x - x ^ q ^ n ∈ 𝔓 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := 𝔓.add_mem (h (g ^ n • x)) (Ideal.mem_of_dvd 𝔓 (sub_dvd_pow_sub_pow _ _ q) ih)
    rwa [sub_add_sub_cancel, ← mul_smul, ← pow_succ', ← pow_mul, ← pow_succ] at this

theorem eventually_forall_frobenius (F : Type) [Field F] [NumberField F] : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
    ∀ 𝔔 : Ideal (𝓞 (AlgebraicClosure F)), 𝔔.IsMaximal → 𝔔.LiesOver v.asIdeal → ∃ g : Gal(AlgebraicClosure F/F),
      ∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔔 := by
  filter_upwards [ReciprocityAllWeights.GaloisAwayFromEll.eventually_exists_frobenius (F := F) (AlgebraicClosure F)] with v ⟨g, 𝔓, max, lies, acts⟩ 𝔔 max' lies'
  obtain ⟨γ, rfl⟩ := FontaineMazurTheory.DeRham.Purity.exists_smul_eq_of_liesOver lies lies'
  refine ⟨γ * g * γ⁻¹, fun x => Ideal.mem_pointwise_smul_iff_inv_smul_mem.2 ?_⟩
  rw [smul_sub, smul_pow', mul_smul, mul_smul, inv_smul_smul]
  exact acts _

theorem eventually_heckeM {K : CharactersWithLocalConditions.Fld} [NumberField K] (B : AutomorphicTensorProduct.Isob K) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 K) in cofinite, ∀ π ∈ B, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc w) α :=
  (eventually_all_finite (I := {π | π ∈ B}) (Multiset.finite_toSet B)).2 fun π _ =>
    (LocalHarmonicAnalysis.flathAll _ _ π.f).unr.mono fun w k => ReciprocityAllWeights.LocalGlobalCompatibility.exists_heckeM (k _ (LocalCoefficients.locF_holds _ _ π.f w).1)

variable {F K : CharactersWithLocalConditions.Fld} [NumberField F] [NumberField K] {h : F ≤ K} {res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F)}
  {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem exists_pullback (hres : IsRestriction h res) {w : HeightOneSpectrum (𝓞 K)} {𝔓 : Ideal (𝓞 (AlgebraicClosure K))} (max : 𝔓.IsMaximal)
    (lies : 𝔓.LiesOver w.asIdeal) : ∃ 𝔔 : Ideal (𝓞 (AlgebraicClosure F)), 𝔔.IsMaximal ∧ 𝔔.LiesOver (AutomorphicTensorProduct.und h w).asIdeal ∧
      ∀ (g : Gal(AlgebraicClosure K/K)) (N : ℕ), (∀ x, g • x - x ^ N ∈ 𝔓) → ∀ x, res g • x - x ^ N ∈ 𝔔 := by
  obtain ⟨j, base, comm⟩ := hres
  let f : 𝓞 (AlgebraicClosure F) ≃+* 𝓞 (AlgebraicClosure K) := RingOfIntegers.mapRingEquiv j
  refine ⟨𝔓.comap f, Ideal.comap_isMaximal_of_surjective f f.surjective, ⟨?_⟩, fun g N acts x => Ideal.mem_comap.2 ?_⟩
  · rw [BaseChangeAndInduction.below_spec, lies.over]
    ext x
    have : f (algebraMap (𝓞 F) _ x) = algebraMap (𝓞 K) _ (RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) x) := RingOfIntegers.ext (base x)
    rw [Ideal.mem_comap, Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, this]
  · have smul : f (res g • x) = g • f x := RingOfIntegers.ext (comm g x)
    rw [map_sub, map_pow, smul]
    exact acts _

theorem roots_restrict (hres : IsRestriction h res) (geo : IsGeometric ρ) {A : AutomorphicTensorProduct.Isob F} (m : Matches σ ρ A) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 K) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal → 𝔓.LiesOver w.asIdeal →
      ∀ g : Gal(AlgebraicClosure K/K), (∀ x : 𝓞 (AlgebraicClosure K), g • x - x ^ Ideal.absNorm w.asIdeal ∈ 𝔓) →
        ((ρ.comp res g⁻¹).val.charpoly.map σ.toRingHom).roots = (AutomorphicTensorProduct.satI A (AutomorphicTensorProduct.und h w)).map (· ^ AutomorphicTensorProduct.fd h w) := by
  have unr : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔔 : Ideal (𝓞 (AlgebraicClosure F)), 𝔔.IsMaximal → 𝔔.LiesOver v.asIdeal →
      ∀ g ∈ 𝔔.inertia Gal(AlgebraicClosure F/F), ρ g = 1 := by
    refine (geo.ramified.preimage (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext).subset fun v hv => ?_
    by_contra k
    exact hv fun 𝔔 max lies g hg => not_not.1 fun ne => k ⟨𝔔, max, lies, g, hg, ne⟩
  refine (BaseChangeAndInduction.eventually_placeUnder (h := h) (unr.and (m.and (eventually_forall_frobenius F)))).mono ?_
  rintro w ⟨u, ⟨-, e⟩, ex⟩ 𝔓 max lies g acts
  obtain ⟨𝔔, max', lies', pull⟩ := exists_pullback hres max lies
  obtain ⟨g₀, frob⟩ := ex 𝔔 max' lies'
  have one : ρ (res g * (g₀ ^ AutomorphicTensorProduct.fd h w)⁻¹) = 1 := u 𝔔 max' lies' _ fun x => by
    have a := pull g _ acts ((g₀ ^ AutomorphicTensorProduct.fd h w)⁻¹ • x)
    rw [BaseChangeAndInduction.absNorm_eq_absNorm_placeUnder_pow₂ h w] at a
    have := 𝔔.sub_mem a (pow_smul_sub_mem frob (AutomorphicTensorProduct.fd h w) ((g₀ ^ AutomorphicTensorProduct.fd h w)⁻¹ • x))
    rwa [sub_sub_sub_cancel_right, smul_inv_smul, ← mul_smul] at this
  have eq : ρ.comp res g⁻¹ = ρ g₀⁻¹ ^ AutomorphicTensorProduct.fd h w := by
    rw [map_mul, map_inv, mul_inv_eq_one] at one
    rw [map_inv, MonoidHom.comp_apply, one, map_pow, map_inv, inv_pow]
  rw [← e 𝔔 max' lies' g₀ frob, eq, Units.val_pow_eq_pow_val, ← Matrix.charpoly_map, ← Matrix.charpoly_map,
    ← ReciprocityAllWeights.EtaleCohomologyOfVarieties.ComplexEigenvalues.roots_pow, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]

theorem matches_restrict (hres : IsRestriction h res) (geo : IsGeometric ρ) (A : AutomorphicTensorProduct.Isob F) (m : Matches σ ρ A) (B : AutomorphicTensorProduct.Isob K) :
    Matches σ (ρ.comp res) B ↔ AutomorphicTensorProduct.WBC h A B := by
  have key := roots_restrict hres geo m
  constructor
  · intro mB
    refine (key.and (mB.and (ReciprocityAllWeights.GaloisAwayFromEll.eventually_exists_frobenius (F := K) (AlgebraicClosure K)))).mono ?_
    rintro w ⟨a, ⟨-, b⟩, g, 𝔓, max, lies, acts⟩
    exact (b 𝔓 max lies g acts).symm.trans (a 𝔓 max lies g acts)
  · intro bc
    refine (key.and ((eventually_heckeM B).and bc)).mono ?_
    rintro w ⟨a, u, b⟩
    exact ⟨u, fun 𝔓 max lies g acts => (a 𝔓 max lies g acts).trans b.symm⟩

end MainClauses.ArithmeticGeometry.System

import Gln.Results.AllFields.AdelicFamilies.Values

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Topology
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Fam
open RamanujanSelberg (G Pl Ad blockScalarDiagonal finitePlaceEmbedding KO Unif)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion rt)

variable {F : Type} [Field F] [NumberField F]

open GeneralLinearForms.MainStatements₂ (HasLevel FiniteLevel)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open UniqueFactorizationMonoid

theorem exists_hom (a : Pl F → ℂ) : ∃ χ : Ideal (𝓞 F) →* ℂ, ∀ v, χ v.asIdeal = a v := by
  let a' : Ideal (𝓞 F) → ℂ := Function.extend HeightOneSpectrum.asIdeal a 0
  refine ⟨{ toFun := fun I => if I = 0 then 0 else ((normalizedFactors I).map a').prod, map_one' := ?_, map_mul' := fun I J => ?_ }, fun v => ?_⟩
  · rw [if_neg one_ne_zero, normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
  · by_cases i : I = 0
    · rw [if_pos i, if_pos (mul_eq_zero_of_left i J), zero_mul]
    by_cases j : J = 0
    · rw [if_pos j, if_pos (mul_eq_zero_of_right I j), mul_zero]
    rw [if_neg i, if_neg j, if_neg (mul_ne_zero i j), normalizedFactors_mul i j, Multiset.map_add, Multiset.prod_add]
  · show (if v.asIdeal = 0 then 0 else ((normalizedFactors v.asIdeal).map a').prod) = _
    rw [if_neg v.irreducible.ne_zero, normalizedFactors_irreducible v.irreducible, normalize_eq, Multiset.map_singleton, Multiset.prod_singleton]
    exact Function.Injective.extend_apply (fun _ _ => HeightOneSpectrum.ext) a 0 v

theorem character {I : Ideal (𝓞 F)} {η} {φ : G F 2 → ℂ} (hI : I ≠ ⊥) (u : IsUnitary η) (cen : HasCharacter η φ) (ne : φ ≠ 0)
    (l : ∀ v, HasLevel v (multiplicity v.asIdeal I) φ) : ∃ χ, Character I χ η := by
  choose π hπ using exists_unif (F := F)
  obtain ⟨χ, hχ⟩ := exists_hom fun v => if v.asIdeal ∣ I then 0 else η (zf (loc v (π v)))
  refine ⟨χ, u, hI, fun v => ⟨fun h => by rw [hχ, if_pos h], fun h ϖ hϖ => ?_⟩⟩
  obtain ⟨g, hg⟩ := Function.ne_iff.1 ne
  have one : Valued.v (ϖ * (π v)⁻¹).val = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hϖ, hπ v, mul_inv_cancel₀ WithZero.exp_ne_zero]
  have m : (blockScalarDiagonal 2 (ϖ * (π v)⁻¹) : GL (Fin 2) _) ∈ KO v 2 := RamanujanSelberg.HeckeSumCosetOrbit.blockScalarDiagonal_mem_integralGeneralLinearAt v 2 _ one
  have := l v _ m (fun a c _ => by
    rw [multiplicity_zero_of hI h, pow_zero]
    exact GaussianFoundations.Ideles.mem_integers.1 (sub_mem ((RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff v).1 m a c).1 ((RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff v).1 (one_mem _) a c).1)) g
  rw [jFin_scalarDiagonal, ← scalarDiagonal_mul_comm_two, cen] at this
  rw [hχ, if_neg h, det_jFin, ← inv_mul_cancel_right ϖ (π v), map_mul, map_mul, map_mul, (mul_eq_right₀ hg).1 this, one_mul]

theorem descend (b : Basic F 2) (s : Slices F 2) {k} (g : Geometry F k) (r : St_group) {I : Ideal (𝓞 F)} {χ μ η} {φ : G F 2 → ℂ} (C : Character I χ η) (a : Aut φ)
    (cen : HasCharacter η φ) (l : ∀ v, HasLevel v (multiplicity v.asIdeal I) φ) (W : Weighted k φ) (E : Eigen μ φ) : ∃ f, IsForm I χ k μ f ∧ Adelises I k f φ := by
  obtain ⟨𝔫, hn⟩ := exists_ideal C.2.1
  have o : OpenLevel φ := a.finite.level
  choose t ht using fractionalIdeal_surj (F := F)
  have w (y) : Weighted k (up (slice φ y)) := weighted_of b (fun _ : Unit => φ) (fun _ _ h => (rightTranslate_archExtension_eq_smul_iff b).2 ((rightTranslate_eq_smul_iff_slice b).1 (h ()) y)) fun _ => W
  choose f f0 hf using fun 𝔞 => g.descend _ (w (blockScalarDiagonal 1 (t 𝔞)))
  have A : Adelises I k f φ := ⟨l, fun 𝔞 u hu x p => by
    have κ : AdelicLinks 𝔫 1 1 1 (blockScalarDiagonal 1 (u⁻¹ * t 𝔞)) := AdelicLinks.diag (integral_of hn) _ (by rw [map_mul, map_inv, ht, fractionalIdeal_iff.2 hu, inv_mul_cancel, div_one])
    rw [hf 𝔞 x p, ← (fixed_iff b hn φ).2 ⟨o, l⟩ _ κ, mul_assoc, ← map_mul, ← diagonalUnit_mul₇, mul_inv_cancel_left]; rfl⟩
  refine ⟨f, ⟨⟨C.2.1, fun v => (C.2.2 v).1⟩, fun 𝔞 => (r F k μ _).2 ⟨f0 𝔞, ?_⟩, fun J 𝔞 𝔟 γ L => funext fun p => ?_⟩, A⟩
  · have e : lift k (f 𝔞) = fun x => if Positive x then slice φ (blockScalarDiagonal 1 (t 𝔞)) x else 0 := funext fun x => by
      split_ifs with p
      · exact hf 𝔞 x p
      · rw [lift, if_neg p]
    rw [e]
    exact g.cut _ μ (s.restrict φ _ a (s.central φ η _ o C.1 cen))
      ⟨fun w => by rw [(slice_laplace b φ _).1, E.1]; rfl, fun w => by rw [(slice_laplace b φ _).2, E.2]; rfl⟩
  · show χ J * slash k (f 𝔞) (arch γ) p = f 𝔟 p
    by_cases hp : p ∈ upper
    · obtain ⟨𝔠, hc⟩ := exists_ideal (links_ne L)
      obtain ⟨P, Q⟩ := (links_iff hn hc γ).1 L
      obtain ⟨x, hx⟩ := (g.sections p hp).1
      have X := (g.sections p hp).2 x hx
      have := values_of_character b hn C a.inv o cen A x (blockScalarDiagonal 1 (t 𝔟)) γ _ 𝔞 (P.mul (AdelicLinks.diag P.lev _ (by rw [ht, div_one]))) (pos_of Q X.1)
      rw [← X.2 _ _ Q, ← section_value g (f 𝔟) hp hx, hf 𝔟 x X.1, slice, this, mul_one]
      show _ = χ (num 𝔠) * _
      rw [num_eq hc]
    · rw [f0 𝔟 p hp, slash, f0 𝔞 _ (mt (g.off _ p).1 hp), mul_zero, mul_zero]

end MainClauses.ArithmeticGeometry.Congruence.Fam

namespace MainClauses.ArithmeticGeometry.Congruence
open Fam

theorem s_cosets (b : St_basic) (s : St_slices) (g : St_geometry) (r : St_group) (d : St_dihedral) : St_cosets := fun F _ _ =>
  have b := b F 2 two_pos
  { ideles := fun 𝔞 => (fractionalIdeal_surj 𝔞).imp fun _ => fractionalIdeal_iff.1
    zero := fun I k η φ hI inv o cen A => funext fun x => by
      obtain ⟨𝔫, hn⟩ := exists_ideal hI
      obtain ⟨γ, 𝔠, 𝔞, p, q⟩ := exists_triple d (integral_of hn) (GeneralLinearForms.MainStatements₂.Spectrum.infPart x) (fin x)
      rw [← split b x, values b hn inv o cen A _ _ γ 𝔠 𝔞 p q]
      simp [lift, slash]
    weighted := fun I k η f φ hI inv o cen A => by
      obtain ⟨𝔫, hn⟩ := exists_ideal hI
      exact (values b hn inv o cen A).weighted b (g F k) d (integral_of hn)
    character := fun _ _ _ => character
    descend := fun _ _ k _ _ _ => descend b (s F 2 two_pos) (g F k) r }

end MainClauses.ArithmeticGeometry.Congruence

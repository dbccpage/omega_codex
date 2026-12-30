import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.EulerArtinReciprocity
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.ArtinMap
import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.OpenSubgroup
import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.HeckeCharacter
import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.Main

noncomputable section
namespace SteinbergRankThree.Decomposition
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Motives Filter MeasureTheory Automorphic.Tower
open GaussianFoundations.Ideles (Place pnorm primeClass U)
open GaussianFoundations.Motives.Conductors (slice slice_univ exists_terms exists_completes completes_product vonMangoldt_pow)

variable {F : Type} [Field F] [NumberField F] {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Θ : Integers.Theta L}
  {Z : Flow} {N : Cover Θ Z} {A : Artin Z F} {div : Place F → L.Div} {χ : Ideles.Class F →ₜ* Circle} {p j : ℕ}
  {Ω : Lin} [Tensor Ω]

section
variable [Integers.Large L] (R : Realisation N L') {x : Maass.Legs.CoverPoint N Ω}

omit [Sheaves L] [Places L]

theorem periods_extend : R.curve.periods (R.extend x) = x.periods := Subgroup.ext fun _ => R.mem_periods_extend x

theorem hasLength (o : Maass.Reduction.Primes.IsOver x p) (hp : p.Prime) : Z.HasLength x.periods (Real.log p) :=
  let ⟨⟨s, t, ne⟩, _, m, e⟩ := o
  x.hasLength hp m e fun h => (h (s - t)).elim fun u k => ne (by simpa [N.act_theta, k.2] using k.1 _ _ (N.le (Θ.mem t)))

variable (l : Z.HasLength x.periods (Real.log p)) (pos : 0 < j)
include l pos

theorem mem_support {z} (m : z ∈ x.periods) (e : Z.pos z = j * Real.log p) : z ∈ (slice R.curve.κTotal p j).support := by
  have := Zeros.riemann (Join.weilBound ℚ).zeta
  have := Crossings.arith (GaloisCurveConstruction.arithmetic R)
  replace pos : 0 < Z.pos z := e ▸ mul_pos (mod_cast pos) l.pos
  rw [← periods_extend R] at l m
  rw [Conductors.slice, ← e]
  exact Maass.Legs.Frobenius.mem_support (Cross.orbits_point _ l) R.curve.crosses_total m
    (Cross.weight_one (Crossings.binomial R.curve _ _) pos.le) l.pos pos.ne'

theorem ae_periods (hp : p.Prime) : ∀ᵐ z ∂slice R.curve.κTotal p j, z ∈ Cross.classes x.periods (j * Real.log p) := by
  have := Zeros.riemann (Join.weilBound ℚ).zeta
  have := Crossings.arith (GaloisCurveConstruction.arithmetic R)
  rw [← periods_extend R] at l ⊢
  exact Maass.Legs.Frobenius.ae_classes _ hp l j pos

end

section
variable (h : A.IsTrue N div)
include h

theorem values {X : Type} [Group X] (φ : Ideles.Class F →* X) {n : ℕ} (ne : n ≠ 0) (triv : ∀ u ∈ U F n, φ u = 1) :
    Values div N (fun g => φ (hom A g)) fun 𝔭 => φ (primeClass 𝔭) := (h.frobenius ne).mono fun x k 𝔭 s z per e => by
  obtain ⟨u, m, r⟩ := k 𝔭 s z per e
  exact ⟨A.mem_group.2 ⟨_, r⟩, by simp [hom_eq A r, triv u m]⟩

theorem sees : Sees div N A.group 1 :=
  let q := Ideles.toQuotient (U F 1) Ideles.isCompact_U.isClosed fun _ => Ideles.pos_of_U
  ⟨_, q, q.map.comp (hom A), Ideles.lie_quotient one_ne_zero le_rfl, fun _ => Ideles.toQuotient_eq_one.1,
    values h q.map.1 one_ne_zero fun _ => Ideles.toQuotient_eq_one.2⟩

variable [Integers.Large L] {M : Cover Θ (.prod GalQ)} (t : TrueFrobenius M) (le : M.field ≤ N.field) (R : Realisation N L')
include t le

theorem large {ψ : Statement.Hecke F} (same : ∀ᶠ v : Place F in cofinite, ψ.χ v.asIdeal = χ (primeClass v)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ j > 0, ∀ᵐ z ∂slice R.curve.κTotal p j, Real.log p * ind A (χ ·) z = ψ.mangoldt (p ^ j) := by
  obtain ⟨Fr, -, k⟩ := exists_elements A.isOpen_group h.index h.factors t le R (sees h)
  obtain ⟨per, sum⟩ := k (χ.comp (hom A)) (Galois.noSmallSubgroups_of_injective Circle.coeHom continuous_subtype_val Subtype.val_injective)
  obtain ⟨n, ne, triv⟩ := Ideles.exists_U_le_ker χ
  filter_upwards [sum, h.factors.exists_selects (per.and (values h χ.1 ne triv)), Maass.Legs.eventually_primesAbove.2 same] with p sum sel same j pos
  filter_upwards [sum (fun a : Circle => a) (by simp) j pos] with z e
  rw [show ind A (χ ·) z = _ from e, Automorphic.Local.mangoldt_eq]
  refine .trans ?_ ((localSum_eq (fun v k => ψ.χ v.asIdeal ^ k) pos).symm.trans (Automorphic.Local.localSum_eq ..))
  refine congrArg _ (Finset.sum_congr rfl fun 𝔭 m => ?_)
  obtain ⟨v, -, s, per, val⟩ := sel 𝔭 m ∅ (by simp)
  obtain ⟨u, c, per, e⟩ := per 𝔭 s
  rw [map_pow, isConj_iff_eq.1 c, same 𝔭 m, show χ.comp (hom A) u = χ (primeClass 𝔭) from (val 𝔭 s u per e).2, Circle.coe_pow]

theorem isEuler : A.IsEuler N := fun χ => by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨ψ, -, -, same⟩ := exists_primitive χ
  filter_upwards [large h t le R (ψ := ψ) ((eventually_euler χ).mono fun v => (same v).trans)] with p k Ω _ x o j pos z m e
  refine (Measure.support_subset_of_isClosed (isClosed_eq ((continuous_ind A (by fun_prop)).const_mul _) continuous_const) (k j pos)
    (mem_support R (hasLength o p.2) pos m e)).trans ?_
  simp only [Automorphic.Local.mangoldt_eq, ← same]; rfl

end

theorem integral_ind [Integers.Large L] (h : A.IsEuler N) (R : Realisation N L') (a : Adapted A χ) (hp : p.Prime) (pos : 0 < j) :
    ∫ z, ind A (χ ·) z ∂slice R.curve.κTotal p j = ∑ x ∈ HeckeCharacters₂.powers F (p ^ j), Real.log (pnorm x.1) * euler χ x.1 ^ (x.2 : ℕ) := by
  have := Zeros.riemann (Join.weilBound ℚ).zeta
  obtain ⟨S, s⟩ := (Crossings.arith (GaloisCurveConstruction.arithmetic R)).solved
  obtain ⟨ψ, m, Λ, xi, same⟩ := exists_xi χ a.eq_zero
  have eq n : ψ.mangoldt n = ∑ x ∈ HeckeCharacters₂.powers F n, Real.log (pnorm x.1) * euler χ x.1 ^ (x.2 : ℕ) := by simp only [Automorphic.Local.mangoldt_eq, ← same]; rfl
  obtain ⟨σ, char⟩ := a.exists_rep
  obtain ⟨ι, _, ρ, irr, sum⟩ := σ.char_eq_sum
  obtain ⟨α, n, obeys, -, terms⟩ := exists_terms s.crosses s.gives s.integral σ (fun i => ⟨_, irr i, rfl⟩) sum
  obtain ⟨β, c, terms'⟩ := exists_completes xi
  rw [σ.integral_char] at obeys
  rw [char] at terms
  obtain ⟨e, -⟩ := (completes_product obeys.formula).rigid c (by
    filter_upwards [eventually_prime (h χ), eventually_prime (exists_of_likely ((Maass.Reduction.Primes.likely_moved Θ).and N.exists_period))] with p k ex hp j pos
    obtain ⟨v, moved, per⟩ := ex hp
    have o : Maass.Reduction.Primes.IsOver (.place N v) p := ⟨moved, per⟩
    replace k : ∀ᵐ z ∂slice R.curve.κTotal p j, Real.log p * ind A (χ ·) z = ψ.mangoldt (p ^ j) := by
      filter_upwards [ae_periods R (hasLength o hp) pos hp] with _ ⟨g, z, m, e, c⟩
      rw [← c, ind_conj, eq]; exact k hp _ o j pos z m e
    refine mul_left_cancel₀ (a := (Real.log p * Real.log p : ℂ)) (mod_cast (mul_pos hp.log_pos hp.log_pos).ne') ?_
    have := integral_congr_ae k
    rw [integral_const_mul, integral_const, Measure.real, slice_univ s.full hp pos, ENNReal.toReal_ofReal hp.log_pos.le, terms p hp j pos, ← terms',
      vonMangoldt_pow hp pos] at this
    simpa only [mul_assoc, Complex.real_smul] using this)
  rw [terms p hp j pos, e _ (hp.isPrimePow.pow pos.ne'), terms', eq]

end SteinbergRankThree.Decomposition

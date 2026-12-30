import Gln.GaussianModel.RankTwo.Automorphic.Adelic.Group
import Gln.GaussianModel.RankTwo.Automorphic.WiltonBound.AdditiveCharacter
import Gln.GaussianModel.RankTwo.Automorphic.WiltonBound.CompactGroupFourier

noncomputable section
namespace Automorphic.Whittaker
open NumberField MeasureTheory GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (upperRightHom)
variable {F : Type} [Field F] [NumberField F] (f : Eigenform F)

structure Model where
  ψ : AddChar (Adele F) Circle
  W : GA F → ℂ
  ne : ∃ g, W g ≠ 0
  continuous : Continuous W
  unramified : ∀ᶠ v in .cofinite, Unramified ψ v
  left (z g) : W (upperRightHom z * g) * ψ z = W g
  central (z g) : W (diagonalGL z z * g) = f.ω z * W g
  right (g) {k} : k ∈ congruence f.level → W (g * k) = W g
  hecke (v : Place F) (ϖ : (v.adicCompletion F)ˣ) : ¬v.asIdeal ∣ f.level → Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → ∀ g,
    ∑ᶠ b : 𝓞 F ⧸ v.asIdeal, W (g * upperRightHom (adeleAt v (algebraMap (𝓞 F) _ b.out)) * diagonalGL (atFin v ϖ) 1) +
      W (g * diagonalGL 1 (atFin v ϖ)) = √(pnorm v : ℝ) * (f.α v + f.β v) * W g
  bdd : ∃ C, ∀ g, ∃ c : 𝓞 F → ℂ, Bdd C c ∧ c 0 = 0 ∧ ∀ (μ : 𝓞 F) (a : Fˣ), a.1 = μ → c μ = W (diagonalGL (diag a) 1 * g)

variable (F) in
abbrev Solenoid := Adele F ⧸ AdeleRing.principalSubgroup (𝓞 F) F

instance instIsClosedAdeleCoeAddSubgroupAdeleRingRingOfIntegersPrincipalSubgroup : IsClosed (AdeleRing.principalSubgroup (𝓞 F) F : Set (Adele F)) := CompactlyGeneratedSpace.isClosed fun _ c =>
  (((finite_of_isCompact c).image (algebraMap F _)).subset (by rintro _ ⟨⟨a, rfl⟩, m⟩; exact ⟨a, m, rfl⟩)).isClosed

def mulBy (a : F) : Solenoid F →+ Solenoid F :=
  QuotientAddGroup.map _ _ (.mulLeft (algebraMap F _ a)) (by rintro _ ⟨b, rfl⟩; exact ⟨a * b, map_mul ..⟩)

theorem mulBy_mk (a : F) (z : Adele F) : mulBy a z = (algebraMap F _ a * z : Adele F) := rfl

theorem continuous_mulBy (a : F) : Continuous (mulBy a) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 (QuotientAddGroup.continuous_mk.comp (continuous_const_mul (algebraMap F (Adele F) a)))

theorem surjective_mulBy (a : Fˣ) : Function.Surjective (mulBy a.1) :=
  QuotientAddGroup.forall_mk.2 fun z => ⟨((diag a)⁻¹.1 * z : Adele F), congrArg QuotientAddGroup.mk ((diag a).mul_inv_cancel_left z)⟩

def along (g : GA F) (x : Solenoid F) : ℂ := f.φ (upperRightHom x.out * g)

theorem along_mk (g) (z : Adele F) : along f g z = f.φ (upperRightHom z * g) := by
  obtain ⟨⟨_, a, rfl⟩, e⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 F) F) z
  rw [along, e, add_comm, AddChar.map_add_eq_mul, mul_assoc, ← f.left (upperRightHom a) (upperRightHom z * g), map_upper]

theorem continuous_along : Continuous (along f).uncurry := by
  refine (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff.1 ?_
  simp only [Function.comp_def, Function.uncurry, Prod.map, along_mk, id]
  exact f.continuous.comp (by fun_prop)

theorem nonempty_model : Nonempty (Model f) := by
  let := borel (Solenoid F)
  have : BorelSpace (Solenoid F) := ⟨rfl⟩
  let ν : Measure (Solenoid F) := .addHaar
  have c (g : GA F) : Continuous (along f g) := (continuous_along f).uncurry_left g
  obtain ⟨C, b⟩ := f.bounded
  obtain ⟨g, n⟩ := Function.ne_iff.1 f.ne_zero
  obtain ⟨ψ, d, n⟩ := exists_coefficient ν (c g) (fun _ => b _) (x := (0 : Adele F)) (by rwa [along_mk, AddChar.map_zero_eq_one, one_mul])
  have cusp (g : GA F) : ∫ x, along f g x ∂ν = 0 := f.cuspidal ν g
  have ne : ∃ x, ψ x ≠ 1 := by by_contra! h; simp [h, cusp] at n
  have int (g : GA F) : Integrable (fun x => along f g x * ψ x) ν :=
    ((c g).mul (continuous_subtype_val.comp d)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨ψ.compAddMonoidHom (QuotientAddGroup.mk' _), fun g => ∫ x, along f g x * ψ x ∂ν, ⟨g, n⟩, ?_, ?_, fun z g => ?_, fun z g => ?_,
    fun g k m => by simp only [along, ← mul_assoc, f.invariant _ m], fun v ϖ p q g => ?_, C * ν.real .univ, fun g => ?_⟩
  · exact continuousOn_univ.1 (continuousOn_integral_of_compact_support isCompact_univ
      ((continuous_along f).mul (continuous_subtype_val.comp d.snd')).continuousOn (by simp))
  · exact eventually_unramified (d.comp QuotientAddGroup.continuous_mk)
      (fun a => (congrArg ψ ((QuotientAddGroup.eq_zero_iff _).2 ⟨a, rfl⟩)).trans ψ.map_zero_eq_one) (QuotientAddGroup.exists_mk.1 ne)
  · rw [← integral_mul_const, ← integral_add_right_eq_self (fun x => along f g x * ψ x) (z : Solenoid F)]
    refine congrArg _ (funext (QuotientAddGroup.forall_mk.2 fun x => ?_))
    rw [ψ.map_add_eq_mul, ← QuotientAddGroup.mk_add, along_mk, along_mk, AddChar.map_add_eq_mul, mul_assoc, mul_assoc]; rfl
  · simp only [along, ← mul_assoc, ← diagonalGL_comm]; simp only [mul_assoc, f.central, integral_const_mul]
  · have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
    rw [finsum_eq_sum_of_fintype, ← integral_finsetSum _ fun _ _ => int _, ← integral_add (integrable_finsetSum _ fun _ _ => int _) (int _),
      ← integral_const_mul]
    simp only [along, ← mul_assoc, ← f.hecke v ϖ p q, finsum_eq_sum_of_fintype, add_mul, Finset.sum_mul]
  · have sub (a b : F) : ∀ x, mulBy (a - b) x = mulBy a x - mulBy b x := QuotientAddGroup.forall_mk.2 fun z => by simp [mulBy_mk, sub_mul]
    refine ⟨_, bdd_coefficients ν (c g) (fun _ => b _) (fun μ : 𝓞 F => ψ.compAddMonoidHom (mulBy (μ : F))) (fun _ => d.comp (continuous_mulBy _))
      (by simp [sub, ψ.map_sub_eq_div]) fun i h => (surjective_mulBy (.mk0 (i : F) (by simpa))).exists.1 ne, ?_, fun μ a e => ?_⟩
    · simp [show ∀ x, mulBy (0 : F) x = 0 by simpa using sub 0 0, cusp]
    have m := AddMonoidHom.measurePreserving (μ := ν) (ν := ν) (continuous_mulBy a.1) (surjective_mulBy a) rfl
    conv_rhs => rw [← m.map_eq, integral_map m.aemeasurable (m.map_eq.symm ▸ (int _).1)]
    refine congrArg _ (funext (QuotientAddGroup.forall_mk.2 fun x => ?_))
    rw [← e, mulBy_mk, along_mk, along_mk, ← f.left (diagonalGL a 1), map_diagonalGL, ← mul_assoc, diagonalGL_mul_upper, map_one, inv_one, mul_one,
      mul_assoc]; rfl

end Automorphic.Whittaker

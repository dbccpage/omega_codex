import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.CrystallineLimit
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Statements
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge PadicHodge.V

namespace PeriodModule
namespace UnramifiedDegreeDivisibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gen_h0 {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H f) {h₀ : Γ p}
    (hd : Deg h₀ 0 f) (N : ℕ) : ∀ g ∈ H, ∃ n : ℤ, (h₀ ^ n)⁻¹ * g ∈ FiniteFieldFixingSubgroup p N := by
  classical
  let _ : Fintype (AdditiveHomProportionality.Kq p N) := Fintype.ofFinite _
  let _ : Field (AdditiveHomProportionality.Kq p N) := Fintype.fieldOfDomain _
  let _ : Algebra (ZMod p) (AdditiveHomProportionality.Kq p N) := ZMod.algebra _ p
  let e : Γ p → (AdditiveHomProportionality.Kq p N ≃+* AdditiveHomProportionality.Kq p N) := fun g => RingEquiv.ofRingHom (AdditiveHomProportionality.σK N g)
    (AdditiveHomProportionality.σK N g⁻¹)
    (RingHom.ext fun x => by rw [RingHom.comp_apply, ← AdditiveHomProportionality.σK_mul, mul_inv_cancel, AdditiveHomProportionality.σK_one]; rfl)
    (RingHom.ext fun x => by rw [RingHom.comp_apply, ← AdditiveHomProportionality.σK_mul, inv_mul_cancel, AdditiveHomProportionality.σK_one]; rfl)
  let ψ : Γ p →* (AdditiveHomProportionality.Kq p N ≃ₐ[ZMod p] AdditiveHomProportionality.Kq p N) :=
    { toFun := fun g => AlgEquiv.ofRingEquiv (f := e g) fun x =>
        RingHom.congr_fun (RingHom.ext_zmod (((e g) : AdditiveHomProportionality.Kq p N →+* AdditiveHomProportionality.Kq p N).comp (algebraMap _ _))
          (algebraMap (ZMod p) (AdditiveHomProportionality.Kq p N))) x
      map_one' := AlgEquiv.ext fun x => AdditiveHomProportionality.σK_one N x
      map_mul' := fun g h => AlgEquiv.ext fun x => AdditiveHomProportionality.σK_mul N g h x }
  have : FiniteDimensional (ZMod p) (AdditiveHomProportionality.Kq p N) := Module.Finite.of_finite
  intro g hg
  have hmem : ψ g ∈ IntermediateField.fixingSubgroup
      (IntermediateField.fixedField (Subgroup.zpowers (ψ h₀))) := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    rw [IntermediateField.mem_fixedField_iff] at hy
    have h1 : ψ h₀ y = y := hy _ (Subgroup.mem_zpowers _)
    have h2 : σF h₀ y.1 = y.1 := congrArg Subtype.val h1
    have hy2 : y.1 ^ p ^ N.factorial = y.1 := y.2
    have hFb : IsFrobeniusPeriodic y.1 := ⟨N.factorial, N.factorial_pos, hy2⟩
    have h3 : y.1 ^ p ^ f = y.1 := by
      have := UnramifiedPowerFrobenius.fix_f hd hFb
      rwa [h2] at this
    exact Subtype.ext (FixedRootsOfUnity.fixed_of_pow_residue_degree_eq hH hf hg h3)
  rw [IntermediateField.fixingSubgroup_fixedField] at hmem
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hmem
  have h3 : ψ ((h₀ ^ n)⁻¹ * g) = 1 := by rw [map_mul, map_inv, map_zpow, hn, inv_mul_cancel]
  refine ⟨n, fun β hβ => ?_⟩
  have := congrArg (fun a => (a ⟨β, hβ⟩ : AdditiveHomProportionality.Kq p N).1) h3
  exact this

theorem nu_inv (g : Γ p) : UnramifiedAdditiveCharacter.nu g⁻¹ = -UnramifiedAdditiveCharacter.nu g := by
  have h1 := UnramifiedAdditiveCharacter.nu_mul g g⁻¹
  have h0 : UnramifiedAdditiveCharacter.nu (1 : Γ p) = 0 := by
    have := UnramifiedAdditiveCharacter.nu_mul (p := p) 1 1
    rw [mul_one] at this
    linear_combination -this
  rw [mul_inv_cancel, h0] at h1
  linear_combination -h1

def DegreeDivisibleSubgroup (e : ℕ) : Subgroup (Γ p) where
  carrier := {g | (p : ℤ_[p]) ^ e ∣ UnramifiedAdditiveCharacter.nu g}
  one_mem' := by
    show (p : ℤ_[p]) ^ e ∣ UnramifiedAdditiveCharacter.nu _
    have := UnramifiedAdditiveCharacter.nu_mul (p := p) 1 1
    rw [mul_one] at this
    have h0 : UnramifiedAdditiveCharacter.nu (1 : Γ p) = 0 := by linear_combination -this
    rw [h0]; exact dvd_zero _
  mul_mem' {a b} ha hb := by
    show (p : ℤ_[p]) ^ e ∣ UnramifiedAdditiveCharacter.nu _
    rw [UnramifiedAdditiveCharacter.nu_mul]; exact dvd_add ha hb
  inv_mem' {a} ha := by
    show (p : ℤ_[p]) ^ e ∣ UnramifiedAdditiveCharacter.nu _
    rw [nu_inv]; exact (dvd_neg).2 ha

theorem isOpen_Vn (e : ℕ) : IsOpen (DegreeDivisibleSubgroup (p := p) e : Set (Γ p)) := by
  obtain ⟨U, hU, h⟩ := UnramifiedAdditiveCharacter.exists_open_subgroup_pow_dvd_nu (p := p) e
  exact Subgroup.isOpen_mono (H₁ := U) (fun g hg => h g hg) hU

theorem nu_dvd {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H f) :
    ∀ g ∈ H, (f : ℤ_[p]) ∣ UnramifiedAdditiveCharacter.nu g := by
  have hp : p.Prime := Fact.out
  obtain ⟨h₀, h₀H, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH hf
  obtain ⟨e, u, hu, hfe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hf.1.1.ne' p hp.one_lt.ne'
  have hU : IsUnit (u : ℤ_[p]) :=
    PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu))
  obtain ⟨N, hN⟩ := exists_Zf_inter_subset_of_isOpen hH (isOpen_Vn (p := p) e) fun g _ d => by
    show (p : ℤ_[p]) ^ e ∣ UnramifiedAdditiveCharacter.nu _
    rw [UnramifiedAdditiveCharacter.nu_in d]; exact dvd_zero _
  intro g hg
  obtain ⟨n, hn⟩ := gen_h0 hH hf hd N g hg
  have hv : (h₀ ^ n)⁻¹ * g ∈ H := H.mul_mem (H.inv_mem (zpow_mem h₀H n)) hg
  have h1 : (p : ℤ_[p]) ^ e ∣ UnramifiedAdditiveCharacter.nu ((h₀ ^ n)⁻¹ * g) := hN _ hv hn
  have hadd : AdditiveHomProportionality.IsAdditiveOnSubgroup (⊤ : Subgroup (Γ p)) (UnramifiedAdditiveCharacter.nu (p := p)) := fun x _ y _ => UnramifiedAdditiveCharacter.nu_mul x y
  have e1 : UnramifiedAdditiveCharacter.nu g = (n : ℤ_[p]) * UnramifiedAdditiveCharacter.nu h₀ + UnramifiedAdditiveCharacter.nu ((h₀ ^ n)⁻¹ * g) := by
    rw [← AdditiveHomProportionality.b_zpow hadd (Subgroup.mem_top h₀), ← UnramifiedAdditiveCharacter.nu_mul, mul_inv_cancel_left]
  have e2 : (f : ℤ_[p]) = (p : ℤ_[p]) ^ e * u := by rw [hfe]; push_cast; ring
  have h2 : (p : ℤ_[p]) ^ e ∣ UnramifiedAdditiveCharacter.nu g := by
    rw [e1, UnramifiedPowerFrobenius.nu_frob hd, e2]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_neg.2 (dvd_mul_right _ _)) _) h1
  obtain ⟨c, hc⟩ := h2
  obtain ⟨w, hw⟩ := hU.exists_right_inv
  exact ⟨c * w, by rw [hc, e2]; linear_combination (-(p : ℤ_[p]) ^ e * c) * hw⟩

end
end UnramifiedDegreeDivisibility
end PeriodModule
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge PadicHodge.V
open scoped Classical

namespace PeriodModule
namespace DegreeCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def dg (f : ℕ) (g : Γ p) : ℤ_[p] := if hd : (f : ℤ_[p]) ∣ UnramifiedAdditiveCharacter.nu g then -hd.choose else 0

theorem mul_degreeChar_eq_neg_nu {f : ℕ} {g : Γ p} (hd : (f : ℤ_[p]) ∣ UnramifiedAdditiveCharacter.nu g) : (f : ℤ_[p]) * dg f g = -UnramifiedAdditiveCharacter.nu g := by
  rw [dg, dif_pos hd, mul_neg, ← hd.choose_spec]

section
variable {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H f)
include hH hf

omit hH in
theorem f_ne : (f : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hf.1.1.ne'

theorem degreeChar_mul {a b : Γ p} (ha : a ∈ H) (hb : b ∈ H) : dg f (a * b) = dg f a + dg f b := by
  refine mul_left_cancel₀ (f_ne hf) ?_
  rw [mul_add, mul_degreeChar_eq_neg_nu (UnramifiedDegreeDivisibility.nu_dvd hH hf _ (H.mul_mem ha hb)), mul_degreeChar_eq_neg_nu (UnramifiedDegreeDivisibility.nu_dvd hH hf _ ha),
    mul_degreeChar_eq_neg_nu (UnramifiedDegreeDivisibility.nu_dvd hH hf _ hb), UnramifiedAdditiveCharacter.nu_mul]
  ring

theorem dg_eq_zero_of_deg_zero {g : Γ p} (hg : g ∈ H) (hd : Deg g 0 0) : dg f g = 0 := by
  refine mul_left_cancel₀ (f_ne hf) ?_
  rw [mul_degreeChar_eq_neg_nu (UnramifiedDegreeDivisibility.nu_dvd hH hf _ hg), UnramifiedAdditiveCharacter.nu_in hd]; simp

theorem degreeChar_frobenius {g : Γ p} (hg : g ∈ H) (hd : Deg g 0 f) : dg f g = 1 := by
  refine mul_left_cancel₀ (f_ne hf) ?_
  rw [mul_degreeChar_eq_neg_nu (UnramifiedDegreeDivisibility.nu_dvd hH hf _ hg), UnramifiedPowerFrobenius.nu_frob hd]; simp

theorem exists_open_subgroup_pow_dvd_dg (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → (p : ℤ_[p]) ^ k ∣ dg f g := by
  have hp : p.Prime := Fact.out
  obtain ⟨e, u, hu, hfe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hf.1.1.ne' p hp.one_lt.ne'
  have hU : IsUnit (u : ℤ_[p]) :=
    PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu))
  obtain ⟨U, hUo, hUn⟩ := UnramifiedAdditiveCharacter.exists_open_subgroup_pow_dvd_nu (p := p) (e + k)
  refine ⟨U, hUo, fun g hgU hg => ?_⟩
  have h1 := hUn g hgU
  have e2 : (f : ℤ_[p]) = (p : ℤ_[p]) ^ e * u := by rw [hfe]; push_cast; ring
  rw [← dvd_neg, ← mul_degreeChar_eq_neg_nu (UnramifiedDegreeDivisibility.nu_dvd hH hf _ hg), e2, pow_add, mul_assoc] at h1
  have hpe : ((p : ℤ_[p]) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  exact hU.dvd_mul_left.1 ((mul_dvd_mul_iff_left hpe).1 h1)

end
end
end DegreeCharacter
end PeriodModule
end

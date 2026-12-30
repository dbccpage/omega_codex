import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.ArtinSchreierWitt
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Mathlib.LinearAlgebra.ExteriorPower.Basis
section

open scoped TensorProduct
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace DualNumberPeriodSplitting
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev iE (E : PadicCoeffField p) : BmaxPlusWithCoefficients p (OE E) →+* BmaxPlusWithCoefficients p (IntegralDualNumber E) := (mx (inE E)).B
abbrev pE (E : PadicCoeffField p) : BmaxPlusWithCoefficients p (IntegralDualNumber E) →+* BmaxPlusWithCoefficients p (OE E) := (mx (prE E)).B
abbrev eB (E : PadicCoeffField p) : BmaxPlusWithCoefficients p (IntegralDualNumber E) := BreuilKisin.aB (IntegralDualNumber E) DualNumber.eps
abbrev basePeriodInclusion (A : Type) [CommRing A] [Algebra ℤ_[p] A] : BmaxPlusWithCoefficients p ℤ_[p] →+* BmaxPlusWithCoefficients p A :=
  (mx (Algebra.ofId ℤ_[p] A)).B

variable {E : PadicCoeffField p}

theorem periodRingMap_coeff {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    (x : A →ₐ[ℤ_[p]] A') (a : A) : (mx x).B (BreuilKisin.aB A a) = BreuilKisin.aB A' (x a) := by
  simp only [BreuilKisin.aB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl

theorem iE_aB_eq_aB_inE (a : OE E) : iE E (BreuilKisin.aB _ a) = BreuilKisin.aB _ (inE E a) := periodRingMap_coeff _ a

theorem iE_jB_eq_jB (c : BmaxPlusWithCoefficients p ℤ_[p]) : iE E (basePeriodInclusion (OE E) c) = basePeriodInclusion (IntegralDualNumber E) c :=
  Mor.B_comp _ _ _ (fun a => (inE E).commutes a) (fun _ => rfl) c

theorem pE_iE_eq_self (u : BmaxPlusWithCoefficients p (OE E)) : pE E (iE E u) = u := by
  rw [Mor.B_comp (mx (inE E)) (mx (prE E)) (mx (AlgHom.id ℤ_[p] (OE E))) (fun _ => rfl) (fun _ => rfl) u]
  exact Mor.B_id _ (fun _ => rfl) (fun _ => rfl) u

theorem pE_eB_eq_zero : pE E (eB E) = 0 := by
  rw [periodRingMap_coeff]; simp

theorem eB_mul_self_eq_zero : eB E * eB E = 0 := by
  rw [← map_mul, DualNumber.eps_mul_eps, map_zero]

theorem gB_iE_comm (g : Γ p) (u : BmaxPlusWithCoefficients p (OE E)) : BreuilKisin.gB _ g (iE E u) = iE E (BreuilKisin.gB _ g u) :=
  (Mor.sq (mx (inE E)) (mσ _ g) (mσ _ g) (mx (inE E)) (fun _ => rfl) (fun _ => rfl)).2.2.1 u

theorem fB_iE_comm (u : BmaxPlusWithCoefficients p (OE E)) : BreuilKisin.fB _ (iE E u) = iE E (BreuilKisin.fB _ u) :=
  (Mor.sq (mx (inE E)) (mφ p _) (mφ p _) (mx (inE E)) (fun _ => rfl) (fun _ => rfl)).2.2.1 u

theorem gB_pE_comm (g : Γ p) (u : BmaxPlusWithCoefficients p (IntegralDualNumber E)) : BreuilKisin.gB _ g (pE E u) = pE E (BreuilKisin.gB _ g u) :=
  (Mor.sq (mx (prE E)) (mσ _ g) (mσ _ g) (mx (prE E)) (fun _ => rfl) (fun _ => rfl)).2.2.1 u

theorem fB_pE_comm (u : BmaxPlusWithCoefficients p (IntegralDualNumber E)) : BreuilKisin.fB _ (pE E u) = pE E (BreuilKisin.fB _ u) :=
  (Mor.sq (mx (prE E)) (mφ p _) (mφ p _) (mx (prE E)) (fun _ => rfl) (fun _ => rfl)).2.2.1 u

theorem mx_zB_eq_zB {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    (x : A →ₐ[ℤ_[p]] A') (z : ℤ_[p]) : (mx x).B (PadicHodge.W.zB p A z) = PadicHodge.W.zB p A' z := by
  simp only [PadicHodge.W.zB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]; rfl

theorem gB_eB_eq_self (g : Γ p) : BreuilKisin.gB _ g (eB E) = eB E := by
  simp only [BreuilKisin.gB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl

theorem frobenius_eps : BreuilKisin.fB _ (eB E) = eB E := by
  simp only [BreuilKisin.fB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl

end
end DualNumberPeriodSplitting
end PeriodModule

namespace PeriodModule
namespace DualNumberPeriodSplitting
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

def bO (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : Module.Basis (Fin (Module.finrank ℤ_[p] (OE E))) ℤ_[p] (OE E) :=
  Module.finBasis ℤ_[p] (OE E)
def bD (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] :
    Module.Basis (Fin (Module.finrank ℤ_[p] (OE E) + Module.finrank ℤ_[p] (OE E))) ℤ_[p] (IntegralDualNumber E) :=
  ((bO E).prod (bO E)).reindex finSumFinEquiv

theorem prodBasis_castAdd (j) : (((bO E).prod (bO E)).reindex finSumFinEquiv) (Fin.castAdd _ j) =
    ((bO E j, 0) : OE E × OE E) := by
  rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd, Module.Basis.prod_apply]; rfl
theorem prodBasis_natAdd (j) : (((bO E).prod (bO E)).reindex finSumFinEquiv) (Fin.natAdd _ j) =
    ((0, bO E j) : OE E × OE E) := by
  rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd, Module.Basis.prod_apply]; rfl
theorem dualNumberBasis_castAdd (j) : bD E (Fin.castAdd _ j) = inE E (bO E j) := prodBasis_castAdd j
theorem dualNumberBasis_natAdd (j) : bD E (Fin.natAdd _ j) = DualNumber.eps * inE E (bO E j) := by
  rw [show bD E (Fin.natAdd _ j) = ((0, bO E j) : OE E × OE E) from prodBasis_natAdd j]
  ext <;> simp
end
end DualNumberPeriodSplitting
end PeriodModule

namespace PeriodModule
namespace DualNumberPeriodSplitting
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem ff_ringOfIntegers : BreuilKisin.FF p (OE E) := ⟨inferInstance, inferInstance⟩
theorem finiteFree_DN : BreuilKisin.FF p (IntegralDualNumber E) := ⟨Module.Finite.of_basis (bD E), Module.Free.of_basis (bD E)⟩

def sO (a : Fin (Module.finrank ℤ_[p] (OE E)) → BmaxPlusWithCoefficients p ℤ_[p]) : BmaxPlusWithCoefficients p (OE E) :=
  ∑ j, BreuilKisin.aB _ (bO E j) * basePeriodInclusion (OE E) (a j)

theorem sD (a b : Fin (Module.finrank ℤ_[p] (OE E)) → BmaxPlusWithCoefficients p ℤ_[p]) :
    ∑ i, BreuilKisin.aB (IntegralDualNumber E) (bD E i) * basePeriodInclusion (IntegralDualNumber E) (Fin.append a b i) = iE E (sO a) + eB E * iE E (sO b) := by
  have h1 : ∀ j, BreuilKisin.aB (IntegralDualNumber E) (bD E (Fin.castAdd _ j)) * basePeriodInclusion (IntegralDualNumber E) (Fin.append a b (Fin.castAdd _ j)) =
      iE E (BreuilKisin.aB _ (bO E j) * basePeriodInclusion (OE E) (a j)) := fun j => by
    rw [Fin.append_left, dualNumberBasis_castAdd, map_mul, iE_aB_eq_aB_inE, iE_jB_eq_jB]
  have h2 : ∀ j, BreuilKisin.aB (IntegralDualNumber E) (bD E (Fin.natAdd _ j)) * basePeriodInclusion (IntegralDualNumber E) (Fin.append a b (Fin.natAdd _ j)) =
      eB E * iE E (BreuilKisin.aB _ (bO E j) * basePeriodInclusion (OE E) (b j)) := fun j => by
    rw [Fin.append_right, dualNumberBasis_natAdd, map_mul, map_mul, iE_aB_eq_aB_inE, iE_jB_eq_jB, ← mul_assoc]
  rw [Fin.sum_univ_add, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_congr rfl fun j _ => h2 j,
    ← Finset.mul_sum, ← map_sum, ← map_sum]
  rfl

theorem sO_surj (u : BmaxPlusWithCoefficients p (OE E)) : ∃ a, sO a = u :=
  ((BreuilKisin.fn p (OE E) ff_ringOfIntegers).2 _ (bO E)).B.2 u

theorem split (y : BmaxPlusWithCoefficients p (IntegralDualNumber E)) : ∃ u v : BmaxPlusWithCoefficients p (OE E), y = iE E u + eB E * iE E v := by
  obtain ⟨c, hc⟩ := ((BreuilKisin.fn p (IntegralDualNumber E) finiteFree_DN).2 _ (bD E)).B.2 y
  refine ⟨sO fun j => c (Fin.castAdd _ j), sO fun j => c (Fin.natAdd _ j), ?_⟩
  rw [← sD, ← hc]
  congr 1; funext i
  exact congrFun (Fin.append_castAdd_natAdd (f := c)).symm i

theorem split_zero {u v : BmaxPlusWithCoefficients p (OE E)} (h : iE E u + eB E * iE E v = 0) : u = 0 ∧ v = 0 := by
  obtain ⟨a, rfl⟩ := sO_surj u
  obtain ⟨b, rfl⟩ := sO_surj v
  have inj := ((BreuilKisin.fn p (IntegralDualNumber E) finiteFree_DN).2 _ (bD E)).B.1
  have e : Fin.append a b = 0 := inj (by
    change ∑ i, BreuilKisin.aB (IntegralDualNumber E) (bD E i) * basePeriodInclusion (IntegralDualNumber E) (Fin.append a b i) = ∑ i, BreuilKisin.aB (IntegralDualNumber E) (bD E i) * basePeriodInclusion (IntegralDualNumber E) 0
    rw [sD, h]; simp)
  have ha : a = 0 := funext fun j => by
    have := congrFun e (Fin.castAdd _ j); rwa [Fin.append_left] at this
  have hb : b = 0 := funext fun j => by
    have := congrFun e (Fin.natAdd _ j); rwa [Fin.append_right] at this
  subst ha hb
  simp [sO]

theorem split_eq {u v u' v' : BmaxPlusWithCoefficients p (OE E)} (h : iE E u + eB E * iE E v = iE E u' + eB E * iE E v') :
    u = u' ∧ v = v' := by
  have := split_zero (u := u - u') (v := v - v') (by rw [map_sub, map_sub]; linear_combination h)
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩
end
end DualNumberPeriodSplitting
end PeriodModule
end
section

open scoped Matrix
open PadicHodge PeriodModule.DualNumberPeriodSplitting

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace DualNumberGaloisSplitting
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

def epsilonPartCharacter (η₀ : Γ p → (OE E)ˣ) (η : Γ p → (IntegralDualNumber E)ˣ) (h : Γ p) : OE E :=
  (η h : IntegralDualNumber E).snd * (((η₀ h)⁻¹ : (OE E)ˣ) : OE E)

theorem dn_eq (w : IntegralDualNumber E) : w = inE E w.fst + DualNumber.eps * inE E w.snd := by
  ext <;> simp

section
variable {H : Subgroup (Γ p)} {η₀ : Γ p → (OE E)ˣ} {η : Γ p → (IntegralDualNumber E)ˣ} (hD : IsUnramifiedDeformation H η₀ η)
include hD

theorem eta_fst {h : Γ p} (hh : h ∈ H) : (η h : IntegralDualNumber E).fst = η₀ h := hD.1 h hh

theorem eta_eq {h : Γ p} (hh : h ∈ H) :
    (η h : IntegralDualNumber E) = inE E (η₀ h) + DualNumber.eps * inE E ((η₀ h : OE E) * epsilonPartCharacter η₀ η h) := by
  conv_lhs => rw [dn_eq (η h : IntegralDualNumber E)]
  rw [eta_fst hD hh, epsilonPartCharacter, mul_comm (((η h : IntegralDualNumber E)).snd), ← mul_assoc, Units.mul_inv, one_mul]

theorem inv_fst {h : Γ p} (hh : h ∈ H) : (((η h)⁻¹ : (IntegralDualNumber E)ˣ) : IntegralDualNumber E).fst = (((η₀ h)⁻¹ : (OE E)ˣ) : OE E) := by
  have e := congrArg TrivSqZeroExt.fst (Units.inv_mul (η h))
  rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one, eta_fst hD hh] at e
  rw [← mul_one ((((η h)⁻¹ : (IntegralDualNumber E)ˣ) : IntegralDualNumber E).fst), ← Units.mul_inv (η₀ h), ← mul_assoc, e, one_mul]

theorem inv_eq {h : Γ p} (hh : h ∈ H) :
    (((η h)⁻¹ : (IntegralDualNumber E)ˣ) : IntegralDualNumber E) = inE E (((η₀ h)⁻¹ : (OE E)ˣ) : OE E) +
      DualNumber.eps * inE E (-(epsilonPartCharacter η₀ η h * (((η₀ h)⁻¹ : (OE E)ˣ) : OE E))) := by
  conv_lhs => rw [dn_eq ((((η h)⁻¹ : (IntegralDualNumber E)ˣ) : IntegralDualNumber E))]
  rw [inv_fst hD hh]
  congr 3
  have e := congrArg TrivSqZeroExt.snd (Units.inv_mul (η h))
  rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_one, inv_fst hD hh, eta_fst hD hh] at e
  simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at e
  rw [epsilonPartCharacter]
  have u := Units.inv_mul (η₀ h)
  linear_combination (((η₀ h)⁻¹ : (OE E)ˣ) : OE E) * e - ((((η h)⁻¹ : (IntegralDualNumber E)ˣ) : IntegralDualNumber E)).snd * u

theorem bch_mul_eq_add {a c : Γ p} (ha : a ∈ H) (hc : c ∈ H) : epsilonPartCharacter η₀ η (a * c) = epsilonPartCharacter η₀ η a + epsilonPartCharacter η₀ η c := by
  have e := congrArg (fun u : (IntegralDualNumber E)ˣ => (u : IntegralDualNumber E).snd) (hD.2.2.1 a ha c hc)
  simp only [Units.val_mul, TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, eta_fst hD ha, eta_fst hD hc] at e
  have m0 : (η₀ (a * c) : OE E) = η₀ a * η₀ c := by
    rw [← eta_fst hD (H.mul_mem ha hc), hD.2.2.1 a ha c hc, Units.val_mul, TrivSqZeroExt.fst_mul,
      eta_fst hD ha, eta_fst hD hc]
  have m1 : (((η₀ (a * c))⁻¹ : (OE E)ˣ) : OE E) = (((η₀ a)⁻¹ : (OE E)ˣ) : OE E) * (((η₀ c)⁻¹ : (OE E)ˣ) : OE E) := by
    have : η₀ (a * c) = η₀ a * η₀ c := Units.ext m0
    rw [this, mul_inv, Units.val_mul, mul_comm]
  rw [epsilonPartCharacter, epsilonPartCharacter, epsilonPartCharacter, e, m1]
  have ua := Units.mul_inv (η₀ a)
  have uc := Units.mul_inv (η₀ c)
  linear_combination (η c : IntegralDualNumber E).snd * (((η₀ c)⁻¹ : (OE E)ˣ) : OE E) * ua +
    (η a : IntegralDualNumber E).snd * (((η₀ a)⁻¹ : (OE E)ˣ) : OE E) * uc

end
end
end DualNumberGaloisSplitting
end PeriodModule

namespace PeriodModule
namespace DualNumberGaloisSplitting
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

section
variable {H : Subgroup (Γ p)} {η₀ : Γ p → (OE E)ˣ} {η : Γ p → (IntegralDualNumber E)ˣ} (hD : IsUnramifiedDeformation H η₀ η)
include hD

theorem bch_eq_zero_of_deg_zero {h : Γ p} (hh : h ∈ H) (hd : Deg h 0 0) : epsilonPartCharacter η₀ η h = 0 := by
  rw [epsilonPartCharacter, hD.2.1 h hh hd]; simp

theorem exists_open_subgroup_pow_dvd_bch (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ x ∈ U, x ∈ H → (p : OE E) ^ k ∣ epsilonPartCharacter η₀ η x := by
  obtain ⟨U, hU, h⟩ := hD.2.2.2.cts k
  refine ⟨U, hU, fun x hx hxH => ?_⟩
  obtain ⟨c, hc⟩ := h x hx hxH 0 0
  rw [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hc
  have := congrArg TrivSqZeroExt.snd hc
  rw [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_one, sub_zero, ← Nat.cast_pow, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast] at this
  simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at this
  rw [epsilonPartCharacter, this]
  exact ⟨c.snd * (((η₀ x)⁻¹ : (OE E)ˣ) : OE E), by push_cast; ring⟩
end

theorem lin_split {ι : Type} [Fintype ι] (a : ι → IntegralDualNumber E) (a0 a1 : ι → OE E)
    (ha : ∀ u, a u = inE E (a0 u) + DualNumber.eps * inE E (a1 u)) (x0 x1 : ι → BmaxPlusWithCoefficients p (OE E)) :
    ∑ u, BreuilKisin.aB (IntegralDualNumber E) (a u) * (iE E (x0 u) + eB E * iE E (x1 u)) =
      iE E (∑ u, BreuilKisin.aB (p := p) (OE E) (a0 u) * x0 u) + eB E * iE E (∑ u, (BreuilKisin.aB (p := p) (OE E) (a0 u) * x1 u + BreuilKisin.aB (p := p) (OE E) (a1 u) * x0 u)) := by
  have key : ∀ {D B B' : Type} [CommRing D] [CommRing B] [CommRing B'] (f : D →+* B') (i : B →+* B') (c s t : D)
      (s' t' y0 y1 : B), i s' = f s → i t' = f t → f c * f c = 0 →
      f (s + c * t) * (i y0 + f c * i y1) = i (s' * y0) + f c * i (s' * y1 + t' * y0) := by
    intro D B B' _ _ _ f i c s t s' t' y0 y1 hs ht hc
    rw [map_add, map_mul, ← hs, ← ht, map_mul, map_add, map_mul, map_mul]
    linear_combination (i t' * i y1) * hc
  have e : ∀ u, BreuilKisin.aB (IntegralDualNumber E) (a u) * (iE E (x0 u) + eB E * iE E (x1 u)) =
      iE E (BreuilKisin.aB (p := p) (OE E) (a0 u) * x0 u) + eB E * iE E (BreuilKisin.aB (p := p) (OE E) (a0 u) * x1 u + BreuilKisin.aB (p := p) (OE E) (a1 u) * x0 u) := fun u => by
    rw [ha u]
    exact key (BreuilKisin.aB (p := p) (IntegralDualNumber E)) (iE E) DualNumber.eps (inE E (a0 u)) (inE E (a1 u))
      (BreuilKisin.aB (p := p) (OE E) (a0 u)) (BreuilKisin.aB (p := p) (OE E) (a1 u)) (x0 u) (x1 u)
      (iE_aB_eq_aB_inE (E := E) (a0 u)) (iE_aB_eq_aB_inE (E := E) (a1 u)) (eB_mul_self_eq_zero (E := E))
  have h1 := map_sum (iE E) (fun u => BreuilKisin.aB (p := p) (OE E) (a0 u) * x0 u) Finset.univ
  have h2 := map_sum (iE E) (fun u => BreuilKisin.aB (p := p) (OE E) (a0 u) * x1 u + BreuilKisin.aB (p := p) (OE E) (a1 u) * x0 u)
    Finset.univ
  have h3 := Finset.mul_sum Finset.univ
    (fun u => iE E (BreuilKisin.aB (p := p) (OE E) (a0 u) * x1 u + BreuilKisin.aB (p := p) (OE E) (a1 u) * x0 u)) (eB E)
  refine (Finset.sum_congr rfl fun u _ => e u).trans ?_
  exact Finset.sum_add_distrib.trans (congrArg₂ (· + ·) h1.symm (h3.symm.trans (congrArg (eB E * ·) h2.symm)))

end
end DualNumberGaloisSplitting
end PeriodModule

namespace PeriodModule
namespace DualNumberGaloisSplitting
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem phi_split {g : ℕ} {ι : Type} {x : ι → BmaxPlusWithCoefficients p (IntegralDualNumber E)} (hx0 : ∀ s, BreuilKisin.fB _ (x s) = (p : BmaxPlusWithCoefficients p (IntegralDualNumber E)) ^ g * x s)
    (x0 x1 : ι → BmaxPlusWithCoefficients p (OE E)) (hx : ∀ s, x s = iE E (x0 s) + eB E * iE E (x1 s)) (s : ι) :
    BreuilKisin.fB _ (x0 s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * x0 s ∧ BreuilKisin.fB _ (x1 s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * x1 s := by
  have e := hx0 s
  rw [hx s, map_add, map_mul, frobenius_eps, fB_iE_comm, fB_iE_comm] at e
  have e2 : (p : BmaxPlusWithCoefficients p (IntegralDualNumber E)) ^ g * (iE E (x0 s) + eB E * iE E (x1 s)) =
      iE E ((p : BmaxPlusWithCoefficients p (OE E)) ^ g * x0 s) + eB E * iE E ((p : BmaxPlusWithCoefficients p (OE E)) ^ g * x1 s) := by
    rw [map_mul, map_mul, map_pow, map_natCast]; ring
  exact split_eq (e.trans e2)

end
end DualNumberGaloisSplitting
end PeriodModule

namespace PeriodModule
namespace DualNumberGaloisSplitting
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem gal_core {ι : Type} [Fintype ι] (Wd : ι → IntegralDualNumber E) (B c : OE E) (C : ι → OE E)
    (ha : ∀ u, Wd u = inE E (B * C u) + DualNumber.eps * inE E (-(c * B) * C u))
    (y : ι → BmaxPlusWithCoefficients p (IntegralDualNumber E)) (y0 y1 : ι → BmaxPlusWithCoefficients p (OE E)) (hy : ∀ u, y u = iE E (y0 u) + eB E * iE E (y1 u))
    (Z x0s x1s : BmaxPlusWithCoefficients p (OE E)) (xs : BmaxPlusWithCoefficients p (IntegralDualNumber E)) (hxs : xs = iE E x0s + eB E * iE E x1s)
    (e : ∑ u, BreuilKisin.aB (IntegralDualNumber E) (Wd u) * y u = iE E Z * xs) :
    ∑ u, BreuilKisin.aB (p := p) (OE E) (B * C u) * y0 u = Z * x0s ∧
    ∑ u, BreuilKisin.aB (p := p) (OE E) (B * C u) * y1 u = Z * x1s + BreuilKisin.aB (p := p) (OE E) c * (Z * x0s) := by
  have L := lin_split Wd (fun u => B * C u) (fun u => -(c * B) * C u) ha y0 y1
  have e1 : ∑ u, BreuilKisin.aB (IntegralDualNumber E) (Wd u) * y u = ∑ u, BreuilKisin.aB (IntegralDualNumber E) (Wd u) * (iE E (y0 u) + eB E * iE E (y1 u)) :=
    Finset.sum_congr rfl fun u _ => congrArg (BreuilKisin.aB (IntegralDualNumber E) (Wd u) * ·) (hy u)
  have m1 : iE E (Z * x0s) = iE E Z * iE E x0s := map_mul _ _ _
  have m2 : iE E (Z * x1s) = iE E Z * iE E x1s := map_mul _ _ _
  have e2 : iE E Z * xs = iE E (Z * x0s) + eB E * iE E (Z * x1s) := by
    rw [hxs]; linear_combination -m1 - eB E * m2
  obtain ⟨r1, r2⟩ := split_eq (L.symm.trans (e1.symm.trans (e.trans e2)))
  refine ⟨r1, ?_⟩
  have e3 : ∑ u, BreuilKisin.aB (p := p) (OE E) (-(c * B) * C u) * y0 u =
      -(BreuilKisin.aB (p := p) (OE E) c * ∑ u, BreuilKisin.aB (p := p) (OE E) (B * C u) * y0 u) := by
    refine (Finset.sum_congr rfl fun u _ => ?_).trans
      ((Finset.sum_neg_distrib _).trans (congrArg Neg.neg (Finset.mul_sum _ _ _).symm))
    have q : BreuilKisin.aB (p := p) (OE E) (-(c * B) * C u) = -(BreuilKisin.aB (p := p) (OE E) c * BreuilKisin.aB (p := p) (OE E) (B * C u)) :=
      (congrArg (BreuilKisin.aB (p := p) (OE E)) (show -(c * B) * C u = -(c * (B * C u)) by ring)).trans
        ((map_neg _ _).trans (congrArg Neg.neg (map_mul _ _ _)))
    rw [q]; ring
  have r2' := (Finset.sum_add_distrib).symm.trans r2
  linear_combination r2' - e3 + BreuilKisin.aB (p := p) (OE E) c * r1

end
end DualNumberGaloisSplitting
end PeriodModule

namespace PeriodModule
namespace DualNumberGaloisSplitting
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem gal_split {H : Subgroup (Γ p)} {m g i : ℕ} {ρ₀ : Γ p → GL (Fin m) (OE E)} {η₀ : Γ p → (OE E)ˣ}
    {η : Γ p → (IntegralDualNumber E)ˣ} (hD : IsUnramifiedDeformation H η₀ η) {x : Sub m i → BmaxPlusWithCoefficients p (IntegralDualNumber E)}
    (hx0 : ∀ h ∈ H, (twistedExteriorPower₂ i (fun h => ((ρ₀ h).val).map (inE E)) η h).map (BreuilKisin.aB (IntegralDualNumber E)) *ᵥ
      (fun s => BreuilKisin.gB (IntegralDualNumber E) h (x s)) = (W.zB p (IntegralDualNumber E) (chi h) ^ g) • x)
    (x0 x1 : Sub m i → BmaxPlusWithCoefficients p (OE E)) (hx : ∀ s, x s = iE E (x0 s) + eB E * iE E (x1 s)) {h : Γ p} (hh : h ∈ H)
    (s : Sub m i) :
    ∑ u, BreuilKisin.aB (p := p) (OE E) ((((η₀ h)⁻¹ : (OE E)ˣ) : OE E) * cmp i (ρ₀ h).val s u) * BreuilKisin.gB _ h (x0 u) =
      W.zB p (OE E) (chi h) ^ g * x0 s ∧
    ∑ u, BreuilKisin.aB (p := p) (OE E) ((((η₀ h)⁻¹ : (OE E)ˣ) : OE E) * cmp i (ρ₀ h).val s u) * BreuilKisin.gB _ h (x1 u) =
      W.zB p (OE E) (chi h) ^ g * x1 s + BreuilKisin.aB (p := p) (OE E) (epsilonPartCharacter η₀ η h) * (W.zB p (OE E) (chi h) ^ g * x0 s) := by
  have hg : ∀ u, BreuilKisin.gB (IntegralDualNumber E) h (x u) = iE E (BreuilKisin.gB _ h (x0 u)) + eB E * iE E (BreuilKisin.gB _ h (x1 u)) := fun u => by
    rw [hx u, map_add (BreuilKisin.gB (IntegralDualNumber E) h), map_mul (BreuilKisin.gB (IntegralDualNumber E) h), gB_eB_eq_self, gB_iE_comm, gB_iE_comm]
  have ha : ∀ u, (twistedExteriorPower₂ i (fun h => ((ρ₀ h).val).map (inE E)) η h) s u =
      inE E ((((η₀ h)⁻¹ : (OE E)ˣ) : OE E) * cmp i (ρ₀ h).val s u) + DualNumber.eps *
        inE E (-(epsilonPartCharacter η₀ η h * (((η₀ h)⁻¹ : (OE E)ˣ) : OE E)) * cmp i (ρ₀ h).val s u) := fun u => by
    have hc : cmp i ((ρ₀ h).val.map (inE E)) s u = inE E (cmp i (ρ₀ h).val s u) :=
      congrFun (congrFun (CompoundMinorVanishing.cmp_map (inE E).toRingHom (ρ₀ h).val) s) u
    change (((η h)⁻¹ : (IntegralDualNumber E)ˣ) : IntegralDualNumber E) * cmp i ((ρ₀ h).val.map (inE E)) s u = _
    rw [hc, inv_eq hD hh]
    simp only [map_mul, map_neg]
    ring
  have m3 : iE E (W.zB p (OE E) (chi h) ^ g) = W.zB p (IntegralDualNumber E) (chi h) ^ g :=
    (map_pow _ _ _).trans (congrArg (· ^ g) (mx_zB_eq_zB _ _))
  have e : ∑ u, BreuilKisin.aB (IntegralDualNumber E) ((twistedExteriorPower₂ i (fun h => ((ρ₀ h).val).map (inE E)) η h) s u) * BreuilKisin.gB (IntegralDualNumber E) h (x u) =
      iE E (W.zB p (OE E) (chi h) ^ g) * x s :=
    (congrFun (hx0 h hh) s).trans (congrArg (· * x s) m3.symm)
  exact gal_core _ _ _ _ ha _ _ _ hg _ _ _ _ (hx s) e

end
end DualNumberGaloisSplitting
end PeriodModule
end
section

open scoped Matrix TensorProduct
open PadicHodge PeriodModule.DualNumberPeriodSplitting PeriodModule.UnramifiedAdditiveCharacter PeriodModule.DualNumberGaloisSplitting

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf
namespace PeriodModule
namespace PeriodJordanBlock
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem exists_dvd_p_pow {t : OE E} (ht : t ≠ 0) : ∃ N, t ∣ (p : OE E) ^ N := by
  have h0 : (t : Qp p) ≠ 0 := fun h => ht (Subtype.ext h)
  have hn : 0 < ‖(t : Qp p)‖ := norm_pos_iff.2 h0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hn (norm_p_lt (p := p))
  refine ⟨N, ⟨⟨(p : Qp p) ^ N / t, div_mem (pow_mem (natCast_mem _ _) _) t.2.1, ?_⟩, Subtype.ext ?_⟩⟩
  · rw [norm_div, norm_pow, npQ, div_le_one hn]; exact hN.le
  · push_cast
    field_simp

theorem aB_unit {t : OE E} (ht : t ≠ 0) : IsUnit (BreuilKisin.aB (p := p) (OE E) t) := by
  obtain ⟨N, q, hq⟩ := exists_dvd_p_pow ht
  have hu : IsUnit ((p : BmaxPlusWithCoefficients p (OE E)) ^ N) := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := OE E)).pow N
  have e : BreuilKisin.aB (p := p) (OE E) t * BreuilKisin.aB (p := p) (OE E) q = (p : BmaxPlusWithCoefficients p (OE E)) ^ N := by
    rw [← map_mul, ← hq, map_pow, map_natCast]
  exact isUnit_of_mul_isUnit_left (e ▸ hu)

theorem coeff_algebraMap_padicInt (z : ℤ_[p]) : BreuilKisin.aB (p := p) (OE E) (algebraMap ℤ_[p] (OE E) z) = BreuilKisin.iB (OE E) (algebraMap ℤ_[p] (Ainf p) z) := by
  have : algebraMap (OE E) (OE E ⊗[ℤ_[p]] Ainf p) (algebraMap ℤ_[p] (OE E) z) =
      Algebra.TensorProduct.includeRight (algebraMap ℤ_[p] (Ainf p) z) := by
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
  simp only [BreuilKisin.aB, BreuilKisin.iB, aR, iR, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [this]

theorem frobenius_coeff_integers (a : OE E) : BreuilKisin.fB _ (BreuilKisin.aB (p := p) (OE E) a) = BreuilKisin.aB (OE E) a := by
  simp only [BreuilKisin.fB, BreuilKisin.aB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl
theorem galoisAction_coeff_integers (g : Γ p) (a : OE E) : BreuilKisin.gB _ g (BreuilKisin.aB (p := p) (OE E) a) = BreuilKisin.aB (OE E) a := by
  simp only [BreuilKisin.gB, BreuilKisin.aB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl
theorem fB_apply_iB (a : Ainf p) : BreuilKisin.fB _ (BreuilKisin.iB (p := p) (OE E) a) = BreuilKisin.iB (OE E) (φA a) := by
  simp only [BreuilKisin.fB, BreuilKisin.iB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]; rfl
theorem gB_apply_iB (g : Γ p) (a : Ainf p) : BreuilKisin.gB _ g (BreuilKisin.iB (p := p) (OE E) a) = BreuilKisin.iB (OE E) (σA g a) := by
  simp only [BreuilKisin.gB, BreuilKisin.iB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]; rfl

theorem sum_lin {ι R : Type} [Fintype ι] [CommRing R] (M v w : ι → R) (a b : R) :
    ∑ u, M u * (a * v u + b * w u) = a * ∑ u, M u * v u + b * ∑ u, M u * w u := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun u _ => by ring

end
end PeriodJordanBlock
end PeriodModule

namespace PeriodModule
namespace PeriodJordanBlock
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem sum_mul_mul_eq_mul_sum₂ {ι R : Type} [Fintype ι] [CommRing R] (M v : ι → R) (a : R) :
    ∑ u, M u * (a * v u) = a * ∑ u, M u * v u := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring

theorem jordan_block_of_dual_period [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {m g i : ℕ} {ρ₀ : Γ p → GL (Fin m) (OE E)}
    {η₀ : Γ p → (OE E)ˣ} (bb : Γ p → OE E) (x0 x1 : Sub m i → BmaxPlusWithCoefficients p (OE E))
    (hf0 : ∀ s, BreuilKisin.fB _ (x0 s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * x0 s)
    (hf1 : ∀ s, BreuilKisin.fB _ (x1 s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * x1 s)
    (hg0 : ∀ h ∈ H, ∀ s, ∑ u, BreuilKisin.aB (p := p) (OE E) ((((η₀ h)⁻¹ : (OE E)ˣ) : OE E) * cmp i (ρ₀ h).val s u) *
      BreuilKisin.gB _ h (x0 u) = W.zB p (OE E) (chi h) ^ g * x0 s)
    (hg1 : ∀ h ∈ H, ∀ s, ∑ u, BreuilKisin.aB (p := p) (OE E) ((((η₀ h)⁻¹ : (OE E)ˣ) : OE E) * cmp i (ρ₀ h).val s u) *
      BreuilKisin.gB _ h (x1 u) = W.zB p (OE E) (chi h) ^ g * x1 s + BreuilKisin.aB (p := p) (OE E) (bb h) * (W.zB p (OE E) (chi h) ^ g * x0 s))
    (hx0 : x0 ≠ 0) (σ t : OE E) (ht : t ≠ 0)
    (hst : ∀ h ∈ H, σ * bb h = t * algebraMap ℤ_[p] (OE E) (nu h)) :
    IsFrobeniusJordanBlock H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η₀) g := by
  refine ⟨fun s => -(BreuilKisin.aB (p := p) (OE E) t * x0 s),
    fun s => BreuilKisin.aB (p := p) (OE E) σ * x1 s - BreuilKisin.aB (p := p) (OE E) t * BreuilKisin.iB (OE E) (bz p) * x0 s,
    fun hX => hx0 (funext fun s => (aB_unit ht).mul_right_eq_zero.1 (neg_eq_zero.1 (congrFun hX s))),
    fun s => ?_, fun s => ?_, fun h hh => funext fun s => ?_, fun h hh => funext fun s => ?_⟩
  · rw [map_neg (BreuilKisin.fB (OE E)), map_mul (BreuilKisin.fB (OE E)), frobenius_coeff_integers, hf0]; ring
  · rw [map_sub (BreuilKisin.fB (OE E)), map_mul (BreuilKisin.fB (OE E)), map_mul (BreuilKisin.fB (OE E)), map_mul (BreuilKisin.fB (OE E)), frobenius_coeff_integers, frobenius_coeff_integers,
      fB_apply_iB, frobenius_bz_eq_add_one, map_add (BreuilKisin.iB (p := p) (OE E)), map_one, hf0, hf1]
    ring
  · change ∑ u, BreuilKisin.aB (p := p) (OE E) ((((η₀ h)⁻¹ : (OE E)ˣ) : OE E) * cmp i (ρ₀ h).val s u) *
      BreuilKisin.gB _ h (-(BreuilKisin.aB (p := p) (OE E) t * x0 u)) = W.zB p (OE E) (chi h) ^ g * -(BreuilKisin.aB (p := p) (OE E) t * x0 s)
    have e : ∀ u, BreuilKisin.gB (OE E) h (-(BreuilKisin.aB (p := p) (OE E) t * x0 u)) = -BreuilKisin.aB (p := p) (OE E) t * BreuilKisin.gB _ h (x0 u) :=
      fun u => by rw [map_neg (BreuilKisin.gB (OE E) h), map_mul (BreuilKisin.gB (OE E) h), galoisAction_coeff_integers]; ring
    simp only [e]
    rw [sum_mul_mul_eq_mul_sum₂, hg0 h hh s]; ring
  · change ∑ u, BreuilKisin.aB (p := p) (OE E) ((((η₀ h)⁻¹ : (OE E)ˣ) : OE E) * cmp i (ρ₀ h).val s u) *
      BreuilKisin.gB _ h (BreuilKisin.aB (p := p) (OE E) σ * x1 u - BreuilKisin.aB (p := p) (OE E) t * BreuilKisin.iB (OE E) (bz p) * x0 u) =
      W.zB p (OE E) (chi h) ^ g * (BreuilKisin.aB (p := p) (OE E) σ * x1 s - BreuilKisin.aB (p := p) (OE E) t * BreuilKisin.iB (OE E) (bz p) * x0 s)
    have e : ∀ u, BreuilKisin.gB (OE E) h (BreuilKisin.aB (p := p) (OE E) σ * x1 u - BreuilKisin.aB (p := p) (OE E) t * BreuilKisin.iB (OE E) (bz p) * x0 u) =
        BreuilKisin.aB (p := p) (OE E) σ * BreuilKisin.gB _ h (x1 u) +
          -(BreuilKisin.aB (p := p) (OE E) t * (BreuilKisin.iB (OE E) (bz p) + BreuilKisin.iB (OE E) (algebraMap ℤ_[p] (Ainf p) (nu h)))) *
            BreuilKisin.gB _ h (x0 u) := fun u => by
      rw [map_sub (BreuilKisin.gB (OE E) h), map_mul (BreuilKisin.gB (OE E) h), map_mul (BreuilKisin.gB (OE E) h), map_mul (BreuilKisin.gB (OE E) h),
        galoisAction_coeff_integers, galoisAction_coeff_integers, gB_apply_iB, nu_spec, map_add (BreuilKisin.iB (p := p) (OE E))]
      ring
    simp only [e]
    rw [sum_lin, hg0 h hh s, hg1 h hh s]
    have q : BreuilKisin.aB (p := p) (OE E) σ * BreuilKisin.aB (p := p) (OE E) (bb h) =
        BreuilKisin.aB (p := p) (OE E) t * BreuilKisin.iB (OE E) (algebraMap ℤ_[p] (Ainf p) (nu h)) := by
      rw [← map_mul, hst h hh, map_mul, coeff_algebraMap_padicInt]
    linear_combination (W.zB p (OE E) (chi h) ^ g * x0 s) * q

end
end PeriodJordanBlock
end PeriodModule
end
section

open PadicHodge PeriodModule.DualNumberPeriodSplitting PeriodModule.UnramifiedAdditiveCharacter PeriodModule.DualNumberGaloisSplitting

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace IntegerRingSeparated
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_forall_p_pow_dvd (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (y : OE E) (h : ∀ k, (p : OE E) ^ k ∣ y) : y = 0 := by
  have : IsHausdorff (Ideal.span {(p : OE E)}) (OE E) := (integers_isCoefficientRing E).2.toIsHausdorff
  exact haus_dvd (p : OE E) h

end
end IntegerRingSeparated

variable (p : ℕ) [Fact p.Prime]

theorem tanU : TangentKernelRigidity p := by
  intro E _ H m g i ρ₀ η₀ η k x _ _ hD hP hx0 hJ
  choose x0 x1 hx using fun s => split (x s)
  have e0 : baseChangePeriodVector (prE E) x = x0 := funext fun s => by
    change pE E (x s) = x0 s
    rw [hx s, map_add, map_mul, pE_eB_eq_zero, pE_iE_eq_self, zero_mul, add_zero]
  have hf0 : ∀ s, BreuilKisin.fB _ (x0 s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * x0 s := fun s => (phi_split hP.1 x0 x1 hx s).1
  have hf1 : ∀ s, BreuilKisin.fB _ (x1 s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * x1 s := fun s => (phi_split hP.1 x0 x1 hx s).2
  have hg0 := fun h (hh : h ∈ H) s => (gal_split hD hP.2.1 x0 x1 hx hh s).1
  have hg1 := fun h (hh : h ∈ H) s => (gal_split hD hP.2.1 x0 x1 hx hh s).2
  have hne : x0 ≠ 0 := e0 ▸ hx0
  have hH : IsOpen (H : Set (Γ p)) := hD.2.2.2.op
  let c : Γ p → OE E := fun h => algebraMap ℤ_[p] (OE E) (nu h)
  have pr := AdditiveHomProportionality.prop (IntegerRingSeparated.eq_zero_of_forall_p_pow_dvd E) hH (epsilonPartCharacter η₀ η) c
    (fun a ha b hb => bch_mul_eq_add hD ha hb) (fun a _ b _ => by simp only [c, nu_mul, map_add])
    (fun a ha hd => bch_eq_zero_of_deg_zero hD ha hd) (fun a _ hd => by simp only [c, nu_in hd, map_zero])
    (exists_open_subgroup_pow_dvd_bch hD) (fun k => (exists_open_subgroup_pow_dvd_nu k).imp fun U hU => ⟨hU.1, fun a ha _ => by
      simpa only [c, map_pow, map_natCast] using map_dvd (algebraMap ℤ_[p] (OE E)) (hU.2 a ha)⟩)
  obtain ⟨h', h'H, hc⟩ : ∃ h' ∈ H, c h' ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hJ (PeriodJordanBlock.jordan_block_of_dual_period (epsilonPartCharacter η₀ η) x0 x1 hf0 hf1 hg0 hg1 hne 0 1 one_ne_zero fun h hh => by
      rw [zero_mul, one_mul]; exact (hn h hh).symm)
  have hb' : epsilonPartCharacter η₀ η h' = 0 := by
    by_contra hb
    exact hJ (PeriodJordanBlock.jordan_block_of_dual_period (epsilonPartCharacter η₀ η) x0 x1 hf0 hf1 hg0 hg1 hne (c h') (epsilonPartCharacter η₀ η h') hb fun h hh => by
      rw [mul_comm]; exact pr h hh h' h'H)
  intro h hh
  have hb : epsilonPartCharacter η₀ η h = 0 := by
    have := pr h hh h' h'H
    rw [hb', zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hc
  refine Units.ext ?_
  rw [eta_eq hD hh, hb, mul_zero, map_zero, mul_zero, add_zero]
  rfl

end PeriodModule
end
section

open scoped Matrix
open Module

namespace PeriodModule
namespace TransvectionCompound
noncomputable section
variable {R : Type} [CommRing R] {m i : ℕ}

def eqv (m i : ℕ) : Sub m i ≃ Set.powersetCard (Fin m) i where
  toFun s := ⟨s.1, s.2⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def bx (R : Type) [CommRing R] (m i : ℕ) : Basis (Set.powersetCard (Fin m) i) R (⋀[R]^i (Fin m → R)) :=
  (Pi.basisFun R (Fin m)).exteriorPower i

abbrev ev (R : Type) [CommRing R] {m : ℕ} (k : Fin m) : Fin m → R := Pi.single k 1

theorem exteriorPowerBasis_apply (u : Sub m i) : bx R m i (eqv m i u) = exteriorPower.ιMulti R i (fun k => ev R (CauchyBinetCompoundMatrix.subsetOrderEnum u k)) := by
  rw [bx, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1
  funext k
  simp only [Function.comp_apply, Pi.basisFun_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rfl

theorem cmp_repr (A : Matrix (Fin m) (Fin m) R) (s u : Sub m i) :
    cmp i A s u = (bx R m i).repr (exteriorPower.map i (Matrix.toLin' A) (bx R m i (eqv m i u))) (eqv m i s) := by
  rw [CauchyBinetCompoundMatrix.cmp_eq, exteriorPowerBasis_apply, exteriorPower.map_apply_ιMulti, bx, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  congr 1
  ext a b
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply, Basis.coord_apply,
    Pi.basisFun_repr, Function.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_single,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, mul_one, Matrix.col_apply]
  rfl

theorem repr_exteriorPowerBasis (s u : Sub m i) :
    (bx R m i).repr (bx R m i (eqv m i u)) (eqv m i s) = if s = u then 1 else 0 := by
  rw [Basis.repr_self, Finsupp.single_apply]
  by_cases h : s = u
  · subst h; simp
  · rw [if_neg (fun e => h ((eqv m i).injective e.symm)), if_neg h]

theorem transvection_mulVec_ev (a b k : Fin m) (c : R) :
    (1 + c • Matrix.single a b (1 : R)) *ᵥ ev R k = ev R k + if k = b then c • ev R a else 0 := by
  funext x
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply]
  congr 1
  by_cases hk : k = b
  · subst hk
    simp [Matrix.single_apply, Pi.single_apply]
    split_ifs <;> simp_all
  · simp [Matrix.single_apply, hk]
    intro _ h; exact absurd h.symm hk

theorem exteriorPower_map_transvection (a b : Fin m) (c : R) (u : Sub m i) :
    exteriorPower.map i (Matrix.toLin' (1 + c • Matrix.single a b (1 : R))) (bx R m i (eqv m i u)) =
      exteriorPower.ιMulti R i (fun k => ev R (CauchyBinetCompoundMatrix.subsetOrderEnum u k) + if CauchyBinetCompoundMatrix.subsetOrderEnum u k = b then c • ev R a else 0) := by
  rw [exteriorPowerBasis_apply, exteriorPower.map_apply_ιMulti]
  congr 1
  funext k
  rw [Function.comp_apply, Matrix.toLin'_apply, transvection_mulVec_ev]

theorem exists_subsetOrderEnum_eq (u : Sub m i) {x : Fin m} (hx : x ∈ u.1) : ∃ k, CauchyBinetCompoundMatrix.subsetOrderEnum u k = x := by
  have h : x ∈ (↑u.1 : Set (Fin m)) := hx
  rw [← Finset.range_orderEmbOfFin u.1 u.2] at h
  exact h

def swp (u : Sub m i) (a b : Fin m) (hb : b ∈ u.1) (ha : a ∉ u.1) : Sub m i :=
  ⟨insert a (u.1.erase b), by
    rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hb, u.2]
    have : 0 < i := u.2 ▸ Finset.card_pos.2 ⟨b, hb⟩
    omega⟩

theorem update_subsetOrderEnum_eq_comp_perm (u : Sub m i) (a b : Fin m) (hb : b ∈ u.1) (ha : a ∉ u.1) (k₀ : Fin i)
    (hk : CauchyBinetCompoundMatrix.subsetOrderEnum u k₀ = b) : ∃ σ : Equiv.Perm (Fin i),
      Function.update (CauchyBinetCompoundMatrix.subsetOrderEnum u) k₀ a = CauchyBinetCompoundMatrix.subsetOrderEnum (swp u a b hb ha) ∘ σ := by
  set f := Function.update (CauchyBinetCompoundMatrix.subsetOrderEnum u) k₀ a
  set J := swp u a b hb ha
  have hf : ∀ k, f k ∈ J.1 := by
    intro k
    by_cases h : k = k₀
    · subst h; simp [f, J, swp]
    · have : f k = CauchyBinetCompoundMatrix.subsetOrderEnum u k := Function.update_of_ne h _ _
      rw [this]
      refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun e => h ?_, Finset.orderEmbOfFin_mem _ _ _⟩)
      exact CauchyBinetCompoundMatrix.subsetOrderEnum_injective u (e.trans hk.symm)
  have f0 : f k₀ = a := Function.update_self _ _ _
  have f1 : ∀ k, k ≠ k₀ → f k = CauchyBinetCompoundMatrix.subsetOrderEnum u k := fun k h => Function.update_of_ne h _ _
  have hinj : Function.Injective f := by
    intro k k' e
    by_cases h : k = k₀ <;> by_cases h' : k' = k₀
    · rw [h, h']
    · rw [h, f0, f1 k' h'] at e
      exact absurd (e ▸ Finset.orderEmbOfFin_mem u.1 u.2 k') ha
    · rw [h', f0, f1 k h] at e
      exact absurd (e ▸ Finset.orderEmbOfFin_mem u.1 u.2 k) ha
    · rw [f1 k h, f1 k' h'] at e
      exact CauchyBinetCompoundMatrix.subsetOrderEnum_injective u e
  let g : Fin i → Fin i := fun k => (J.1.orderIsoOfFin J.2).symm ⟨f k, hf k⟩
  have hg : ∀ k, CauchyBinetCompoundMatrix.subsetOrderEnum J (g k) = f k := by
    intro k
    rw [CauchyBinetCompoundMatrix.subsetOrderEnum, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have ginj : Function.Injective g := fun k k' e => hinj (by rw [← hg k, ← hg k', e])
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 ginj), ?_⟩
  funext k
  exact (hg k).symm

theorem fam_eq (a b : Fin m) (c : R) (u : Sub m i) (k₀ : Fin i) (hk : CauchyBinetCompoundMatrix.subsetOrderEnum u k₀ = b) :
    (fun k => ev R (CauchyBinetCompoundMatrix.subsetOrderEnum u k) + if CauchyBinetCompoundMatrix.subsetOrderEnum u k = b then c • ev R a else 0) =
      Function.update (fun k => ev R (CauchyBinetCompoundMatrix.subsetOrderEnum u k)) k₀ (ev R b + c • ev R a) := by
  funext k
  by_cases h : k = k₀
  · subst h; simp [hk]
  · rw [Function.update_of_ne h, if_neg (fun e => h (CauchyBinetCompoundMatrix.subsetOrderEnum_injective u (e.trans hk.symm))), add_zero]

theorem map_tv' (a b : Fin m) (c : R) (u : Sub m i) (k₀ : Fin i) (hk : CauchyBinetCompoundMatrix.subsetOrderEnum u k₀ = b) :
    exteriorPower.map i (Matrix.toLin' (1 + c • Matrix.single a b (1 : R))) (bx R m i (eqv m i u)) =
      bx R m i (eqv m i u) + c • exteriorPower.ιMulti R i
        (Function.update (fun k => ev R (CauchyBinetCompoundMatrix.subsetOrderEnum u k)) k₀ (ev R a)) := by
  rw [exteriorPower_map_transvection, fam_eq a b c u k₀ hk, AlternatingMap.map_update_add, AlternatingMap.map_update_smul, exteriorPowerBasis_apply]
  congr 2
  rw [← hk]
  exact Function.update_eq_self _ _

theorem compound_transvection_apply (a b : Fin m) (hab : a ≠ b) (u : Sub m i) : ∃ z : ℤ, (z = 1 ∨ z = -1) ∧
    ∀ (R : Type) [CommRing R] (c : R) (s : Sub m i),
      cmp i (1 + c • Matrix.single a b (1 : R)) s u = (if s = u then 1 else 0) +
        (if b ∈ u.1 ∧ a ∉ u.1 ∧ s.1 = insert a (u.1.erase b) then c * z else 0) := by
  by_cases hb : b ∈ u.1
  · obtain ⟨k₀, hk⟩ := exists_subsetOrderEnum_eq u hb
    by_cases ha : a ∈ u.1
    · obtain ⟨k₁, hk1⟩ := exists_subsetOrderEnum_eq u ha
      have hne : k₀ ≠ k₁ := fun e => hab (by rw [← hk1, ← hk, e])
      refine ⟨1, Or.inl rfl, fun R _ c s => ?_⟩
      rw [cmp_repr, map_tv' a b c u k₀ hk, AlternatingMap.map_eq_zero_of_eq _ _ (i := k₀) (j := k₁) ?_ hne,
        smul_zero, add_zero, repr_exteriorPowerBasis,
        if_neg (show ¬ (b ∈ u.1 ∧ a ∉ u.1 ∧ s.1 = insert a (u.1.erase b)) from fun h => h.2.1 ha), add_zero]
      rw [Function.update_self, Function.update_of_ne hne.symm, hk1]
    · obtain ⟨σ, hσ⟩ := update_subsetOrderEnum_eq_comp_perm u a b hb ha k₀ hk
      refine ⟨(Equiv.Perm.sign σ : ℤ), (Int.units_eq_one_or (Equiv.Perm.sign σ)).imp (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl), fun R _ c s => ?_⟩
      have hv : Function.update (fun k => ev R (CauchyBinetCompoundMatrix.subsetOrderEnum u k)) k₀ (ev R a) =
          (fun k => ev R (CauchyBinetCompoundMatrix.subsetOrderEnum (swp u a b hb ha) k)) ∘ σ := by
        funext k
        have := congrFun hσ k
        simp only [Function.comp_apply] at this ⊢
        rw [← this]
        by_cases h : k = k₀
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      rw [cmp_repr, map_tv' a b c u k₀ hk, hv, AlternatingMap.map_perm, Units.smul_def, ← exteriorPowerBasis_apply, map_add,
        map_smul, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        repr_exteriorPowerBasis, repr_exteriorPowerBasis]
      congr 1
      by_cases hs : s = swp u a b hb ha
      · rw [if_pos hs, if_pos ⟨hb, ha, by rw [hs]; rfl⟩, zsmul_eq_mul, smul_eq_mul]
        ring
      · rw [if_neg hs, if_neg (fun h => hs (Subtype.ext h.2.2)), smul_zero, smul_zero]
  · refine ⟨1, Or.inl rfl, fun R _ c s => ?_⟩
    have hv : (fun k => ev R (CauchyBinetCompoundMatrix.subsetOrderEnum u k) + if CauchyBinetCompoundMatrix.subsetOrderEnum u k = b then c • ev R a else 0) =
        fun k => ev R (CauchyBinetCompoundMatrix.subsetOrderEnum u k) := by
      funext k
      rw [if_neg (fun e : CauchyBinetCompoundMatrix.subsetOrderEnum u k = b => hb (by rw [← e]; exact Finset.orderEmbOfFin_mem u.1 u.2 k)), add_zero]
    rw [cmp_repr, exteriorPower_map_transvection, hv, ← exteriorPowerBasis_apply, repr_exteriorPowerBasis,
      if_neg (show ¬ (b ∈ u.1 ∧ a ∉ u.1 ∧ s.1 = insert a (u.1.erase b)) from fun h => hb h.1), add_zero]

end
end TransvectionCompound
end PeriodModule
end
section

open scoped Matrix
open TrivSqZeroExt

namespace PeriodModule
namespace DualNumberCompoundEpsilonPart
noncomputable section
variable {K : Type} [CommRing K] {m i : ℕ}

abbrev il (x : K) : DualNumber K := inl x

def CompoundDerivative (i : ℕ) (X : Matrix (Fin m) (Fin m) K) : Matrix (Sub m i) (Sub m i) K :=
  (cmp i (1 + (DualNumber.eps : DualNumber K) • X.map il)).map snd

theorem split {ι : Type} (M : Matrix ι ι (DualNumber K)) :
    M = (M.map fst).map il + (DualNumber.eps : DualNumber K) • (M.map snd).map il := by
  ext a b
  · simp
  · simp

theorem eps_mul {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι (DualNumber K)) :
    (1 + (DualNumber.eps : DualNumber K) • A) * (1 + (DualNumber.eps : DualNumber K) • B) =
      1 + (DualNumber.eps : DualNumber K) • (A + B) := by
  have key : ∀ (R : Type) [CommRing R] (e : R) (_ : e * e = 0) (A B : Matrix ι ι R),
      (1 + e • A) * (1 + e • B) = 1 + e • (A + B) := by
    intro R _ e he A B
    have : (e • A) * (e • B) = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, zero_smul]
    rw [add_mul, mul_add, mul_add, this]
    simp only [one_mul, mul_one, add_zero, smul_add]
    abel
  exact key (DualNumber K) DualNumber.eps DualNumber.eps_mul_eps A B

theorem fst_cmp (X : Matrix (Fin m) (Fin m) K) :
    (cmp i (1 + (DualNumber.eps : DualNumber K) • X.map il)).map fst = 1 := by
  have h := CompoundMinorVanishing.cmp_map (i := i) (fstHom K K K).toRingHom (1 + (DualNumber.eps : DualNumber K) • X.map il)
  have e : (1 + (DualNumber.eps : DualNumber K) • X.map il).map (fstHom K K K).toRingHom = 1 := by
    ext a b
    simp [Matrix.one_apply]
    split_ifs <;> simp
  rw [e, CompoundMinorVanishing.cmp_one] at h
  exact h.symm

theorem cmp_eq (X : Matrix (Fin m) (Fin m) K) :
    cmp i (1 + (DualNumber.eps : DualNumber K) • X.map il) = 1 + (DualNumber.eps : DualNumber K) • (CompoundDerivative i X).map il := by
  conv_lhs => rw [split (cmp i (1 + (DualNumber.eps : DualNumber K) • X.map il)), fst_cmp]
  rw [Matrix.map_one _ (by simp) (by simp)]
  rfl

theorem compoundDerivative_add (X Y : Matrix (Fin m) (Fin m) K) : CompoundDerivative i (X + Y) = CompoundDerivative i X + CompoundDerivative i Y := by
  have h1 : (1 + (DualNumber.eps : DualNumber K) • (X + Y).map il) =
      (1 + (DualNumber.eps : DualNumber K) • X.map il) * (1 + (DualNumber.eps : DualNumber K) • Y.map il) := by
    rw [eps_mul, Matrix.map_add _ (by simp)]
  rw [CompoundDerivative, h1, CauchyBinetCompoundMatrix.cmp_mul, cmp_eq X, cmp_eq Y, eps_mul]
  ext a b
  simp [Matrix.one_apply]
  split_ifs <;> simp

theorem compoundDerivative_zero : CompoundDerivative i (0 : Matrix (Fin m) (Fin m) K) = 0 := by
  have h := compoundDerivative_add (i := i) (0 : Matrix (Fin m) (Fin m) K) 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

def DvH (i : ℕ) : Matrix (Fin m) (Fin m) K →+ Matrix (Sub m i) (Sub m i) K := AddMonoidHom.mk' (CompoundDerivative i) compoundDerivative_add

theorem Dv_smul_single_of_ne (a b : Fin m) (hab : a ≠ b) (c : K) (s u : Sub m i) :
    CompoundDerivative i (c • Matrix.single a b 1) s u = if b ∈ u.1 ∧ a ∉ u.1 ∧ s.1 = insert a (u.1.erase b) then
      c * ((TransvectionCompound.compound_transvection_apply a b hab u).choose : K) else 0 := by
  have e : 1 + (DualNumber.eps : DualNumber K) • (c • Matrix.single a b (1 : K)).map il =
      1 + ((DualNumber.eps : DualNumber K) * il c) • Matrix.single a b (1 : DualNumber K) := by
    congr 1
    ext x y
    · simp [Matrix.single_apply]
      split_ifs <;> simp
    · simp [Matrix.single_apply]
      split_ifs <;> simp
  rw [CompoundDerivative, Matrix.map_apply, e, (TransvectionCompound.compound_transvection_apply a b hab u).choose_spec.2 (DualNumber K) _ s]
  split_ifs with h1 h2 h2 <;> simp [il]

theorem Dv_smul_single_diag (a : Fin m) (c : K) (s u : Sub m i) :
    CompoundDerivative i (c • Matrix.single a a 1) s u = if s = u ∧ a ∈ u.1 then c else 0 := by
  have e : 1 + (DualNumber.eps : DualNumber K) • (c • Matrix.single a a (1 : K)).map il =
      Matrix.diagonal fun l => if l = a then 1 + (DualNumber.eps : DualNumber K) * il c else 1 := by
    ext x y
    all_goals by_cases hxy : x = y
    all_goals by_cases hxa : x = a
    all_goals by_cases hya : y = a
    all_goals simp [Matrix.single_apply, Matrix.one_apply, Matrix.diagonal_apply, hxy, hxa, hya, il, eq_comm (a := a)]
  rw [CompoundDerivative, Matrix.map_apply, e, CompoundMinorVanishing.cmp_diag, Matrix.diagonal_apply]
  by_cases hs : s = u
  · subst hs
    rw [if_pos rfl, Finset.prod_ite_eq' s.1 a (fun _ => 1 + (DualNumber.eps : DualNumber K) * il c)]
    split_ifs <;> simp_all [il]
  · rw [if_neg hs, if_neg (fun h => hs h.1)]
    rfl

def tc (a b : Fin m) (s u : Sub m i) : ℤ :=
  if h : a = b then (if s = u ∧ a ∈ u.1 then 1 else 0)
  else if b ∈ u.1 ∧ a ∉ u.1 ∧ s.1 = insert a (u.1.erase b) then (TransvectionCompound.compound_transvection_apply a b h u).choose else 0

theorem Dv_apply_eq_sum_tc (X : Matrix (Fin m) (Fin m) K) (s u : Sub m i) :
    CompoundDerivative i X s u = ∑ a, ∑ b, X a b * (tc a b s u : K) := by
  have hX : X = ∑ a, ∑ b, X a b • Matrix.single a b 1 := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp [Matrix.smul_single]
  have h1 : CompoundDerivative i X = ∑ a, ∑ b, CompoundDerivative i (X a b • Matrix.single a b 1) := by
    conv_lhs => rw [hX]
    change DvH i _ = _
    simp only [map_sum]
    rfl
  rw [h1, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    rw [Dv_smul_single_diag, tc, dif_pos rfl]
    split_ifs <;> simp
  · rw [Dv_smul_single_of_ne a b hab, tc, dif_neg hab]
    split_ifs <;> simp

theorem cases_of_tc_ne_zero (a b : Fin m) (s u : Sub m i) (h : tc a b s u ≠ 0) :
    (a = b ∧ s = u ∧ a ∈ u.1) ∨ (a ≠ b ∧ b ∈ u.1 ∧ a ∉ u.1 ∧ s.1 = insert a (u.1.erase b)) := by
  unfold tc at h
  split_ifs at h with h1 h2 h3
  · exact Or.inl ⟨h1, h2⟩
  · exact absurd rfl h
  · exact Or.inr ⟨h1, h3⟩
  · exact absurd rfl h

theorem tc_eq_one_or_neg_one (a b : Fin m) (s u : Sub m i) (hab : a ≠ b) (hb : b ∈ u.1) (ha : a ∉ u.1)
    (hs : s.1 = insert a (u.1.erase b)) : tc a b s u = 1 ∨ tc a b s u = -1 := by
  rw [tc, dif_neg hab, if_pos ⟨hb, ha, hs⟩]
  exact (TransvectionCompound.compound_transvection_apply a b hab u).choose_spec.1

end
end DualNumberCompoundEpsilonPart
end PeriodModule
end
section

open scoped Matrix

namespace PeriodModule
namespace CoboundaryLowerPart
noncomputable section
variable {G K : Type} [CommRing K] {m : ℕ}

def Cob (act : G → K →+* K) (U : Set G) : AddSubgroup (G → K) where
  carrier := {f | ∃ y, ∀ h ∈ U, f h = act h y - y}
  zero_mem' := ⟨0, fun h _ => by simp⟩
  add_mem' := by
    rintro f g ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨y + z, fun h hh => by rw [Pi.add_apply, hy h hh, hz h hh, map_add]; ring⟩
  neg_mem' := by
    rintro f ⟨y, hy⟩
    exact ⟨-y, fun h hh => by rw [Pi.neg_apply, hy h hh, map_neg]; ring⟩

variable {act : G → K →+* K} {U : Set G}

theorem mul_mem {f : G → K} (l : K) (hl : ∀ h ∈ U, act h l = l) (hf : f ∈ Cob act U) :
    (fun h => f h * l) ∈ Cob act U := by
  obtain ⟨y, hy⟩ := hf
  exact ⟨y * l, fun h hh => by simp only; rw [hy h hh, map_mul, hl h hh]; ring⟩

theorem of_mul {f : G → K} (l : K) (hl : ∀ h ∈ U, act h l = l) (h0 : IsUnit l)
    (hf : (fun h => f h * l) ∈ Cob act U) : f ∈ Cob act U := by
  set l' : K := ((h0.unit⁻¹ : Kˣ) : K)
  have e1 : l * l' = 1 := by simp [l']
  have hl' : ∀ h ∈ U, act h l' = l' := fun h hh => by
    have := congrArg (act h) e1
    rw [map_mul, map_one, hl h hh] at this
    calc act h l' = act h l' * (l * l') := by rw [e1, mul_one]
      _ = (l * act h l') * l' := by ring
      _ = l' := by rw [this, one_mul]
  have := mul_mem l' hl' hf
  simp only [mul_assoc, e1, mul_one] at this
  exact this

theorem sum_mem_coboundaries {ι : Type} (s : Finset ι) (f : ι → G → K) (hf : ∀ x ∈ s, f x ∈ Cob act U) :
    (fun h => ∑ x ∈ s, f x h) ∈ Cob act U := by
  have : (fun h => ∑ x ∈ s, f x h) = ∑ x ∈ s, f x := by
    funext h; rw [Finset.sum_apply]
  rw [this]
  exact AddSubgroup.sum_mem _ hf

def top (i : ℕ) (hi : i ≤ m) : Sub m i :=
  ⟨(Finset.univ : Finset (Fin i)).map (Fin.castLEEmb hi), by simp⟩

theorem mem_top (i : ℕ) (hi : i ≤ m) (l : Fin m) : l ∈ (top i hi).1 ↔ l.val < i := by
  simp only [top, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨k, rfl⟩; exact k.2
  · intro h; exact ⟨⟨l.val, h⟩, rfl⟩

theorem compoundDerivative_mulVec_eq_sum {i : ℕ} (X : Matrix (Fin m) (Fin m) K) (α : Sub m i → K) (J : Sub m i) :
    (DualNumberCompoundEpsilonPart.CompoundDerivative i X *ᵥ α) J =
      ∑ x : Sub m i × Fin m × Fin m, X x.2.1 x.2.2 * ((DualNumberCompoundEpsilonPart.tc x.2.1 x.2.2 J x.1 : K) * α x.1) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [DualNumberCompoundEpsilonPart.Dv_apply_eq_sum_tc, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem key {i : ℕ} (c : G → Matrix (Fin m) (Fin m) K) (α : Sub m i → K) (hα : ∀ s, ∀ h ∈ U, act h (α s) = α s)
    (J : Sub m i) (S : Finset (Sub m i × Fin m × Fin m))
    (hS : ∀ x ∉ S, DualNumberCompoundEpsilonPart.tc x.2.1 x.2.2 J x.1 ≠ 0 → (fun h => c h x.2.1 x.2.2) ∈ Cob act U) :
    (fun h => (DualNumberCompoundEpsilonPart.CompoundDerivative i (c h) *ᵥ α) J -
      ∑ x ∈ S, c h x.2.1 x.2.2 * ((DualNumberCompoundEpsilonPart.tc x.2.1 x.2.2 J x.1 : K) * α x.1)) ∈ Cob act U := by
  have e : ∀ h, (DualNumberCompoundEpsilonPart.CompoundDerivative i (c h) *ᵥ α) J -
      ∑ x ∈ S, c h x.2.1 x.2.2 * ((DualNumberCompoundEpsilonPart.tc x.2.1 x.2.2 J x.1 : K) * α x.1) =
      ∑ x ∈ Sᶜ, c h x.2.1 x.2.2 * ((DualNumberCompoundEpsilonPart.tc x.2.1 x.2.2 J x.1 : K) * α x.1) := by
    intro h
    rw [compoundDerivative_mulVec_eq_sum, ← Finset.sum_add_sum_compl S]
    ring
  simp_rw [e]
  refine sum_mem_coboundaries _ _ fun x hx => ?_
  by_cases h0 : DualNumberCompoundEpsilonPart.tc x.2.1 x.2.2 J x.1 = 0
  · simp only [h0, Int.cast_zero, zero_mul, mul_zero]
    exact (Cob act U).zero_mem
  · exact mul_mem _ (fun h hh => by rw [map_mul, map_intCast, hα _ h hh]) (hS x (Finset.mem_compl.1 hx) h0)

theorem recover (I : Finset (Fin m)) (a b : Fin m) (ha : a ∉ I) (hb : b ∈ I) :
    insert b ((insert a (I.erase b)).erase a) = I := by
  rw [Finset.erase_insert (fun h => ha (Finset.mem_of_mem_erase h)), Finset.insert_erase hb]

section core
variable (c : G → Matrix (Fin m) (Fin m) K) (α : (i : ℕ) → Sub m i → K) (u : ℕ → G → K)
  (hα : ∀ i s, ∀ h ∈ U, act h (α i s) = α i s)
  (hα0 : ∀ i (hi : i ≤ m), 1 ≤ i → IsUnit (α i (top i hi)))
  (hu : ∀ i, u i ∈ Cob act U)
  (hup : ∀ a b : Fin m, a < b → (fun h => c h a b) ∈ Cob act U)
  (hP : ∀ i, 1 ≤ i → i ≤ m → ∀ J : Sub m i,
    (fun h => (DualNumberCompoundEpsilonPart.CompoundDerivative i (c h) *ᵥ α i) J - u i h * α i J) ∈ Cob act U)
include hα hu hP

theorem arith {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ m) (J : Sub m i) (F : G → K)
    (hF : (fun h => (DualNumberCompoundEpsilonPart.CompoundDerivative i (c h) *ᵥ α i) J - F h) ∈ Cob act U) : F ∈ Cob act U := by
  have h2 := mul_mem (α i J) (hα i J) (hu i)
  have h3 := (Cob act U).sub_mem ((Cob act U).add_mem (hP i h1 hi J) h2) hF
  convert h3 using 1
  funext h
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

include hα0 hup in
theorem diag_sum (i : ℕ) (hi : i ≤ m) :
    (fun h => ∑ l : Fin m, if l.val < i then c h l l else 0) ∈ Cob act U := by
  rcases Nat.eq_zero_or_pos i with h0 | h1
  · subst h0
    simp only [Nat.not_lt_zero, if_false, Finset.sum_const_zero]
    exact (Cob act U).zero_mem
  set T := top i hi
  let S : Finset (Sub m i × Fin m × Fin m) :=
    (Finset.univ.filter (fun l : Fin m => l.val < i)).map ⟨fun l => (T, l, l), by intro a b e; simpa using e⟩
  have hS : ∀ x ∉ S, DualNumberCompoundEpsilonPart.tc x.2.1 x.2.2 T x.1 ≠ 0 → (fun h => c h x.2.1 x.2.2) ∈ Cob act U := by
    rintro ⟨I, a, b⟩ hx h0
    rcases DualNumberCompoundEpsilonPart.cases_of_tc_ne_zero a b T I h0 with ⟨rfl, hTI, ha⟩ | ⟨hab, hb, ha, hT⟩
    · refine absurd ?_ hx
      subst hTI
      exact Finset.mem_map.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_top i hi a).1 ha⟩, rfl⟩
    · have haT : a ∈ T.1 := by rw [hT]; exact Finset.mem_insert_self _ _
      have hbT : b ∉ T.1 := by
        rw [hT]
        intro hm
        rcases Finset.mem_insert.1 hm with e | e
        · exact hab e.symm
        · exact (Finset.notMem_erase b I.1) e
      have hbi : ¬ b.val < i := fun e => hbT ((mem_top i hi b).2 e)
      have hai := (mem_top i hi a).1 haT
      exact hup a b (Fin.lt_def.2 (by omega))
  have hk := key c (α i) (hα i) T S hS
  have e : ∀ h, ∑ x ∈ S, c h x.2.1 x.2.2 * ((DualNumberCompoundEpsilonPart.tc x.2.1 x.2.2 T x.1 : K) * α i x.1) =
      (∑ l : Fin m, if l.val < i then c h l l else 0) * α i T := by
    intro h
    rw [Finset.sum_map, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · show c h l l * ((DualNumberCompoundEpsilonPart.tc l l T T : K) * α i T) = c h l l * α i T
      rw [DualNumberCompoundEpsilonPart.tc, dif_pos rfl, if_pos ⟨rfl, (mem_top i hi l).2 hl⟩]
      simp
    · simp
  simp_rw [e] at hk
  exact of_mul _ (hα i T) (hα0 i hi h1) (arith c α u hα hu hP h1 hi T _ hk)

include hα0 hup in
theorem diag (l : Fin m) : (fun h => c h l l) ∈ Cob act U := by
  have h1 := diag_sum c α u hα hα0 hu hup hP (l.val + 1) l.2
  have h2 := diag_sum c α u hα hα0 hu hup hP l.val l.2.le
  convert (Cob act U).sub_mem h1 h2 using 1
  funext h
  simp only [Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  have e : c h l l = ∑ k : Fin m, if k = l then c h k k else 0 := by simp
  rw [e]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = l
  · subst hk; simp
  · have : k.val ≠ l.val := fun e => hk (Fin.ext e)
    by_cases hlt : k.val < l.val
    · simp [hk, hlt, Nat.lt_succ_of_lt hlt]
    · have : ¬ k.val < l.val + 1 := by omega
      simp [hk, hlt, this]

include hα0 hup in
theorem lower (d : ℕ) : ∀ a b : Fin m, a.val = b.val + d + 1 → (fun h => c h a b) ∈ Cob act U := by
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro B A hBA
  have hi : A.val + 1 ≤ m := by have := B.2; omega
  set I₀ := top (A.val + 1) hi
  have hA : A ∈ I₀.1 := (mem_top _ hi A).2 (Nat.lt_succ_self _)
  have hB : B ∉ I₀.1 := fun h => by have := (mem_top _ hi B).1 h; omega
  set J := TransvectionCompound.swp I₀ B A hA hB
  have hJ : J.1 = insert B (I₀.1.erase A) := rfl
  have hS : ∀ x ∉ ({(I₀, B, A)} : Finset _), DualNumberCompoundEpsilonPart.tc x.2.1 x.2.2 J x.1 ≠ 0 →
      (fun h => c h x.2.1 x.2.2) ∈ Cob act U := by
    rintro ⟨I, a, b⟩ hx h0
    rcases DualNumberCompoundEpsilonPart.cases_of_tc_ne_zero a b J I h0 with ⟨rfl, -, -⟩ | ⟨hab, hb, ha, hJI⟩
    · exact diag c α u hα hα0 hu hup hP a
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact hup a b hlt
    · exact absurd heq hab
    have haJ : a ∈ J.1 := by rw [hJI]; exact Finset.mem_insert_self _ _
    have hbJ : b ∉ J.1 := by
      rw [hJI]
      intro hm
      rcases Finset.mem_insert.1 hm with e | e
      · exact hab e.symm
      · exact (Finset.notMem_erase b I.1) e
    have hgt' := Fin.lt_def.1 hgt
    by_cases haB : a = B
    · subst haB
      by_cases hbA : b = A
      · subst hbA
        refine absurd (Finset.mem_singleton.2 ?_) hx
        have e1 : I.1 = I₀.1 := by
          rw [← recover I.1 a b ha hb, ← hJI, ← recover I₀.1 a b hB hA, ← hJ]
        rw [Subtype.ext e1]
      · have hbI : b ∉ I₀.1 := fun hm => hbJ (by rw [hJ]; exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hbA, hm⟩))
        have hb' : A.val < b.val := by
          by_contra hc
          exact hbI ((mem_top _ hi b).2 (by omega))
        exact IH (a.val - b.val - 1) (by omega) a b (by omega)
    · have ha' : a ∈ I₀.1.erase A := by
        rw [hJ] at haJ
        rcases Finset.mem_insert.1 haJ with e | e
        · exact absurd e haB
        · exact e
      have ha2 := (mem_top _ hi a).1 (Finset.mem_of_mem_erase ha')
      have haA : a ≠ A := Finset.ne_of_mem_erase ha'
      have haA' : a.val ≠ A.val := fun e => haA (Fin.ext e)
      refine absurd ?_ hbJ
      rw [hJ]
      refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun e => ?_, (mem_top _ hi b).2 (by omega)⟩)
      subst e
      omega
  have hk := key c (α _) (hα _) J _ hS
  simp only [Finset.sum_singleton] at hk
  have hk' := arith c α u hα hu hP (Nat.succ_pos _) hi J _ hk
  have hne : IsUnit (((DualNumberCompoundEpsilonPart.tc B A J I₀ : ℤ) : K) * α _ I₀) := by
    refine IsUnit.mul ?_ (hα0 _ hi (Nat.succ_pos _))
    have hBA' : B ≠ A := fun e => by subst e; omega
    rcases DualNumberCompoundEpsilonPart.tc_eq_one_or_neg_one B A J I₀ hBA' hA hB hJ with e | e <;> rw [e] <;> simp
  exact of_mul _ (fun h hh => by rw [map_mul, map_intCast, hα _ _ h hh]) hne hk'

include hα0 hup in
theorem core (a b : Fin m) : (fun h => c h a b) ∈ Cob act U := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact hup a b hlt
  · exact diag c α u hα hα0 hu hup hP a
  · have := Fin.lt_def.1 hgt
    exact lower c α u hα hα0 hu hup hP (a.val - b.val - 1) a b (by omega)

end core
end
end CoboundaryLowerPart
end PeriodModule
end
section

open scoped Matrix
open TrivSqZeroExt

namespace PeriodModule
namespace DeRhamOfCoboundary
noncomputable section
variable {G K : Type} [CommRing K] {m i : ℕ}

theorem cmp_inv (d : Matrix (Fin m) (Fin m) K) (hd : IsUnit d.det) : (cmp i d)⁻¹ = cmp i d⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← CauchyBinetCompoundMatrix.cmp_mul, Matrix.mul_nonsing_inv _ hd, CompoundMinorVanishing.cmp_one])

theorem cmp_unit (d : Matrix (Fin m) (Fin m) K) (hd : IsUnit d.det) : IsUnit (cmp i d).det := by
  have : cmp i d * cmp i d⁻¹ = 1 := by rw [← CauchyBinetCompoundMatrix.cmp_mul, Matrix.mul_nonsing_inv _ hd, CompoundMinorVanishing.cmp_one]
  exact Matrix.isUnit_det_of_right_inverse this

theorem map_inv {ι : Type} [Fintype ι] [DecidableEq ι] (f : K →+* K) (d : Matrix ι ι K) (hd : IsUnit d.det) :
    d⁻¹.map f = (d.map f)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hd, Matrix.map_one _ f.map_zero f.map_one])).symm

theorem unit_map {ι : Type} [Fintype ι] [DecidableEq ι] (f : K →+* K) (d : Matrix ι ι K) (hd : IsUnit d.det) :
    IsUnit (d.map f).det := by
  have := hd.map f
  rwa [RingHom.map_det] at this

abbrev dualNumberInlHom (K : Type) [CommRing K] : K →+* DualNumber K := inlHom K K

theorem split3 {ι : Type} [Fintype ι] [DecidableEq ι] (A B C : Matrix ι ι K) :
    A.map (dualNumberInlHom K) * (1 + (DualNumber.eps : DualNumber K) • B.map (dualNumberInlHom K)) * C.map (dualNumberInlHom K) =
      (A * C).map (dualNumberInlHom K) + (DualNumber.eps : DualNumber K) • (A * B * C).map (dualNumberInlHom K) := by
  have key : ∀ (R : Type) [CommRing R] (e : R) (f : K →+* R),
      A.map f * (1 + e • B.map f) * C.map f = (A * C).map f + e • (A * B * C).map f := by
    intro R _ e f
    rw [mul_add, mul_one, add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  exact key (DualNumber K) DualNumber.eps (dualNumberInlHom K)

theorem map_snd_inl_add_eps_smul {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι K) :
    (A.map (dualNumberInlHom K) + (DualNumber.eps : DualNumber K) • B.map (dualNumberInlHom K)).map snd = B := by
  ext a b; simp

theorem map_fst_inl_add_eps_smul {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι K) :
    (A.map (dualNumberInlHom K) + (DualNumber.eps : DualNumber K) • B.map (dualNumberInlHom K)).map fst = A := by
  ext a b; simp

theorem compound_mul_one_add_eps_mul_inv (d c q : Matrix (Fin m) (Fin m) K) :
    cmp i ((d * q⁻¹).map (dualNumberInlHom K) + (DualNumber.eps : DualNumber K) • (d * c * q⁻¹).map (dualNumberInlHom K)) =
      (cmp i d * cmp i q⁻¹).map (dualNumberInlHom K) +
        (DualNumber.eps : DualNumber K) • (cmp i d * DualNumberCompoundEpsilonPart.CompoundDerivative i c * cmp i q⁻¹).map (dualNumberInlHom K) := by
  rw [← split3, CauchyBinetCompoundMatrix.cmp_mul, CauchyBinetCompoundMatrix.cmp_mul, CompoundMinorVanishing.cmp_map, CompoundMinorVanishing.cmp_map, ← split3]
  congr 2
  exact DualNumberCompoundEpsilonPart.cmp_eq c

theorem act_vec {ι : Type} [Fintype ι] (f : K →+* K) (A : Matrix ι ι K) (v : ι → K) (r : K) :
    (fun J => f ((r • (A *ᵥ v)) J)) = f r • (A.map f *ᵥ fun J => f (v J)) := by
  funext J
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem inj_vec {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι K) (hP : IsUnit P.det) (v w : ι → K)
    (h : P *ᵥ v = P *ᵥ w) : v = w := by
  have := congrArg (fun x => P⁻¹ *ᵥ x) h
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP] using this

def cc (act : G → K →+* K) (d : Matrix (Fin m) (Fin m) K) (R₁ : G → Matrix (Fin m) (Fin m) K) (h : G) :
    Matrix (Fin m) (Fin m) K := d⁻¹ * R₁ h * d.map (act h)

def al (i : ℕ) (r : K) (d : Matrix (Fin m) (Fin m) K) (X : Sub m i → K) : Sub m i → K :=
  Ring.inverse r • ((cmp i d)⁻¹ *ᵥ X)

theorem eq_smul_compound_mulVec (r : K) (hr : IsUnit r) (d : Matrix (Fin m) (Fin m) K) (hd : IsUnit d.det) (X : Sub m i → K) :
    X = r • (cmp i d *ᵥ al i r d X) := by
  rw [al, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (cmp_unit d hd), Matrix.one_mulVec,
    smul_smul, Ring.mul_inverse_cancel r hr, one_smul]

section
variable (act : G → K →+* K) (U : Set G)

theorem period_eq (d : Matrix (Fin m) (Fin m) K) (hd : IsUnit d.det) (R₀ R₁ : G → Matrix (Fin m) (Fin m) K)
    (hR : ∀ h ∈ U, R₀ h * d.map (act h) = d) (X₀ X₁ : Sub m i → K) (s₀ s₁ : G → K) (r : K) (hr0 : IsUnit r)
    (hr : ∀ h ∈ U, act h r = s₀ h * r)
    (H0 : ∀ h ∈ U, cmp i (R₀ h) *ᵥ (fun J => act h (X₀ J)) = s₀ h • X₀)
    (H1 : ∀ h ∈ U, cmp i (R₀ h) *ᵥ (fun J => act h (X₁ J)) +
      (cmp i ((R₀ h).map (dualNumberInlHom K) + (DualNumber.eps : DualNumber K) • (R₁ h).map (dualNumberInlHom K))).map snd *ᵥ
        (fun J => act h (X₀ J)) = s₀ h • X₁ + s₁ h • X₀) :
    (∀ J, ∀ h ∈ U, act h (al i r d X₀ J) = al i r d X₀ J) ∧
      ∀ J, (fun h => (DualNumberCompoundEpsilonPart.CompoundDerivative i (cc act d R₁ h) *ᵥ al i r d X₀) J - s₁ h * Ring.inverse (s₀ h) * al i r d X₀ J) ∈
        CoboundaryLowerPart.Cob act U := by
  set α := al i r d X₀
  set β := al i r d X₁
  have hP := cmp_unit (i := i) d hd
  have key : ∀ h ∈ U, (fun J => act h (α J)) = α ∧
      (fun J => act h (β J)) + DualNumberCompoundEpsilonPart.CompoundDerivative i (cc act d R₁ h) *ᵥ α = β + (s₁ h * Ring.inverse (s₀ h)) • α := by
    intro h hh
    set q := d.map (act h)
    have hq := unit_map (act h) d hd
    have hr' : IsUnit (act h r) := hr0.map _
    have hs0 : IsUnit (s₀ h) := isUnit_of_mul_isUnit_left (hr h hh ▸ hr')
    have hsr : IsUnit (s₀ h * r) := hs0.mul hr0
    have eR₀ : R₀ h = d * q⁻¹ := by
      rw [← hR h hh, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hq, Matrix.mul_one]
    have eR₁ : R₁ h = d * cc act d R₁ h * q⁻¹ := by
      rw [cc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hq, Matrix.mul_one]
    have hsnd : (cmp i ((R₀ h).map (dualNumberInlHom K) + (DualNumber.eps : DualNumber K) • (R₁ h).map (dualNumberInlHom K))).map snd =
        cmp i d * DualNumberCompoundEpsilonPart.CompoundDerivative i (cc act d R₁ h) * cmp i q⁻¹ := by
      rw [eR₀, eR₁, compound_mul_one_add_eps_mul_inv, map_snd_inl_add_eps_smul]
    have hcq : cmp i q⁻¹ * cmp i q = 1 := by
      rw [← CauchyBinetCompoundMatrix.cmp_mul, Matrix.nonsing_inv_mul _ hq, CompoundMinorVanishing.cmp_one]
    have hσ : ∀ X : Sub m i → K, (fun J => act h (X J)) =
        act h r • (cmp i q *ᵥ fun J => act h (al i r d X J)) := by
      intro X
      conv_lhs => rw [eq_smul_compound_mulVec r hr0 d hd X]
      rw [act_vec]
      congr 2
      exact (CompoundMinorVanishing.cmp_map (act h) d).symm
    have e0 := H0 h hh
    rw [hσ X₀, eR₀, CauchyBinetCompoundMatrix.cmp_mul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, hcq,
      Matrix.mul_one, hr h hh] at e0
    conv_rhs at e0 => rw [eq_smul_compound_mulVec r hr0 d hd X₀]
    rw [smul_smul] at e0
    have hα : (fun J => act h (α J)) = α := by
      refine inj_vec _ hP _ _ ?_
      exact (hsr.smul_left_cancel).1 e0
    refine ⟨hα, ?_⟩
    have e1 := H1 h hh
    rw [hsnd, hσ X₀, hσ X₁, hα, eR₀, CauchyBinetCompoundMatrix.cmp_mul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hcq, Matrix.mul_one, Matrix.mul_assoc,
      Matrix.mul_assoc, hcq, Matrix.mul_one, hr h hh] at e1
    conv_rhs at e1 => rw [eq_smul_compound_mulVec r hr0 d hd X₀, eq_smul_compound_mulVec r hr0 d hd X₁]
    refine inj_vec _ hP _ _ ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [← Matrix.mulVec_mulVec] at e1
    have e1' : (s₀ h * r) • (cmp i d *ᵥ fun J => act h (β J)) +
        (s₀ h * r) • (cmp i d *ᵥ (DualNumberCompoundEpsilonPart.CompoundDerivative i (cc act d R₁ h) *ᵥ α)) =
        (s₀ h * r) • (cmp i d *ᵥ β) + (s₀ h * r * (s₁ h * Ring.inverse (s₀ h))) • (cmp i d *ᵥ α) := by
      rw [e1, smul_smul, smul_smul]
      congr 2
      rw [show s₀ h * r * (s₁ h * Ring.inverse (s₀ h)) = s₁ h * r * (s₀ h * Ring.inverse (s₀ h)) by ring,
        Ring.mul_inverse_cancel _ hs0, mul_one]
    refine (hsr.smul_left_cancel).1 ?_
    simp only [smul_add]
    rw [smul_smul]
    exact e1'
  refine ⟨fun J h hh => congrFun (key h hh).1 J, fun J => ⟨-β J, fun h hh => ?_⟩⟩
  have := congrFun (key h hh).2 J
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [map_neg]
  linear_combination this
end

section
variable [Mul G] (act : G → K →+* K)

theorem cc_mul (d : Matrix (Fin m) (Fin m) K) (hd : IsUnit d.det) (R₀ R₁ : G → Matrix (Fin m) (Fin m) K) (a b : G)
    (hact : ∀ x, act (a * b) x = act a (act b x))
    (h1 : R₁ (a * b) = R₀ a * R₁ b + R₁ a * R₀ b)
    (f0 : (R₀ b).map (act a) = R₀ b) (f1 : (R₁ b).map (act a) = R₁ b)
    (ha : R₀ a * d.map (act a) = d) (hb : R₀ b * d.map (act b) = d) :
    cc act d R₁ (a * b) = cc act d R₁ a + (cc act d R₁ b).map (act a) := by
  have hqa := unit_map (act a) d hd
  have eab : d.map (act (a * b)) = (d.map (act b)).map (act a) := by
    ext x y; simp [hact]
  have hb' : R₀ b * d.map (act (a * b)) = d.map (act a) := by
    rw [eab]
    have := congrArg (fun M => M.map (act a)) hb
    simp only [Matrix.map_mul, f0] at this
    exact this
  have ea : R₀ a = d * (d.map (act a))⁻¹ := by
    calc R₀ a = R₀ a * (d.map (act a) * (d.map (act a))⁻¹) := by rw [Matrix.mul_nonsing_inv _ hqa, Matrix.mul_one]
      _ = d * (d.map (act a))⁻¹ := by rw [← Matrix.mul_assoc, ha]
  have e2 : (cc act d R₁ b).map (act a) = (d.map (act a))⁻¹ * R₁ b * d.map (act (a * b)) := by
    rw [cc, Matrix.map_mul, Matrix.map_mul, map_inv (act a) d hd, f1, eab]
  rw [e2, cc, cc, h1, Matrix.mul_add, Matrix.add_mul, add_comm]
  congr 1
  · simp only [Matrix.mul_assoc]
    rw [hb']
  · rw [ea]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc d⁻¹ d, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]

omit [Mul G] in
theorem eq_coboundary_conj_of_coboundary (d : Matrix (Fin m) (Fin m) K) (hd : IsUnit d.det) (R₀ R₁ : G → Matrix (Fin m) (Fin m) K)
    (Y : Matrix (Fin m) (Fin m) K) (h : G) (hR : R₀ h * d.map (act h) = d)
    (hY : cc act d R₁ h = Y.map (act h) - Y) :
    R₁ h = -(d * Y * d⁻¹) * R₀ h - R₀ h * (-(d * Y * d⁻¹)).map (act h) := by
  have hq := unit_map (act h) d hd
  have e0 : R₀ h = d * (d.map (act h))⁻¹ := by
    calc R₀ h = R₀ h * (d.map (act h) * (d.map (act h))⁻¹) := by rw [Matrix.mul_nonsing_inv _ hq, Matrix.mul_one]
      _ = d * (d.map (act h))⁻¹ := by rw [← Matrix.mul_assoc, hR]
  have e1 : R₁ h = d * cc act d R₁ h * (d.map (act h))⁻¹ := by
    rw [cc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hq, Matrix.mul_one]
  have e3 : (-(d * Y * d⁻¹)).map (act h) = -(d.map (act h) * Y.map (act h) * (d.map (act h))⁻¹) := by
    rw [Matrix.map_neg _ (map_neg _), Matrix.map_mul, Matrix.map_mul, map_inv (act h) d hd]
  rw [e3, e1, hY, e0]
  simp only [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_sub, Matrix.sub_mul]
  have x1 : d * Y * d⁻¹ * (d * (d.map (act h))⁻¹) = d * Y * (d.map (act h))⁻¹ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc d⁻¹, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
  have x2 : d * (d.map (act h))⁻¹ * (d.map (act h) * Y.map (act h) * (d.map (act h))⁻¹) =
      d * Y.map (act h) * (d.map (act h))⁻¹ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (d.map (act h))⁻¹, Matrix.nonsing_inv_mul _ hq, Matrix.one_mul]
  rw [x1, x2]
  abel
end

end
end DeRhamOfCoboundary
end PeriodModule
end

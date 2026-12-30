import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.EigenvalueMultisets
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RefinedPointTransport
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
section

open NumberField CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace RayRelationFrobeniusChoice

variable {L : Fld} [NumberField L] {T : Finset (Pl L)} {e : Pl L → ℕ} {N : Fld}

theorem ray_pair (hR : IsRay T e N) {w w' : Pl L} {φ φ' : G} (hw : w ∉ T ∧ FrAt w φ) (hw' : w' ∉ T ∧ FrAt w' φ')
    (hp : φ' * φ⁻¹ ∈ Gal N) : ∃ γ : Lˣ, IsPrincipalWithDivisor T e 1 (Finsupp.single w' 1 - Finsupp.single w 1) γ := by
  obtain ⟨g, -, hg1, hray⟩ := hR.2.2.2.2 1
  have hg : g = 1 := hg1 (fun v _ => rfl)
  obtain ⟨γ, hγ⟩ := hray 2 ![w', w] ![φ', φ] ![1, -1] (fun i => by fin_cases i <;> simpa using ‹_›)
    (by rw [hg, inv_one, one_mul]; simpa using hp)
  refine ⟨γ, ?_⟩
  have hs : (∑ i : Fin 2, Finsupp.single (![w', w] i) (![(1 : ℤ), -1] i)) = Finsupp.single w' 1 - Finsupp.single w 1 := by
    rw [Fin.sum_univ_two]; simp [sub_eq_add_neg, Finsupp.single_neg]
  rwa [hs] at hγ

theorem choose_in {L E₀ : Fld} [NumberField L] [IsCMField L]
    (hC : ∀ (Z : Finset (Pl L)), ∀ g ∈ Gal L, ∀ M : Fld, FiniteDimensional ℚ M → ∃ w φ, w ∉ Z ∧ cP w ∉ Z ∧ cP w ≠ w ∧
      UnitarySimilitudeShimura.SplitE E₀ w ∧ FrAt w φ ∧ g⁻¹ * φ ∈ Gal M)
    (Z : Finset (Pl L)) {g : G} (hg : g ∈ Gal L) (M N : Fld) [FiniteDimensional ℚ M] [FiniteDimensional ℚ N] :
    ∃ w φ h, w ∉ Z ∧ cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧ FrAt w φ ∧ h ∈ Gal L ∧ h ∈ Gal M ∧ h ∈ Gal N ∧ φ = g * h := by
  obtain ⟨w, φ, hZ, -, hc, hs, hF, hG⟩ := hC Z g hg (M ⊔ N) inferInstance
  have hφ : φ ∈ Gal L := by obtain ⟨P, -, hP⟩ := hF; exact hP.1
  refine ⟨w, φ, g⁻¹ * φ, hZ, hc, hs, hF, mul_mem (inv_mem hg) hφ, EigenvalueMultisetRestriction.gal_anti le_sup_left hG,
    EigenvalueMultisetRestriction.gal_anti le_sup_right hG, by group⟩

end RayRelationFrobeniusChoice
end Classicality
end
end
section

open NumberField CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TwistCharacterCondition

theorem hom_three {M : Type} [Group M] {H : Subgroup G} {r : G → M} (hr : IsHom H r) {g x h : G}
    (hg : g ∈ H) (hx : x ∈ H) (hh : h ∈ H) (e : ℕ) :
    r (g * x ^ e * h)⁻¹ = r h⁻¹ * (r x⁻¹) ^ e * r g⁻¹ := by
  have key : (g * x ^ e * h)⁻¹ = ((⟨h, hh⟩ : H)⁻¹ * ((⟨x, hx⟩ : H)⁻¹) ^ e * (⟨g, hg⟩ : H)⁻¹ : H) := by simp [mul_assoc]
  have hf : ∀ y : H, r y = EigenvalueMultisetRestriction.resHom H r hr y := fun _ => rfl
  rw [key, hf, map_mul, map_mul, map_pow]
  rfl

theorem hom_one {M : Type} [Group M] {H : Subgroup G} {r : G → M} (hr : IsHom H r) : r 1 = 1 := by
  have h := hr 1 H.one_mem 1 H.one_mem
  rw [mul_one] at h
  exact mul_eq_left.1 h.symm

theorem hom_inv {M : Type} [Group M] {H : Subgroup G} {r : G → M} (hr : IsHom H r) {x : G} (hx : x ∈ H) :
    r x⁻¹ = (r x)⁻¹ := by
  have h := hr x hx x⁻¹ (H.inv_mem hx)
  rw [mul_inv_cancel, hom_one hr] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

section alg
variable {K : Type} [NormedField K] [IsUltrametricDist K]
theorem add_lt {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
theorem mul_lt {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hy
end alg

variable {l : ℕ} [Fact l.Prime]

theorem norm_l_lt : ‖(l : Ql l)‖ < 1 := by
  have : (l : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

theorem norm_nat_le_iff (n k : ℕ) : ‖(n : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ k ↔ l ^ k ∣ n := by
  have h1 : (n : Ql l) = algebraMap ℚ_[l] (Ql l) ((n : ℤ) : ℚ_[l]) := by simp
  have h2 : (l : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [h1, h2, PadicAlgCl.norm_extends, PadicAlgCl.norm_extends, Padic.norm_p]
  have := Padic.norm_int_le_pow_iff_dvd (p := l) (n : ℤ) k
  rw [show ((l : ℝ)⁻¹) ^ k = (l : ℝ) ^ (-(k : ℤ)) by rw [zpow_neg, zpow_natCast, inv_pow], this]
  exact_mod_cast Int.natCast_dvd_natCast

theorem res_mul {m : ℕ} (P Q : Matrix (Fin m) (Fin m) (Ol l))
    (hP : ∀ a b, ‖((P a b : Ol l) : Ql l) - (1 : Matrix (Fin m) (Fin m) (Ql l)) a b‖ < 1) (a b : Fin m) :
    ‖(((P * Q) a b : Ol l) : Ql l) - ((Q a b : Ol l) : Ql l)‖ < 1 := by
  have h1 : P.map (IsLocalRing.residue (Ol l)) = 1 := by
    ext i j
    rw [Matrix.map_apply]
    have : (IsLocalRing.residue (Ol l)) (P i j) = (IsLocalRing.residue (Ol l)) ((1 : Matrix (Fin m) (Fin m) (Ol l)) i j) := by
      rw [TameTaylorWilesSystems.ReducedTraces.res_eq_iff]
      convert hP i j using 2
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have h2 : (P * Q).map (IsLocalRing.residue (Ol l)) = Q.map (IsLocalRing.residue (Ol l)) := by
    rw [Matrix.map_mul, h1, one_mul]
  rw [← TameTaylorWilesSystems.ReducedTraces.res_eq_iff]
  exact congrFun (congrFun h2 a) b

theorem w_cond {a b : Ql l} {N N' j : ℕ} (hb : ‖b‖ ≤ 1) (ha : ‖a‖ ≤ 1) (hN : (N : Ql l) = a) (hN' : (N' : Ql l) = b)
    (h1 : 1 ≤ N) (h1' : 1 ≤ N') (hab : ‖a - b‖ ≤ ‖(l : Ql l)‖ ^ j) (hW : ¬ l ^ j ∣ N ^ 2 - 1) : ¬ l ^ j ∣ N' ^ 2 - 1 := by
  intro hd
  apply hW
  rw [← norm_nat_le_iff] at hd ⊢
  have c1 : ((N ^ 2 - 1 : ℕ) : Ql l) = a ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ h1), Nat.cast_pow, hN, Nat.cast_one]
  have c2 : ((N' ^ 2 - 1 : ℕ) : Ql l) = b ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ h1'), Nat.cast_pow, hN', Nat.cast_one]
  rw [c2] at hd
  rw [c1]
  have e : a ^ 2 - 1 = (b ^ 2 - 1) + (a - b) * (a + b) := by ring
  rw [e]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hd ?_)
  rw [norm_mul]
  have hs : ‖a + b‖ ≤ 1 := le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ha hb)
  calc ‖a - b‖ * ‖a + b‖ ≤ ‖(l : Ql l)‖ ^ j * 1 := mul_le_mul hab hs (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

end TwistCharacterCondition
end Classicality
end
end
section

open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UnitNormEstimates
variable {l : ℕ} [Fact l.Prime]

theorem nat_le_one (k : ℕ) : ‖(k : Ql l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (Ql l) k

theorem sub_le {a b : Ql l} {ε : ℝ} (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) : ‖a - b‖ ≤ ε := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rw [norm_neg]; exact hb))

theorem add_le {a b : Ql l} {ε : ℝ} (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) : ‖a + b‖ ≤ ε :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

theorem sq_of_mul {ε : ℝ} {a b : Ql l} (hb : ‖b‖ ≤ 1) (ha : ‖a ^ 2 - 1‖ ≤ ε) (hab : ‖(a * b) ^ 2 - 1‖ ≤ ε) :
    ‖b ^ 2 - 1‖ ≤ ε := by
  have e : b ^ 2 - 1 = ((a * b) ^ 2 - 1) - b ^ 2 * (a ^ 2 - 1) := by ring
  rw [e]
  refine sub_le hab ?_
  rw [norm_mul, norm_pow]
  have h0 : 0 ≤ ‖a ^ 2 - 1‖ := norm_nonneg _
  have h1 : ‖b‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
  nlinarith

theorem sq_of_near {ε : ℝ} {t : Ql l} (hε : ε ≤ 1) (ht : ‖t - 1‖ ≤ ε) : ‖t ^ 2 - 1‖ ≤ ε := by
  have e : t ^ 2 - 1 = (t - 1) * ((t - 1) + 2) := by ring
  have h2 : ‖(t - 1) + 2‖ ≤ 1 := add_le (ht.trans hε) (by exact_mod_cast nat_le_one (l := l) 2)
  rw [e, norm_mul]
  have := norm_nonneg (t - 1)
  nlinarith [norm_nonneg ((t - 1) + 2)]

theorem not_sq_mul {ε : ℝ} {s t : Ql l} (hε : ε ≤ 1) (hs : ‖s‖ ≤ 1) (ht : ‖t - 1‖ ≤ ε) (hns : ε < ‖s ^ 2 - 1‖) :
    ε < ‖(s * t) ^ 2 - 1‖ := by
  by_contra h
  rw [not_lt] at h
  have := sq_of_mul (a := t) (b := s) hs (sq_of_near hε ht) (by rw [mul_comm]; exact h)
  linarith

theorem not_sq_inv {ε : ℝ} {x : Ql l} (hε : 0 ≤ ε) (hx : ‖x‖ ≤ 1) (hx0 : x ≠ 0) (hns : ε < ‖x ^ 2 - 1‖) :
    ε < ‖x⁻¹ ^ 2 - 1‖ := by
  by_contra h
  rw [not_lt] at h
  have := sq_of_mul (a := x⁻¹) (b := x) hx h (by rw [inv_mul_cancel₀ hx0]; simpa using hε)
  linarith

theorem three {ε : ℝ} {c s : Ql l} (hc : ‖c‖ ≤ 1) (hs : ‖s‖ ≤ 1) (h4 : ε < ‖s ^ 4 - 1‖) :
    (ε < ‖s ^ 2 - 1‖ ∧ ε < ‖(c * s) ^ 2 - 1‖) ∨ (ε < ‖(s ^ 2) ^ 2 - 1‖ ∧ ε < ‖(c * s ^ 2) ^ 2 - 1‖) := by
  have hs2 : ε < ‖s ^ 2 - 1‖ := by
    by_contra h
    rw [not_lt] at h
    have e : s ^ 4 - 1 = (s ^ 2 - 1) * ((s ^ 2 - 1) + 2) := by ring
    have hsq : ‖s ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hs
    have h2 : ‖(s ^ 2 - 1) + 2‖ ≤ 1 := add_le (sub_le hsq (by simp)) (by exact_mod_cast nat_le_one (l := l) 2)
    rw [e, norm_mul] at h4
    nlinarith [norm_nonneg (s ^ 2 - 1), norm_nonneg ((s ^ 2 - 1) + 2)]
  by_cases h1 : ε < ‖(c * s) ^ 2 - 1‖
  · exact Or.inl ⟨hs2, h1⟩
  · refine Or.inr ⟨by rw [← pow_mul]; exact h4, ?_⟩
    by_contra h
    rw [not_lt] at h h1
    have := sq_of_mul (a := c * s) (b := s) hs h1 (by rw [mul_assoc, ← sq]; exact h)
    linarith

theorem pow_near {δ : ℝ} {u : Ql l} (hu : ‖u‖ ≤ 1) (h : ‖u - 1‖ ≤ δ) (k : ℕ) : ‖u ^ k - 1‖ ≤ δ := by
  induction k with
  | zero => simpa using (norm_nonneg _).trans h
  | succ k ih =>
    have e : u ^ (k + 1) - 1 = u * (u ^ k - 1) + (u - 1) := by ring
    rw [e]
    refine add_le ?_ h
    rw [norm_mul]
    nlinarith [norm_nonneg u, norm_nonneg (u ^ k - 1)]

theorem unit_norm (x : (Ol l)ˣ) : ‖(((x : (Ol l)ˣ) : Ol l) : Ql l)‖ = 1 := by
  have h1 : ‖(((x : (Ol l)ˣ) : Ol l) : Ql l)‖ ≤ 1 := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (x : Ol l).2
  have h2 : ‖((((x⁻¹ : (Ol l)ˣ)) : Ol l) : Ql l)‖ ≤ 1 := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 ((x⁻¹ : (Ol l)ˣ) : Ol l).2
  have e : (((x : (Ol l)ˣ) : Ol l) : Ql l) * ((((x⁻¹ : (Ol l)ˣ)) : Ol l) : Ql l) = 1 := by
    norm_cast
    simp
  have := congrArg norm e
  rw [norm_mul, norm_one] at this
  nlinarith [norm_nonneg (((x : (Ol l)ˣ) : Ol l) : Ql l), norm_nonneg ((((x⁻¹ : (Ol l)ˣ)) : Ol l) : Ql l)]

end UnitNormEstimates
end Classicality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
open SphericalHeckeProperties in
theorem iwahoriHeckeIdentity_of_spherical_properties (hR : EichlerShimuraIwahori.IwahoriHeckeStatements.IwahoriHeckeKernelRelations) (hT : EichlerShimuraIwahori.IwahoriHeckeStatements.IwahoriHeckeIntertwinerRelations) (hC : SymmetricFunctionsCentralModIdeal) (hS : SphericalHeckeActsBySatake) (hD : TwistedDiscriminantPowMemSphericalIdeal) : T.IwahoriHeckeIdentity := by
  intro L _ v N I K q
  obtain ⟨a, ha⟩ := IwahoriHeckeBaseAction.hkBase hR hT L v N
  obtain ⟨r, h, h', e, hh, hd⟩ := hD L v N a ha
  exact ⟨a, _, r, h, h', e, ha.1, ha.2, rfl, fun i hi =>
    ⟨hC L v N a ha i hi, CentralSphericalIdealizer.centralMemSphericalIdealizer_holds L v N _ (a.mem _) (hC L v N a ha i hi), hS L v N a ha i hi⟩, hh, hd⟩
end Classicality

end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace HeckeFiniteGenerationBernstein
open SphericalHeckeProperties

def finPart (L : Fld) [NumberField L] (v : Pl L) (N : ℕ) : Set (MonoidAlgebra ℚ (GLv (Fin N) v)) :=
  {t | t ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).hecke ∧ ∀ g ∈ t.coeff.support, g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)}

def IwahoriHeckeGenerationModIdeal : Prop := ∀ (L : Fld) [NumberField L] (v : Pl L) (N : ℕ) a, ThetaUnitRelations L v N a →
  ∀ y ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).hecke, ∃ p ∈ Algebra.adjoin ℚ
      (Set.range (fun s => a.op (MvPolynomial.X s : MvPolynomial (Fin N ⊕ Fin N) ℚ)) ∪ finPart L v N),
    y - p ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).ideal

def SymmetricCommuteFinitePart : Prop := ∀ (L : Fld) [NumberField L] (v : Pl L) (N : ℕ) a, ThetaUnitRelations L v N a →
  ∀ i ≤ N, ∀ t ∈ finPart L v N,
    a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) * t -
      t * a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) ∈
    (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).ideal

abbrev lev (L : Fld) [NumberField L] (v : Pl L) (N : ℕ) : ArithmeticGroupCohomology.Level ℚ (GLv (Fin N) v) := ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)

def levelIdealInIdealizer (L : Fld) [NumberField L] (v : Pl L) (N : ℕ) : Submodule ℚ (lev L v N).hecke :=
  ((lev L v N).ideal.restrictScalars ℚ).comap (lev L v N).hecke.val.toLinearMap

abbrev IwahoriHeckeQuotientModule (L : Fld) [NumberField L] (v : Pl L) (N : ℕ) : Type := (lev L v N).hecke ⧸ levelIdealInIdealizer L v N

abbrev mk {L : Fld} [NumberField L] {v : Pl L} {N : ℕ} (y : (lev L v N).hecke) : IwahoriHeckeQuotientModule L v N := Submodule.Quotient.mk y

def elt {L : Fld} [NumberField L] {v : Pl L} {N : ℕ} (f : GLv (Fin N) v → ℚ) : MonoidAlgebra ℚ (GLv (Fin N) v) :=
  ∑ᶠ x : GLv (Fin N) v ⧸ AutomorphicRepresentationsGL.Iw v N, f x.out • MonoidAlgebra.single x.out (1 : ℚ)

open EichlerShimuraIwahori.IwahoriHeckeStatements in
def IdealizerIwahoriHeckeModule : Prop := ∀ (L : Fld) [NumberField L] (v : Pl L) (N : ℕ) a, ThetaUnitRelations L v N a →
  ∃ ld : DiscretelyValuedFieldData (Fv L v), iwahoriSubgroup ld N = AutomorphicRepresentationsGL.Iw v N ∧ integralGL₂ ld N = SymplecticTransfer.IntegralGLSubgroup v (Fin N) ∧
    ((ld.q : ℕ) : ℚ) = (Ideal.absNorm v.asIdeal : ℚ) ∧ ∃ R : HeckeRingModule (iwahoriSubgroup ld N) ℚ (IwahoriHeckeQuotientModule L v N),
    (∀ f, GoodK (iwahoriSubgroup ld N) f → elt f ∈ (lev L v N).hecke ∧
      ∀ y w : (lev L v N).hecke, (w : MonoidAlgebra ℚ (GLv (Fin N) v)) = elt f * (y : MonoidAlgebra ℚ (GLv (Fin N) v)) → R.rho f (mk y) = mk w) ∧
    (elt (fun g => open Classical in if g ∈ integralGL₂ ld N then (1 : ℚ) else 0) ∈ (lev L v N).hecke ∧
      ∀ y w : (lev L v N).hecke, (w : MonoidAlgebra ℚ (GLv (Fin N) v)) =
        elt (fun g => open Classical in if g ∈ integralGL₂ ld N then (1 : ℚ) else 0) * (y : MonoidAlgebra ℚ (GLv (Fin N) v)) →
        R.rho (fun g => open Classical in if g ∈ integralGL₂ ld N then 1 else 0) (mk y) = mk w) ∧
    ∀ j : Fin N, ∀ y w : (lev L v N).hecke, (w : MonoidAlgebra ℚ (GLv (Fin N) v)) =
      a.op (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin N ⊕ Fin N) ℚ) * (y : MonoidAlgebra ℚ (GLv (Fin N) v)) → thM ld R j (mk y) = mk w

def tOp (L : Fld) [NumberField L] (v : Pl L) (N : ℕ) (j : ℕ) : MonoidAlgebra ℚ (GLv (Fin N) v) :=
  ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw v N) (EichlerShimuraIwahori.IwahoriHeckeStatements.simpleReflectionGL N j)

def FiniteIwahoriMatsumoto : Prop := ∀ (L : Fld) [NumberField L] (v : Pl L) (N : ℕ), ∀ t ∈ finPart L v N,
  ∃ p ∈ Algebra.adjoin ℚ (Set.range fun j : {j : ℕ // j + 1 < N} => tOp L v N j.1),
    t - p ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).ideal

def BernsteinCommutation : Prop := ∀ (L : Fld) [NumberField L] (v : Pl L) (N : ℕ) a, ThetaUnitRelations L v N a →
  ∀ j, j + 1 < N → tOp L v N j ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).hecke ∧ ∀ i ≤ N,
    a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) * tOp L v N j -
      tOp L v N j * a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) ∈
    (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).ideal

end HeckeFiniteGenerationBernstein
end Classicality
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace IdealizerHeckeModule
open EichlerShimuraIwahori.IwahoriHeckeStatements CentralSphericalIdealizer DoubleCosetElementConvolution IdealizerQuotientRepresentation RightMultiplicationAction LocalDataIwahori IwahoriHeckeBaseAction
variable {F : Type} [Field F] [NumberField F] (v : Pl F) (N : ℕ)

theorem good_K (dk : DecidablePred (· ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N))) :
    GoodK (AutomorphicRepresentationsGL.Iw v N) (fun g => @ite ℚ (g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (dk g) 1 0) := by
  have := fin_idx v N
  have hK : AutomorphicRepresentationsGL.Iw v N ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := SimpleTraceFormula.Iw.I_le
  refine ⟨fun a ha b hb x => ?_, (Finset.univ : Finset (SymplecticTransfer.IntegralGLSubgroup v (Fin N) ⧸ (AutomorphicRepresentationsGL.Iw v N).subgroupOf (SymplecticTransfer.IntegralGLSubgroup v (Fin N)))).image
    (fun c => ((Quotient.out c : SymplecticTransfer.IntegralGLSubgroup v (Fin N)) : GLv (Fin N) v)), fun x hx => ?_⟩
  · dsimp only
    by_cases h : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)
    · rw [if_pos h, if_pos ((SymplecticTransfer.IntegralGLSubgroup v (Fin N)).mul_mem ((SymplecticTransfer.IntegralGLSubgroup v (Fin N)).mul_mem (hK ha) h) (hK hb))]
    · rw [if_neg h, if_neg]
      intro h'
      apply h
      have := (SymplecticTransfer.IntegralGLSubgroup v (Fin N)).mul_mem ((SymplecticTransfer.IntegralGLSubgroup v (Fin N)).mul_mem ((SymplecticTransfer.IntegralGLSubgroup v (Fin N)).inv_mem (hK ha)) h')
        ((SymplecticTransfer.IntegralGLSubgroup v (Fin N)).inv_mem (hK hb))
      simpa [mul_assoc] using this
  · have hxK : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by
      by_contra h; exact hx (if_neg h)
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((AutomorphicRepresentationsGL.Iw v N).subgroupOf (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) (⟨x, hxK⟩ : SymplecticTransfer.IntegralGLSubgroup v (Fin N))
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (((⟨x, hxK⟩ : SymplecticTransfer.IntegralGLSubgroup v (Fin N))) :
      SymplecticTransfer.IntegralGLSubgroup v (Fin N) ⧸ (AutomorphicRepresentationsGL.Iw v N).subgroupOf (SymplecticTransfer.IntegralGLSubgroup v (Fin N)))), 1, (AutomorphicRepresentationsGL.Iw v N).one_mem,
      (((h⁻¹ : (AutomorphicRepresentationsGL.Iw v N).subgroupOf (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) : SymplecticTransfer.IntegralGLSubgroup v (Fin N)) : GLv (Fin N) v),
      Subgroup.mem_subgroupOf.1 (h⁻¹).2, ?_⟩
    rw [hh]
    simp [mul_assoc]

section thm
variable (hR : IwahoriHeckeKernelRelations) (hT : IwahoriHeckeIntertwinerRelations)

theorem act_pre {L : CharactersWithLocalConditions.Fld} [NumberField L] {v : Pl L} {N : ℕ} {a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).Act (MvPolynomial (Fin N ⊕ Fin N) ℚ)}
    (ha : SphericalHeckeProperties.ThetaUnitRelations L v N a) {i : ℕ} (hi : i ≤ N) :
    idealizerAction (a.mem (initialVariablesProd N i)) = (((Ideal.absNorm v.asIdeal : ℚ)) ^ (i * (i - 1) / 2)) • iwahoriOperatorU₂ (ld v) (rR v N hR) i := by
  have h := ha.2 i hi
  change a.op (initialVariablesProd N i) - _ ∈ _ at h
  rw [idealizerAction_congr (a.mem _) (Subalgebra.smul_mem _ (dbl_mem v N i) _) h, ← idealizerAction_smul, opUM_eq_idealizerAction]

theorem act_mul {L : CharactersWithLocalConditions.Fld} [NumberField L] {v : Pl L} {N : ℕ} (a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).Act (MvPolynomial (Fin N ⊕ Fin N) ℚ))
    (p p' : MvPolynomial (Fin N ⊕ Fin N) ℚ) : idealizerAction (a.mem (p * p')) = idealizerAction (a.mem p) * idealizerAction (a.mem p') := by
  rw [idealizerAction_congr (a.mem _) (Subalgebra.mul_mem _ (a.mem p) (a.mem p')) (a.mul p p'), idealizerAction_mul]

omit hR in
theorem smul_cancel {M : Type} [AddCommGroup M] [Module ℚ M] (c : ℚ) (hc : c ≠ 0) {A B : M} (h : c • A = c • B) :
    A = B := by
  have := congrArg (fun E => c⁻¹ • E) h
  simpa [smul_smul, inv_mul_cancel₀ hc] using this

include hT in
theorem idealizerAction_X_eq_theta {L : CharactersWithLocalConditions.Fld} [NumberField L] {v : Pl L} {N : ℕ}
    {a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).Act (MvPolynomial (Fin N ⊕ Fin N) ℚ)}
    (ha : SphericalHeckeProperties.ThetaUnitRelations L v N a) (j : Fin N) :
    idealizerAction (a.mem (MvPolynomial.X (Sum.inl j))) = thM (ld v) (rR v N hR) j := by
  set T := idealizerAction (a.mem (MvPolynomial.X (Sum.inl j)))
  set q : ℚ := (Ideal.absNorm v.asIdeal : ℚ)
  have hq : q ≠ 0 := (q_unit v).ne_zero
  have hu := units_U v N hR hT j
  have h3 := act_mul a (initialVariablesProd N j) (MvPolynomial.X (Sum.inl j))
  rw [← initialVariablesProd_succ N j j.2, act_pre hR ha j.2, act_pre hR ha j.2.le] at h3
  have ht : ((j : ℕ).succ * ((j : ℕ).succ - 1)) / 2 = (j : ℕ) * ((j : ℕ) - 1) / 2 + j := (tri (j : ℕ)).symm
  rw [smul_mul_assoc, ht, pow_add, mul_smul] at h3
  have key : iwahoriOperatorU₂ (ld v) (rR v N hR) j * T = q ^ (j : ℕ) • iwahoriOperatorU₂ (ld v) (rR v N hR) ((j : ℕ) + 1) := by
    exact (smul_cancel _ (pow_ne_zero _ hq) h3).symm
  have e : T = Ring.inverse (iwahoriOperatorU₂ (ld v) (rR v N hR) j) * (q ^ (j : ℕ) • iwahoriOperatorU₂ (ld v) (rR v N hR) ((j : ℕ) + 1)) := by
    rw [← key, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  rw [e, thM, mul_smul_comm, (comm_inv hu (comm_U v N hR hT ((j : ℕ) + 1) j)).eq]
  rfl

end thm

theorem good_K' (K' : Subgroup (GLv (Fin N) v)) (e : K' = SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (dk : DecidablePred (· ∈ K')) :
    GoodK (AutomorphicRepresentationsGL.Iw v N) (fun g => @ite ℚ (g ∈ K') (dk g) 1 0) := by
  subst e; exact good_K v N dk

theorem elt_eq_cosetSumElement {L : CharactersWithLocalConditions.Fld} [NumberField L] {v : Pl L} {N : ℕ} (f : GLv (Fin N) v → ℚ) :
    HeckeFiniteGenerationBernstein.elt f = cosetSumElement (AutomorphicRepresentationsGL.Iw v N) f := rfl

theorem rho_mk' {L : CharactersWithLocalConditions.Fld} [NumberField L] (v : Pl L) (N : ℕ) (hR : IwahoriHeckeKernelRelations) {f : GLv (Fin N) v → ℚ}
    (hf : GoodK (AutomorphicRepresentationsGL.Iw v N) f) (y w : (HeckeFiniteGenerationBernstein.lev L v N).hecke)
    (hw : (w : MonoidAlgebra ℚ (GLv (Fin N) v)) = HeckeFiniteGenerationBernstein.elt f * y) :
    (rR v N hR).rho f (HeckeFiniteGenerationBernstein.mk y) = HeckeFiniteGenerationBernstein.mk w := by
  change (idealizerHeckeModule₂ _ _ _ _ _).rho f (Submodule.Quotient.mk y) = Submodule.Quotient.mk w
  rw [idealizerHeckeModule_rho_mk _ _ _ _ _ hf]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hw.symm)

set_option maxHeartbeats 400000 in
theorem hdRep (hR : IwahoriHeckeKernelRelations) (hT : IwahoriHeckeIntertwinerRelations) : HeckeFiniteGenerationBernstein.IdealizerIwahoriHeckeModule := by
  intro L _ v N a ha
  refine ⟨ld v, iwahoriSubgroup_eq v N, kmax_eq_integralGL v N, rfl, rR v N hR, fun f hf => ?_, ⟨?_, fun y w hw => ?_⟩, fun j y w hw => ?_⟩
  · rw [iwahoriSubgroup_eq] at hf
    exact ⟨cosetSumElement_mem_hecke (iwahori_doubleCoset_finite₃ v N) hf, fun y w hw => rho_mk' v N hR hf y w hw⟩
  · rw [elt_eq_cosetSumElement]
    refine cosetSumElement_mem_hecke (iwahori_doubleCoset_finite₃ v N) ?_
    exact good_K' v N _ (kmax_eq_integralGL v N) _
  · refine rho_mk' v N hR ?_ y w hw
    exact good_K' v N _ (kmax_eq_integralGL v N) _
  · have e := idealizerAction_X_eq_theta hR hT ha j
    change (thM (ld v) (rR v N hR) j) (Submodule.Quotient.mk y : IdealizerModIdeal (AutomorphicRepresentationsGL.Iw v N)) =
      (Submodule.Quotient.mk w : IdealizerModIdeal (AutomorphicRepresentationsGL.Iw v N))
    rw [← e, idealizerAction_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext hw.symm)

end IdealizerHeckeModule
end Classicality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace AdjoinCommutation
open SphericalHeckeProperties HeckeFiniteGenerationBernstein
variable {G : Type} [Group G] {Lv : ArithmeticGroupCohomology.Level ℚ G}

theorem comm_adjoin {z : MonoidAlgebra ℚ G} (hz : z ∈ Lv.hecke) {S : Set (MonoidAlgebra ℚ G)}
    (hS : ∀ s ∈ S, s ∈ Lv.hecke ∧ z * s - s * z ∈ Lv.ideal) :
    ∀ p ∈ Algebra.adjoin ℚ S, p ∈ Lv.hecke ∧ z * p - p * z ∈ Lv.ideal := by
  intro p hp
  induction hp using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    refine ⟨Lv.hecke.algebraMap_mem r, ?_⟩
    rw [Algebra.commutes, sub_self]; exact Lv.ideal.zero_mem
  | add x y _ _ hx hy =>
    refine ⟨add_mem hx.1 hy.1, ?_⟩
    have := add_mem hx.2 hy.2
    convert this using 1; noncomm_ring
  | mul x y _ _ hx hy =>
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    have e : z * (x * y) - x * y * z = (z * x - x * z) * y + x * (z * y - y * z) := by noncomm_ring
    rw [e]
    exact add_mem (hy.1 _ hx.2) (Lv.ideal.mul_mem_left _ hy.2)

theorem comm_congr {z y p : MonoidAlgebra ℚ G} (hz : z ∈ Lv.hecke) (hyp : y - p ∈ Lv.ideal)
    (hp : z * p - p * z ∈ Lv.ideal) : z * y - y * z ∈ Lv.ideal := by
  have e : z * y - y * z = z * (y - p) - (y - p) * z + (z * p - p * z) := by noncomm_ring
  rw [e]
  exact add_mem (sub_mem (Lv.ideal.mul_mem_left _ hyp) (hz _ hyp)) hp

theorem act_comm {T : Type} [CommRing T] [Algebra ℚ T] (a : Lv.Act T) (s t : T) : a.op s * a.op t - a.op t * a.op s ∈ Lv.ideal := by
  have h1 := a.mul s t
  have h2 := a.mul t s
  rw [mul_comm t s] at h2
  have := sub_mem h2 h1
  convert this using 1; abel

end AdjoinCommutation

open SphericalHeckeProperties HeckeFiniteGenerationBernstein AdjoinCommutation in
theorem symmetricFunctionsCentralModIdeal_holds (hG : IwahoriHeckeGenerationModIdeal) (hF : SymmetricCommuteFinitePart) : SphericalHeckeProperties.SymmetricFunctionsCentralModIdeal := by
  intro L _ v N a ha i hi y hy
  obtain ⟨p, hp, hyp⟩ := hG L v N a ha y hy
  refine comm_congr (a.mem _) hyp (comm_adjoin (a.mem _) ?_ p hp).2
  rintro s (⟨x, hx⟩ | hs)
  · rw [← hx]; exact ⟨a.mem _, act_comm a _ _⟩
  · exact ⟨hs.1, hF L v N a ha i hi s hs⟩

open SphericalHeckeProperties HeckeFiniteGenerationBernstein AdjoinCommutation in
theorem symmetricCommuteFinitePart_holds (hG : FiniteIwahoriMatsumoto) (hB : BernsteinCommutation) : HeckeFiniteGenerationBernstein.SymmetricCommuteFinitePart := by
  intro L _ v N a ha i hi t ht
  obtain ⟨p, hp, htp⟩ := hG L v N t ht
  refine comm_congr (a.mem _) htp (comm_adjoin (a.mem _) ?_ p hp).2
  rintro s ⟨j, hj⟩
  rw [← hj]
  exact ⟨(hB L v N a ha j.1 j.2).1, (hB L v N a ha j.1 j.2).2 i hi⟩

end Classicality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IdealizerQuotientRelation
open SphericalHeckeProperties HeckeFiniteGenerationBernstein
variable {L : Fld} [NumberField L] {v : Pl L} {N : ℕ}

theorem mk_eq {y w : (lev L v N).hecke} :
    mk y = mk w ↔ (y : MonoidAlgebra ℚ (GLv (Fin N) v)) - w ∈ (lev L v N).ideal := by
  rw [Submodule.Quotient.eq]
  simp [levelIdealInIdealizer]

variable (a : (lev L v N).Act (MvPolynomial (Fin N ⊕ Fin N) ℚ))

def Rel (E : Module.End ℚ (IwahoriHeckeQuotientModule L v N)) (P : MvPolynomial (Fin N ⊕ Fin N) ℚ) : Prop :=
  ∀ y w : (lev L v N).hecke, (w : MonoidAlgebra ℚ (GLv (Fin N) v)) - a.op P * y ∈ (lev L v N).ideal →
    E (mk y) = mk w

def pm (P : MvPolynomial (Fin N ⊕ Fin N) ℚ) (y : (lev L v N).hecke) : (lev L v N).hecke :=
  ⟨a.op P * y, mul_mem (a.mem P) y.2⟩

variable {a}

theorem rel_app {E : Module.End ℚ (IwahoriHeckeQuotientModule L v N)} {P : MvPolynomial (Fin N ⊕ Fin N) ℚ} (h : Rel a E P)
    (y : (lev L v N).hecke) : E (mk y) = mk (pm a P y) :=
  h y _ (by simp [pm])

theorem rel_of_eq {E : Module.End ℚ (IwahoriHeckeQuotientModule L v N)} {P : MvPolynomial (Fin N ⊕ Fin N) ℚ}
    (h : ∀ y w : (lev L v N).hecke, (w : MonoidAlgebra ℚ (GLv (Fin N) v)) = a.op P * y → E (mk y) = mk w) :
    Rel a E P := fun y w hw => by
  rw [h y (pm a P y) rfl, mk_eq]
  have := (lev L v N).ideal.neg_mem hw
  rwa [neg_sub] at this

theorem rel_mul {E E' : Module.End ℚ (IwahoriHeckeQuotientModule L v N)} {P P' : MvPolynomial (Fin N ⊕ Fin N) ℚ}
    (h : Rel a E P) (h' : Rel a E' P') : Rel a (E * E') (P * P') := fun y w hw => by
  rw [Module.End.mul_apply, rel_app h' y]
  refine h _ _ ?_
  have e : (w : MonoidAlgebra ℚ (GLv (Fin N) v)) - a.op P * (pm a P' y) =
      ((w : MonoidAlgebra ℚ (GLv (Fin N) v)) - a.op (P * P') * y) + (a.op (P * P') - a.op P * a.op P') * y := by
    simp only [pm]; noncomm_ring
  rw [e]
  exact add_mem hw (y.2 _ (a.mul P P'))

theorem rel_sub {E E' : Module.End ℚ (IwahoriHeckeQuotientModule L v N)} {P P' : MvPolynomial (Fin N ⊕ Fin N) ℚ}
    (h : Rel a E P) (h' : Rel a E' P') : Rel a (E - E') (P - P') := fun y w hw => by
  rw [LinearMap.sub_apply, rel_app h y, rel_app h' y, ← Submodule.Quotient.mk_sub, mk_eq]
  have h3 := a.add (P - P') P'
  rw [sub_add_cancel] at h3
  have e : ((pm a P y - pm a P' y : (lev L v N).hecke) : MonoidAlgebra ℚ (GLv (Fin N) v)) - w =
      (a.op P - (a.op (P - P') + a.op P')) * y - ((w : MonoidAlgebra ℚ (GLv (Fin N) v)) - a.op (P - P') * y) := by
    simp only [pm, Subalgebra.coe_sub]; noncomm_ring
  rw [e]
  exact sub_mem (y.2 _ h3) hw

theorem rel_smul {E : Module.End ℚ (IwahoriHeckeQuotientModule L v N)} {P : MvPolynomial (Fin N ⊕ Fin N) ℚ} (c : ℚ)
    (h : Rel a E P) : Rel a (c • E) (c • P) := fun y w hw => by
  rw [LinearMap.smul_apply, rel_app h y, ← Submodule.Quotient.mk_smul, mk_eq]
  have h1 := a.mul (algebraMap ℚ _ c) P
  have h2 := (a.mem P) _ (a.alg c)
  rw [← Algebra.smul_def] at h1
  have e : ((c • pm a P y : (lev L v N).hecke) : MonoidAlgebra ℚ (GLv (Fin N) v)) - w =
      (-((a.op (algebraMap ℚ _ c) - algebraMap ℚ _ c) * a.op P) - (a.op (c • P) - a.op (algebraMap ℚ _ c) * a.op P)) * y -
        ((w : MonoidAlgebra ℚ (GLv (Fin N) v)) - a.op (c • P) * y) := by
    simp only [pm, Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]; noncomm_ring
  rw [e]
  exact sub_mem (y.2 _ (sub_mem ((lev L v N).ideal.neg_mem h2) h1)) hw

theorem rel_one : Rel a 1 1 := fun y w hw => by
  rw [Module.End.one_apply, mk_eq]
  have h1 := a.alg 1
  rw [map_one, map_one] at h1
  have e : (y : MonoidAlgebra ℚ (GLv (Fin N) v)) - w = -((a.op 1 - 1) * y) - ((w : MonoidAlgebra ℚ (GLv (Fin N) v)) - a.op 1 * y) := by
    noncomm_ring
  rw [e]
  exact sub_mem ((lev L v N).ideal.neg_mem (y.2 _ h1)) hw

theorem rel_pow {E : Module.End ℚ (IwahoriHeckeQuotientModule L v N)} {P : MvPolynomial (Fin N ⊕ Fin N) ℚ} (h : Rel a E P) :
    ∀ n : ℕ, Rel a (E ^ n) (P ^ n)
  | 0 => by simpa using rel_one
  | n + 1 => by rw [pow_succ, pow_succ]; exact rel_mul (rel_pow h n) h

theorem rel_list {ι : Type} (F : ι → Module.End ℚ (IwahoriHeckeQuotientModule L v N)) (Q : ι → MvPolynomial (Fin N ⊕ Fin N) ℚ) :
    ∀ l : List ι, (∀ i ∈ l, Rel a (F i) (Q i)) → Rel a (l.map F).prod (l.map Q).prod
  | [] => fun _ => by simpa using rel_one
  | i :: l => fun h => by
    simp only [List.map_cons, List.prod_cons]
    exact rel_mul (h i (by simp)) (rel_list F Q l fun j hj => h j (by simp [hj]))

end IdealizerQuotientRelation
end Classicality
end
end

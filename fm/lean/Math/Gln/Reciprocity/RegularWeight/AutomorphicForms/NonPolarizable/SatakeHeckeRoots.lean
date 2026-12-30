import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ScaledMultisetPolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.RegularityAndLimit
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.DoubleCosetComposition
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.MonomialCohomologyMap
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.RayClassProductFormula
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open WeightedShifting (HeckeRingGLAwayS LeviHeckeRing)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace LeviSatakeHeckeRoots
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)} {b c ℓ : ℕ}

theorem algHom_algebraMap_qu_pow {T : Type} [CommRing T] [Algebra (Ol p) T] (φ : T →ₐ[Ol p] Ql p) (v : Pl F)
    (hp : (p : 𝓞 F) ∉ v.asIdeal) (hv : Ideal.absNorm v.asIdeal = ℓ) (m : ℕ) :
    φ (algebraMap (Ol p) T ((WeightedShifting.qu p v : Ol p) ^ m)) = (ℓ : Ql p) ^ m := by
  rw [AlgHom.commutes, map_pow, WeightedShifting.EsymmResidueUnit.residueCardUnit_val_of_not_mem p v hp, hv, map_natCast]

theorem satL_apply_eq_sum (φ : LeviHeckeRing p b c S →ₐ[Ol p] Ql p) (v : Pl F) (hp : (p : 𝓞 F) ∉ v.asIdeal)
    (hv : Ideal.absNorm v.asIdeal = ℓ) (s : Bool) (k : ℕ) :
    φ (WeightedShifting.parabolicSatake p b c S (WeightedShifting.tv p (b + c) S v k s)) = ∑ a ∈ Finset.range (b + 1), ∑ d ∈ Finset.range (c + 1),
      if a + d = k then (ℓ : Ql p) ^ (if s then a * (c - d) else (b - a) * d) *
        φ (MvPolynomial.rename Sum.inl (WeightedShifting.tv p b S v a s)) * φ (MvPolynomial.rename Sum.inr (WeightedShifting.tv p c S v d s))
      else 0 := by
  rw [WeightedShifting.HeckeProductSums.parabolicSatake_tv p b c S v k s, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : a + d = k
  · rw [if_pos h, if_pos h, map_mul, map_mul, ← MvPolynomial.algebraMap_eq, algHom_algebraMap_qu_pow φ v hp hv]
  · rw [if_neg h, if_neg h, map_zero]

def leviBlockRescaling (ℓ c : ℕ) (s : Bool) : Ql p := if s then (ℓ : Ql p) ^ c else 1
def leviRootMultiplier (ℓ b : ℕ) (s : Bool) : Ql p := if s then 1 else (ℓ : Ql p) ^ b

theorem rootsL (φ : LeviHeckeRing p b c S →ₐ[Ol p] Ql p) (v : Pl F) (hp : (p : 𝓞 F) ∉ v.asIdeal)
    (hv : Ideal.absNorm v.asIdeal = ℓ) (s : Bool) (s₁ s₂ : Multiset (Ql p)) (hc₁ : s₁.card = b) (hc₂ : s₂.card = c)
    (h₁ : UnitarySimilitudeShimura.hpoly b ℓ (fun i => φ (MvPolynomial.rename Sum.inl (WeightedShifting.tv p b S v i s))) =
      (s₁.map fun a => Polynomial.X - Polynomial.C a).prod)
    (h₂ : UnitarySimilitudeShimura.hpoly c ℓ (fun i => φ (MvPolynomial.rename Sum.inr (WeightedShifting.tv p c S v i s))) =
      (s₂.map fun a => Polynomial.X - Polynomial.C a).prod) :
    UnitarySimilitudeShimura.hpoly (b + c) ℓ (fun k => φ (WeightedShifting.parabolicSatake p b c S (WeightedShifting.tv p (b + c) S v k s))) =
      ((s₁.map (· * leviBlockRescaling ℓ c s) + s₂.map (· * leviRootMultiplier ℓ b s)).map fun a => Polynomial.X - Polynomial.C a).prod := by
  refine HeckePolynomialRootsResultant.hp_of_esymm _ _ _ _ (by simp [hc₁, hc₂]) fun k hk => ?_
  refine HeckePolynomialRootsResultant.facRoots ℓ s₁ s₂ _ _ (fun k => φ (WeightedShifting.parabolicSatake p b c S (WeightedShifting.tv p (b + c) S v k s)))
    (fun a d => (ℓ : Ql p) ^ (if s then a * (c - d) else (b - a) * d)) (leviBlockRescaling ℓ c s) (leviRootMultiplier ℓ b s)
    (fun k hk => HeckePolynomialRootsResultant.esymm_of_hp b ℓ _ s₁ hc₁ h₁ (hc₁ ▸ hk))
    (fun k hk => HeckePolynomialRootsResultant.esymm_of_hp c ℓ _ s₂ hc₂ h₂ (hc₂ ▸ hk)) (fun a ha d hd => ?_) k ?_
  · rw [hc₁] at ha; rw [hc₂] at hd
    rw [← pow_add]
    cases s
    · simp only [leviBlockRescaling, leviRootMultiplier, Bool.false_eq_true, if_false, one_pow, one_mul]
      rw [← pow_mul]; congr 1
      rw [← Nat.add_mul, Nat.add_sub_cancel' ha, mul_comm]
    · simp only [leviBlockRescaling, leviRootMultiplier, if_true, one_pow, mul_one]
      rw [← pow_mul]; congr 1
      rw [← Nat.mul_add, Nat.add_sub_cancel' hd, mul_comm]
  · rw [hc₁, hc₂, satL_apply_eq_sum φ v hp hv s k]

end LeviSatakeHeckeRoots
end NonPolarizableAndCovers.J
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open WeightedShifting (HeckeRingGLAwayS LeviHeckeRing)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace LeviGenericLocus
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)} {ℓ : ℕ}

theorem not_mem_and_absNorm_eq_of_split_place (E : Eta p S) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hpS : UnitaryTraceFormula.ovP F p ⊆ S) (hℓ : Ell E ℓ) {w : Pl F}
    (hw : (ℓ : 𝓞 F) ∈ w.asIdeal) : ((p : 𝓞 F) ∉ w.asIdeal ∧ Ideal.absNorm w.asIdeal = ℓ) ∧
      ((p : 𝓞 F) ∉ (cP w).asIdeal ∧ Ideal.absNorm (cP w).asIdeal = ℓ) := by
  have hwS : w ∉ S := fun h => hℓ.2.2.2 w h hw
  have hcS : cP w ∉ S := WeightedShifting.TwistedSatakeMultiset.cP_not_mem₂ hS hwS
  have hn : Ideal.absNorm w.asIdeal = ℓ := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact (hℓ.2.1 w hw).1
  have hq := UnitaryLift.residueCard_conjPlace₅ w
  simp only [SymplecticTransfer.qv] at hq
  have hn' : Ideal.absNorm (cP w).asIdeal = ℓ := by rw [← hn]; exact_mod_cast hq
  exact ⟨⟨fun h => hwS (hpS h), hn⟩, ⟨fun h => hcS (hpS h), hn'⟩⟩

theorem abs_abs_add_sub_two_mul_le (e : ℤ) (j b c : ℕ) (h : |(|e| - 2 * (j : ℤ))| ≤ 4 * (b : ℤ) ^ 2) :
    |(|e + c| - 2 * (j : ℤ))| ≤ 4 * ((b + c : ℕ) : ℤ) ^ 2 := by
  have h1 : |(|e + c| - |e|)| ≤ (c : ℤ) := by simpa using abs_abs_sub_abs_le_abs_sub (e + c) e
  have h2 := abs_add_le (|e + c| - |e|) (|e| - 2 * (j : ℤ))
  have h3 : (c : ℤ) ≤ c * c := by exact_mod_cast Nat.le_mul_self c
  have h4 : (0 : ℤ) ≤ b * c := by positivity
  rw [show |e + c| - |e| + (|e| - 2 * (j : ℤ)) = |e + c| - 2 * j by ring] at h2
  push_cast
  nlinarith

theorem abs_abs_sub_sub_two_mul_le (e : ℤ) (j b c : ℕ) (h : |(|e| - 2 * (j : ℤ))| ≤ 4 * (c : ℤ) ^ 2) :
    |(|e - b| - 2 * (j : ℤ))| ≤ 4 * ((b + c : ℕ) : ℤ) ^ 2 := by
  have h1 : |(|e - b| - |e|)| ≤ (b : ℤ) := by simpa using abs_abs_sub_abs_le_abs_sub (e - b) e
  have h2 := abs_add_le (|e - b| - |e|) (|e| - 2 * (j : ℤ))
  have h3 : (b : ℤ) ≤ b * b := by exact_mod_cast Nat.le_mul_self b
  have h4 : (0 : ℤ) ≤ b * c := by positivity
  rw [show |e - b| - |e| + (|e| - 2 * (j : ℤ)) = |e - b| - 2 * j by ring] at h2
  push_cast
  nlinarith

variable {b c : ℕ}

theorem liftRoots (φ : LeviHeckeRing p b c S →ₐ[Ol p] Ql p) (v : Pl F) (hp : (p : 𝓞 F) ∉ v.asIdeal)
    (hv : Ideal.absNorm v.asIdeal = ℓ) (s : Bool) :
    (∀ x, RootAt (φ.comp (MvPolynomial.rename Sum.inl)) ℓ v s x →
      RootAt (φ.comp (WeightedShifting.parabolicSatake p b c S)) ℓ v s (x * LeviSatakeHeckeRoots.leviBlockRescaling ℓ c s)) ∧
    (∀ x, RootAt (φ.comp (MvPolynomial.rename Sum.inr)) ℓ v s x →
      RootAt (φ.comp (WeightedShifting.parabolicSatake p b c S)) ℓ v s (x * LeviSatakeHeckeRoots.leviRootMultiplier ℓ b s)) := by
  obtain ⟨s₁, hc₁, h₁⟩ := HeckePolynomialRootsResultant.exists_roots b ℓ
    (fun i => φ (MvPolynomial.rename Sum.inl (WeightedShifting.tv p b S v i s))) (by simp [WeightedShifting.tv])
  obtain ⟨s₂, hc₂, h₂⟩ := HeckePolynomialRootsResultant.exists_roots c ℓ
    (fun i => φ (MvPolynomial.rename Sum.inr (WeightedShifting.tv p c S v i s))) (by simp [WeightedShifting.tv])
  have h := LeviSatakeHeckeRoots.rootsL φ v hp hv s s₁ s₂ hc₁ hc₂ h₁ h₂
  unfold RootAt
  simp only [AlgHom.comp_apply]
  rw [h, h₁, h₂]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [HeckePolynomialRootsResultant.isRoot_prod] at hx ⊢
    exact Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem _ hx))
  · rw [HeckePolynomialRootsResultant.isRoot_prod] at hx ⊢
    exact Multiset.mem_add.2 (Or.inr (Multiset.mem_map_of_mem _ hx))

theorem gen_blocks_of_gen_comp_satL (E : Eta p S) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hpS : UnitaryTraceFormula.ovP F p ⊆ S) (hℓ : Ell E ℓ) (j : ℕ)
    (φ : LeviHeckeRing p b c S →ₐ[Ol p] Ql p) (hG : Gen (b + c) j ℓ (φ.comp (WeightedShifting.parabolicSatake p b c S))) :
    Gen b j ℓ (φ.comp (MvPolynomial.rename Sum.inl)) ∧ Gen c j ℓ (φ.comp (MvPolynomial.rename Sum.inr)) := by
  have hl : (ℓ : Ql p) ≠ 0 := Nat.cast_ne_zero.2 hℓ.1.ne_zero
  constructor
  · intro w hw
    obtain ⟨⟨hp1, hn1⟩, ⟨hp2, hn2⟩⟩ := not_mem_and_absNorm_eq_of_split_place E hS hpS hℓ hw
    obtain ⟨G1, G2⟩ := hG w hw
    refine ⟨fun s x y hx hy hxy => ?_, fun e x y he hx hy hxy => ?_⟩
    · exact G1 s _ _ ((liftRoots φ w hp1 hn1 s).1 x hx) ((liftRoots φ w hp1 hn1 s).1 y hy) (by rw [hxy]; ring)
    · refine G2 (e + c) _ _ (abs_abs_add_sub_two_mul_le e j b c he) ((liftRoots φ w hp1 hn1 true).1 x hx)
        ((liftRoots φ (cP w) hp2 hn2 false).1 y hy) ?_
      simp only [LeviSatakeHeckeRoots.leviBlockRescaling, if_true, Bool.false_eq_true, if_false, mul_one]
      rw [hxy, zpow_add₀ hl, zpow_natCast]; ring
  · intro w hw
    obtain ⟨⟨hp1, hn1⟩, ⟨hp2, hn2⟩⟩ := not_mem_and_absNorm_eq_of_split_place E hS hpS hℓ hw
    obtain ⟨G1, G2⟩ := hG w hw
    refine ⟨fun s x y hx hy hxy => ?_, fun e x y he hx hy hxy => ?_⟩
    · exact G1 s _ _ ((liftRoots φ w hp1 hn1 s).2 x hx) ((liftRoots φ w hp1 hn1 s).2 y hy) (by rw [hxy]; ring)
    · refine G2 (e - b) _ _ (abs_abs_sub_sub_two_mul_le e j b c he) ((liftRoots φ w hp1 hn1 true).2 x hx)
        ((liftRoots φ (cP w) hp2 hn2 false).2 y hy) ?_
      simp only [LeviSatakeHeckeRoots.leviRootMultiplier, if_true, Bool.false_eq_true, if_false, mul_one]
      rw [hxy, zpow_sub₀ hl, zpow_natCast]
      field_simp

end LeviGenericLocus
end NonPolarizableAndCovers.J
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open WeightedShifting (HeckeRingGLAwayS HeckeRingUnitaryAwayS)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace UnitaryHeckeAlgebraTwist
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)} {ℓ n : ℕ}

theorem twE_tv_of_eq_one (E : Eta p S) (i : ℕ) (v : Pl F) (hv : E.v v = 1) (k : ℕ) (s : Bool) :
    twE E n i (WeightedShifting.tv p n S v k s) = WeightedShifting.tv p n S v k s := by
  unfold WeightedShifting.tv
  split_ifs with h0 h1
  · simp
  · simp [twE, hv]
  · simp

theorem algebraMap_qu_zpow (v : Pl F) (hp : (p : 𝓞 F) ∉ v.asIdeal) (hv : Ideal.absNorm v.asIdeal = ℓ) (m : ℤ) :
    algebraMap (Ol p) (Ql p) (((WeightedShifting.qu p v : (Ol p)ˣ) ^ m : (Ol p)ˣ) : Ol p) = (ℓ : Ql p) ^ m := by
  have e : algebraMap (Ol p) (Ql p) (((WeightedShifting.qu p v : (Ol p)ˣ) ^ m : (Ol p)ˣ) : Ol p) =
      ((Units.map (algebraMap (Ol p) (Ql p) : Ol p →* Ql p) (WeightedShifting.qu p v ^ m) : (Ql p)ˣ) : Ql p) := rfl
  rw [e, map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map]
  simp [WeightedShifting.EsymmResidueUnit.residueCardUnit_val_of_not_mem p v hp, hv]

theorem pow_mul_zpow_rearrange {x : Ql p} (hx : x ≠ 0) (u : ℤ) {a b : ℕ} (hb : b ≤ n) :
    x ^ (a * b) * (x ^ (a * (n - b)) * x ^ (u * (a : ℤ)) * x ^ (-(u * (b : ℤ)))) =
      (x ^ ((n : ℤ) + u)) ^ a * (x ^ (-u)) ^ b := by
  rw [← zpow_natCast x (a * b), ← zpow_natCast x (a * (n - b)), ← zpow_natCast (x ^ ((n : ℤ) + u)) a,
    ← zpow_natCast (x ^ (-u)) b, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hx, ← zpow_add₀ hx, ← zpow_add₀ hx,
    ← zpow_add₀ hx]
  congr 1
  push_cast [Nat.cast_sub hb]
  ring

abbrev twistedUnitarySatakeMap (E : Eta p S) (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p) (i : ℕ) (u : ℤ) : HeckeRingUnitaryAwayS p (2 * n) S →ₐ[Ol p] Ql p :=
  (φ.comp (twE E n i)).comp (WeightedShifting.siegelSatake p n S u)

theorem psi_val (E : Eta p S) (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p) (i : ℕ) (u : ℤ) (v : Pl F) (hvS : v ∉ S) (hc : cP v ≠ v)
    (hE : E.v v = 1) (hE' : E.v (cP v) = 1) (hp : (p : 𝓞 F) ∉ v.asIdeal) (hv : Ideal.absNorm v.asIdeal = ℓ)
    (hp' : (p : 𝓞 F) ∉ (cP v).asIdeal) (hv' : Ideal.absNorm (cP v).asIdeal = ℓ) (k : ℕ) (hk : k ≤ 2 * n) :
    twistedUnitarySatakeMap E φ i u (WeightedShifting.tu p (2 * n) S v k) = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
      if a + b = k then ((ℓ : Ql p) ^ (a * (n - b)) * (ℓ : Ql p) ^ (u * (a : ℤ)) * (ℓ : Ql p) ^ (-(u * (b : ℤ)))) *
        φ (WeightedShifting.tv p n S v a true) * φ (WeightedShifting.tv p n S (cP v) b false) else 0 := by
  simp only [twistedUnitarySatakeMap, AlgHom.comp_apply]
  rw [WeightedShifting.HeckeProductSums.siegelSatake_tu p n S u v ⟨hvS, hc⟩ k hk]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a + b = k
  · rw [if_pos h, if_pos h]
    simp only [map_mul, WeightedShifting.HeckeProductSums.twist_heckeVariable₅, MvPolynomial.algHom_C, AlgHom.commutes, twE_tv_of_eq_one E i v hE,
      twE_tv_of_eq_one E i (cP v) hE', if_true, Bool.false_eq_true, if_false, algebraMap_qu_zpow v hp hv, algebraMap_qu_zpow (cP v) hp' hv', map_pow,
      WeightedShifting.EsymmResidueUnit.residueCardUnit_val_of_not_mem p v hp, hv, map_natCast]
    ring
  · rw [if_neg h, if_neg h]; simp

end UnitaryHeckeAlgebraTwist
end NonPolarizableAndCovers.J
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open WeightedShifting (HeckeRingGLAwayS HeckeRingUnitaryAwayS)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace TwistGenericLocus
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)} {ℓ n : ℕ}

theorem abs_abs_sub_two_mul_le_four_mul_sq (j : ℕ) (u : ℤ) (hn : 0 < n) (h1 : (j : ℤ) ≤ |u|) (h2 : |u| ≤ j + n) (v : ℤ)
    (hv : v = (n : ℤ) + 2 * u + 1 ∨ v = (n : ℤ) + 2 * u - 1) : |(|v| - 2 * (j : ℤ))| ≤ 4 * (n : ℤ) ^ 2 := by
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hsq : 3 * (n : ℤ) + 1 ≤ 4 * (n : ℤ) ^ 2 := by nlinarith
  rw [abs_le]
  rcases abs_cases u with ⟨hu, hu0⟩ | ⟨hu, hu0⟩ <;> rw [hu] at h1 h2 <;>
    rcases abs_cases v with ⟨hv', hv0⟩ | ⟨hv', hv0⟩ <;> rw [hv'] <;> rcases hv with rfl | rfl <;>
    constructor <;> linarith

theorem ell_pow_ne (hℓ : ℓ.Prime) {k : ℕ} (hk : k ≠ 0) : (ℓ : Ql p) ^ k ≠ 1 := by
  intro h
  have h' : ((ℓ ^ k : ℕ) : Ql p) = ((1 : ℕ) : Ql p) := by push_cast; exact h
  exact (Nat.one_lt_pow hk hℓ.one_lt).ne' (Nat.cast_injective h')

theorem rootsU (E : Eta p S) (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p) (i : ℕ) (u : ℤ) (w : Pl F) (hwS : w ∉ S)
    (hc : cP w ≠ w) (hE : E.v w = 1) (hE' : E.v (cP w) = 1) (hp : (p : 𝓞 F) ∉ w.asIdeal)
    (hv : Ideal.absNorm w.asIdeal = ℓ) (hp' : (p : 𝓞 F) ∉ (cP w).asIdeal) (hv' : Ideal.absNorm (cP w).asIdeal = ℓ)
    (hl : (ℓ : Ql p) ≠ 0) (s₁ s₂ : Multiset (Ql p)) (hc₁ : s₁.card = n) (hc₂ : s₂.card = n)
    (h₁ : UnitarySimilitudeShimura.hpoly n ℓ (fun k => φ (WeightedShifting.tv p n S w k true)) = (s₁.map fun a => X - C a).prod)
    (h₂ : UnitarySimilitudeShimura.hpoly n ℓ (fun k => φ (WeightedShifting.tv p n S (cP w) k false)) = (s₂.map fun a => X - C a).prod) :
    UnitarySimilitudeShimura.hpoly (2 * n) ℓ (fun k => UnitaryHeckeAlgebraTwist.twistedUnitarySatakeMap E φ i u (WeightedShifting.tu p (2 * n) S w k)) =
      ((s₁.map (· * (ℓ : Ql p) ^ ((n : ℤ) + u)) + s₂.map (· * (ℓ : Ql p) ^ (-u))).map fun a => X - C a).prod := by
  refine HeckePolynomialRootsResultant.hp_of_esymm _ _ _ _ (by simp [hc₁, hc₂]; omega) fun k hk => ?_
  refine HeckePolynomialRootsResultant.facRoots ℓ s₁ s₂ _ _ (fun k => UnitaryHeckeAlgebraTwist.twistedUnitarySatakeMap E φ i u (WeightedShifting.tu p (2 * n) S w k))
    (fun a b => (ℓ : Ql p) ^ (a * (n - b)) * (ℓ : Ql p) ^ (u * (a : ℤ)) * (ℓ : Ql p) ^ (-(u * (b : ℤ))))
    ((ℓ : Ql p) ^ ((n : ℤ) + u)) ((ℓ : Ql p) ^ (-u))
    (fun k hk => HeckePolynomialRootsResultant.esymm_of_hp n ℓ _ s₁ hc₁ h₁ (hc₁ ▸ hk))
    (fun k hk => HeckePolynomialRootsResultant.esymm_of_hp n ℓ _ s₂ hc₂ h₂ (hc₂ ▸ hk)) (fun a ha b hb => ?_) k ?_
  · exact UnitaryHeckeAlgebraTwist.pow_mul_zpow_rearrange hl u (hc₂ ▸ hb)
  · rw [hc₁, hc₂]; exact UnitaryHeckeAlgebraTwist.psi_val E φ i u w hwS hc hE hE' hp hv hp' hv' k hk

theorem place_ne (E : Eta p S) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hpS : UnitaryTraceFormula.ovP F p ⊆ S) (hℓ : Ell E ℓ)
    (j : ℕ) (u : ℤ) (i : ℕ) (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p) (hn : 0 < n) (h1 : (j : ℤ) ≤ |u|) (h2 : |u| ≤ j + n)
    (hG : Gen n j ℓ φ) {w : Pl F} (hw : (ℓ : 𝓞 F) ∈ w.asIdeal) :
    UnitaryHeckeAlgebraTwist.twistedUnitarySatakeMap E φ i u (WeightedShifting.heckeResultantGenericElement (2 * n) ℓ (WeightedShifting.tu p (2 * n) S w)) ≠ 0 := by
  obtain ⟨⟨hp1, hn1⟩, ⟨hp2, hn2⟩⟩ := LeviGenericLocus.not_mem_and_absNorm_eq_of_split_place E hS hpS hℓ hw
  have hwS : w ∉ S := fun h => hℓ.2.2.2 w h hw
  have hc : cP w ≠ w := AutomorphicCohomology.splitC_ne F ℓ hℓ.1 hℓ.2.1 w hw
  have hw' : (ℓ : 𝓞 F) ∈ (cP w).asIdeal := (UnitarySimilitudeShimura.E.nat_mem_cPl w ℓ).2 hw
  have hE : E.v w = 1 := by simp [Eta.v, hn1, hℓ.2.2.1]
  have hE' : E.v (cP w) = 1 := by simp [Eta.v, hn2, hℓ.2.2.1]
  have hl : (ℓ : Ql p) ≠ 0 := Nat.cast_ne_zero.2 hℓ.1.ne_zero
  have e := WeightedShifting.GeneratorPolynomialBaseChange.genN_map (UnitaryHeckeAlgebraTwist.twistedUnitarySatakeMap E φ i u).toRingHom (2 * n) ℓ (WeightedShifting.tu p (2 * n) S w)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e
  rw [e, WeightedShifting.heckeResultantGenericElement, UnitarySimilitudeShimura.CC.Pres_aeval]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => sub_ne_zero.2
    (ell_pow_ne hℓ.1 (by have := (Finset.mem_Icc.1 hk).1; omega))) ?_
  obtain ⟨s₁, hc₁, h₁⟩ := HeckePolynomialRootsResultant.exists_roots n ℓ (fun k => φ (WeightedShifting.tv p n S w k true)) (by simp [WeightedShifting.tv])
  obtain ⟨s₂, hc₂, h₂⟩ := HeckePolynomialRootsResultant.exists_roots n ℓ (fun k => φ (WeightedShifting.tv p n S (cP w) k false)) (by simp [WeightedShifting.tv])
  have hH : UnitarySimilitudeShimura.hpoly (2 * n) ℓ (⇑(UnitaryHeckeAlgebraTwist.twistedUnitarySatakeMap E φ i u) ∘ WeightedShifting.tu p (2 * n) S w) = _ :=
    rootsU E φ i u w hwS hc hE hE' hp1 hn1 hp2 hn2 hl s₁ s₂ hc₁ hc₂ h₁ h₂
  have r1 : ∀ x, RootAt φ ℓ w true x ↔ x ∈ s₁ := fun x => by unfold RootAt; rw [h₁, HeckePolynomialRootsResultant.isRoot_prod]
  have r2 : ∀ x, RootAt φ ℓ (cP w) false x ↔ x ∈ s₂ := fun x => by unfold RootAt; rw [h₂, HeckePolynomialRootsResultant.isRoot_prod]
  have t0 : (⇑(UnitaryHeckeAlgebraTwist.twistedUnitarySatakeMap E φ i u) ∘ WeightedShifting.tu p (2 * n) S w) 0 = 1 := by simp [WeightedShifting.tu]
  intro hres
  rw [HeckePolynomialRootsResultant.res_zero_iff (HeckePolynomialRootsResultant.hpoly_monic _ _ _ t0) (HeckePolynomialRootsResultant.hpoly_natDegree _ _ _ t0)
    (UnitarySimilitudeShimura.CC.natDeg_comp _ _ _ _)] at hres
  obtain ⟨x, hx1, hx2⟩ := hres
  have hx2' : (UnitarySimilitudeShimura.hpoly (2 * n) ℓ (⇑(UnitaryHeckeAlgebraTwist.twistedUnitarySatakeMap E φ i u) ∘ WeightedShifting.tu p (2 * n) S w)).IsRoot ((ℓ : Ql p) * x) := by
    simpa [IsRoot, eval_comp] using hx2
  rw [hH, HeckePolynomialRootsResultant.isRoot_prod] at hx1 hx2'
  have hL : (ℓ : Ql p) ^ ((n : ℤ) + u) ≠ 0 := zpow_ne_zero _ hl
  have hM : (ℓ : Ql p) ^ (-u) ≠ 0 := zpow_ne_zero _ hl
  rcases Multiset.mem_add.1 hx1 with ha | hb
  · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 ha
    rcases Multiset.mem_add.1 hx2' with ha' | hb'
    · obtain ⟨α', hα', he⟩ := Multiset.mem_map.1 ha'
      exact (hG w hw).1 true α' α ((r1 _).2 hα') ((r1 _).2 hα) (mul_right_cancel₀ hL (by rw [he]; ring))
    · obtain ⟨β, hβ, he⟩ := Multiset.mem_map.1 hb'
      refine (hG w hw).2 (-((n : ℤ) + 2 * u + 1)) α β
        (by rw [abs_neg]; exact abs_abs_sub_two_mul_le_four_mul_sq j u hn h1 h2 _ (Or.inl rfl)) ((r1 _).2 hα) ((r2 _).2 hβ) ?_
      rw [show -((n : ℤ) + 2 * u + 1) = -u - ((n : ℤ) + u + 1) by ring, zpow_sub₀ hl, zpow_add_one₀ hl]
      field_simp
      linear_combination -he
  · obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hb
    rcases Multiset.mem_add.1 hx2' with ha' | hb'
    · obtain ⟨α, hα, he⟩ := Multiset.mem_map.1 ha'
      refine (hG w hw).2 (1 - (n : ℤ) - 2 * u) α β
        (by rw [show (1 - (n : ℤ) - 2 * u) = -((n : ℤ) + 2 * u - 1) by ring, abs_neg]
            exact abs_abs_sub_two_mul_le_four_mul_sq j u hn h1 h2 _ (Or.inr rfl)) ((r1 _).2 hα) ((r2 _).2 hβ) ?_
      rw [show (1 - (n : ℤ) - 2 * u) = (-u + 1) - ((n : ℤ) + u) by ring, zpow_sub₀ hl, zpow_add_one₀ hl]
      field_simp
      linear_combination he
    · obtain ⟨β', hβ', he⟩ := Multiset.mem_map.1 hb'
      exact (hG (cP w) hw').1 false β' β ((r2 _).2 hβ') ((r2 _).2 hβ) (mul_right_cancel₀ hM (by rw [he]; ring))

theorem twE_satU_gen_ne_zero (E : Eta p S) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hpS : UnitaryTraceFormula.ovP F p ⊆ S) (hℓ : Ell E ℓ)
    (j : ℕ) (u : ℤ) (i : ℕ) (φ : HeckeRingGLAwayS p n S →ₐ[Ol p] Ql p) (hn : 0 < n) (h1 : (j : ℤ) ≤ |u|) (h2 : |u| ≤ j + n)
    (hG : Gen n j ℓ φ) : φ (twE E n i (WeightedShifting.siegelSatake p n S u (WeightedShifting.gen p (2 * n) S ℓ))) ≠ 0 := by
  have hfin : {w : Pl F | (ℓ : 𝓞 F) ∈ w.asIdeal}.Finite :=
    Set.finite_coe_iff.mp (AutomorphicCohomology.ConjugatePlacePairs.finite_over (E := F) hℓ.1)
  show UnitaryHeckeAlgebraTwist.twistedUnitarySatakeMap E φ i u (WeightedShifting.gen p (2 * n) S ℓ) ≠ 0
  rw [WeightedShifting.gen, finprod_mem_eq_finite_toFinset_prod _ hfin, map_prod]
  exact Finset.prod_ne_zero_iff.2 fun w hw =>
    place_ne E hS hpS hℓ j u i φ hn h1 h2 hG ((Set.Finite.mem_toFinset hfin).1 hw)

end TwistGenericLocus
end NonPolarizableAndCovers.J
end
end
section
noncomputable section
namespace NonPolarizableAndCovers.J

theorem genericLocusProperties_holds : GenericLocusProperties := by
  intro F _ _ p _ ι S E hS hpS
  exact ⟨AuxiliarySplitPrime.exists_ell E, fun ℓ j hℓ => ⟨fun n => HeckeGenericElement.isGen j hℓ.1,
    fun n u i φ hn h1 h2 hG => TwistGenericLocus.twE_satU_gen_ne_zero E hS hpS hℓ j u i φ hn h1 h2 hG,
    fun b c φ hb hc hG => LeviGenericLocus.gen_blocks_of_gen_comp_satL E hS hpS hℓ j φ hG⟩⟩

end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localComponentGL)
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ParahoricLevelNormality

theorem par_zero {F : Type} [Field F] [NumberField F] (w : Pl F) (n : ℕ) :
    TameTaylorWilesSystems.Par w (fun _ : Fin n => 0) = SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  rw [TameTaylorWilesSystems.Par, SymplecticTransfer.IntegralGLSubgroup]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, SymplecticTransfer.IsIntegralMatrix₃, NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.nle, lt_irrefl, false_imp_iff, implies_true, and_true]
  exact ⟨fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩, fun h i j => ⟨h.1 i j, h.2 i j⟩⟩

theorem Km_antitone {F : Type} [Field F] [NumberField F] {w : Pl F} {N a b : ℕ} (hb : b ≤ a) {x : GL (Fin N) (Fv F w)}
    (h : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N a) : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N b := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at *; exact SymplecticTransfer.principalCongruenceSubgroupGL_anti hb h


theorem cong_anti {F : Fld} [NumberField F] {n : ℕ} {S : Finset (Pl F)} {m m' : Pl F → ℕ} (hm : ∀ w, m w ≤ m' w) :
    WeightedShifting.cong n S m' ≤ WeightedShifting.cong n S m := fun x hx => by
  simp only [WeightedShifting.cong, Subgroup.mem_iInf, Subgroup.mem_comap] at hx ⊢
  exact fun w hw => Km_antitone (hm w) (hx w hw)

theorem mem_lev {F : Fld} [NumberField F] [IsCMField F] {n : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {a : Pl F}
    {o : Pl F → Fin n → ℕ} {x : GLq F n} : x ∈ lev n S m a o ↔
      (∀ w ∈ S, localComponentGL w (rationalToAdelicGL₅ F n x) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w)) ∧
      ∀ w, w = a ∨ w = cP a → localComponentGL w (rationalToAdelicGL₅ F n x) ∈ TameTaylorWilesSystems.Par w (o w) := by
  simp only [lev, WeightedShifting.cong, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.coe_comp,
    Function.comp_apply]

theorem lev_normal {F : Fld} [NumberField F] [IsCMField F] {n : ℕ} {S : Finset (Pl F)} {m m' : Pl F → ℕ} {a : Pl F}
    {o : Pl F → Fin n → ℕ} {g h : GLq F n} (hg : g ∈ lev n S m a o) (hh : h ∈ lev n S m' a o) :
    g * h * g⁻¹ ∈ lev n S m' a o := by
  rw [mem_lev] at *
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · simp only [map_mul, map_inv]
    exact WeightedShifting.SubspaceStabiliserConj.conj_mem_principalCongruence_of_level_zero (Km_antitone (Nat.zero_le _) (hg.1 w hw)) (hh.1 w hw)
  · simp only [map_mul, map_inv]
    exact mul_mem (mul_mem (hg.2 w hw) (hh.2 w hw)) (inv_mem (hg.2 w hw))

end ParahoricLevelNormality

theorem standardOrderParahorics_holds : StandardOrderParahorics := fun _ _ w n => ⟨ParahoricLevelNormality.par_zero w n, NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.iwahori_eq_iwahori.symm⟩

theorem levelBasicProperties_holds : LevelBasicProperties₂ := fun F _ _ p _ ι S a _ _ _ n o m m' hm => by
  refine ⟨inf_le_inf_right _ (ParahoricLevelNormality.cong_anti hm), ⟨fun x hx g => ?_⟩⟩
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  simpa using ParahoricLevelNormality.lev_normal g.2 hx

end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ParahoricLevelMembership
variable {F : Fld} [NumberField F] [IsCMField F] {w : Pl F}

def IsParahoricByNorm (w : Pl F) {n : ℕ} (o : Fin n → ℕ) (g : GL (Fin n) (Fv F w)) : Prop :=
  (∀ i j, ‖g.val i j‖ ≤ 1 ∧ ‖(g⁻¹).val i j‖ ≤ 1) ∧ ∀ i j, o j < o i → ‖g.val i j‖ ≤ (SymplecticTransfer.qv w)⁻¹

theorem mem_par_iff_isParahoricByNorm {n : ℕ} (o : Fin n → ℕ) (g : GL (Fin n) (Fv F w)) : g ∈ TameTaylorWilesSystems.Par w o ↔ IsParahoricByNorm w o g := by
  rw [ArithmeticGroupCohomology.LocalComponentCharacters.par_iff]
  simp only [IsParahoricByNorm, ← NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.nle, ← NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.nlt, SymplecticTransfer.norm_lt_one_iff]

theorem par_of_cong {n : ℕ} (o : Fin n → ℕ) {g : GL (Fin n) (Fv F w)} (h : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) 1) : g ∈ TameTaylorWilesSystems.Par w o := by
  rw [mem_par_iff_isParahoricByNorm]
  have hi := (SymplecticTransfer.mem_integralGLSubgroup.1 (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 1 h))
  refine ⟨fun i j => ⟨hi.1 i j, hi.2 i j⟩, fun i j hij => ?_⟩
  have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
  have := h.1 i j
  rwa [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero, pow_one] at this

abbrev phi (w : Pl F) : F →+* Fv F w := (AutomorphicRepresentationsGL.ev w).comp (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))

theorem cmp_val {n : ℕ} (g : GLq F n) : (localComponentGL w (rationalToAdelicGL₅ F n g)).val = g.val.map (phi w) := rfl

theorem blkD_mem_par {b c : ℕ} (o : Fin (b + c) → ℕ) (X : GL (Fin b) (Fv F w)) (Z : GL (Fin c) (Fv F w))
    (hX : X ∈ TameTaylorWilesSystems.Par w (fun i => o (Fin.castAdd c i))) (hZ : Z ∈ TameTaylorWilesSystems.Par w (fun i => o (Fin.natAdd b i))) :
    AutomorphicCohomology.blockDiagonalGL b c (X, Z) ∈ TameTaylorWilesSystems.Par w o := by
  rw [mem_par_iff_isParahoricByNorm] at *
  have hq : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ := (SymplecticTransfer.inv_residueCard_pos₂ w).le
  unfold IsParahoricByNorm at *
  rw [WeightedShifting.BlockProjectionSurjective.blk_inv]
  refine ⟨fun i j => ?_, fun i j hij => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [AutomorphicCohomology.BlockCongruences.blk_cc]; exact hX.1 i j
    · simp [AutomorphicCohomology.BlockCongruences.blockDiagonalGL_castAdd_natAdd]
    · simp [AutomorphicCohomology.BlockCongruences.blockDiagonalGL_natAdd_castAdd]
    · simp only [AutomorphicCohomology.BlockCongruences.blk_nn]; exact hZ.1 i j
  · revert hij
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij; simp only [AutomorphicCohomology.BlockCongruences.blk_cc]; exact hX.2 i j hij
    · intro hij; simp only [AutomorphicCohomology.BlockCongruences.blockDiagonalGL_castAdd_natAdd, norm_zero]; exact hq
    · intro hij; simp only [AutomorphicCohomology.BlockCongruences.blockDiagonalGL_natAdd_castAdd, norm_zero]; exact hq
    · intro hij; simp only [AutomorphicCohomology.BlockCongruences.blk_nn]; exact hZ.2 i j hij

theorem par_top {b c : ℕ} (o : Fin (b + c) → ℕ) (G : GL (Fin (b + c)) (Fv F w)) (X : GL (Fin b) (Fv F w))
    (hG : G ∈ TameTaylorWilesSystems.Par w o) (hX : ∀ i j, X.val i j = G.val (Fin.castAdd c i) (Fin.castAdd c j))
    (hXi : ∀ i j, (X⁻¹).val i j = (G⁻¹).val (Fin.castAdd c i) (Fin.castAdd c j)) :
    X ∈ TameTaylorWilesSystems.Par w (fun i => o (Fin.castAdd c i)) := by
  rw [mem_par_iff_isParahoricByNorm] at *
  refine ⟨fun i j => ?_, fun i j hij => ?_⟩
  · rw [hX, hXi]; exact hG.1 _ _
  · rw [hX]; exact hG.2 _ _ hij

theorem par_bot {b c : ℕ} (o : Fin (b + c) → ℕ) (G : GL (Fin (b + c)) (Fv F w)) (X : GL (Fin c) (Fv F w))
    (hG : G ∈ TameTaylorWilesSystems.Par w o) (hX : ∀ i j, X.val i j = G.val (Fin.natAdd b i) (Fin.natAdd b j))
    (hXi : ∀ i j, (X⁻¹).val i j = (G⁻¹).val (Fin.natAdd b i) (Fin.natAdd b j)) :
    X ∈ TameTaylorWilesSystems.Par w (fun i => o (Fin.natAdd b i)) := by
  rw [mem_par_iff_isParahoricByNorm] at *
  refine ⟨fun i j => ?_, fun i j hij => ?_⟩
  · rw [hX, hXi]; exact hG.1 _ _
  · rw [hX]; exact hG.2 _ _ hij

theorem sum_bd {ι : Type} [Fintype ι] (f g : ι → Fv F w) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k, (‖f k‖ ≤ r ∧ ‖g k‖ ≤ 1) ∨ (‖f k‖ ≤ 1 ∧ ‖g k‖ ≤ r)) : ‖∑ k, f k * g k‖ ≤ r :=
  SymplecticTransfer.norm_sum_le_of_le_local _ _ hr fun k _ => by
    rw [norm_mul]
    rcases h k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa using mul_le_mul h1 h2 (norm_nonneg _) hr
    · simpa using mul_le_mul h1 h2 (norm_nonneg _) zero_le_one

def Lo {b c : ℕ} (oi : Fin b → ℕ) (oj : Fin c → ℕ) (M : Matrix (Fin b) (Fin c) (Fv F w)) : Prop :=
  ∀ i j, oj j < oi i → ‖M i j‖ ≤ (SymplecticTransfer.qv w)⁻¹

theorem lo_mulR {b c : ℕ} (oi : Fin b → ℕ) (oj : Fin c → ℕ) (M : Matrix (Fin b) (Fin c) (Fv F w))
    (Y : GL (Fin c) (Fv F w)) (hM : SymplecticTransfer.IsIntegralMatrix₃ w M) (hL : Lo oi oj M) (hY : Y ∈ TameTaylorWilesSystems.Par w oj) :
    SymplecticTransfer.IsIntegralMatrix₃ w (M * Y.val) ∧ Lo oi oj (M * Y.val) := by
  rw [mem_par_iff_isParahoricByNorm] at hY
  refine ⟨fun i j => ?_, fun i j hij => ?_⟩
  · rw [Matrix.mul_apply]; exact sum_bd _ _ zero_le_one fun k => Or.inl ⟨hM i k, (hY.1 k j).1⟩
  · rw [Matrix.mul_apply]
    refine sum_bd _ _ (SymplecticTransfer.inv_residueCard_pos₂ w).le fun k => ?_
    by_cases h : oj k < oi i
    · exact Or.inl ⟨hL i k h, (hY.1 k j).1⟩
    · exact Or.inr ⟨hM i k, hY.2 k j (by omega)⟩

theorem lo_mulL {b c : ℕ} (oi : Fin b → ℕ) (oj : Fin c → ℕ) (X : GL (Fin b) (Fv F w))
    (M : Matrix (Fin b) (Fin c) (Fv F w)) (hX : X ∈ TameTaylorWilesSystems.Par w oi) (hM : SymplecticTransfer.IsIntegralMatrix₃ w M) (hL : Lo oi oj M) :
    SymplecticTransfer.IsIntegralMatrix₃ w (X.val * M) ∧ Lo oi oj (X.val * M) := by
  rw [mem_par_iff_isParahoricByNorm] at hX
  refine ⟨fun i j => ?_, fun i j hij => ?_⟩
  · rw [Matrix.mul_apply]; exact sum_bd _ _ zero_le_one fun k => Or.inl ⟨(hX.1 i k).1, hM k j⟩
  · rw [Matrix.mul_apply]
    refine sum_bd _ _ (SymplecticTransfer.inv_residueCard_pos₂ w).le fun k => ?_
    by_cases h : oi k < oi i
    · exact Or.inl ⟨hX.2 i k h, hM k j⟩
    · exact Or.inr ⟨(hX.1 i k).1, hL k j (by omega)⟩

theorem norm_mul_entry_le_of_intM_right {b c : ℕ} {r : ℝ} (hr : 0 ≤ r) (M : Matrix (Fin b) (Fin c) (Fv F w)) (N : Matrix (Fin c) (Fin c) (Fv F w))
    (hM : ∀ i j, ‖M i j‖ ≤ r) (hN : SymplecticTransfer.IsIntegralMatrix₃ w N) : ∀ i j, ‖(M * N) i j‖ ≤ r := fun i j => by
  rw [Matrix.mul_apply]; exact sum_bd _ _ hr fun k => Or.inl ⟨hM i k, hN k j⟩

theorem norm_mul_entry_le_of_intM_left {b c : ℕ} {r : ℝ} (hr : 0 ≤ r) (N : Matrix (Fin b) (Fin b) (Fv F w)) (M : Matrix (Fin b) (Fin c) (Fv F w))
    (hN : SymplecticTransfer.IsIntegralMatrix₃ w N) (hM : ∀ i j, ‖M i j‖ ≤ r) : ∀ i j, ‖(N * M) i j‖ ≤ r := fun i j => by
  rw [Matrix.mul_apply]; exact sum_bd _ _ hr fun k => Or.inr ⟨hN i k, hM k j⟩

theorem cmp_inv {n : ℕ} (g : GLq F n) : (localComponentGL w (rationalToAdelicGL₅ F n g))⁻¹ = localComponentGL w (rationalToAdelicGL₅ F n g⁻¹) := by
  rw [map_inv, map_inv]

theorem lp_iff (p : ℕ) {b c : ℕ} (a : Pl F) (o : Pl F → Fin (b + c) → ℕ) (m : Pl F → ℕ) (X : Matrix (Fin b) (Fin c) F) :
    ParabolicBlockLatticeData.UpperRightBlockLevel p a o m X ↔ (∀ w ∈ UnitaryTraceFormula.ovP F p, ∀ i j, ‖(X.map (phi w)) i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w) ∧
      ∀ w, w = a ∨ w = cP a → Lo (firstBlockOrders o w) (oR o w) (X.map (phi w)) := by
  constructor
  · intro h
    refine ⟨fun w hw i j => (h i j).1 w hw, fun w hw i j hl => ?_⟩
    have := (h i j).2 w hw hl
    simp only [WeightedShifting.UnipotentCoordinateStatements.Sm, pow_one] at this
    exact this
  · intro h i j
    refine ⟨fun w hw => h.1 w hw i j, fun w hw hl => ?_⟩
    simp only [WeightedShifting.UnipotentCoordinateStatements.Sm, pow_one]
    exact h.2 w hw i j hl

end ParahoricLevelMembership
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace LeviProjectionSurjective
open ParabolicBlockLatticeData ParahoricLevelMembership
variable {F : Fld} [NumberField F] [IsCMField F] {b c : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {a : Pl F}
  {o : Pl F → Fin (b + c) → ℕ} {σ : Finset ℕ}

theorem faceGroup_le : FaceGroup b c S m a o σ ≤ WeightedShifting.faceCongruenceSubgroup b c S m σ := inf_le_inf_right _ inf_le_left

variable (b c S m a o σ) in
def pi0 : ↥(FaceGroup b c S m a o σ) →* ↥(WeightedShifting.cong b S m) × ↥(WeightedShifting.cong c S m ⊓ AutomorphicCohomology.standardParabolic F c σ) :=
  (WeightedShifting.BlockProjectionSurjective.piB b c S m σ).comp (Subgroup.inclusion faceGroup_le)

theorem pi0_inv1 (γ : ↥(FaceGroup b c S m a o σ)) : ((pi0 b c S m a o σ γ).1.1)⁻¹ = (pi0 b c S m a o σ γ⁻¹).1.1 := by
  rw [map_inv]; rfl

theorem pi0_inv2 (γ : ↥(FaceGroup b c S m a o σ)) : ((pi0 b c S m a o σ γ).2.1)⁻¹ = (pi0 b c S m a o σ γ⁻¹).2.1 := by
  rw [map_inv]; rfl

theorem par1 (γ : ↥(FaceGroup b c S m a o σ)) (w : Pl F) (hw : w = a ∨ w = cP a) :
    localComponentGL w (rationalToAdelicGL₅ F b (pi0 b c S m a o σ γ).1.1) ∈ TameTaylorWilesSystems.Par w (firstBlockOrders o w) := by
  have hG := (ParahoricLevelNormality.mem_lev.1 γ.2.1).2 w hw
  refine par_top (o w) _ _ hG (fun i j => rfl) (fun i j => ?_)
  rw [cmp_inv, cmp_inv, pi0_inv1]; rfl

theorem cmpGL_pi0_snd_mem_par (γ : ↥(FaceGroup b c S m a o σ)) (w : Pl F) (hw : w = a ∨ w = cP a) :
    localComponentGL w (rationalToAdelicGL₅ F c (pi0 b c S m a o σ γ).2.1) ∈ TameTaylorWilesSystems.Par w (oR o w) := by
  have hG := (ParahoricLevelNormality.mem_lev.1 γ.2.1).2 w hw
  refine par_bot (o w) _ _ hG (fun i j => rfl) (fun i j => ?_)
  rw [cmp_inv, cmp_inv, pi0_inv2]; rfl

theorem mem1 (γ : ↥(FaceGroup b c S m a o σ)) : (pi0 b c S m a o σ γ).1.1 ∈ lev b S m a (firstBlockOrders o) :=
  ⟨(pi0 b c S m a o σ γ).1.2, Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun hw =>
    Subgroup.mem_comap.2 (par1 γ w hw)⟩

theorem mem2 (γ : ↥(FaceGroup b c S m a o σ)) : (pi0 b c S m a o σ γ).2.1 ∈ lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ :=
  ⟨⟨(pi0 b c S m a o σ γ).2.2.1, Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun hw =>
    Subgroup.mem_comap.2 (cmpGL_pi0_snd_mem_par γ w hw)⟩, (pi0 b c S m a o σ γ).2.2.2⟩

variable (b c S m a o σ) in
def piW : ↥(FaceGroup b c S m a o σ) →* ParabolicLeviQuotient b c S m a o σ :=
  ((((WeightedShifting.cong b S m).subtype.comp ((MonoidHom.fst _ _).comp (pi0 b c S m a o σ))).codRestrict _ mem1).prod
    (((WeightedShifting.cong c S m ⊓ AutomorphicCohomology.standardParabolic F c σ).subtype.comp ((MonoidHom.snd _ _).comp (pi0 b c S m a o σ))).codRestrict _ mem2))

theorem isDiagonalBlockPair_piW (γ : ↥(FaceGroup b c S m a o σ)) : IsDiagonalBlockPair γ.1 (piW b c S m a o σ γ).1.1 (piW b c S m a o σ γ).2.1 := ⟨rfl, rfl⟩

theorem blk_lev {x : GLq F b} {z : GLq F c} (hx : x ∈ lev b S m a (firstBlockOrders o)) (hz : z ∈ lev c S m a (oR o) ⊓ AutomorphicCohomology.standardParabolic F c σ) :
    AutomorphicCohomology.blockDiagonalGL b c (x, z) ∈ FaceGroup b c S m a o σ := by
  have e1 : rationalToAdelicGL₅ F (b + c) (AutomorphicCohomology.blockDiagonalGL b c (x, z)) = AutomorphicCohomology.blockDiagonalGL b c (rationalToAdelicGL₅ F b x, rationalToAdelicGL₅ F c z) := AutomorphicCohomology.BlockMatrixDecomposition.map_blockDiagonalGL _ x z
  have hq : AutomorphicCohomology.blockDiagonalGL b c (x, z) ∈ WeightedShifting.faceCongruenceSubgroup b c S m σ := by
    refine ⟨(WeightedShifting.BlockProjectionSurjective.mem_congruenceSubgroup_iff₄ _).2 fun w hw => ?_, AutomorphicCohomology.UnipotentCoordinateConjugation.sec_mem (x, ⟨z, hz.2⟩)⟩
    have hx' := (WeightedShifting.BlockProjectionSurjective.mem_congruenceSubgroup_iff₄ x).1 hx.1 w hw
    have hz' := (WeightedShifting.BlockProjectionSurjective.mem_congruenceSubgroup_iff₄ z).1 hz.1.1 w hw
    refine ⟨?_, ?_⟩
    · rw [e1, AutomorphicCohomology.LeviImageOfLevel.cmp_blk]; exact AutomorphicCohomology.BlockCongruences.cong_blk hx'.1 hz'.1
    · rw [e1, WeightedShifting.BlockProjectionSurjective.blk_inv, AutomorphicCohomology.LeviImageOfLevel.cmp_blk]; exact AutomorphicCohomology.BlockCongruences.cong_blk hx'.2 hz'.2
  refine ⟨⟨hq.1, Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun hw => Subgroup.mem_comap.2 ?_⟩, hq.2⟩
  show localComponentGL w (rationalToAdelicGL₅ F (b + c) (AutomorphicCohomology.blockDiagonalGL b c (x, z))) ∈ _
  have e2 : localComponentGL w (AutomorphicCohomology.blockDiagonalGL b c (rationalToAdelicGL₅ F b x, rationalToAdelicGL₅ F c z)) =
      AutomorphicCohomology.blockDiagonalGL b c (localComponentGL w (rationalToAdelicGL₅ F b x), localComponentGL w (rationalToAdelicGL₅ F c z)) := AutomorphicCohomology.BlockMatrixDecomposition.map_blockDiagonalGL (AutomorphicRepresentationsGL.ev w) _ _
  rw [e1, e2]
  exact blkD_mem_par (o w) _ _ ((ParahoricLevelNormality.mem_lev.1 hx).2 w hw) ((ParahoricLevelNormality.mem_lev.1 hz.1).2 w hw)

theorem piW_surjective : Function.Surjective (piW b c S m a o σ) := by
  rintro ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
  refine ⟨⟨_, blk_lev hx hz⟩, Prod.ext (Subtype.ext (Units.ext (Matrix.ext fun i j => ?_)))
    (Subtype.ext (Units.ext (Matrix.ext fun i j => ?_)))⟩
  · exact AutomorphicCohomology.BlockCongruences.blk_cc x z i j
  · exact AutomorphicCohomology.BlockCongruences.blk_nn x z i j

end LeviProjectionSurjective
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace LeviActionMatrixEntries
open ParabolicBlockLatticeData IntegerRingLatticeBasis
variable {F : Fld} [NumberField F]
def al {b c : ℕ} (θ : Fin b → Fin c → F) (x₁ : Matrix (Fin b) (Fin b) F) (y₂ : Matrix (Fin c) (Fin c) F)
    (u v : Fin b × Fin c) : F :=
  x₁ u.1 v.1 * y₂ v.2 u.2 * θ v.1 v.2 / θ u.1 u.2
theorem sum_al_mul_al {b c : ℕ} {θ : Fin b → Fin c → F} (hθ : ∀ i j, θ i j ≠ 0) (x₁ x₁' : Matrix (Fin b) (Fin b) F)
    (y₂ y₂' : Matrix (Fin c) (Fin c) F) (u v : Fin b × Fin c) :
    ∑ w, al θ x₁ y₂ u w * al θ x₁' y₂' w v = al θ (x₁ * x₁') (y₂' * y₂) u v := by
  simp only [al, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 := hθ k l
  have h2 := hθ u.1 u.2
  field_simp
theorem al_one_one_eq_ite {b c : ℕ} {θ : Fin b → Fin c → F} (hθ : ∀ i j, θ i j ≠ 0) (u v : Fin b × Fin c) :
    al θ 1 1 u v = if u = v then 1 else 0 := by
  unfold al
  by_cases h : u = v
  · subst h; simp [div_self (hθ _ _)]
  · rw [if_neg h]
    have : u.1 ≠ v.1 ∨ u.2 ≠ v.2 := by
      by_contra h'; push Not at h'; exact h (Prod.ext h'.1 h'.2)
    rcases this with h1 | h2
    · simp [Matrix.one_apply_ne h1]
    · simp [Matrix.one_apply_ne (Ne.symm h2)]
abbrev phi (w : Pl F) : F →+* Fv F w := (AutomorphicRepresentationsGL.ev w).comp (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
variable [IsCMField F]
theorem mem_par_iff_norm_entries {w : Pl F} {n : ℕ} (o : Fin n → ℕ) (g : GL (Fin n) (Fv F w)) : g ∈ TameTaylorWilesSystems.Par w o ↔
    (∀ i j, ‖g.val i j‖ ≤ 1 ∧ ‖(g⁻¹).val i j‖ ≤ 1) ∧ ∀ i j, o j < o i → ‖g.val i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ := by
  rw [ArithmeticGroupCohomology.LocalComponentCharacters.par_iff]
  simp only [← NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.nle, ← NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.nlt, SymplecticTransfer.norm_lt_one_iff]
theorem lev_int {n : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {a : Pl F} {o : Pl F → Fin n → ℕ} {x : GLq F n}
    (hx : x ∈ lev n S m a o) {w : Pl F} (hw : w ∈ S) (i j : Fin n) : ‖phi w (x.val i j)‖ ≤ 1 := by
  have h := (ParahoricLevelNormality.mem_lev.1 hx).1 w hw
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at h
  exact (SymplecticTransfer.mem_integralGLSubgroup.1 (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ h)).1 i j
theorem lev_small {n : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {a : Pl F} {o : Pl F → Fin n → ℕ} {x : GLq F n}
    (hx : x ∈ lev n S m a o) {w : Pl F} (hw : w ∈ S) (i j : Fin n) :
    ‖phi w (x.val i j) - (if i = j then 1 else 0)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w := by
  have h := (ParahoricLevelNormality.mem_lev.1 hx).1 w hw
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at h
  have e : phi w (x.val i j) = (localComponentGL w (rationalToAdelicGL₅ F n x)).val i j := rfl
  rw [e]
  have := h.1 i j
  rwa [Matrix.sub_apply, Matrix.one_apply] at this
theorem lev_par {n : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {a : Pl F} {o : Pl F → Fin n → ℕ} {x : GLq F n}
    (hx : x ∈ lev n S m a o) {w : Pl F} (hw : w = a ∨ w = cP a) (i j : Fin n) (h : o w j < o w i) :
    ‖phi w (x.val i j)‖ ≤ (SymplecticTransfer.qv w)⁻¹ :=
  ((mem_par_iff_norm_entries _ _).1 ((ParahoricLevelNormality.mem_lev.1 hx).2 w hw)).2 i j h
end LeviActionMatrixEntries
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace LeviActionEntryIntegrality
open ParabolicBlockLatticeData IntegerRingLatticeBasis LeviActionMatrixEntries
variable {F : Fld} [NumberField F] [IsCMField F]
theorem norm_phi_al {b c : ℕ} (w : Pl F) (θ : Fin b → Fin c → F) (x₁ : Matrix (Fin b) (Fin b) F) (y₂ : Matrix (Fin c) (Fin c) F)
    (u v : Fin b × Fin c) : ‖phi w (al θ x₁ y₂ u v)‖ =
      ‖phi w (x₁ u.1 v.1)‖ * ‖phi w (y₂ v.2 u.2)‖ * ‖phi w (θ v.1 v.2)‖ / ‖phi w (θ u.1 u.2)‖ := by
  simp only [al, map_mul, map_div₀, norm_mul, norm_div]
theorem q_pos (w : Pl F) : 0 < (SymplecticTransfer.qv w)⁻¹ := SymplecticTransfer.inv_residueCard_pos₂ w
theorem q_le (w : Pl F) : (SymplecticTransfer.qv w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le
theorem qv_inv_pow_le_one₂ (w : Pl F) (e : ℕ) : (SymplecticTransfer.qv w)⁻¹ ^ e ≤ 1 := pow_le_one₀ (q_pos w).le (q_le w)
theorem norm_phi_al_le_one {b c : ℕ} {p : ℕ} {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ} {θ : Fin b → Fin c → F}
    (hθ : HasPrescribedNorms p a o (fun _ => 0) θ) (hp : UnitaryTraceFormula.ovP F p ⊆ S) {x₁ : GLq F b} (h₁ : x₁ ∈ maximalLevel b S a (firstBlockOrders o))
    {x₂ : GLq F c} (h₂ : x₂ ∈ maximalLevel c S a (oR o)) {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F p) (u v : Fin b × Fin c) :
    ‖phi w (al θ x₁.val (x₂⁻¹).val u v)‖ ≤ 1 := by
  have h₂' : x₂⁻¹ ∈ maximalLevel c S a (oR o) := inv_mem h₂
  have A1 := lev_int h₁ (hp hw) u.1 v.1
  have A2 := lev_int h₂' (hp hw) v.2 u.2
  have hq := q_pos w
  have hq1 := q_le w
  have t1 : ‖phi w (θ v.1 v.2)‖ = _ := (hθ v.1 v.2).2.2 w hw
  have t2 : ‖phi w (θ u.1 u.2)‖ = _ := (hθ u.1 u.2).2.2 w hw
  rw [norm_phi_al, t1, t2]
  have n1 := norm_nonneg (phi w (x₁.val u.1 v.1))
  have n2 := norm_nonneg (phi w ((x₂⁻¹).val v.2 u.2))
  unfold req
  by_cases hwa : w = a ∨ w = cP a
  · simp only [if_pos hwa]
    by_cases cu : o w (Fin.natAdd b u.2) < o w (Fin.castAdd c u.1)
    · by_cases cv : o w (Fin.natAdd b v.2) < o w (Fin.castAdd c v.1)
      · simp only [if_pos cu, if_pos cv, pow_one]
        rw [mul_div_assoc, div_self hq.ne', mul_one]
        exact mul_le_one₀ A1 n2 A2
      · simp only [if_pos cu, if_neg cv, pow_one, pow_zero, mul_one]
        rw [div_le_one hq]
        by_cases hk : o w (Fin.castAdd c v.1) < o w (Fin.castAdd c u.1)
        · have := lev_par h₁ hwa u.1 v.1 hk
          calc _ ≤ (SymplecticTransfer.qv w)⁻¹ * 1 := mul_le_mul this A2 n2 hq.le
            _ = _ := mul_one _
        · have hk' : o w (Fin.natAdd b u.2) < o w (Fin.natAdd b v.2) := by omega
          have := lev_par h₂' hwa v.2 u.2 hk'
          calc _ ≤ 1 * (SymplecticTransfer.qv w)⁻¹ := mul_le_mul A1 this n2 zero_le_one
            _ = _ := one_mul _
    · simp only [if_neg cu, pow_zero, div_one]
      split_ifs
      · rw [pow_one]
        calc _ ≤ 1 * 1 * 1 := mul_le_mul (by rw [mul_one]; exact mul_le_one₀ A1 n2 A2) hq1 hq.le (by norm_num)
          _ = 1 := by ring
      · rw [pow_zero, mul_one]; exact mul_le_one₀ A1 n2 A2
  · simp only [if_neg hwa, pow_zero, div_one, mul_one]
    exact mul_le_one₀ A1 n2 A2
theorem norm_al_sub_ite_le {b c : ℕ} {p : ℕ} {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ} {θ : Fin b → Fin c → F}
    (hθ : HasPrescribedNorms p a o (fun _ => 0) θ) (hp : UnitaryTraceFormula.ovP F p ⊆ S) {m : Pl F → ℕ} {x₁ : GLq F b} (h₁ : x₁ ∈ lev b S m a (firstBlockOrders o))
    {x₂ : GLq F c} (h₂ : x₂ ∈ lev c S m a (oR o)) {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F p) (hwa : w ≠ a) (hwc : w ≠ cP a)
    (u v : Fin b × Fin c) :
    ‖phi w (al θ x₁.val (x₂⁻¹).val u v - if u = v then 1 else 0)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w := by
  have h₂' : x₂⁻¹ ∈ lev c S m a (oR o) := inv_mem h₂
  have hn : ¬ (w = a ∨ w = cP a) := by tauto
  have ht : ∀ i j, ‖phi w (θ i j)‖ = 1 := fun i j => by
    have t : ‖phi w (θ i j)‖ = _ := (hθ i j).2.2 w hw
    rw [t]; unfold req; simp [if_neg hn]
  have hθ0 : ∀ i j, phi w (θ i j) ≠ 0 := fun i j h => by have := ht i j; rw [h, norm_zero] at this; exact zero_ne_one this
  have E1 := lev_small h₁ (hp hw) u.1 v.1
  have E2 := lev_small h₂' (hp hw) v.2 u.2
  have I1 := lev_int h₁ (hp hw) u.1 v.1
  have I2 := lev_int h₂' (hp hw) v.2 u.2
  have hr0 : 0 ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w := pow_nonneg (q_pos w).le _
  have hr1 : (SymplecticTransfer.qv w)⁻¹ ^ m w ≤ 1 := qv_inv_pow_le_one₂ w _
  by_cases huv : u = v
  · subst huv
    have key : al θ x₁.val (x₂⁻¹).val u u = x₁.val u.1 u.1 * (x₂⁻¹).val u.2 u.2 := by
      unfold al; rw [mul_div_assoc, div_self (hθ u.1 u.2).1, mul_one]
    rw [if_pos rfl] at E1 E2
    rw [if_pos rfl, key, map_sub, map_one, map_mul]
    set e1 := phi w (x₁.val u.1 u.1) - 1
    set e2 := phi w ((x₂⁻¹).val u.2 u.2) - 1
    have : phi w (x₁.val u.1 u.1) * phi w ((x₂⁻¹).val u.2 u.2) - 1 = e1 + e2 + e1 * e2 := by
      simp only [e1, e2]; ring
    rw [this]
    refine SymplecticTransfer.norm_add_le_of_le_local (SymplecticTransfer.norm_add_le_of_le_local E1 E2) ?_
    rw [norm_mul]
    calc _ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w * 1 := mul_le_mul E1 (E2.trans hr1) (norm_nonneg _) hr0
      _ = _ := mul_one _
  · rw [if_neg huv, sub_zero, norm_phi_al, ht, ht, div_one, mul_one]
    by_cases h1 : u.1 = v.1
    · have h2 : v.2 ≠ u.2 := fun h => huv (Prod.ext h1 h.symm)
      rw [if_neg h2, sub_zero] at E2
      calc _ ≤ 1 * (SymplecticTransfer.qv w)⁻¹ ^ m w := mul_le_mul I1 E2 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [if_neg h1, sub_zero] at E1
      calc _ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w * 1 := mul_le_mul E1 I2 (norm_nonneg _) hr0
        _ = _ := mul_one _
end LeviActionEntryIntegrality
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace IdempotentCoordinateMatrices
open ParabolicBlockLatticeData IntegerRingLatticeBasis LocallyIntegralElements LeviActionMatrixEntries LeviActionEntryIntegrality WeightedShifting.LatticeCoordReductionModPrimePower
theorem idem_mul {R : Type} [Ring R] {e m m' : R} (he : e * e = e) (h1 : e * m = m * e) :
    (e * m + (1 - e)) * (e * m' + (1 - e)) = e * (m * m') + (1 - e) := by
  have h3 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h4 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h5 : (1 - e) * (1 - e) = 1 - e := by rw [sub_mul, one_mul, h3, sub_zero]
  have t1 : e * m * (e * m') = e * (m * m') := by
    rw [← mul_assoc, mul_assoc e m e, ← h1, ← mul_assoc, he, mul_assoc]
  have t2 : e * m * (1 - e) = 0 := by rw [h1, mul_assoc, h3, mul_zero]
  have t3 : (1 - e) * (e * m') = 0 := by rw [← mul_assoc, h4, zero_mul]
  rw [add_mul, mul_add, mul_add, t1, t2, t3, h5, add_zero, zero_add]
variable {F : Fld} [NumberField F]
def RationalActionBlocks {b c : ℕ} (θ : Fin b → Fin c → F) (x₁ : Matrix (Fin b) (Fin b) F) (y₂ : Matrix (Fin c) (Fin c) F) :
    Matrix (Fin b × Fin c) (Fin b × Fin c) (Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℚ) :=
  fun u v => mu F (al θ x₁ y₂ u v)
theorem mQ_mul_mQ {b c : ℕ} {θ : Fin b → Fin c → F} (hθ : ∀ i j, θ i j ≠ 0) (x₁ x₁' : Matrix (Fin b) (Fin b) F)
    (y₂ y₂' : Matrix (Fin c) (Fin c) F) : RationalActionBlocks θ x₁ y₂ * RationalActionBlocks θ x₁' y₂' = RationalActionBlocks θ (x₁ * x₁') (y₂' * y₂) := by
  ext1 u v
  simp only [Matrix.mul_apply, RationalActionBlocks, ← map_mul, ← map_sum, sum_al_mul_al hθ]
theorem mQ_one_one {b c : ℕ} {θ : Fin b → Fin c → F} (hθ : ∀ i j, θ i j ≠ 0) : RationalActionBlocks θ (1 : Matrix (Fin b) (Fin b) F) 1 = 1 := by
  ext1 u v
  simp only [RationalActionBlocks, al_one_one_eq_ite hθ, Matrix.one_apply]
  split_ifs <;> simp
variable {p : ℕ} [Fact p.Prime]
def PadicActionBlocks (p : ℕ) [Fact p.Prime] {b c : ℕ} (θ : Fin b → Fin c → F) (x₁ : Matrix (Fin b) (Fin b) F)
    (y₂ : Matrix (Fin c) (Fin c) F) :
    Matrix (Fin b × Fin c) (Fin b × Fin c) (Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p]) :=
  fun u v => (mu F (al θ x₁ y₂ u v)).map (zp p)
def IdempotentBlockDiagonal {b c : ℕ} (E : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p]) :
    Matrix (Fin b × Fin c) (Fin b × Fin c) (Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p]) :=
  Matrix.diagonal fun _ => E
def IdempotentCutActionBlocks {b c : ℕ} (E : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p]) (θ : Fin b → Fin c → F)
    (x₁ : Matrix (Fin b) (Fin b) F) (y₂ : Matrix (Fin c) (Fin c) F) :
    Matrix (Fin b × Fin c) (Fin b × Fin c) (Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p]) :=
  IdempotentBlockDiagonal E * PadicActionBlocks p θ x₁ y₂ + (1 - IdempotentBlockDiagonal E)
abbrev cB (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [DecidableEq I] (d : ℕ) :
    Matrix I I (Matrix (Fin d) (Fin d) ℤ_[p]) →+* Matrix I I (Matrix (Fin d) (Fin d) ℚ_[p]) :=
  (PadicInt.Coe.ringHom.mapMatrix).mapMatrix
theorem cB_injective (I : Type) [Fintype I] [DecidableEq I] (d : ℕ) : Function.Injective (cB p I d) := by
  intro X Y h
  ext u v r s
  have := congrFun (congrFun (congrFun (congrFun h u) v) r) s
  exact Subtype.ext this
abbrev ratToPadicBlockMatrix (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [DecidableEq I] (d : ℕ) :
    Matrix I I (Matrix (Fin d) (Fin d) ℚ) →+* Matrix I I (Matrix (Fin d) (Fin d) ℚ_[p]) :=
  ((Rat.castHom ℚ_[p]).mapMatrix).mapMatrix
theorem cB_mZ_eq_qB_mQ {b c : ℕ} {θ : Fin b → Fin c → F} {x₁ : Matrix (Fin b) (Fin b) F} {y₂ : Matrix (Fin c) (Fin c) F}
    (h : ∀ u v r s, Good p ((mu F (al θ x₁ y₂ u v)) r s)) :
    cB p _ _ (PadicActionBlocks p θ x₁ y₂) = ratToPadicBlockMatrix p _ _ (RationalActionBlocks θ x₁ y₂) := by
  ext u v r s
  simp only [cB, ratToPadicBlockMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, PadicActionBlocks, RationalActionBlocks]
  exact coe_zp_eq_ratCast (h u v r s)
end IdempotentCoordinateMatrices
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace UnipotentLatticeAction
open ParabolicBlockLatticeData IntegerRingLatticeBasis LocallyIntegralElements LeviActionMatrixEntries LeviActionEntryIntegrality IdempotentCoordinateMatrices WeightedShifting.LatticeCoordReductionModPrimePower
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem sm_zero_bZ (w : Pl F) (s : Fin (Module.finrank ℚ F)) : WeightedShifting.UnipotentCoordinateStatements.Sm w 0 (bZ F s) := by
  rw [sm_zero_iff_valuation_le_one]
  have e : bZ F s = algebraMap (𝓞 F) F ((RingOfIntegers.basis F) ((Fintype.equivFinOfCardEq (card_cbi F)).symm s)) := by
    unfold bZ; rw [Module.Basis.reindex_apply, integralBasis_apply]
  rw [e]; exact WeightedShifting.IntegralSmallLattice.val_int_le w _
theorem good_mu {α : F} (h : ∀ w ∈ UnitaryTraceFormula.ovP F p, WeightedShifting.UnipotentCoordinateStatements.Sm w 0 α) (r s : Fin (Module.finrank ℚ F)) :
    Good p (mu F α r s) := by
  have e : mu F α r s = (bZ F).repr (α * bZ F s) r := Algebra.leftMulMatrix_eq_repr_mul _ _ _ _
  rw [e]
  refine good_repr (fun w hw => ?_) r
  have h1 := h w hw
  have h2 := sm_zero_bZ w s
  unfold WeightedShifting.UnipotentCoordinateStatements.Sm at h1 h2 ⊢
  rw [map_mul, map_mul, norm_mul]
  simpa using mul_le_one₀ (by simpa using h1) (norm_nonneg _) (by simpa using h2)
theorem good_mu_al {b c : ℕ} {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ} {θ : Fin b → Fin c → F}
    (hθ : HasPrescribedNorms p a o (fun _ => 0) θ) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (x : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o))
    (u v : Fin b × Fin c) (r s : Fin (Module.finrank ℚ F)) :
    Good p (mu F (al θ x.1.1.val (x.2.1⁻¹).val u v) r s) :=
  good_mu (fun w hw => by
    have := norm_phi_al_le_one hθ hp x.1.2 x.2.2 hw u v
    unfold WeightedShifting.UnipotentCoordinateStatements.Sm; simpa using this) r s
def fl (R : Type) [CommRing R] (b c d : ℕ) :
    Matrix (Fin b × Fin c) (Fin b × Fin c) (Matrix (Fin d) (Fin d) R) ≃+* Matrix (Fin (b * c * d)) (Fin (b * c * d)) R :=
  (Matrix.compRingEquiv (Fin b × Fin c) (Fin d) R).trans (Matrix.reindexAlgEquiv R R (idx b c d).symm).toRingEquiv
section
variable {b c : ℕ} {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ} {θ : Fin b → Fin c → F}
  {E : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p]}
theorem cB_eB_eq_diagonal : cB p (Fin b × Fin c) _ (IdempotentBlockDiagonal E) = Matrix.diagonal fun _ => E.map (fun x => (x : ℚ_[p])) := by
  ext u v r s
  simp only [cB, IdempotentBlockDiagonal, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs with h
  · rfl
  · simp
theorem cB_aZ_eq_mul_add_one_sub (hθ : HasPrescribedNorms p a o (fun _ => 0) θ) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (x : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o)) :
    cB p _ _ (IdempotentCutActionBlocks E θ x.1.1.val (x.2.1⁻¹).val) = cB p (Fin b × Fin c) _ (IdempotentBlockDiagonal E) * ratToPadicBlockMatrix p _ _ (RationalActionBlocks θ x.1.1.val (x.2.1⁻¹).val) +
      (1 - cB p (Fin b × Fin c) _ (IdempotentBlockDiagonal E)) := by
  rw [IdempotentCutActionBlocks, map_add, map_mul, map_sub, map_one, cB_mZ_eq_qB_mQ (good_mu_al hθ hp x)]
theorem aZ_map_mul (hθ : HasPrescribedNorms p a o (fun _ => 0) θ) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (hE : E * E = E)
    (hc : ∀ α : F, E.map (fun x => (x : ℚ_[p])) * (mu F α).map (fun q => (q : ℚ_[p])) =
      (mu F α).map (fun q => (q : ℚ_[p])) * E.map (fun x => (x : ℚ_[p])))
    (x y : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o)) :
    IdempotentCutActionBlocks E θ (x * y).1.1.val ((x * y).2.1⁻¹).val = IdempotentCutActionBlocks E θ x.1.1.val (x.2.1⁻¹).val * IdempotentCutActionBlocks E θ y.1.1.val (y.2.1⁻¹).val := by
  apply cB_injective
  rw [map_mul, cB_aZ_eq_mul_add_one_sub hθ hp x, cB_aZ_eq_mul_add_one_sub hθ hp y, cB_aZ_eq_mul_add_one_sub hθ hp (x * y)]
  have hee : cB p (Fin b × Fin c) _ (IdempotentBlockDiagonal E) * cB p (Fin b × Fin c) _ (IdempotentBlockDiagonal E) = cB p (Fin b × Fin c) _ (IdempotentBlockDiagonal E) := by
    rw [← map_mul, IdempotentBlockDiagonal, Matrix.diagonal_mul_diagonal, hE]
  have hcm : ∀ M : Matrix (Fin b × Fin c) (Fin b × Fin c) (Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℚ),
      (∀ u v, ∃ α, M u v = mu F α) → cB p (Fin b × Fin c) _ (IdempotentBlockDiagonal E) * ratToPadicBlockMatrix p _ _ M = ratToPadicBlockMatrix p _ _ M * cB p (Fin b × Fin c) _ (IdempotentBlockDiagonal E) := by
    intro M hM
    rw [cB_eB_eq_diagonal]
    ext1 u v
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    obtain ⟨α, hα⟩ := hM u v
    simp only [ratToPadicBlockMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, hα]
    exact hc α
  rw [idem_mul hee (hcm (RationalActionBlocks θ x.1.1.val (x.2.1⁻¹).val) fun u v => ⟨_, rfl⟩), ← map_mul, mQ_mul_mQ (fun i j => (hθ i j).1)]
  congr 4
theorem aZ_map_one (hθ : HasPrescribedNorms p a o (fun _ => 0) θ) (hp : UnitaryTraceFormula.ovP F p ⊆ S) :
    IdempotentCutActionBlocks E θ (1 : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o)).1.1.val
      (((1 : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o)).2.1)⁻¹).val = 1 := by
  apply cB_injective
  rw [cB_aZ_eq_mul_add_one_sub hθ hp 1, map_one]
  have e1 : RationalActionBlocks θ (1 : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o)).1.1.val
      (((1 : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o)).2.1)⁻¹).val = 1 := by
    convert mQ_one_one (fun i j => (hθ i j).1) using 2 <;> simp
  rw [e1, map_one, mul_one, add_sub_cancel]
def IdempotentCutRep (hθ : HasPrescribedNorms p a o (fun _ => 0) θ) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (hE : E * E = E)
    (hc : ∀ α : F, E.map (fun x => (x : ℚ_[p])) * (mu F α).map (fun q => (q : ℚ_[p])) =
      (mu F α).map (fun q => (q : ℚ_[p])) * E.map (fun x => (x : ℚ_[p]))) :
    maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o) →* Matrix (Fin (b * c * Module.finrank ℚ F)) (Fin (b * c * Module.finrank ℚ F)) ℤ_[p] where
  toFun x := fl ℤ_[p] b c _ (IdempotentCutActionBlocks E θ x.1.1.val (x.2.1⁻¹).val)
  map_one' := by rw [aZ_map_one hθ hp, map_one]
  map_mul' x y := by rw [aZ_map_mul hθ hp hE hc x y, map_mul]
end
end UnipotentLatticeAction
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace LatticeActionReduction
open ParabolicBlockLatticeData IntegerRingLatticeBasis LocallyIntegralElements LeviActionMatrixEntries LeviActionEntryIntegrality IdempotentCoordinateMatrices UnipotentLatticeAction WeightedShifting.LatticeCoordReductionModPrimePower
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem red_mul_of_good (k : ℕ) {q q' : ℚ} (h : Good p q) (h' : Good p q') : red p k (q * q') = red p k q * red p k q' := by
  obtain ⟨t, ht, z, hz⟩ := h
  obtain ⟨t', ht', z', hz'⟩ := h'
  have htt : (t * t').Coprime p := Nat.Coprime.mul_left ht ht'
  have hs : ((t * t' : ℕ) : ℚ) * (q * q') = ((z * z' : ℤ) : ℚ) := by push_cast; rw [← hz, ← hz']; ring
  apply cancel p k htt
  rw [red_mul p k htt hs]
  have e1 := red_mul p k ht hz
  have e2 := red_mul p k ht' hz'
  push_cast
  rw [← e1, ← e2]; ring
theorem red_sum (k : ℕ) {ι : Type} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, Good p (f i)) :
    red p k (∑ i ∈ s, f i) = ∑ i ∈ s, red p k (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using red_int p k 0
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, red_add p k (h x (Finset.mem_insert_self _ _))
      (good_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)), ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
theorem sm_zero_iff_norm_le_one (w : Pl F) (y : F) : WeightedShifting.UnipotentCoordinateStatements.Sm w 0 y ↔ ‖phi w y‖ ≤ 1 := by
  unfold WeightedShifting.UnipotentCoordinateStatements.Sm; simp
theorem lp_div {b c : ℕ} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ} {m : Pl F → ℕ} {θ : Fin b → Fin c → F}
    (hθ : HasPrescribedNorms p a o m θ) (hm : m a = 0) (hmc : m (cP a) = 0) {X : Matrix (Fin b) (Fin c) F} (hX : UpperRightBlockLevel p a o m X)
    (i : Fin b) (j : Fin c) {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F p) : WeightedShifting.UnipotentCoordinateStatements.Sm w 0 (X i j / θ i j) := by
  rw [sm_zero_iff_norm_le_one, map_div₀, norm_div]
  have t : ‖phi w (θ i j)‖ = _ := (hθ i j).2.2 w hw
  rw [t, div_le_one (pow_pos (q_pos w) _)]
  have hX1 : ∀ e, WeightedShifting.UnipotentCoordinateStatements.Sm w e (X i j) → ‖phi w (X i j)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ e := fun e h => h
  unfold req
  by_cases hwa : w = a ∨ w = cP a
  · rw [if_pos hwa]
    split_ifs with hc
    · exact hX1 1 ((hX i j).2 w hwa hc)
    · have := (hX i j).1 w hw
      rcases hwa with rfl | rfl
      · rw [hm] at this; exact hX1 0 this
      · rw [hmc] at this; exact hX1 0 this
  · rw [if_neg hwa]; exact hX1 _ ((hX i j).1 w hw)
theorem AZ_apply_eq_mul_add_ite {b c : ℕ} (E : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p]) (θ : Fin b → Fin c → F)
    (x₁ : Matrix (Fin b) (Fin b) F) (y₂ : Matrix (Fin c) (Fin c) F) (u v : Fin b × Fin c) :
    IdempotentCutActionBlocks E θ x₁ y₂ u v = E * PadicActionBlocks p θ x₁ y₂ u v + (if u = v then 1 - E else 0) := by
  unfold IdempotentCutActionBlocks IdempotentBlockDiagonal
  rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> simp
theorem toZ_p (k : ℕ) : PadicInt.toZModPow k ((p : ℤ_[p]) ^ k) = 0 := by
  rw [map_pow, map_natCast]; exact_mod_cast ZMod.natCast_self (p ^ k)
theorem integral_action_matrix_entry {b c : ℕ} {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ} {θ : Fin b → Fin c → F}
    (hθ : HasPrescribedNorms p a o (fun _ => 0) θ) (hp : UnitaryTraceFormula.ovP F p ⊆ S)
    {E : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p]}
    (hE3 : ∀ (k : ℕ) (z : F), (∀ w ∈ UnitaryTraceFormula.ovP F p, WeightedShifting.UnipotentCoordinateStatements.Sm w 0 z) →
      (∀ w ∈ UnitaryTraceFormula.ovP F p, w ≠ a → w ≠ cP a → WeightedShifting.UnipotentCoordinateStatements.Sm w (k * Module.finrank ℚ F) z) →
      ∃ Z : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p],
        (1 - E).map (fun x => (x : ℚ_[p])) * (mu F z).map (fun q => (q : ℚ_[p])) =
          (((p : ℤ_[p]) ^ k) • Z).map (fun x => (x : ℚ_[p])))
    {k : ℕ} {m₀ m : Pl F → ℕ} (hD : Deep p a k m₀ m) (x : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o))
    (h1 : x.1.1 ∈ lev b S m a (firstBlockOrders o)) (h2 : x.2.1 ∈ lev c S m a (oR o)) (u v : Fin b × Fin c)
    (r s : Fin (Module.finrank ℚ F)) :
    PadicInt.toZModPow k (IdempotentCutActionBlocks E θ x.1.1.val (x.2.1⁻¹).val u v r s) =
      red p k (mu F (al θ x.1.1.val (x.2.1⁻¹).val u v) r s) := by
  set α := al θ x.1.1.val (x.2.1⁻¹).val u v with hα
  set δ : F := if u = v then 1 else 0 with hδ
  have hδ1 : ∀ w : Pl F, ‖phi w δ‖ ≤ 1 := fun w => by
    rw [hδ]; split_ifs <;> simp
  have hz0 : ∀ w ∈ UnitaryTraceFormula.ovP F p, WeightedShifting.UnipotentCoordinateStatements.Sm w 0 (α - δ) := fun w hw => by
    rw [sm_zero_iff_norm_le_one, map_sub, sub_eq_add_neg]
    exact SymplecticTransfer.norm_add_le_of_le_local (norm_phi_al_le_one hθ hp x.1.2 x.2.2 hw u v) (by rw [norm_neg]; exact hδ1 w)
  have hzk : ∀ w ∈ UnitaryTraceFormula.ovP F p, w ≠ a → w ≠ cP a → WeightedShifting.UnipotentCoordinateStatements.Sm w (k * Module.finrank ℚ F) (α - δ) :=
    fun w hw hwa hwc => (norm_al_sub_ite_le hθ hp h1 h2 hw hwa hwc u v).trans
      (pow_le_pow_of_le_one (q_pos w).le (q_le w) (hD.2.2.2 w hw hwa hwc))
  obtain ⟨Z, hZ⟩ := hE3 k (α - δ) hz0 hzk
  have hG := good_mu_al hθ hp x u v
  have hMq : (PadicActionBlocks p θ x.1.1.val (x.2.1⁻¹).val u v).map (fun y => (y : ℚ_[p])) = (mu F α).map (fun q => (q : ℚ_[p])) := by
    ext r' s'; exact coe_zp_eq_ratCast (hG r' s')
  have hmz : (mu F (α - δ)).map (fun q => (q : ℚ_[p])) =
      (mu F α).map (fun q => (q : ℚ_[p])) - (if u = v then 1 else 0) := by
    rw [map_sub, hδ]
    split_ifs
    · rw [map_one]; ext r' s'; simp only [Matrix.map_apply, Matrix.one_apply, Matrix.sub_apply]; split_ifs <;> simp
    · rw [map_zero]; ext r' s'; simp
  have key : IdempotentCutActionBlocks E θ x.1.1.val (x.2.1⁻¹).val u v = PadicActionBlocks p θ x.1.1.val (x.2.1⁻¹).val u v - ((p : ℤ_[p]) ^ k) • Z := by
    have e1 : ∀ M : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p],
        PadicInt.Coe.ringHom.mapMatrix M = M.map (fun y => (y : ℚ_[p])) := fun M => rfl
    have H : PadicInt.Coe.ringHom.mapMatrix (IdempotentCutActionBlocks E θ x.1.1.val (x.2.1⁻¹).val u v) =
        PadicInt.Coe.ringHom.mapMatrix (PadicActionBlocks p θ x.1.1.val (x.2.1⁻¹).val u v - ((p : ℤ_[p]) ^ k) • Z) := by
      have e2 : (1 - E).map (fun y => (y : ℚ_[p])) = 1 - E.map (fun y => (y : ℚ_[p])) := by
        rw [← e1, map_sub, map_one, e1]
      rw [AZ_apply_eq_mul_add_ite, map_add, map_sub, map_mul, e1, e1, e1 (((p : ℤ_[p]) ^ k) • Z), ← hZ, hMq, hmz, e2]
      split_ifs
      · rw [map_sub, map_one, e1]; noncomm_ring
      · rw [map_zero]; noncomm_ring
    ext r' s'
    exact Subtype.ext (congrFun (congrFun H r') s')
  rw [key, Matrix.sub_apply, map_sub, Matrix.smul_apply, smul_eq_mul, map_mul,
    toZ_p, zero_mul, sub_zero]
  exact toZModPow_zp_eq_red k (hG r s)
end LatticeActionReduction
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace PadicCoordinateMultiplication
open ParabolicBlockLatticeData IntegerRingLatticeBasis LocallyIntegralElements LeviActionMatrixEntries LeviActionEntryIntegrality IdempotentCoordinateMatrices UnipotentLatticeAction LatticeActionReduction WeightedShifting.LatticeCoordReductionModPrimePower
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem flattenBlocks_apply {R : Type} [CommRing R] {b c d : ℕ} (M : Matrix (Fin b × Fin c) (Fin b × Fin c) (Matrix (Fin d) (Fin d) R))
    (r s : Fin (b * c * d)) : fl R b c d M r s = M (idx b c d r).1 (idx b c d s).1 (idx b c d r).2 (idx b c d s).2 := rfl
theorem cc_add {b c k : ℕ} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ} {m : Pl F → ℕ} {θ : Fin b → Fin c → F}
    (hθ : HasPrescribedNorms p a o m θ) (hm : m a = 0) (hmc : m (cP a) = 0) {X X' : Matrix (Fin b) (Fin c) F}
    (hX : UpperRightBlockLevel p a o m X) (hX' : UpperRightBlockLevel p a o m X') : ccW p k θ (X + X') = ccW p k θ X + ccW p k θ X' := by
  funext r
  simp only [ccW, Pi.add_apply, Matrix.add_apply, add_div, map_add, Finsupp.add_apply]
  exact red_add p k (good_repr (fun w hw => lp_div hθ hm hmc hX _ _ hw) _) (good_repr (fun w hw => lp_div hθ hm hmc hX' _ _ hw) _)
theorem expand {b c : ℕ} {θ : Fin b → Fin c → F} (hθ : ∀ i j, θ i j ≠ 0) {t : F} (ht : t ≠ 0)
    (x₁ : Matrix (Fin b) (Fin b) F) (U : Matrix (Fin b) (Fin c) F) (y₂ : Matrix (Fin c) (Fin c) F) (u : Fin b × Fin c) :
    (x₁ * U * y₂) u.1 u.2 / (t * θ u.1 u.2) = ∑ v, al θ x₁ y₂ u v * (U v.1 v.2 / (t * θ v.1 v.2)) := by
  simp only [Matrix.mul_apply, al, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  have h1 := hθ l k
  have h2 := hθ u.1 u.2
  field_simp
theorem repr_sum {ι : Type} [Fintype ι] (f g : ι → F) (r : Fin (Module.finrank ℚ F)) :
    (bZ F).repr (∑ i, f i * g i) r = ∑ i, ∑ s, mu F (f i) r s * (bZ F).repr (g i) s := by
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Algebra.leftMulMatrix_mulVec_repr]
  rfl
theorem cc_equiv {b c : ℕ} {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ} {θ : Fin b → Fin c → F}
    (hθ : HasPrescribedNorms p a o (fun _ => 0) θ) (hp : UnitaryTraceFormula.ovP F p ⊆ S)
    {E : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p]} (hE : E * E = E)
    (hc : ∀ α : F, E.map (fun x => (x : ℚ_[p])) * (mu F α).map (fun q => (q : ℚ_[p])) =
      (mu F α).map (fun q => (q : ℚ_[p])) * E.map (fun x => (x : ℚ_[p])))
    (hE3 : ∀ (k : ℕ) (z : F), (∀ w ∈ UnitaryTraceFormula.ovP F p, WeightedShifting.UnipotentCoordinateStatements.Sm w 0 z) →
      (∀ w ∈ UnitaryTraceFormula.ovP F p, w ≠ a → w ≠ cP a → WeightedShifting.UnipotentCoordinateStatements.Sm w (k * Module.finrank ℚ F) z) →
      ∃ Z : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p],
        (1 - E).map (fun x => (x : ℚ_[p])) * (mu F z).map (fun q => (q : ℚ_[p])) =
          (((p : ℤ_[p]) ^ k) • Z).map (fun x => (x : ℚ_[p])))
    {k : ℕ} {m₀ m : Pl F → ℕ} (hD : Deep p a k m₀ m) {t : F} (ht : t ≠ 0)
    (hθm : HasPrescribedNorms p a o m (fun i j => t * θ i j)) (x : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o))
    (h1 : x.1.1 ∈ lev b S m a (firstBlockOrders o)) (h2 : x.2.1 ∈ lev c S m a (oR o)) (U : Matrix (Fin b) (Fin c) F)
    (hU : UpperRightBlockLevel p a o m U) :
    ccW p k (fun i j => t * θ i j) (x.1.1.val * U * (x.2.1⁻¹).val) =
      (IdempotentCutRep hθ hp hE hc x).map (PadicInt.toZModPow k) *ᵥ ccW p k (fun i j => t * θ i j) U := by
  funext r
  have hY : ∀ v : Fin b × Fin c, ∀ s, Good p ((bZ F).repr (U v.1 v.2 / (t * θ v.1 v.2)) s) := fun v s =>
    good_repr (fun w hw => lp_div hθm hD.2.1 hD.2.2.1 hU v.1 v.2 hw) s
  have lhs : ccW p k (fun i j => t * θ i j) (x.1.1.val * U * (x.2.1⁻¹).val) r =
      ∑ v, ∑ s, red p k (mu F (al θ x.1.1.val (x.2.1⁻¹).val (idx b c _ r).1 v) (idx b c _ r).2 s) *
        red p k ((bZ F).repr (U v.1 v.2 / (t * θ v.1 v.2)) s) := by
    unfold ccW
    rw [expand (fun i j => (hθ i j).1) ht, repr_sum, red_sum k _ _ fun v _ => good_sum _ _ fun s _ =>
      good_mul (good_mu_al hθ hp x _ v _ s) (hY v s)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [red_sum k _ _ fun s _ => good_mul (good_mu_al hθ hp x _ v _ s) (hY v s)]
    exact Finset.sum_congr rfl fun s _ => red_mul_of_good k (good_mu_al hθ hp x _ v _ s) (hY v s)
  have hsum : ∀ g : Fin (b * c * Module.finrank ℚ F) → ZMod (p ^ k),
      ∑ r2, g r2 = ∑ v : Fin b × Fin c, ∑ s, g ((idx b c _).symm (v, s)) := fun g => by
    rw [← Equiv.sum_comp (idx b c _).symm g, Fintype.sum_prod_type]
  rw [lhs]
  simp only [Matrix.mulVec, dotProduct]
  rw [hsum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.map_apply, IdempotentCutRep, MonoidHom.coe_mk, OneHom.coe_mk, flattenBlocks_apply, Equiv.apply_symm_apply]
  rw [integral_action_matrix_entry hθ hp hE3 hD x h1 h2]
  simp only [ccW, Equiv.apply_symm_apply]
end PadicCoordinateMultiplication
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace EmbeddingMatrixInverse
open IntegerRingLatticeBasis
def EmbeddingBasisMatrix₂ (F : Type) [Field F] [NumberField F] : Matrix (F →+* ℂ) (Fin (Module.finrank ℚ F)) ℂ :=
  Matrix.of fun τ s => τ (bZ F s)
theorem exists_two_sided_inverse_pE (F : Type) [Field F] [NumberField F] :
    ∃ Pinv : Matrix (Fin (Module.finrank ℚ F)) (F →+* ℂ) ℂ, Pinv * EmbeddingBasisMatrix₂ F = 1 ∧ EmbeddingBasisMatrix₂ F * Pinv = 1 := by
  have hc : Fintype.card (Fin (Module.finrank ℚ F)) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card]
  let e : Fin (Module.finrank ℚ F) ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hc
  let M := Algebra.embeddingsMatrixReindex ℚ ℂ (bZ F) e
  have hdet : M.det ≠ 0 := by
    intro h
    have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ (bZ F) e
    rw [h, zero_pow two_ne_zero] at h1
    exact Algebra.discr_not_zero_of_basis ℚ (bZ F) ((algebraMap ℚ ℂ).injective (by rw [h1, map_zero]))
  have hu : IsUnit Mᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hdet
  let g : (F →+* ℂ) ≃ Fin (Module.finrank ℚ F) := (RingHom.equivRatAlgHom F ℂ).trans e.symm
  have hP : EmbeddingBasisMatrix₂ F = Mᵀ.submatrix g id := by
    ext τ s
    simp [EmbeddingBasisMatrix₂, M, g, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, Matrix.reindex_apply,
      RingHom.equivRatAlgHom_apply]
  refine ⟨(Mᵀ)⁻¹.submatrix id g, ?_, ?_⟩
  · rw [hP, ← Matrix.submatrix_mul _ _ _ _ _ g.bijective, Matrix.nonsing_inv_mul _ hu]
    exact Matrix.submatrix_id_id _
  · rw [hP, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_nonsing_inv _ hu]
    exact Matrix.submatrix_one_equiv g
end EmbeddingMatrixInverse
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace EmbeddingMatrixRows
open ParabolicBlockLatticeData IntegerRingLatticeBasis LocallyIntegralElements EmbeddingMatrixInverse
variable {F : Fld} [NumberField F]
theorem row_mu (τ : F →+* ℂ) (α : F) (s : Fin (Module.finrank ℚ F)) :
    ∑ t, τ (bZ F t) * ((mu F α t s : ℚ) : ℂ) = τ α * τ (bZ F s) := by
  have e : α * bZ F s = ∑ t, (mu F α t s) • bZ F t := by
    conv_lhs => rw [← (bZ F).sum_repr (α * bZ F s)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show mu F α t s = (bZ F).repr (α * bZ F s) t from Algebra.leftMulMatrix_eq_repr_mul _ _ _ _]
  rw [← map_mul, e, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast, mul_comm]
variable {p : ℕ} [Fact p.Prime]
def kap (ι : Ql p ≃+* ℂ) : ℤ_[p] →+* ℂ :=
  ι.toRingHom.comp ((algebraMap ℚ_[p] (Ql p)).comp PadicInt.Coe.ringHom)
theorem kap_zp_eq_ratCast (ι : Ql p ≃+* ℂ) {q : ℚ} (h : WeightedShifting.LatticeCoordReductionModPrimePower.Good p q) : kap ι (zp p q) = (q : ℂ) := by
  show ι (algebraMap ℚ_[p] (Ql p) ((zp p q : ℚ_[p]))) = q
  rw [coe_zp_eq_ratCast h, map_ratCast, map_ratCast]
theorem row_E (ι : Ql p ≃+* ℂ) {a : Pl F} [IsCMField F] {E : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p]}
    (hE : ∀ (τ : F →+* ℂ) (r : Fin (Module.finrank ℚ F)),
      ∑ s, tp ι τ (bZ F s) * algebraMap ℚ_[p] (Ql p) (E s r) = (if OvB ι a τ then 1 else 0) * tp ι τ (bZ F r))
    (τ : F →+* ℂ) (r : Fin (Module.finrank ℚ F)) :
    ∑ s, τ (bZ F s) * kap ι (E s r) = (if OvB ι a τ then 1 else 0) * τ (bZ F r) := by
  have := congrArg ι (hE τ r)
  rw [map_sum, map_mul] at this
  simp only [map_mul, tp, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
    RingEquiv.apply_symm_apply] at this
  have h' : ι (if OvB ι a τ then 1 else 0) = if OvB ι a τ then 1 else 0 := by split_ifs <;> simp
  calc ∑ s, τ (bZ F s) * kap ι (E s r) = ∑ x, τ (bZ F x) * ι (algebraMap ℚ_[p] (Ql p) (E x r)) := rfl
    _ = _ := by rw [this, h']
end EmbeddingMatrixRows
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ChangeOfBasisMatrixInverse
open IntegerRingLatticeBasis EmbeddingMatrixInverse
variable {F : Type} [Field F] [NumberField F] {b c : ℕ}
def EmbeddingIntertwiner (θ : Fin b → Fin c → F) : Matrix ((Fin b × Fin c) × (F →+* ℂ)) (Fin (b * c * Module.finrank ℚ F)) ℂ :=
  fun q r => if (idx b c _ r).1 = q.1 then q.2 (θ q.1.1 q.1.2) * q.2 (bZ F (idx b c _ r).2) else 0
def EmbeddingIntertwinerInv (θ : Fin b → Fin c → F) (Pinv : Matrix (Fin (Module.finrank ℚ F)) (F →+* ℂ) ℂ) :
    Matrix (Fin (b * c * Module.finrank ℚ F)) ((Fin b × Fin c) × (F →+* ℂ)) ℂ :=
  fun r q => if (idx b c _ r).1 = q.1 then Pinv (idx b c _ r).2 q.2 / q.2 (θ q.1.1 q.1.2) else 0
theorem idx_eq_iff {r s : Fin (b * c * Module.finrank ℚ F)} :
    r = s ↔ (idx b c _ r).1 = (idx b c _ s).1 ∧ (idx b c _ r).2 = (idx b c _ s).2 := by
  rw [← Prod.ext_iff, (idx b c _).injective.eq_iff]
theorem qi_mul_qm_eq_one {θ : Fin b → Fin c → F} (hθ : ∀ i j, θ i j ≠ 0) {Pinv : Matrix (Fin (Module.finrank ℚ F)) (F →+* ℂ) ℂ}
    (h1 : Pinv * EmbeddingBasisMatrix₂ F = 1) : EmbeddingIntertwinerInv θ Pinv * EmbeddingIntertwiner θ = 1 := by
  ext r s
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (idx b c _ r).1]
  · simp only [EmbeddingIntertwinerInv, EmbeddingIntertwiner, if_true]
    by_cases h : (idx b c _ s).1 = (idx b c _ r).1
    · simp only [if_pos h]
      have e : ∑ τ : F →+* ℂ, Pinv (idx b c _ r).2 τ / τ (θ (idx b c _ r).1.1 (idx b c _ r).1.2) *
          (τ (θ (idx b c _ r).1.1 (idx b c _ r).1.2) * τ (bZ F (idx b c _ s).2)) =
          (Pinv * EmbeddingBasisMatrix₂ F) (idx b c _ r).2 (idx b c _ s).2 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have : τ (θ (idx b c _ r).1.1 (idx b c _ r).1.2) ≠ 0 := (map_ne_zero τ).2 (hθ _ _)
        simp only [EmbeddingBasisMatrix₂, Matrix.of_apply]
        field_simp
      rw [e, h1, Matrix.one_apply, Matrix.one_apply]
      by_cases h2 : (idx b c _ r).2 = (idx b c _ s).2
      · rw [if_pos h2, if_pos (idx_eq_iff.2 ⟨h.symm, h2⟩)]
      · rw [if_neg h2, if_neg fun e => h2 (idx_eq_iff.1 e).2]
    · simp only [if_neg h, mul_zero, Finset.sum_const_zero]
      rw [Matrix.one_apply, if_neg fun e => h (idx_eq_iff.1 e).1.symm]
  · intro u _ hu
    refine Finset.sum_eq_zero fun τ _ => ?_
    simp only [EmbeddingIntertwinerInv, if_neg (Ne.symm hu), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem qm_mul_qi_eq_one {θ : Fin b → Fin c → F} (hθ : ∀ i j, θ i j ≠ 0) {Pinv : Matrix (Fin (Module.finrank ℚ F)) (F →+* ℂ) ℂ}
    (h2 : EmbeddingBasisMatrix₂ F * Pinv = 1) : EmbeddingIntertwiner θ * EmbeddingIntertwinerInv θ Pinv = 1 := by
  ext q q'
  have hsum : ∀ g : Fin (b * c * Module.finrank ℚ F) → ℂ,
      ∑ r2, g r2 = ∑ v : Fin b × Fin c, ∑ s, g ((idx b c _).symm (v, s)) := fun g => by
    rw [← Equiv.sum_comp (idx b c _).symm g, Fintype.sum_prod_type]
  rw [Matrix.mul_apply, hsum, Finset.sum_eq_single q.1]
  · simp only [EmbeddingIntertwiner, EmbeddingIntertwinerInv, Equiv.apply_symm_apply, if_true]
    by_cases h : q.1 = q'.1
    · simp only [if_pos h]
      have hq : q'.2 (θ q.1.1 q.1.2) ≠ 0 := (map_ne_zero _).2 (hθ _ _)
      have e : ∑ s, q.2 (θ q.1.1 q.1.2) * q.2 (bZ F s) * (Pinv s q'.2 / q'.2 (θ q'.1.1 q'.1.2)) =
          q.2 (θ q.1.1 q.1.2) / q'.2 (θ q.1.1 q.1.2) * (EmbeddingBasisMatrix₂ F * Pinv) q.2 q'.2 := by
        rw [Matrix.mul_apply, Finset.mul_sum, ← h]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [EmbeddingBasisMatrix₂, Matrix.of_apply]
        field_simp
      rw [e, h2, Matrix.one_apply, Matrix.one_apply]
      by_cases ht : q.2 = q'.2
      · rw [if_pos ht, if_pos (Prod.ext h ht), ht, div_self hq, mul_one]
      · rw [if_neg ht, if_neg fun e => ht (congrArg Prod.snd e), mul_zero]
    · simp only [if_neg h, mul_zero, Finset.sum_const_zero]
      rw [Matrix.one_apply, if_neg fun e => h (congrArg Prod.fst e)]
  · intro u _ hu
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [EmbeddingIntertwiner, Equiv.apply_symm_apply, if_neg hu, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
end ChangeOfBasisMatrixInverse
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace EmbeddingBlockLatticeAction
open ParabolicBlockLatticeData IntegerRingLatticeBasis LocallyIntegralElements LeviActionMatrixEntries IdempotentCoordinateMatrices UnipotentLatticeAction LatticeActionReduction PadicCoordinateMultiplication EmbeddingMatrixInverse EmbeddingMatrixRows ChangeOfBasisMatrixInverse
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {b c : ℕ}
def ConjugatePairActionMatrix (ι : Ql p ≃+* ℂ) (a : Pl F) (x : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ)) :
    Matrix ((Fin b × Fin c) × (F →+* ℂ)) ((Fin b × Fin c) × (F →+* ℂ)) ℂ :=
  fun q q' => if q.2 = q'.2 then (if OvB ι a q.2 then (x.1 q.2).val q.1.1 q'.1.1 * ((x.2 q.2)⁻¹).val q'.1.2 q.1.2
    else if q.1 = q'.1 then 1 else 0) else 0
theorem dm_mul_qm_apply (ι : Ql p ≃+* ℂ) (a : Pl F) (θ : Fin b → Fin c → F)
    (x : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ)) (q : (Fin b × Fin c) × (F →+* ℂ))
    (s : Fin (b * c * Module.finrank ℚ F)) :
    (ConjugatePairActionMatrix ι a x * EmbeddingIntertwiner θ) q s = ConjugatePairActionMatrix ι a x q ((idx b c _ s).1, q.2) *
      (q.2 (θ (idx b c _ s).1.1 (idx b c _ s).1.2) * q.2 (bZ F (idx b c _ s).2)) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (idx b c _ s).1]
  · rw [Finset.sum_eq_single q.2]
    · simp only [EmbeddingIntertwiner, if_true]
    · intro τ _ hτ; simp only [ConjugatePairActionMatrix, if_neg (Ne.symm hτ), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    refine Finset.sum_eq_zero fun τ _ => ?_
    simp only [EmbeddingIntertwiner, if_neg (Ne.symm hu), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
section
variable {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ} {θ : Fin b → Fin c → F}
  {E : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p]}
theorem kap_AZ_eq_sum (ι : Ql p ≃+* ℂ) (hθ : HasPrescribedNorms p a o (fun _ => 0) θ) (hp : UnitaryTraceFormula.ovP F p ⊆ S)
    (γ : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o)) (u v : Fin b × Fin c) (r s : Fin (Module.finrank ℚ F)) :
    kap ι (IdempotentCutActionBlocks E θ γ.1.1.val (γ.2.1⁻¹).val u v r s) =
      ∑ t, kap ι (E r t) * ((mu F (al θ γ.1.1.val (γ.2.1⁻¹).val u v) t s : ℚ) : ℂ) +
        (if u = v then ((if r = s then 1 else 0) - kap ι (E r s)) else 0) := by
  rw [AZ_apply_eq_mul_add_ite, Matrix.add_apply, Matrix.mul_apply, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul]
    congr 1
    exact kap_zp_eq_ratCast ι (good_mu_al hθ hp γ u v t s)
  · by_cases h1 : u = v <;> by_cases h2 : r = s <;> simp [h1, h2, Matrix.sub_apply, Matrix.one_apply]
theorem Qm_mul_Am_entry (ι : Ql p ≃+* ℂ) (hθ : HasPrescribedNorms p a o (fun _ => 0) θ) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (hE : E * E = E)
    (hc : ∀ α : F, E.map (fun x => (x : ℚ_[p])) * (mu F α).map (fun q => (q : ℚ_[p])) =
      (mu F α).map (fun q => (q : ℚ_[p])) * E.map (fun x => (x : ℚ_[p])))
    (hE4 : ∀ (τ : F →+* ℂ) (r : Fin (Module.finrank ℚ F)),
      ∑ s, tp ι τ (bZ F s) * algebraMap ℚ_[p] (Ql p) (E s r) = (if OvB ι a τ then 1 else 0) * tp ι τ (bZ F r))
    (γ : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o)) (q : (Fin b × Fin c) × (F →+* ℂ))
    (s : Fin (b * c * Module.finrank ℚ F)) :
    (EmbeddingIntertwiner θ * (IdempotentCutRep hθ hp hE hc γ).map (kap ι)) q s = q.2 (θ q.1.1 q.1.2) *
      ((if OvB ι a q.2 then 1 else 0) * q.2 (al θ γ.1.1.val (γ.2.1⁻¹).val q.1 (idx b c _ s).1) *
        q.2 (bZ F (idx b c _ s).2) +
      (if q.1 = (idx b c _ s).1 then (1 - (if OvB ι a q.2 then 1 else 0)) * q.2 (bZ F (idx b c _ s).2) else 0)) := by
  have hsum : ∀ g : Fin (b * c * Module.finrank ℚ F) → ℂ,
      ∑ r2, g r2 = ∑ v : Fin b × Fin c, ∑ s, g ((idx b c _).symm (v, s)) := fun g => by
    rw [← Equiv.sum_comp (idx b c _).symm g, Fintype.sum_prod_type]
  set B : ℂ := if OvB ι a q.2 then 1 else 0 with hB
  set α := al θ γ.1.1.val (γ.2.1⁻¹).val q.1 (idx b c _ s).1 with hα
  rw [Matrix.mul_apply, hsum, Finset.sum_eq_single q.1]
  · simp only [EmbeddingIntertwiner, Equiv.apply_symm_apply, if_true, Matrix.map_apply, IdempotentCutRep, MonoidHom.coe_mk, OneHom.coe_mk, flattenBlocks_apply]
    simp only [kap_AZ_eq_sum ι hθ hp γ]
    rw [← hα]
    have hrowE := row_E ι hE4 q.2
    have hrowM := row_mu q.2 α (idx b c _ s).2
    have e1 : ∀ r : Fin (Module.finrank ℚ F), q.2 (θ q.1.1 q.1.2) * q.2 (bZ F r) *
        (∑ t, kap ι (E r t) * ((mu F α t (idx b c _ s).2 : ℚ) : ℂ) +
          (if q.1 = (idx b c _ s).1 then ((if r = (idx b c _ s).2 then 1 else 0) - kap ι (E r (idx b c _ s).2)) else 0)) =
        q.2 (θ q.1.1 q.1.2) * (∑ t, q.2 (bZ F r) * kap ι (E r t) * ((mu F α t (idx b c _ s).2 : ℚ) : ℂ) +
          (if q.1 = (idx b c _ s).1 then (q.2 (bZ F r) * (if r = (idx b c _ s).2 then 1 else 0) -
            q.2 (bZ F r) * kap ι (E r (idx b c _ s).2)) else 0)) := fun r => by
      rw [mul_assoc]
      congr 1
      rw [mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun t _ => by ring
      · split_ifs <;> ring
    simp only [e1, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    have e2 : ∀ t, ∑ r, q.2 (bZ F r) * kap ι (E r t) * ((mu F α t (idx b c _ s).2 : ℚ) : ℂ) =
        B * q.2 (bZ F t) * ((mu F α t (idx b c _ s).2 : ℚ) : ℂ) := fun t => by
      rw [← Finset.sum_mul, hrowE t]
    simp only [e2]
    have e3 : ∑ t, B * q.2 (bZ F t) * ((mu F α t (idx b c _ s).2 : ℚ) : ℂ) = B * (q.2 α * q.2 (bZ F (idx b c _ s).2)) := by
      rw [← hrowM, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; ring
    rw [e3]
    split_ifs with h
    · rw [Finset.sum_sub_distrib, hrowE]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    · simp; ring
  · intro u _ hu
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [EmbeddingIntertwiner, Equiv.apply_symm_apply, if_neg hu, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
end
end EmbeddingBlockLatticeAction
end NonPolarizableAndCovers.J
end
end

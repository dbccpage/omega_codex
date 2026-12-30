import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.RamifiedTowerTraces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.CyclotomicPeriod
section

open PadicHodge PadicHodge.W PadicHodge.G
open scoped TensorProduct Matrix
open PadicHodge

namespace EichlerShimuraIwahori
namespace HodgeTateEigenvectorProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem zpow_sum' {ι : Type} (s : Finset ι) {a : ℂ_[p]} (ha : a ≠ 0) (b : ι → ℤ) :
    ∏ i ∈ s, a ^ b i = a ^ (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ ha]

theorem exists_hodgeTate_eigenvector_prod {ι : Type} [Fintype ι] {H : Subgroup (Γ p)} {χ : LRep p 1} (hH : IsOpen (H : Set (Γ p)))
    (γ : ι → Γ p) (b : ι → ℤ) (hb : ∀ i, HasHT H χ (γ i) {b i}) :
    ∃ (U : Subgroup (Γ p)) (x : ℂ_[p]), IsOpen (U : Set (Γ p)) ∧ x ≠ 0 ∧ ∀ g ∈ U,
      algebraMap (Qp p) ℂ_[p] (∏ i, (γ i)⁻¹ ((χ g).val 0 0)) * σC g x * eC g ^ (∑ i, b i) = x := by
  have h1 : ∀ i, HasWeightEigenbasis₂ χ (γ i) fun _ => b i := fun i => by
    obtain ⟨a, ha, h⟩ := exists_hodgeTateBasis_of_card_eq hH (hb i) (Multiset.card_singleton _)
    have : a = fun _ => b i := by
      funext l
      fin_cases l
      simpa using ha
    exact this ▸ h
  choose U A hU h using h1
  have h0 : ∀ i, (A i).val 0 0 ≠ 0 := fun i => by simpa using (A i).det_ne_zero
  refine ⟨⨅ i, U i, ∏ i, (A i).val 0 0, by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hU,
    Finset.prod_ne_zero_iff.2 fun i _ => h0 i, fun g hg => ?_⟩
  have e : ∀ i, cI (γ i) ((χ g).val 0 0) * σC g ((A i).val 0 0) * eC g ^ b i = (A i).val 0 0 := fun i => by
    simpa [Matrix.mul_apply] using congrFun (congrFun (h i g (Subgroup.mem_iInf.1 hg i)) 0) 0
  rw [map_prod, map_prod, ← zpow_sum' _ (cyclotomicCharacter_padicComplex_ne_zero g), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [← e i]
  rfl

end

noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

def dlift (s : E ≃ₐ[ℚ_[p]] E) : Γ p := s.liftNormal (Qp p)

theorem dlift_apply_coe (s : E ≃ₐ[ℚ_[p]] E) (x : E) : dlift s (x : Qp p) = (s x : Qp p) :=
  AlgEquiv.liftNormal_commutes s (Qp p) x

theorem dlift_inv_apply_coe (s : E ≃ₐ[ℚ_[p]] E) (x : E) : (dlift s)⁻¹ (x : Qp p) = (s⁻¹ x : Qp p) := by
  have h : dlift s ((s⁻¹ x : E) : Qp p) = (x : Qp p) := by
    rw [dlift_apply_coe]; congr 1; exact AlgEquiv.apply_symm_apply s x
  rw [← h]
  change (dlift s).symm (dlift s _) = _
  rw [AlgEquiv.symm_apply_apply]

def normToPadic (x : E) : ℚ_[p] := Algebra.norm ℚ_[p] x

theorem algebraMap_normToPadic_eq_prod [FiniteDimensional ℚ_[p] E] [IsGalois ℚ_[p] E] (x : E) : algebraMap ℚ_[p] (Qp p) (normToPadic x) = ∏ s : E ≃ₐ[ℚ_[p]] E, dlift s (x : Qp p) := by
  have h := Algebra.norm_eq_prod_automorphisms ℚ_[p] x
  have h2 := congrArg (algebraMap E (Qp p)) h
  rw [← IsScalarTower.algebraMap_apply, map_prod] at h2
  rw [normToPadic, h2]
  exact Finset.prod_congr rfl fun s _ => (dlift_apply_coe s x).symm

theorem norm_normToPadic_eq_one [FiniteDimensional ℚ_[p] E] [IsGalois ℚ_[p] E] {x : E} (hx : ‖(x : Qp p)‖ = 1) : ‖normToPadic x‖ = 1 := by
  rw [← PadicAlgCl.norm_extends p, algebraMap_normToPadic_eq_prod, norm_prod]
  exact Finset.prod_eq_one fun s _ => by rw [norm_gal, hx]

theorem normToPadic_mul (x y : E) : normToPadic (x * y) = normToPadic x * normToPadic y := map_mul _ x y

end

open HodgeTateEigenvectorProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem alg_isom : Isometry (algebraMap ℚ_[p] (Qp p)) :=
  AddMonoidHomClass.isometry_of_norm _ (PadicAlgCl.norm_extends p)

theorem gal_cont (δ : Γ p) : Continuous (δ : Qp p → Qp p) :=
  (AddMonoidHomClass.isometry_of_norm δ (norm_gal δ)).continuous

def cyclotomicUnitChar (g : Γ p) : ℤ_[p]ˣ := cyclotomicCharacter (Qp p) p g.toRingEquiv

theorem cyclotomicUnitChar_mul (g h : Γ p) : cyclotomicUnitChar (g * h) = cyclotomicUnitChar g * cyclotomicUnitChar h := Units.ext (chi_mul g h)

theorem continuous_cyclotomicUnitChar : Continuous fun g : Γ p => ((cyclotomicUnitChar g : ℤ_[p]) : ℚ_[p]) := by
  have h1 : Continuous fun g : Γ p => (cyclotomicUnitChar g : ℤ_[p]) :=
    Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (Qp p))
  have h2 : Continuous ((↑) : ℤ_[p] → ℚ_[p]) := continuous_subtype_val
  exact h2.comp h1

theorem algebraMap_cyclotomicUnitChar (g : Γ p) : algebraMap ℚ_[p] (Qp p) ((cyclotomicUnitChar g : ℤ_[p]) : ℚ_[p]) = (epsL g : Qp p) := by
  rw [cyclotomicCharacter_val_eq_algebraMap, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]; rfl

theorem cyclotomicUnitChar_coe_ne_zero (g : Γ p) : ((cyclotomicUnitChar g : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun h => by
  have := algebraMap_cyclotomicUnitChar g
  rw [h, map_zero] at this
  exact (epsL g).ne_zero this.symm

def padicIntUnitsMap : ℤ_[p]ˣ →* (ℚ_[p])ˣ := Units.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toMonoidHom

theorem padicIntUnitsMap_coe (u : ℤ_[p]ˣ) : ((padicIntUnitsMap u : (ℚ_[p])ˣ) : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) := rfl

end
end HodgeTateEigenvectorProduct
end EichlerShimuraIwahori
end
section

open PadicHodge
open scoped TensorProduct

namespace EichlerShimuraIwahori
namespace EmbeddingRestrictionCount
open HodgeTateEigenvectorProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def inverseLiftRestrict (K : PadicCoeffField p) {E : PadicCoeffField p} (s : E ≃ₐ[ℚ_[p]] E) : K →ₐ[ℚ_[p]] Qp p := ((dlift s)⁻¹ : Γ p).toAlgHom.comp K.val

theorem rK_apply {K E : PadicCoeffField p} (hKE : K ≤ E) (s : E ≃ₐ[ℚ_[p]] E) (k : K) :
    inverseLiftRestrict K s k = ((s⁻¹ ⟨k, hKE k.2⟩ : E) : Qp p) :=
  dlift_inv_apply_coe s ⟨k, hKE k.2⟩

theorem rK_eq_val {K E : PadicCoeffField p} (hKE : K ≤ E) (t : E ≃ₐ[ℚ_[p]] E) :
    inverseLiftRestrict K t = K.val ↔ ∀ k : K, ((t⁻¹ ⟨k, hKE k.2⟩ : E) : Qp p) = k := by
  constructor
  · intro h k; rw [← rK_apply hKE, h]; rfl
  · intro h; ext k; rw [rK_apply hKE, h]; rfl

theorem rK_mul {K E : PadicCoeffField p} (hKE : K ≤ E) (t s : E ≃ₐ[ℚ_[p]] E) :
    inverseLiftRestrict K (t * s) = inverseLiftRestrict K s ↔ inverseLiftRestrict K t = K.val := by
  rw [rK_eq_val hKE]
  constructor
  · intro h k
    have := congrArg (fun φ : K →ₐ[ℚ_[p]] Qp p => φ k) h
    simp only [rK_apply hKE, mul_inv_rev, AlgEquiv.mul_apply] at this
    have i : t⁻¹ ⟨k, hKE k.2⟩ = ⟨k, hKE k.2⟩ := s⁻¹.injective (Subtype.ext this)
    exact congrArg Subtype.val i
  · intro h
    ext k
    simp only [rK_apply hKE, mul_inv_rev, AlgEquiv.mul_apply]
    congr 2
    exact Subtype.ext (h k)

theorem rK_surj {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [IsGalois ℚ_[p] E] (hKE : K ≤ E)
    (τ : K →ₐ[ℚ_[p]] Qp p) : ∃ s : E ≃ₐ[ℚ_[p]] E, inverseLiftRestrict K s = τ := by
  let σ := τ.liftNormal (Qp p)
  let σe : Qp p ≃ₐ[ℚ_[p]] Qp p := AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ)
  refine ⟨(σe.restrictNormal E)⁻¹, ?_⟩
  ext k
  rw [rK_apply hKE, inv_inv]
  have := AlgEquiv.restrictNormal_commutes σe E ⟨k, hKE k.2⟩
  exact this.trans (τ.liftNormal_commutes (Qp p) k)

end

open HodgeTateEigenvectorProduct EmbeddingRestrictionCount
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem count {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E] [IsGalois ℚ_[p] E]
    (hKE : K ≤ E) (a : (K →ₐ[ℚ_[p]] Qp p) → ℤ) :
    ∃ m : ℕ, 0 < m ∧ Module.finrank ℚ_[p] E = m * Module.finrank ℚ_[p] K ∧
      ∑ s : E ≃ₐ[ℚ_[p]] E, a (inverseLiftRestrict K s) = m * ∑ τ, a τ := by
  classical
  set m := (Finset.univ.filter fun t : E ≃ₐ[ℚ_[p]] E => inverseLiftRestrict K t = K.val).card with hm
  have fib : ∀ τ, (Finset.univ.filter fun s : E ≃ₐ[ℚ_[p]] E => inverseLiftRestrict K s = τ).card = m := by
    intro τ
    obtain ⟨s₀, rfl⟩ := rK_surj hKE τ
    symm
    apply Finset.card_nbij' (· * s₀) (· * s₀⁻¹)
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      exact (rK_mul hKE t s₀).2 ht
    · intro s hs
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
      exact (rK_mul hKE (s * s₀⁻¹) s₀).1 (by simpa [mul_assoc] using hs)
    · intro t _; simp [mul_assoc]
    · intro s _; simp [mul_assoc]
  have m0 : 0 < m := Finset.card_pos.2 ⟨1, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rK_eq_val hKE, inv_one]
    intro k; rfl⟩
  refine ⟨m, m0, ?_, ?_⟩
  · have h1 := IsGalois.card_aut_eq_finrank ℚ_[p] E
    have h2 := AlgHom.card ℚ_[p] K (Qp p)
    have h3 := Finset.card_eq_sum_card_fiberwise (f := inverseLiftRestrict K) (s := (Finset.univ : Finset (E ≃ₐ[ℚ_[p]] E))) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    rw [Nat.card_eq_fintype_card] at h1
    rw [← h1, ← h2, ← Finset.card_univ, h3, Finset.sum_congr rfl fun τ _ => fib τ, Finset.sum_const,
      smul_eq_mul, Finset.card_univ, mul_comm]
  · rw [← Finset.sum_fiberwise Finset.univ (inverseLiftRestrict K) (fun s => a (inverseLiftRestrict K s)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2], Finset.sum_const, fib,
      nsmul_eq_mul]

end
end EmbeddingRestrictionCount
end EichlerShimuraIwahori
end
section

open PadicHodge PadicHodge.W PadicHodge.G
open scoped TensorProduct Matrix
open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge IsDedekindDomain

namespace EichlerShimuraIwahori
namespace EmbeddingPlaceFrobenius
open HodgeTateEigenvectorProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sen_norm {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [IsGalois ℚ_[p] E]
    {χ : LRep p 1} (hρ : IsRepL K.fixingSubgroup χ) (y : Γ p → E)
    (hy : ∀ g ∈ K.fixingSubgroup, (χ g).val 0 0 = y g) (hy1 : ∀ g, ‖(y g : Qp p)‖ = 1)
    (b : (E ≃ₐ[ℚ_[p]] E) → ℤ) (hb : ∀ s, HasHT K.fixingSubgroup χ (dlift s)⁻¹ {b s}) :
    ∃ H' ≤ K.fixingSubgroup, IsOpen (H' : Set (Γ p)) ∧ ∀ g ∈ H', Deg g 0 0 →
      (∏ s : E ≃ₐ[ℚ_[p]] E, dlift s ((χ g).val 0 0)) * ((epsL g ^ (∑ s, b s) : (Qp p)ˣ) : Qp p) = 1 := by
  set H := K.fixingSubgroup with hH
  obtain ⟨U, x, hU, hx0, hx⟩ := exists_hodgeTate_eigenvector_prod hρ.1 (fun s => (dlift s)⁻¹) b hb
  set B := ∑ s, b s with hB
  let ν : Γ p → ℤ_[p]ˣ := fun g => PadicInt.mkUnits (norm_normToPadic_eq_one (hy1 g))
  let η : Γ p → ℤ_[p]ˣ := fun g => (ν g)⁻¹ * (cyclotomicUnitChar g) ^ (-B)
  have hν : ∀ g, ((ν g : ℤ_[p]) : ℚ_[p]) = normToPadic (y g) := fun g => rfl
  have nq0 : ∀ g, normToPadic (y g) ≠ 0 := fun g h => by
    have := norm_normToPadic_eq_one (hy1 g); rw [h, norm_zero] at this; exact zero_ne_one this
  have F1 : ∀ g ∈ H, algebraMap ℚ_[p] (Qp p) (normToPadic (y g)) = ∏ s : E ≃ₐ[ℚ_[p]] E, dlift s ((χ g).val 0 0) := fun g hg => by
    rw [algebraMap_normToPadic_eq_prod, hy g hg]
  have F0 : ∀ g, ((η g : ℤ_[p]) : ℚ_[p]) = (normToPadic (y g))⁻¹ * ((cyclotomicUnitChar g : ℤ_[p]) : ℚ_[p]) ^ (-B) := fun g => by
    rw [← padicIntUnitsMap_coe, map_mul, map_inv, map_zpow, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      padicIntUnitsMap_coe, padicIntUnitsMap_coe, hν]
  have arithmeticMulAction : ∀ g ∈ H, ∀ h ∈ H, y (g * h) = y g * y h := fun g hg h hh => Subtype.ext (by
    rw [IntermediateField.coe_mul, ← hy g hg, ← hy h hh, ← hy _ (mul_mem hg hh), hρ.2.1 g hg h hh]
    simp [Matrix.mul_apply])
  have M : ∀ g ∈ H ⊓ U, ∀ h ∈ H ⊓ U, η (g * h) = η g * η h := fun g hg h hh => by
    have e1 : ν (g * h) = ν g * ν h := Units.ext (Subtype.ext (by
      change normToPadic (y (g * h)) = normToPadic (y g) * normToPadic (y h)
      rw [arithmeticMulAction g hg.1 h hh.1, normToPadic_mul]))
    simp only [η, e1, cyclotomicUnitChar_mul, mul_inv, mul_zpow]
    ac_rfl
  have C : ContinuousOn (fun g => (η g : ℤ_[p])) (H ⊓ U : Subgroup (Γ p)) := by
    have ind : Topology.IsInducing (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) :=
      (AddMonoidHomClass.isometry_of_norm (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])
        fun x => (PadicInt.norm_def (z := x)).symm).isEmbedding.isInducing
    refine (ind.continuousOn_iff (f := fun g => (η g : ℤ_[p]))).2 ?_
    have c1 : ContinuousOn (fun g => normToPadic (y g)) H := by
      rw [alg_isom.isEmbedding.isInducing.continuousOn_iff]
      refine ContinuousOn.congr (s := H) ?_ fun g hg => F1 g hg
      refine continuousOn_finsetProd _ fun s _ => (gal_cont _).comp_continuousOn ?_
      exact ((continuous_apply 0).comp (continuous_apply 0)).comp_continuousOn hρ.2.2
    have c2 := (c1.mono (fun g hg => hg.1 : ((H ⊓ U : Subgroup (Γ p)) : Set (Γ p)) ⊆ H)).inv₀ fun g _ => nq0 g
    have c3 := ((continuous_cyclotomicUnitChar (p := p)).continuousOn (s := ((H ⊓ U : Subgroup (Γ p)) : Set (Γ p)))).zpow₀ (-B)
      fun g _ => Or.inl (cyclotomicUnitChar_coe_ne_zero g)
    exact (c2.mul c3).congr fun g _ => F0 g
  have S : ∀ g ∈ H ⊓ U, σC g x = algebraMap ℚ_[p] ℂ_[p] (η g : ℤ_[p]) * x := fun g hg => by
    have h := hx g hg.2
    simp only [inv_inv] at h
    rw [← F1 g hg.1, ← IsScalarTower.algebraMap_apply] at h
    have e : eC g = algebraMap ℚ_[p] ℂ_[p] ((cyclotomicUnitChar g : ℤ_[p]) : ℚ_[p]) := by
      rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qp p) ℂ_[p], algebraMap_cyclotomicUnitChar]; rfl
    rw [e, ← map_zpow₀] at h
    rw [F0, map_mul, map_zpow₀, map_inv₀]
    conv_rhs => rw [← h]
    have a0 : algebraMap ℚ_[p] ℂ_[p] (normToPadic (y g)) ≠ 0 := (map_ne_zero _).2 (nq0 g)
    have a1 : algebraMap ℚ_[p] ℂ_[p] ((cyclotomicUnitChar g : ℤ_[p]) : ℚ_[p]) ≠ 0 := (map_ne_zero _).2 (cyclotomicUnitChar_coe_ne_zero g)
    rw [map_zpow₀, zpow_neg]
    field_simp
  obtain ⟨H', le, o, h⟩ := PeriodModulesAndTowers.sen p (H ⊓ U) η x (hρ.1.inter hU) M C hx0 S
  refine ⟨H', le.trans inf_le_left, o, fun g hg d => ?_⟩
  have e := congrArg (fun u : ℤ_[p]ˣ => ((u : ℤ_[p]) : ℚ_[p])) (h g hg d)
  simp only [F0] at e
  rw [← F1 g (le hg).1, Units.val_zpow_eq_zpow_val, ← algebraMap_cyclotomicUnitChar, ← map_zpow₀, ← map_mul]
  rw [map_eq_one_iff _ (algebraMap ℚ_[p] (Qp p)).injective]
  have := nq0 g
  have := cyclotomicUnitChar_coe_ne_zero g
  rw [zpow_neg] at e
  field_simp at e
  simpa [mul_comm] using e.symm

end

noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure PadicEmbeddingPlace (p : ℕ) [Fact p.Prime] where
  j : Qb →+* Ql p
  P : Ideal Zb
  max : P.IsMaximal
  mem : (p : Zb) ∈ P
  ind : Ind j P

theorem nonempty_padicEmbeddingPlace (p : ℕ) [Fact p.Prime] : Nonempty (PadicEmbeddingPlace p) := by
  let j : Qb →+* Ql p := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Ql p)).toRingHom
  obtain ⟨P, hm, hp, hi⟩ := (trans p).ind j
  exact ⟨⟨j, P, hm, hp, hi⟩⟩

def padicEmbeddingPlaceChoice (p : ℕ) [Fact p.Prime] : PadicEmbeddingPlace p := Classical.choice (nonempty_padicEmbeddingPlace p)

theorem localSubgroup_bot_eq_top : localGaloisComap (padicEmbeddingPlaceChoice p).j ⊥ (padicEmbeddingPlaceChoice p).P = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  show res (padicEmbeddingPlaceChoice p).j g ∈ loc ⊥ (padicEmbeddingPlaceChoice p).P
  refine ⟨?_, ?_⟩
  · rw [← (trans p).range (padicEmbeddingPlaceChoice p).P (padicEmbeddingPlaceChoice p).j (padicEmbeddingPlaceChoice p).ind]; exact ⟨g, rfl⟩
  · show _ ∈ (⊥ : Fld).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]; trivial

theorem ex_k (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) :
    ∃ k : Fld, FiniteDimensional ℚ k ∧ localGaloisComap (padicEmbeddingPlaceChoice p).j k (padicEmbeddingPlaceChoice p).P = H := by
  obtain ⟨k, -, hk, e⟩ := (trans p).exact (padicEmbeddingPlaceChoice p).P (padicEmbeddingPlaceChoice p).j ⊥ (padicEmbeddingPlaceChoice p).ind inferInstance H
    (localSubgroup_bot_eq_top (p := p) ▸ le_top) hH
  exact ⟨k, hk, e⟩

theorem frob_open (hr : RDw) (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) :
    ∃ f, ResidueFieldDegreeDivides H f ∧ ∃ g ∈ H, Deg g 0 f := by
  obtain ⟨k, hk, e⟩ := ex_k H hH
  have : NumberField k := ⟨⟩
  have := (padicEmbeddingPlaceChoice p).max.isPrime
  have hpr : ((padicEmbeddingPlaceChoice p).P.comap (algebraMap (𝓞 k) Zb)).IsPrime := Ideal.comap_isPrime _ _
  have hne : (padicEmbeddingPlaceChoice p).P.comap (algebraMap (𝓞 k) Zb) ≠ ⊥ := fun h => by
    have : ((p : ℕ) : 𝓞 k) ∈ (padicEmbeddingPlaceChoice p).P.comap (algebraMap (𝓞 k) Zb) := by
      rw [Ideal.mem_comap, map_natCast]; exact (padicEmbeddingPlaceChoice p).mem
    rw [h, Ideal.mem_bot] at this
    exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero this
  let w : HeightOneSpectrum (𝓞 k) := ⟨_, hpr, hne⟩
  let v : UnitarySimilitudeShimura.Over k w := ⟨(padicEmbeddingPlaceChoice p).P, (padicEmbeddingPlaceChoice p).max, rfl⟩
  obtain ⟨⟨f, hf⟩, h⟩ := hr p k w v (padicEmbeddingPlaceChoice p).mem
  obtain ⟨h1, g, hg, d, -⟩ := h (padicEmbeddingPlaceChoice p).j (padicEmbeddingPlaceChoice p).ind f hf
  exact ⟨f, e ▸ h1, g, e ▸ hg, d⟩

end
end EmbeddingPlaceFrobenius
end EichlerShimuraIwahori
end
section

open PadicHodge IntermediateField
open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W

namespace EichlerShimuraIwahori
namespace RankOneSlopeNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem integralLocal_rankOne {H : Subgroup (Γ p)} {χ : LRep p 1} (hρ : IsRepL H χ) : IsIntegralRepOn H χ := by
  obtain ⟨X, hX⟩ := (trans p).lat 1 H χ hρ
  intro g hg i j
  fin_cases i; fin_cases j
  have h := hX g hg 0 0
  have e : (X * χ g * X⁻¹).val 0 0 = (χ g).val 0 0 := by
    have := congrFun (congrFun X.inv_mul 0) 0
    simp only [Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.one_apply_eq] at this ⊢
    calc _ = (χ g).val 0 0 * ((X⁻¹).val 0 0 * X.val 0 0) := by ring
      _ = _ := by rw [this, mul_one]
  rw [e] at h
  exact h

theorem field_of {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {χ : LRep p 1} (hρ : IsRepL K.fixingSubgroup χ) :
    ∃ (E : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E) (_ : IsGalois ℚ_[p] E) (y : Γ p → E), K ≤ E ∧
      (∀ g ∈ K.fixingSubgroup, (χ g).val 0 0 = y g) ∧ ∀ g, ‖(y g : Qp p)‖ = 1 := by
  obtain ⟨E₁, ρ', hK, hE, e⟩ := (trans p).fld 1 _ χ hρ (integralLocal_rankOne hρ) K inferInstance
  let E : PadicCoeffField p := normalClosure ℚ_[p] E₁ (Qp p)
  have h1 : E₁ ≤ E := le_normalClosure E₁
  have mem : ∀ g, ((ρ' g).val 0 0 : Qp p) ∈ E := fun g => h1 ((ρ' g).val 0 0).2.1
  refine ⟨E, inferInstance, inferInstance, fun g => ⟨_, mem g⟩, hK.trans h1, fun g hg => ?_, fun g => ?_⟩
  · rw [← e g hg]; rfl
  · change ‖((ρ' g).val 0 0 : Qp p)‖ = 1
    have u := congrFun (congrFun (ρ' g).inv_mul 0) 0
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq] at u
    have u' := congrArg (fun z : OE E₁ => ‖(z : Qp p)‖) u
    simp only [Subalgebra.coe_mul, norm_mul, Subalgebra.coe_one, norm_one] at u'
    have a1 := ((ρ' g).val 0 0).2.2
    have a2 := ((ρ' g)⁻¹.val 0 0).2.2
    have a3 := norm_nonneg ((ρ' g).val 0 0 : Qp p)
    have a4 := norm_nonneg ((ρ' g)⁻¹.val 0 0 : Qp p)
    nlinarith

end

open CyclotomicPeriodFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ofUnit (v : Γ p → (Qp p)ˣ) : LRep p 1 := fun g => Units.map (Matrix.scalar (Fin 1) : Qp p →+* _).toMonoidHom (v g)

theorem ofUnit_val_zero_zero (v : Γ p → (Qp p)ˣ) (g : Γ p) : (ofUnit v g).val 0 0 = v g := by simp [ofUnit]

def rankOneEntryUnit (χ : LRep p 1) (g : Γ p) : (Qp p)ˣ where
  val := (χ g).val 0 0
  inv := (χ g)⁻¹.val 0 0
  val_inv := by simpa [Matrix.mul_apply] using congrFun (congrFun (χ g).mul_inv 0) 0
  inv_val := by simpa [Matrix.mul_apply] using congrFun (congrFun (χ g).inv_mul 0) 0

theorem rankOneEntryUnit_coe (χ : LRep p 1) (g : Γ p) : (rankOneEntryUnit χ g : Qp p) = (χ g).val 0 0 := rfl

theorem gl_one_ext {a b : GL (Fin 1) (Qp p)} (h : a.val 0 0 = b.val 0 0) : a = b := by
  ext i j; fin_cases i; fin_cases j; exact h

theorem isRepL_ofUnit {H : Subgroup (Γ p)} {v : Γ p → (Qp p)ˣ} (ho : IsOpen (H : Set (Γ p)))
    (hm : ∀ a ∈ H, ∀ b ∈ H, v (a * b) = v a * v b) (hc : ContinuousOn (fun g => (v g : Qp p)) H) :
    IsRepL H (ofUnit v) := by
  refine ⟨ho, fun a ha b hb => gl_one_ext ?_, ?_⟩
  · rw [ofUnit_val_zero_zero, hm a ha b hb]; simp [ofUnit, Matrix.mul_apply]
  · have : (fun g => (ofUnit v g).val) = fun g => Matrix.scalar (Fin 1) (v g : Qp p) := by
      funext g; simp [ofUnit]
    rw [this]
    exact (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id)).comp_continuousOn hc

theorem hasUnitPeriodEigenvalue_of_unramified (L : Laws p) {H : Subgroup (Γ p)} {ρ : LRep p 1} {f : ℕ} {g : Γ p} (hf : ResidueFieldDegreeDivides H f)
    (hρ : IsRepL H ρ) (hu : ∀ g ∈ H, Deg g 0 0 → ρ g = 1) (hg : g ∈ H) (d : Deg g 0 f) :
    HasUnitPeriodEigenvalue H ρ f ((ρ g).val 0 0) := by
  have := L.unr 1 H ρ f g hf hρ hu hg d
  have e : (ρ g).val = Matrix.scalar (Fin 1) ((ρ g).val 0 0) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [e] at this
  exact hasFrobeniusMatrix_scalar_iff.1 this

theorem residueFieldDegreeDivides_mul {H : Subgroup (Γ p)} {f : ℕ} (h : ResidueFieldDegreeDivides H f) (m : ℕ) (hm : 0 < m) : ResidueFieldDegreeDivides H (f * m) := by
  refine ⟨Nat.mul_pos h.1 hm, ?_⟩
  induction m, hm using Nat.le_induction with
  | base => simpa using h.2
  | succ m hm ih =>
    intro x hx h1
    have y1 : ∀ g ∈ H, g (x ^ p ^ f) = x ^ p ^ f := fun g hg => by rw [map_pow, hx g hg]
    have y2 : ‖x ^ p ^ f‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h1
    have a := ih _ y1 y2
    have b := h.2 x hx h1
    rw [Nat.mul_succ, pow_add, mul_comm (p ^ (f * m)), pow_mul]
    calc ‖(x ^ p ^ f) ^ p ^ (f * m) - x‖ = ‖((x ^ p ^ f) ^ p ^ (f * m) - x ^ p ^ f) + (x ^ p ^ f - x)‖ := by
          congr 1; ring
      _ ≤ Max.max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt a b

end

open CyclotomicPeriodFrobenius RankOneUnitPeriod HodgeTateEigenvectorProduct EmbeddingPlaceFrobenius RankOneSlopeNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_eps (g : Γ p) : ‖(epsL g : Qp p)‖ = 1 := by
  rw [← algebraMap_cyclotomicUnitChar, PadicAlgCl.norm_extends]
  exact PadicInt.norm_units _

theorem core (L : Laws p) (hr : RDw) {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [IsGalois ℚ_[p] E]
    {χ : LRep p 1} {f : ℕ} {c : Qp p} (hf : ResidueFieldDegreeDivides K.fixingSubgroup f) (hc : Crys K.fixingSubgroup χ)
    (hF : HasFrobeniusMatrix K.fixingSubgroup χ f (Matrix.scalar _ c))
    (y : Γ p → E) (hy : ∀ g ∈ K.fixingSubgroup, (χ g).val 0 0 = y g) (hy1 : ∀ g, ‖(y g : Qp p)‖ = 1)
    (b : (E ≃ₐ[ℚ_[p]] E) → ℤ) (hb : ∀ s, HasHT K.fixingSubgroup χ (dlift s)⁻¹ {b s}) :
    ‖c‖ ^ Fintype.card (E ≃ₐ[ℚ_[p]] E) = ‖(p : Qp p)‖ ^ ((f : ℤ) * ∑ s, b s) := by
  set H := K.fixingSubgroup with hH
  have hρ := hc.1
  obtain ⟨H', le, o, hun⟩ := sen_norm hρ y hy hy1 b hb
  set B := ∑ s, b s with hB
  let w : Γ p → (Qp p)ˣ := fun g => ∏ s : E ≃ₐ[ℚ_[p]] E, Units.map ((dlift s : Γ p) : Qp p →* Qp p) (rankOneEntryUnit χ g)
  let v : Γ p → (Qp p)ˣ := fun g => w g * epsL g ^ B
  have hw : ∀ g, (w g : Qp p) = ∏ s : E ≃ₐ[ℚ_[p]] E, dlift s ((χ g).val 0 0) := fun g => by
    simp [w, Units.coe_prod, rankOneEntryUnit_coe]
  have hv : ∀ g, (v g : Qp p) = (∏ s : E ≃ₐ[ℚ_[p]] E, dlift s ((χ g).val 0 0)) * ((epsL g ^ B : (Qp p)ˣ) : Qp p) :=
    fun g => by rw [Units.val_mul, hw]
  have A1 : HasUnitPeriodEigenvalue H (ofUnit w) f (∏ s : E ≃ₐ[ℚ_[p]] E, dlift s c) :=
    hasUnitPeriodEigenvalue_prod_conj (fun s => dlift s) (hasFrobeniusMatrix_scalar_iff.1 hF) fun g _ => by rw [ofUnit_val_zero_zero, hw]
  have A2 : HasUnitPeriodEigenvalue H (ofUnit v) f ((∏ s : E ≃ₐ[ℚ_[p]] E, dlift s c) * (((RankOneUnitPeriod.pUnit (p := p)) ^ f) ^ (-B) : (Qp p)ˣ)) :=
    hasUnitPeriodEigenvalue_cyclotomic_twist B A1 fun g _ => by rw [ofUnit_val_zero_zero, ofUnit_val_zero_zero]; exact (Units.val_mul _ _).trans (mul_comm _ _)
  have chiU_mul : ∀ a ∈ H, ∀ b ∈ H, rankOneEntryUnit χ (a * b) = rankOneEntryUnit χ a * rankOneEntryUnit χ b := fun a ha b hb => Units.ext (by
    rw [Units.val_mul, rankOneEntryUnit_coe, rankOneEntryUnit_coe, rankOneEntryUnit_coe, hρ.2.1 a ha b hb]
    simp [Matrix.mul_apply])
  have vmul : ∀ a ∈ H', ∀ b ∈ H', v (a * b) = v a * v b := fun a ha b hb => by
    simp only [v, w, chiU_mul a (le ha) b (le hb), map_mul, Finset.prod_mul_distrib, cyclotomicCharacter_map_mul, mul_zpow]
    ac_rfl
  have vcont : ContinuousOn (fun g => (v g : Qp p)) H' := by
    refine ContinuousOn.congr (f := fun g => (∏ s : E ≃ₐ[ℚ_[p]] E, dlift s ((χ g).val 0 0)) *
      ((epsL g ^ B : (Qp p)ˣ) : Qp p)) ?_ fun g _ => hv g
    refine ContinuousOn.mul ?_ (cont_eps B).continuousOn
    refine continuousOn_finsetProd _ fun s _ => (gal_cont _).comp_continuousOn ?_
    exact (((continuous_apply 0).comp (continuous_apply 0)).comp_continuousOn hρ.2.2).mono le
  have rep : IsRepL H' (ofUnit v) := isRepL_ofUnit o vmul vcont
  have unr : ∀ g ∈ H', Deg g 0 0 → ofUnit v g = 1 := fun g hg d => gl_one_ext (by
    rw [ofUnit_val_zero_zero, hv, hun g hg d]; simp)
  obtain ⟨f', hrd, g, hg, d⟩ := frob_open hr H' o
  have A3 := hasUnitPeriodEigenvalue_of_unramified L hrd rep unr hg d
  have A4 := hasUnitPeriodEigenvalue_pow A3 f
  have A5 := hasUnitPeriodEigenvalue_pow (hasUnitPeriodEigenvalue_of_le le A2) f'
  rw [mul_comm f f'] at A5
  have eq := hasUnitPeriodEigenvalue_unique A4 A5 o (residueFieldDegreeDivides_mul hrd f hf.1) L
  have n1 : ‖(ofUnit v g).val 0 0‖ = 1 := by
    rw [ofUnit_val_zero_zero, hv, norm_mul, norm_prod, Units.val_zpow_eq_zpow_val, norm_zpow, norm_eps, one_zpow, mul_one]
    refine Finset.prod_eq_one fun s _ => ?_
    rw [norm_gal, hy g (le hg)]
    exact hy1 g
  have n2 := congrArg norm eq
  rw [norm_pow, n1, one_pow, norm_pow] at n2
  have n3 : ‖(∏ s : E ≃ₐ[ℚ_[p]] E, dlift s c) * (((RankOneUnitPeriod.pUnit (p := p)) ^ f) ^ (-B) : (Qp p)ˣ)‖ = 1 :=
    ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.pos_iff_ne_zero.1 hrd.1)).1 n2.symm)
  rw [norm_mul, norm_prod, Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_pow_eq_pow_val, norm_pow] at n3
  simp only [norm_gal, Finset.prod_const, Finset.card_univ] at n3
  have pn : ‖((pUnit (p := p) : (Qp p)ˣ) : Qp p)‖ ≠ 0 := norm_ne_zero_iff.2 (Units.ne_zero _)
  have pe : ((pUnit (p := p) : (Qp p)ˣ) : Qp p) = (p : Qp p) := rfl
  rw [pe] at pn n3
  rw [zpow_mul, zpow_natCast]
  have := congrArg (· * (‖(p : Qp p)‖ ^ f) ^ B) n3
  simp only [one_mul, mul_assoc] at this
  rw [← zpow_add₀ (pow_ne_zero _ pn), neg_add_cancel, zpow_zero, mul_one] at this
  rw [this]

end
end RankOneSlopeNorm
end EichlerShimuraIwahori
end
section

open PadicHodge

namespace EichlerShimuraIwahori

theorem slope1 (p : ℕ) [Fact p.Prime] (_h1 : FixPhi p) (h2 : Laws p) (h3 : RDw) : EichlerShimuraIwahori.Slope1 p := by
  intro K _ χ f c a hf hc hF hHT
  obtain ⟨E, _, _, y, hKE, hy, hy1⟩ := RankOneSlopeNorm.field_of hc.1
  obtain ⟨m, m0, hd, hs⟩ := EmbeddingRestrictionCount.count hKE a
  have core := RankOneSlopeNorm.core h2 h3 hf hc hF y hy hy1 (fun s => a (EmbeddingRestrictionCount.inverseLiftRestrict K s)) fun s => hHT _
  have hcard : Fintype.card (E ≃ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] E := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ_[p] E
  rw [hcard, hd, hs] at core
  have m0' : m ≠ 0 := Nat.pos_iff_ne_zero.1 m0
  refine (pow_left_inj₀ (pow_nonneg (norm_nonneg c) _) (zpow_nonneg (norm_nonneg _) _) m0').1 ?_
  rw [← pow_mul, mul_comm _ m, core, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

end EichlerShimuraIwahori

end

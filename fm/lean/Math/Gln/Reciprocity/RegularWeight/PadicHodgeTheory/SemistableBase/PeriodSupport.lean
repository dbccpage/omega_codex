import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.KroneckerProducts
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.BasePoint
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace WedgePeriodFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem a0_phiQ (δ : Dat lam (inc (le_refl E))) :
    δ.A0.val * δ.Q.map (BreuilKisin.fB (p := p) _) = (p : BmaxPlusWithCoefficients p (OE E)) ^ δ.c • δ.Q := by
  have ht := WedgePeriodExistence.t_pow_mem_nonZeroDivisors₃ E δ.c
  have hqp := FrobeniusEigenvalueNonzero.mul_comm_eq_smul_one_of_nonZeroDivisor _ _ _ ht δ.PQ
  have e1 : δ.P.map (BreuilKisin.fB (p := p) _) * δ.Q.map (BreuilKisin.fB (p := p) _) =
      ((p : BmaxPlusWithCoefficients p (OE E)) ^ δ.c * tB p (OE E) ^ δ.c) • (1 : Matrix (Fin m) (Fin m) _) := by
    rw [← Matrix.map_mul, δ.PQ, SemistableCompatibility.FixedPeriodUnit.map_smul_one_matrix, map_pow, show BreuilKisin.fB (p := p) (OE E) = (mφ p (OE E)).B from rfl,
      PadicHodge.t_phi, mul_pow]
  rw [show BreuilKisin.fB (p := p) (OE E) = (mφ p (OE E)).B from rfl] at e1
  rw [δ.phi, Matrix.mul_assoc] at e1
  have e2 := congrArg (δ.Q * ·) e1
  simp only [← Matrix.mul_assoc, hqp, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at e2
  ext a b
  have e3 := congrFun (congrFun e2 a) b
  simp only [Matrix.smul_apply, smul_eq_mul] at e3
  rw [Matrix.smul_apply, smul_eq_mul]
  rw [show BreuilKisin.fB (p := p) (OE E) = (mφ p (OE E)).B from rfl]
  rw [mul_assoc, mul_left_comm] at e3
  exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 ht).1 (_ - _) (by rw [mul_sub, e3, sub_self]))

theorem phi_y (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (i : ℕ) (x : Sub m i → BmaxPlusWithCoefficients p (OE E)) (g : ℕ)
    (hx : ∀ s, BreuilKisin.fB (p := p) _ (x s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * x s) (s : Sub m i) :
    (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (∏ l ∈ s.1, α j l)) * BreuilKisin.fB _ ((cmp i δ.Q *ᵥ x) s) =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ (δ.c * i + g) * (cmp i δ.Q *ᵥ x) s := by
  have e := congrArg (cmp i) (a0_phiQ δ)
  rw [compound_laws.mul, compound_laws.smul, UnipotentCompoundMatrix.a0_diag hG, compound_laws.diag, ← pow_mul] at e
  have e2 := fun t => congrFun (congrFun e s) t
  simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at e2
  obtain ⟨ho, hid, hs⟩ := UnipotentCompoundMatrix.eps_o hG
  have hd : (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (∏ l ∈ s.1, α j l)) = ∏ a ∈ s.1, UnipotentCompoundMatrix.dA ε α a := by
    unfold UnipotentCompoundMatrix.dA; rw [UnipotentCompoundMatrix.prod_idem _ _ ho hid hs]; simp only [map_prod]
  rw [hd]
  have e3 : BreuilKisin.fB (p := p) _ ((cmp i δ.Q *ᵥ x) s) = ∑ t, cmp i (δ.Q.map (BreuilKisin.fB (p := p) _)) s t *
      ((p : BmaxPlusWithCoefficients p (OE E)) ^ g * x t) := by
    rw [compound_laws.map _ _ (BreuilKisin.fB (p := p) _)]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, hx]
  rw [e3, Finset.mul_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_assoc, e2 t, pow_add]; ring

theorem invariant_period_mul {H : Subgroup (Γ p)} {ρ₀ : Γ p → GL (Fin m) (OE E)} {η : Γ p → (OE E)ˣ} (i : ℕ)
    (x : Sub m i → BmaxPlusWithCoefficients p (OE E)) (g : ℕ) (u : BmaxPlusWithCoefficients p (OE E)) (K e : ℕ) (hKe : K ≤ e)
    (hu : ∀ h ∈ H, BreuilKisin.aB (p := p) _ ((η h : (OE E)ˣ) : OE E) * W.zB p (OE E) (chi h) ^ K * BreuilKisin.gB _ h u =
        W.zB p (OE E) (chi h) ^ e * u)
    (hx : ∀ h ∈ H, (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η h).map (BreuilKisin.aB (p := p) _) *ᵥ (fun s => BreuilKisin.gB _ h (x s)) =
      W.zB p (OE E) (chi h) ^ g • x) (h : Γ p) (hh : h ∈ H) :
    cmp i ((ρ₀ h).val.map (BreuilKisin.aB _)) *ᵥ (fun s => BreuilKisin.gB _ h (x s * u)) =
      W.zB p (OE E) (chi h) ^ (g + (e - K)) • (fun s => x s * u) := by
  have hz : IsUnit (W.zB p (OE E) (chi h) ^ K) :=
    ((Units.isUnit (cyclotomicCharacter (Qp p) p h.toRingEquiv)).map (W.zB p (OE E))).pow K
  have hη : BreuilKisin.aB (p := p) _ ((η h : (OE E)ˣ) : OE E) * BreuilKisin.aB (p := p) _ (((η h)⁻¹ : (OE E)ˣ) : OE E) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have e1 := hx h hh
  rw [WedgePeriodExistence.wedge_map_coefficient, Matrix.smul_mulVec] at e1
  have e2 : cmp i ((ρ₀ h).val.map (BreuilKisin.aB _)) *ᵥ (fun s => BreuilKisin.gB _ h (x s)) =
      (BreuilKisin.aB (p := p) _ ((η h : (OE E)ˣ) : OE E) * W.zB p (OE E) (chi h) ^ g) • x := by
    rw [← smul_smul, ← e1, smul_smul, hη, one_smul]
  apply hz.smul_left_cancel.1
  have e3 : (fun s => BreuilKisin.gB _ h (x s * u)) = BreuilKisin.gB _ h u • fun s => BreuilKisin.gB _ h (x s) := by
    funext s; rw [map_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e3, Matrix.mulVec_smul, e2, smul_smul, smul_smul, smul_smul]
  have key : W.zB p (OE E) (chi h) ^ K * BreuilKisin.gB _ h u * (BreuilKisin.aB (p := p) _ ((η h : (OE E)ˣ) : OE E) *
      W.zB p (OE E) (chi h) ^ g) = W.zB p (OE E) (chi h) ^ g * (W.zB p (OE E) (chi h) ^ e * u) := by
    rw [← hu h hh]; ring
  have key2 : W.zB p (OE E) (chi h) ^ K * W.zB p (OE E) (chi h) ^ (g + (e - K)) =
      W.zB p (OE E) (chi h) ^ g * W.zB p (OE E) (chi h) ^ e := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [key, key2]
  funext s; simp only [Pi.smul_apply, smul_eq_mul]; ring

end dat

end
end WedgePeriodFrobenius
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace WedgePeriodSupport
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i} {H : Subgroup (Γ p)} {ρ₀ : Γ p → GL (Fin m) (OE E)}

theorem inv_y (hPE : PerChrE p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p)
    (hB : Big H E) (hH : IsOpen (H : Set (Γ p))) (hR : RDx H F) (hεH : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j)
    (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (hN : SemistableCompatibility.GalN δ N H ρ₀) {η : Γ p → (OE E)ˣ} {ew : Γ p → ℤ} (i : ℕ)
    (hη : CharacterGroupOperations.IsCrystallineCharacter₂ H F η ((WedgePeriodExistence.cI α i : OE E) : Qp p) ew) (g : ℕ) (x : Sub m i → BmaxPlusWithCoefficients p (OE E))
    (hx : ∀ h ∈ H, (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η h).map (BreuilKisin.aB (p := p) _) *ᵥ (fun s => BreuilKisin.gB _ h (x s)) =
      W.zB p (OE E) (chi h) ^ g • x) :
    SemistableCompatibility.cmpDer i N *ᵥ (cmp i δ.Q *ᵥ x) = 0 ∧ ∀ s, IsTwistedInvariantPeriod p H η⁻¹ (δ.c * i + g) ((cmp i δ.Q *ᵥ x) s) := by
  obtain ⟨u, K, e, hu, hKe, huI⟩ := CharacterUntwisting.exists_untwisted_period hPE hD hB hH hR hεH hG i hη
  have h1 := CompoundDualStructure.struct1 hE hI hN i x u hu (g + (e - K))
    (fun h hh => WedgePeriodFrobenius.invariant_period_mul i x g u K e hKe huI hx h hh)
  refine ⟨h1.1, fun s h hh => ?_⟩
  set y := (cmp i δ.Q *ᵥ x) s
  have e1 := h1.2 h hh s
  have hz : IsUnit (W.zB p (OE E) (chi h) ^ e) :=
    ((Units.isUnit (cyclotomicCharacter (Qp p) p h.toRingEquiv)).map (W.zB p (OE E))).pow e
  set aη := BreuilKisin.aB (p := p) _ ((η h : (OE E)ˣ) : OE E)
  set z := W.zB p (OE E) (chi h)
  have e2 : (BreuilKisin.gB _ h y * z ^ e - aη * z ^ (δ.c * i + g) * z ^ e * y) * u = 0 := by
    have e3 := huI h hh
    have e4 : BreuilKisin.gB _ h y * BreuilKisin.gB _ h u = z ^ (δ.c * i + (g + (e - K))) * (y * u) := by rw [← map_mul]; exact e1
    have e5 : z ^ (δ.c * i + (g + (e - K))) * z ^ K = z ^ (δ.c * i + g) * z ^ e := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc (BreuilKisin.gB _ h y * z ^ e - aη * z ^ (δ.c * i + g) * z ^ e * y) * u
        = BreuilKisin.gB _ h y * (z ^ e * u) - aη * (z ^ (δ.c * i + g) * z ^ e) * y * u := by ring
      _ = BreuilKisin.gB _ h y * (aη * z ^ K * BreuilKisin.gB _ h u) - aη * (z ^ (δ.c * i + (g + (e - K))) * z ^ K) * y * u := by
          rw [e3, e5]
      _ = aη * z ^ K * (BreuilKisin.gB _ h y * BreuilKisin.gB _ h u - z ^ (δ.c * i + (g + (e - K))) * (y * u)) := by ring
      _ = 0 := by rw [e4, sub_self, mul_zero]
  have e6 := sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 hu).2 _ e2)
  have e7 : BreuilKisin.gB _ h y = aη * z ^ (δ.c * i + g) * y := by
    apply hz.mul_right_cancel
    rw [e6]; ring
  show BreuilKisin.aB (p := p) _ (((η⁻¹) h : (OE E)ˣ) : OE E) * BreuilKisin.gB _ h y = z ^ (δ.c * i + g) * y
  rw [e7, Pi.inv_apply, ← mul_assoc, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

theorem supp (hPE : PerChrE p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p)
    (hB : Big H E) (hH : IsOpen (H : Set (Γ p))) (hR : RDx H F) (hεH : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j)
    (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (hN : SemistableCompatibility.GalN δ N H ρ₀) {η : Γ p → (OE E)ˣ} {ew : Γ p → ℤ} (i : ℕ)
    (hi : i ≤ m) (hη : CharacterGroupOperations.IsCrystallineCharacter₂ H F η ((WedgePeriodExistence.cI α i : OE E) : Qp p) ew) (g : ℕ) (x : Sub m i → BmaxPlusWithCoefficients p (OE E))
    (hx : ∀ h ∈ H, (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η h).map (BreuilKisin.aB (p := p) _) *ᵥ (fun s => BreuilKisin.gB _ h (x s)) =
      W.zB p (OE E) (chi h) ^ g • x)
    (hxφ : ∀ s, BreuilKisin.fB (p := p) _ (x s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * x s) :
    ∀ s, s ≠ SemistableCompatibility.initialSegmentSubset m i hi → (cmp i δ.Q *ᵥ x) s = 0 := by
  have h1 := inv_y hPE hD hE hI hB hH hR hεH hG hN i hη g x hx
  exact InitialSubsetSupport.eq_zero_of_ne_initialSegmentSubset hPE hB hH hR hεH hG i hi hη (δ.c * i + g) _ h1.1 h1.2 (WedgePeriodFrobenius.phi_y hG i x g hxφ)

end dat

end
end WedgePeriodSupport
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace WedgePeriodRecovery
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i} {H : Subgroup (Γ p)} {ρ₀ : Γ p → GL (Fin m) (OE E)}

theorem compound_mul_compound_eq_smul_one (δ : Dat lam (inc (le_refl E))) (i : ℕ) :
    cmp i δ.P * cmp i δ.Q = (tB p (OE E) ^ (δ.c * i)) • (1 : Matrix (Sub m i) (Sub m i) _) := by
  rw [← compound_laws.mul, δ.PQ, compound_laws.smul, compound_laws.one, ← pow_mul]

theorem x_of_y (δ : Dat lam (inc (le_refl E))) (i : ℕ) (x : Sub m i → BmaxPlusWithCoefficients p (OE E)) :
    cmp i δ.P *ᵥ (cmp i δ.Q *ᵥ x) = tB p (OE E) ^ (δ.c * i) • x := by
  rw [Matrix.mulVec_mulVec, compound_mul_compound_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem zero_of_y (δ : Dat lam (inc (le_refl E))) (i : ℕ) (x : Sub m i → BmaxPlusWithCoefficients p (OE E))
    (h : cmp i δ.Q *ᵥ x = 0) : x = 0 := by
  have e := x_of_y δ i x
  rw [h, Matrix.mulVec_zero] at e
  funext s
  have := congrFun e s
  rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  exact (mem_nonZeroDivisors_iff.1 (WedgePeriodExistence.t_pow_mem_nonZeroDivisors₃ E (δ.c * i))).1 _ this.symm

theorem h0 (hPE : PerChrE p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p)
    (hB : Big H E) (hH : IsOpen (H : Set (Γ p))) (hR : RDx H F) (hεH : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j)
    (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (hN : SemistableCompatibility.GalN δ N H ρ₀) {η : Γ p → (OE E)ˣ} {ew : Γ p → ℤ} (i : ℕ)
    (hi : i ≤ m) (hη : CharacterGroupOperations.IsCrystallineCharacter₂ H F η ((WedgePeriodExistence.cI α i : OE E) : Qp p) ew) (g : ℕ)
    (x x' : Sub m i → BmaxPlusWithCoefficients p (OE E))
    (hx : Per H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η) (AlgHom.id ℤ_[p] (OE E)) g 0 x)
    (hx' : Per H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η) (AlgHom.id ℤ_[p] (OE E)) g 0 x') :
    ∃ a b : OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * x l) = fun l => BreuilKisin.aB _ b * x' l := by
  set ini := SemistableCompatibility.initialSegmentSubset m i hi
  have s1 := WedgePeriodSupport.supp hPE hD hE hI hB hH hR hεH hG hN i hi hη g x hx.2.1 hx.1
  have s2 := WedgePeriodSupport.supp hPE hD hE hI hB hH hR hεH hG hN i hi hη g x' hx'.2.1 hx'.1
  have i1 := (WedgePeriodSupport.inv_y hPE hD hE hI hB hH hR hεH hG hN i hη g x hx.2.1).2 ini
  have i2 := (WedgePeriodSupport.inv_y hPE hD hE hI hB hH hR hεH hG hN i hη g x' hx'.2.1).2 ini
  have f1 := WedgePeriodFrobenius.phi_y hG i x g hx.1 ini
  have f2 := WedgePeriodFrobenius.phi_y hG i x' g hx'.1 ini
  have hη' := CharacterGroupOperations.isCrystallineCharacter_inv hη
  have hb0 : ∀ j, (∏ l ∈ ini.1, α j l) ≠ 0 := fun j => Finset.prod_ne_zero_iff.2 fun l _ => FrobeniusEigenvalueNonzero.alpha_ne hG j l
  have hβ : ((WedgePeriodExistence.cI α i : OE E) : Qp p)⁻¹ * ∏ j, (((∏ l ∈ ini.1, α j l : OE E)) : Qp p) = 1 := by
    have e : ∏ j, (((∏ l ∈ ini.1, α j l : OE E)) : Qp p) = ((WedgePeriodExistence.cI α i : OE E) : Qp p) := by
      rw [WedgePeriodExistence.initialProduct_eq_prod_prod α i hi]; push_cast; rfl
    rw [e, inv_mul_cancel₀]
    exact fun h => WedgePeriodExistence.cI_ne hG i (Subtype.ext h)
  obtain ⟨-, -, hl⟩ := hPE E H F (δ.c * i + g) ε (fun j => ∏ l ∈ ini.1, α j l) η⁻¹ _ (-ew) hB hH hR hG.eps
    hεH hb0 hη'.1 hη'.2.1 hη'.2.2
  obtain ⟨a, b, hab, e⟩ := (hl hβ).1 _ _ i1 i2 f1 f2
  refine ⟨a, b, hab, ?_⟩
  have hz : cmp i δ.Q *ᵥ (fun l => BreuilKisin.aB _ a * x l - BreuilKisin.aB _ b * x' l) = 0 := by
    funext s
    have e2 : (cmp i δ.Q *ᵥ (fun l => BreuilKisin.aB _ a * x l - BreuilKisin.aB _ b * x' l)) s =
        BreuilKisin.aB _ a * (cmp i δ.Q *ᵥ x) s - BreuilKisin.aB _ b * (cmp i δ.Q *ᵥ x') s := by
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_left_comm]
    rw [e2, Pi.zero_apply]
    by_cases hs : s = ini
    · rw [hs, e, sub_self]
    · rw [s1 s hs, s2 s hs, mul_zero, mul_zero, sub_self]
  have := zero_of_y δ i _ hz
  funext l
  exact sub_eq_zero.1 (congrFun this l)

end dat

end
end WedgePeriodRecovery
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace FrobeniusIterateProduct₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem iter_eq {R : Type} [CommRing R] (φ : R →+* R) (B q m my : R) (hq : φ q = q)
    (hm : B * φ m = q * m) (hmy : B * φ my = q * (my + m)) (n : ℕ) :
    (∏ k ∈ Finset.range n, φ^[k] B) * φ^[n] m = q ^ n * m ∧
      (∏ k ∈ Finset.range n, φ^[k] B) * φ^[n] my = q ^ n * (my + n * m) := by
  have hqk : ∀ k, φ^[k] q = q := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hq]
  have hit : ∀ (k : ℕ) (a b : R), φ^[k] (a * b) = φ^[k] a * φ^[k] b := fun k a b => by
    rw [← RingHom.coe_pow, map_mul]
  have hadd : ∀ (k : ℕ) (a b : R), φ^[k] (a + b) = φ^[k] a + φ^[k] b := fun k a b => by
    rw [← RingHom.coe_pow, map_add]
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    have a1 : φ^[n] B * φ^[n + 1] m = q * φ^[n] m := by
      rw [Function.iterate_succ_apply, ← hit, hm, hit, hqk]
    have a2 : φ^[n] B * φ^[n + 1] my = q * (φ^[n] my + φ^[n] m) := by
      rw [Function.iterate_succ_apply, ← hit, hmy, hit, hqk, hadd]
    rw [Finset.prod_range_succ]
    constructor
    · rw [mul_assoc, a1, mul_left_comm, i1, pow_succ]; ring
    · rw [mul_assoc, a2, mul_left_comm, mul_add, i2, i1, pow_succ]; push_cast; ring

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

omit [FiniteDimensional ℚ_[p] E] in
theorem phi_aB (a : OE E) : BreuilKisin.fB (p := p) _ (BreuilKisin.aB _ a) = BreuilKisin.aB _ a := by
  show (mφ p (OE E)).B (rB p _ (aR p _ a)) = rB p _ (aR p _ a)
  rw [Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl

theorem iter_eps (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (j : ZMod F) (k : ℕ) :
    (BreuilKisin.fB (p := p) _)^[k] (rB p _ (ε j)) = rB p _ (ε (j + k)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, InitialSubsetSupport.phi_eps hG]; push_cast; ring_nf

omit [FiniteDimensional ℚ_[p] E] in
theorem iter_aB (a : OE E) (k : ℕ) : (BreuilKisin.fB (p := p) _)^[k] (BreuilKisin.aB _ a) = BreuilKisin.aB _ a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, phi_aB]

theorem prod_cyc (b : ZMod F → OE E) (j : ZMod F) :
    ∏ k ∈ Finset.range F, b (j - (k : ZMod F)) = ∏ j', b j' := by
  refine Finset.prod_bij (fun k _ => j - (k : ZMod F)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro k₁ h₁ k₂ h₂ h
    have : ((k₁ : ℕ) : ZMod F) = (k₂ : ZMod F) := by linear_combination -h
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rw [Nat.mod_eq_of_lt (Finset.mem_range.1 h₁), Nat.mod_eq_of_lt (Finset.mem_range.1 h₂)] at this
    exact this
  · intro j' _
    refine ⟨(j - j').val, Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
    rw [ZMod.natCast_zmod_val]; ring

theorem prod_B (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (b : ZMod F → OE E) :
    ∏ k ∈ Finset.range F, (BreuilKisin.fB (p := p) _)^[k] (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (b j)) = BreuilKisin.aB _ (∏ j, b j) := by
  obtain ⟨ho, hid, hs⟩ := UnipotentCompoundMatrix.eps_o hG
  have e1 : ∀ k, (BreuilKisin.fB (p := p) _)^[k] (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (b j)) =
      ∑ j, rB p _ (ε j) * BreuilKisin.aB _ (b (j - (k : ZMod F))) := fun k => by
    rw [← RingHom.coe_pow, map_sum]
    simp only [map_mul, RingHom.coe_pow, iter_eps hG, iter_aB]
    exact Fintype.sum_equiv (Equiv.addRight (k : ZMod F)) _ _ fun j => by simp
  rw [Finset.prod_congr rfl fun k _ => e1 k, UnipotentCompoundMatrix.prod_idem _ _ ho hid hs]
  simp only [← map_prod, prod_cyc]
  rw [← Finset.sum_mul, hs, one_mul]

end dat

end
end FrobeniusIterateProduct₂
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace MonodromyCommutation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

omit [FiniteDimensional ℚ_[p] E] in
theorem common (bb : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) (c : Fin m → Fin m → ℕ)
    (A : Fin m → Fin m → ZMod F → OE E)
    (h : ∀ a b, (p : BmaxPlusWithCoefficients p (OE E)) ^ c a b * bb a b = ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (A a b j)) :
    ∃ (c0 : ℕ) (M : ZMod F → Matrix (Fin m) (Fin m) (OE E)), ∀ a b,
      (p : BmaxPlusWithCoefficients p (OE E)) ^ c0 * bb a b = ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (M j a b) := by
  refine ⟨∑ ab : Fin m × Fin m, c ab.1 ab.2, fun j a b => (p : OE E) ^ ((∑ ab : Fin m × Fin m, c ab.1 ab.2) - c a b) *
    A a b j, fun a b => ?_⟩
  have hle : c a b ≤ ∑ ab : Fin m × Fin m, c ab.1 ab.2 :=
    Finset.single_le_sum (f := fun ab : Fin m × Fin m => c ab.1 ab.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b))
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, h a b, Finset.mul_sum, Nat.sub_add_cancel hle]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_natCast]; ring

theorem n_entry (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (a b : Fin m) :
    N a b = ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (ν j a b) := by
  rw [hG.mon, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

theorem comm0 (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (B' : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)))
    (M : ZMod F → Matrix (Fin m) (Fin m) (OE E)) (hB : ∀ a b, B' a b = ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (M j a b))
    (hc : N * B' = B' * N) : ν 0 * M 0 = M 0 * ν 0 := by
  refine Matrix.ext fun a b => ?_
  apply PeriodQuotientInjectivity.q_aB_inj hG 0
  have e := congrArg (fun X => Ideal.Quotient.mk (PeriodQuotientInjectivity.IdempotentComplementIdeal ε 0) (X a b)) hc
  simp only [Matrix.mul_apply, map_sum, map_mul, n_entry hG, hB, PeriodQuotientInjectivity.q_sum hG] at e
  simpa [Matrix.mul_apply, map_sum, map_mul] using e

theorem phi_comp (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (B' : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)))
    (M : ZMod F → Matrix (Fin m) (Fin m) (OE E)) (hB : ∀ a b, B' a b = ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (M j a b))
    (hφ : δ.A0.val * B'.map (BreuilKisin.fB (p := p) _) = (p : BmaxPlusWithCoefficients p (OE E)) • (B' * δ.A0.val)) (k : ZMod F) :
    Matrix.diagonal (α k) * M (k - 1) = (p : OE E) • (M k * Matrix.diagonal (α k)) := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
  apply PeriodQuotientInjectivity.q_aB_inj hG k
  have e := congrArg (fun X => Ideal.Quotient.mk (PeriodQuotientInjectivity.IdempotentComplementIdeal ε k) (X a b)) hφ
  simp only [UnipotentCompoundMatrix.a0_diag hG, UnipotentCompoundMatrix.dA, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, map_mul, hB] at e
  have e1 : ∀ a b, BreuilKisin.fB (p := p) _ (∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (M j a b)) =
      ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (M (j - 1) a b) := fun a b => by
    rw [map_sum]
    simp only [map_mul, InitialSubsetSupport.phi_eps hG, FrobeniusIterateProduct₂.phi_aB]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod F)) _ _ fun j => by simp
  rw [e1] at e
  simp only [PeriodQuotientInjectivity.q_sum hG] at e
  simp only [map_mul, map_natCast] at e ⊢
  linear_combination e

end dat

end
end MonodromyCommutation
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace AdjointPeriodIterate
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem prod_shift {F : ℕ} [NeZero F] {R : Type} [CommMonoid R] (b : ZMod F → R) :
    ∏ k ∈ Finset.range F, b ((k : ZMod F) + 1) = ∏ j, b j := by
  refine Finset.prod_bij (fun k _ => (k : ZMod F) + 1) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro k₁ h₁ k₂ h₂ h
    have : ((k₁ : ℕ) : ZMod F) = (k₂ : ZMod F) := add_right_cancel h
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rw [Nat.mod_eq_of_lt (Finset.mem_range.1 h₁), Nat.mod_eq_of_lt (Finset.mem_range.1 h₂)] at this
    exact this
  · intro j _
    refine ⟨(j - 1).val, Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
    rw [ZMod.natCast_zmod_val]; ring

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem iter_M (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (M : ZMod F → Matrix (Fin m) (Fin m) (OE E))
    (hrel : ∀ k : ZMod F, Matrix.diagonal (α k) * M (k - 1) = (p : OE E) • (M k * Matrix.diagonal (α k))) (n : ℕ) :
    Matrix.diagonal (fun l => ∏ k ∈ Finset.range n, α ((k : ZMod F) + 1) l) * M 0 =
      (p : OE E) ^ n • (M (n : ZMod F) * Matrix.diagonal (fun l => ∏ k ∈ Finset.range n, α ((k : ZMod F) + 1) l)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : Matrix.diagonal (fun l => ∏ k ∈ Finset.range (n + 1), α ((k : ZMod F) + 1) l) =
        Matrix.diagonal (α ((n : ZMod F) + 1)) * Matrix.diagonal (fun l => ∏ k ∈ Finset.range n, α ((k : ZMod F) + 1) l) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; funext l; rw [Finset.prod_range_succ, mul_comm]
    have hd' : Matrix.diagonal (fun l => ∏ k ∈ Finset.range (n + 1), α ((k : ZMod F) + 1) l) =
        Matrix.diagonal (fun l => ∏ k ∈ Finset.range n, α ((k : ZMod F) + 1) l) * Matrix.diagonal (α ((n : ZMod F) + 1)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; funext l; rw [Finset.prod_range_succ]
    have hr := hrel ((n : ZMod F) + 1)
    rw [add_sub_cancel_right] at hr
    calc _ = Matrix.diagonal (α ((n : ZMod F) + 1)) *
          (Matrix.diagonal (fun l => ∏ k ∈ Finset.range n, α ((k : ZMod F) + 1) l) * M 0) := by
            rw [hd, Matrix.mul_assoc]
      _ = (p : OE E) ^ n • ((Matrix.diagonal (α ((n : ZMod F) + 1)) * M n) *
          Matrix.diagonal (fun l => ∏ k ∈ Finset.range n, α ((k : ZMod F) + 1) l)) := by
            rw [ih, Matrix.mul_smul, Matrix.mul_assoc]
      _ = _ := by
            rw [hr, Matrix.smul_mul, smul_smul, ← pow_succ, Matrix.mul_assoc, ← hd, Nat.cast_succ]

theorem m_zero (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (M : ZMod F → Matrix (Fin m) (Fin m) (OE E))
    (hrel : ∀ k : ZMod F, Matrix.diagonal (α k) * M (k - 1) = (p : OE E) • (M k * Matrix.diagonal (α k)))
    (h0 : M 0 = 0) : ∀ j, M j = 0 := by
  have hn : ∀ n : ℕ, M (n : ZMod F) = 0 := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hr := hrel ((n : ZMod F) + 1)
      rw [add_sub_cancel_right, ih, Matrix.mul_zero] at hr
      refine Matrix.ext fun a b => ?_
      have e := congrFun (congrFun hr a) b
      rw [Matrix.zero_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul] at e
      have hp : (p : OE E) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      rw [Nat.cast_succ, Matrix.zero_apply]
      rcases mul_eq_zero.1 e.symm with h | h
      · exact absurd h hp
      · exact (mul_eq_zero.1 h).resolve_right (FrobeniusEigenvalueNonzero.alpha_ne hG _ b)
  intro j
  have := hn j.val
  rwa [ZMod.natCast_zmod_val] at this

theorem g2_M (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (M : ZMod F → Matrix (Fin m) (Fin m) (OE E))
    (hrel : ∀ k : ZMod F, Matrix.diagonal (α k) * M (k - 1) = (p : OE E) • (M k * Matrix.diagonal (α k)))
    (hc : ν 0 * M 0 = M 0 * ν 0) : ∀ j, M j = 0 := by
  refine m_zero hG M hrel ?_
  have hit := iter_M hG M hrel F
  rw [ZMod.natCast_self] at hit
  have hΦ : (fun l => ∏ k ∈ Finset.range F, α ((k : ZMod F) + 1) l) = fun l => ∏ ψ, α ψ l :=
    funext fun l => prod_shift (fun ψ => α ψ l)
  rw [hΦ] at hit
  set f : OE E →+* Qp p := (OE E).val.toRingHom
  have hinj : Function.Injective f := Subtype.val_injective
  set Y0 := (M 0).map f
  have h1 : Y0 * (Matrix.diagonal fun l => ((∏ ψ, α ψ l : OE E) : Qp p)) ^ 1 =
      ((p : Qp p) ^ (F * 1))⁻¹ • ((Matrix.diagonal fun l => ((∏ ψ, α ψ l : OE E) : Qp p)) ^ 1 * Y0) := by
    have e := congrArg (fun X => X.map f) hit
    simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul f), Matrix.diagonal_map (map_zero f)] at e
    simp only [pow_one, mul_one]
    have hp : ((p : Qp p) ^ F) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have e2 : f ((p : OE E) ^ F) = (p : Qp p) ^ F := by simp [f]
    rw [e2] at e
    have e' : (Matrix.diagonal fun l => ((∏ ψ, α ψ l : OE E) : Qp p)) * Y0 =
        ((p : Qp p) ^ F) • (Y0 * Matrix.diagonal fun l => ((∏ ψ, α ψ l : OE E) : Qp p)) := e
    rw [e', smul_smul, inv_mul_cancel₀ hp, one_smul]
  have h2 : Y0 * (ν 0).map f = (ν 0).map f * Y0 := by
    simp only [Y0, ← Matrix.map_mul, hc]
  have := hG.g2 1 Y0 one_pos h1 h2
  refine Matrix.ext fun a b => hinj ?_
  have e := congrFun (congrFun this a) b
  simpa [Y0] using e

end dat

end
end AdjointPeriodIterate
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace AdjointTwistPeriodVanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i} {H : Subgroup (Γ p)} {ρ₀ : Γ p → GL (Fin m) (OE E)}

theorem frobenius_conjugatedPeriodMatrix (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (g' : ℕ) (x : Fin m × Fin m → BmaxPlusWithCoefficients p (OE E))
    (hxφ : ∀ s, BreuilKisin.fB (p := p) _ (x s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g' * x s) :
    δ.A0.val * (AdjointTwistedInvariance.yA δ x).map (BreuilKisin.fB (p := p) _) =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ (δ.c + g' + 1) • (AdjointTwistedInvariance.yA δ x * δ.A0.val) := by
  have e1 : (AdjointKroneckerProduct.mat fun s => tB p (OE E) * x s).map (BreuilKisin.fB (p := p) _) =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ (g' + 1) • AdjointKroneckerProduct.mat fun s => tB p (OE E) * x s := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.map_apply, AdjointKroneckerProduct.mat, Matrix.smul_apply, smul_eq_mul, map_mul, hxφ]
    rw [show BreuilKisin.fB (p := p) (OE E) (tB p (OE E)) = (p : BmaxPlusWithCoefficients p (OE E)) * tB p (OE E) from PadicHodge.t_phi]
    ring
  have e2 : δ.P.map (BreuilKisin.fB (p := p) _) = δ.P * δ.A0.val := δ.phi
  have e3 := WedgePeriodFrobenius.a0_phiQ δ
  unfold AdjointTwistedInvariance.yA
  rw [Matrix.map_mul, Matrix.map_mul, e1, e2]
  calc δ.A0.val * (δ.Q.map (BreuilKisin.fB (p := p) _) * ((p : BmaxPlusWithCoefficients p (OE E)) ^ (g' + 1) • AdjointKroneckerProduct.mat fun s => tB p (OE E) * x s) *
        (δ.P * δ.A0.val))
      = (δ.A0.val * δ.Q.map (BreuilKisin.fB (p := p) _)) * ((p : BmaxPlusWithCoefficients p (OE E)) ^ (g' + 1) • AdjointKroneckerProduct.mat fun s => tB p (OE E) * x s) *
        δ.P * δ.A0.val := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [e3]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
      congr 1; ring

theorem g2_datum (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p) (hIE : InvEps p) (hB : Big H E)
    (hH : IsOpen (H : Set (Γ p))) (hR : RDx H F) (hεH : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j)
    (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (hN : SemistableCompatibility.GalN δ N H ρ₀) (g' : ℕ) :
    ¬ HasPer H (cyclotomicTwist₂ 1 (adR ρ₀)) (AlgHom.id ℤ_[p] (OE E)) g' 0 := by
  rintro ⟨x, ⟨hxφ, hxI, -⟩, hx0⟩
  obtain ⟨hc, hinv, hbb⟩ := AdjointTwistedInvariance.adj_y hE hI hN g' x hxI
  set k := δ.c + g'
  set Y := AdjointTwistedInvariance.yA δ x with hY
  choose bb hbb using hbb
  have ht := WedgePeriodExistence.t_pow_mem_nonZeroDivisors₃ E k
  have hbbI : ∀ h ∈ H, ∀ a b, BreuilKisin.gB _ h (bb a b) = bb a b := by
    intro h hh a b
    have hz : IsUnit (W.zB p (OE E) (chi h) ^ k) :=
      ((Units.isUnit (cyclotomicCharacter (Qp p) p h.toRingEquiv)).map (W.zB p (OE E))).pow k
    have e := hinv h hh a b
    rw [hbb, map_mul, map_pow, show BreuilKisin.gB (p := p) (OE E) h (tB p (OE E)) = W.zB p (OE E) (chi h) * tB p (OE E) from
      W.σ_t h, mul_pow] at e
    have e2 : W.zB p (OE E) (chi h) ^ k * (tB p (OE E) ^ k * (BreuilKisin.gB _ h (bb a b) - bb a b)) = 0 := by
      linear_combination e
    exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 ht).1 _ (hz.mul_right_eq_zero.1 e2))
  have hIE' := fun a b => hIE E H F ε hB hH hR hG.eps hεH (bb a b) (fun h hh => hbbI h hh a b)
  choose c A hA using hIE'
  obtain ⟨c0, M, hM⟩ := MonodromyCommutation.common (Matrix.of bb) c A hA
  set B' : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)) := (p : BmaxPlusWithCoefficients p (OE E)) ^ c0 • Matrix.of bb with hB'
  have hBe : ∀ a b, B' a b = ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (M j a b) := fun a b => hM a b
  have hYb : Y = tB p (OE E) ^ k • Matrix.of bb := Matrix.ext fun a b => hbb a b
  have hpu : IsUnit ((p : BmaxPlusWithCoefficients p (OE E)) ^ k) := PadicHodge.isUnit_p_bmaxPlusWithCoefficients.pow k
  have hcomm : N * B' = B' * N := by
    have e : tB p (OE E) ^ k • (N * Matrix.of bb - Matrix.of bb * N) = 0 := by
      rw [smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul, ← hYb, hc, sub_self]
    have e2 : N * Matrix.of bb = Matrix.of bb * N := by
      refine sub_eq_zero.1 (Matrix.ext fun a b => ?_)
      have := congrFun (congrFun e a) b
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
      exact (mem_nonZeroDivisors_iff.1 ht).1 _ this
    rw [hB', Matrix.mul_smul, e2, Matrix.smul_mul]
  have hφ : δ.A0.val * B'.map (BreuilKisin.fB (p := p) _) = (p : BmaxPlusWithCoefficients p (OE E)) • (B' * δ.A0.val) := by
    have e := frobenius_conjugatedPeriodMatrix hG g' x hxφ
    rw [← hY, hYb] at e
    have e3 : (tB p (OE E) ^ k • Matrix.of bb).map (BreuilKisin.fB (p := p) _) =
        ((p : BmaxPlusWithCoefficients p (OE E)) ^ k * tB p (OE E) ^ k) • (Matrix.of bb).map (BreuilKisin.fB (p := p) _) := by
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow]
      rw [show BreuilKisin.fB (p := p) (OE E) (tB p (OE E)) = (p : BmaxPlusWithCoefficients p (OE E)) * tB p (OE E) from PadicHodge.t_phi, mul_pow]
    rw [e3, Matrix.mul_smul, Matrix.smul_mul, smul_smul] at e
    have e4 : δ.A0.val * (Matrix.of bb).map (BreuilKisin.fB (p := p) _) = (p : BmaxPlusWithCoefficients p (OE E)) • (Matrix.of bb * δ.A0.val) := by
      refine Matrix.ext fun a b => ?_
      have f := congrFun (congrFun e a) b
      simp only [Matrix.smul_apply, smul_eq_mul] at f
      rw [Matrix.smul_apply, smul_eq_mul]
      have f2 : tB p (OE E) ^ k * ((p : BmaxPlusWithCoefficients p (OE E)) ^ k *
          ((δ.A0.val * (Matrix.of bb).map (BreuilKisin.fB (p := p) _)) a b - (p : BmaxPlusWithCoefficients p (OE E)) * (Matrix.of bb * δ.A0.val) a b)) = 0 := by
        rw [pow_succ] at f; linear_combination f
      exact sub_eq_zero.1 (hpu.mul_right_eq_zero.1 ((mem_nonZeroDivisors_iff.1 ht).1 _ f2))
    have e5 : B'.map (BreuilKisin.fB (p := p) _) = (p : BmaxPlusWithCoefficients p (OE E)) ^ c0 • (Matrix.of bb).map (BreuilKisin.fB (p := p) _) := by
      refine Matrix.ext fun a b => ?_
      simp [hB', map_mul, map_pow, map_natCast]
    rw [e5, Matrix.mul_smul, e4, hB', Matrix.smul_mul, smul_smul, smul_smul, mul_comm]
  have hrel := fun k => MonodromyCommutation.phi_comp hG B' M hBe hφ k
  have hc0 := MonodromyCommutation.comm0 hG B' M hBe hcomm
  have hMz := AdjointPeriodIterate.g2_M hG M hrel hc0
  have hbb0 : ∀ a b, bb a b = 0 := by
    intro a b
    have e := hBe a b
    simp only [hMz, Matrix.zero_apply, map_zero, mul_zero, Finset.sum_const_zero] at e
    rw [hB', Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at e
    exact (PadicHodge.isUnit_p_bmaxPlusWithCoefficients.pow c0).mul_right_eq_zero.1 e
  have hY0 : Y = 0 := by rw [hYb]; exact Matrix.ext fun a b => by simp [hbb0]
  apply hx0
  have ht2 := WedgePeriodExistence.t_pow_mem_nonZeroDivisors₃ E (δ.c + δ.c + 1)
  have hqp := FrobeniusEigenvalueNonzero.mul_comm_eq_smul_one_of_nonZeroDivisor _ _ _ (WedgePeriodExistence.t_pow_mem_nonZeroDivisors₃ E δ.c) δ.PQ
  have e : δ.P * Y * δ.Q = (tB p (OE E) ^ (δ.c + δ.c + 1)) • AdjointKroneckerProduct.mat x := by
    rw [hY]; unfold AdjointTwistedInvariance.yA
    rw [show δ.P * (δ.Q * AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s) * δ.P) * δ.Q =
      (δ.P * δ.Q) * AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s) * (δ.P * δ.Q) by simp only [Matrix.mul_assoc]]
    rw [δ.PQ, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.smul_apply, AdjointKroneckerProduct.mat, smul_eq_mul]; ring
  rw [hY0, Matrix.mul_zero, Matrix.zero_mul] at e
  funext s
  have f := congrFun (congrFun e s.1) s.2
  rw [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at f
  exact (mem_nonZeroDivisors_iff.1 ht2).1 _ f.symm

end dat

end
end AdjointTwistPeriodVanishing
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace WedgeNoJordanBlock
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i} {H : Subgroup (Γ p)} {ρ₀ : Γ p → GL (Fin m) (OE E)}

theorem phi_gen (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (i : ℕ) (x z : Sub m i → BmaxPlusWithCoefficients p (OE E)) (g : ℕ)
    (hx : ∀ s, BreuilKisin.fB (p := p) _ (x s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z s) (s : Sub m i) :
    (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (∏ l ∈ s.1, α j l)) * BreuilKisin.fB _ ((cmp i δ.Q *ᵥ x) s) =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ (δ.c * i + g) * (cmp i δ.Q *ᵥ z) s := by
  have e := congrArg (cmp i) (WedgePeriodFrobenius.a0_phiQ δ)
  rw [compound_laws.mul, compound_laws.smul, UnipotentCompoundMatrix.a0_diag hG, compound_laws.diag, ← pow_mul] at e
  have e2 := fun t => congrFun (congrFun e s) t
  simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at e2
  obtain ⟨ho, hid, hs⟩ := UnipotentCompoundMatrix.eps_o hG
  have hd : (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (∏ l ∈ s.1, α j l)) = ∏ a ∈ s.1, UnipotentCompoundMatrix.dA ε α a := by
    unfold UnipotentCompoundMatrix.dA; rw [UnipotentCompoundMatrix.prod_idem _ _ ho hid hs]; simp only [map_prod]
  rw [hd]
  have e3 : BreuilKisin.fB (p := p) _ ((cmp i δ.Q *ᵥ x) s) = ∑ t, cmp i (δ.Q.map (BreuilKisin.fB (p := p) _)) s t *
      ((p : BmaxPlusWithCoefficients p (OE E)) ^ g * z t) := by
    rw [compound_laws.map _ _ (BreuilKisin.fB (p := p) _)]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, hx]
  rw [e3, Finset.mul_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_assoc, e2 t, pow_add]; ring

theorem not_isFrobeniusJordanBlock_wedge (hPE : PerChrE p) (hPF : PerChrF p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p)
    (hB : Big H E) (hH : IsOpen (H : Set (Γ p))) (hR : RDx H F) (hεH : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j)
    (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (hN : SemistableCompatibility.GalN δ N H ρ₀) {η : Γ p → (OE E)ˣ} {ew : Γ p → ℤ} (i : ℕ)
    (hi : i ≤ m) (hη : CharacterGroupOperations.IsCrystallineCharacter₂ H F η ((WedgePeriodExistence.cI α i : OE E) : Qp p) ew) (g : ℕ) :
    ¬ IsFrobeniusJordanBlock H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η) g := by
  rintro ⟨x, y, hx0, hxφ, hyφ, hxI, hyI⟩
  set ini := SemistableCompatibility.initialSegmentSubset m i hi
  set G := δ.c * i + g
  set X := cmp i δ.Q *ᵥ x with hX
  set Y := cmp i δ.Q *ᵥ y with hY
  have sX := WedgePeriodSupport.supp hPE hD hE hI hB hH hR hεH hG hN i hi hη g x hxI hxφ
  have iX := WedgePeriodSupport.inv_y hPE hD hE hI hB hH hR hεH hG hN i hη g x hxI
  have iY := WedgePeriodSupport.inv_y hPE hD hE hI hB hH hR hεH hG hN i hη g y hyI
  have hxy : cmp i δ.Q *ᵥ (fun s : Sub m i => y s + x s) = fun s => Y s + X s := by
    funext s; simp [hX, hY, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  set Y' : Sub m i → BmaxPlusWithCoefficients p (OE E) := fun s => if s = ini then 0 else Y s with hY'
  have hD0 : ∀ s, SemistableCompatibility.cmpDer i N s ini = 0 := fun s => CompoundMatrixDerivative.cmpDer_initialSegment_eq_zero N (UnipotentCompoundMatrix.n_sup hG) hi s
  have hDY : SemistableCompatibility.cmpDer i N *ᵥ Y' = 0 := by
    rw [← iY.1]
    funext s
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t = ini
    · rw [ht, hD0]; simp
    · simp only [hY', ht, if_false]; rfl
  have hIY : ∀ s, IsTwistedInvariantPeriod p H η⁻¹ G (Y' s) := fun s => by
    by_cases hs : s = ini
    · intro h _; simp [hY', hs]
    · simp only [hY', hs, if_false]; exact iY.2 s
  have hφY : ∀ s, (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (∏ l ∈ s.1, α j l)) * BreuilKisin.fB _ (Y' s) =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ G * Y' s := fun s => by
    by_cases hs : s = ini
    · simp [hY', hs]
    · simp only [hY', hs, if_false]
      rw [phi_gen hG i y _ g hyφ s, hxy]
      show (p : BmaxPlusWithCoefficients p (OE E)) ^ G * (Y s + X s) = _
      rw [show X s = 0 from sX s hs, add_zero]
  have sY := InitialSubsetSupport.eq_zero_of_ne_initialSegmentSubset hPE hB hH hR hεH hG i hi hη G Y' hDY hIY hφY
  set b : ZMod F → OE E := fun j => ∏ l ∈ ini.1, α j l
  set Bi := ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (b j)
  have hm : Bi * BreuilKisin.fB _ (X ini) = (p : BmaxPlusWithCoefficients p (OE E)) ^ G * X ini := phi_gen hG i x x g hxφ ini
  have hmy : Bi * BreuilKisin.fB _ (Y ini) = (p : BmaxPlusWithCoefficients p (OE E)) ^ G * (Y ini + X ini) := by
    rw [phi_gen hG i y _ g hyφ ini, hxy]
  have hq : BreuilKisin.fB (p := p) (OE E) ((p : BmaxPlusWithCoefficients p (OE E)) ^ G) = (p : BmaxPlusWithCoefficients p (OE E)) ^ G := by
    rw [map_pow, map_natCast]
  have it := (FrobeniusIterateProduct₂.iter_eq (BreuilKisin.fB (p := p) (OE E)) Bi _ _ _ hq hm hmy F).2
  rw [FrobeniusIterateProduct₂.prod_B hG b] at it
  have hη' := CharacterGroupOperations.isCrystallineCharacter_inv hη
  have hβ : ((WedgePeriodExistence.cI α i : OE E) : Qp p)⁻¹ * (((∏ j, b j : OE E)) : Qp p) = 1 := by
    have e : (((∏ j, b j : OE E)) : Qp p) = ((WedgePeriodExistence.cI α i : OE E) : Qp p) := by
      rw [WedgePeriodExistence.initialProduct_eq_prod_prod α i hi]
    rw [e, inv_mul_cancel₀]
    exact fun h => WedgePeriodExistence.cI_ne hG i (Subtype.ext h)
  have pf := hPF E H F G (∏ j, b j) η⁻¹ _ (-ew) hB hH hR hη'.1 hη'.2.1 hη'.2.2 hβ (Y ini) (iY.2 ini)
  rw [pf, mul_comm F G] at it
  have e1 : (p : BmaxPlusWithCoefficients p (OE E)) ^ (G * F) * ((F : BmaxPlusWithCoefficients p (OE E)) * X ini) = 0 := by
    linear_combination -it
  have hu : IsUnit ((p : BmaxPlusWithCoefficients p (OE E)) ^ (G * F) * (F : BmaxPlusWithCoefficients p (OE E))) :=
    (PadicHodge.isUnit_p_bmaxPlusWithCoefficients.pow _).mul (DiagonalExactPeriod.isUnit_nat (NeZero.ne F))
  have e2 : X ini = 0 := by
    rw [← mul_assoc] at e1; exact hu.mul_right_eq_zero.1 e1
  apply hx0
  refine WedgePeriodRecovery.zero_of_y δ i x (funext fun s => ?_)
  by_cases hs : s = ini
  · rw [hs]; exact e2
  · exact sX s hs

end dat

end
end WedgeNoJordanBlock
end PeriodModule
end

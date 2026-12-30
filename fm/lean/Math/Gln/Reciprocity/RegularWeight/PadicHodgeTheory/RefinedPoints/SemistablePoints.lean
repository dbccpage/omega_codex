import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def WSt : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (m g f : ℕ) (i : Fin (m + 1))
  (ρ : Γ p → GL (Fin m) (PadicHodge.OE E)) (η : Γ p → (PadicHodge.OE E)ˣ) (a : Fin (m + 1) → Qp p) (wt : Γ p → Fin m → ℤ)
  (ew : Γ p → ℤ) (k : Sg E → ℕ), Big H E → Rp H (fun h => (ρ h).val) → RDx H f → SemistableCompatibility.IsSemistableWithWeilDeligneFlag H f (toL ρ) a → a 0 = 1 →
  Classicality.IsCrystallineCharacter H f η (a i) ew → (∀ δ, PhiModuleTheory.T.DBs (toL ρ) δ (wt δ)) →
  (∀ δ σ (s : Sub m i.val), Cmp δ σ → (k σ : ℤ) ≤ g + ∑ l ∈ s.1, wt δ l - ew δ) →
  HasPer H (twistedExteriorPower₂ i.val (fun h => (ρ h).val) η) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g k

end
end PeriodModule
end
section

open scoped Matrix Kronecker
open PadicHodge Matrix

namespace PeriodModule
namespace AdjointTwistEigenbasis
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem inv_sub_dvd {A : Type} [CommRing A] (X : GL (Fin m) A) (c : A) (h : ∀ i j, c ∣ (X.val - 1) i j) (i j : Fin m) :
    c ∣ (X⁻¹.val - 1) i j := by
  have e : X⁻¹.val - 1 = -(X⁻¹.val * (X.val - 1)) := by
    rw [Matrix.mul_sub, Units.inv_mul, Matrix.mul_one, neg_sub]
  rw [e, Matrix.neg_apply, dvd_neg, Matrix.mul_apply]
  exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (h l j) _

theorem isContinuousRep_adjoint {A : Type} [CommRing A] {H : Subgroup (Γ p)} (ρ : Γ p → GL (Fin m) A)
    (hρ : Rp H (fun h => (ρ h).val)) : Rp H (adR ρ) where
  op := hρ.op
  one := by
    have h1 : ρ 1 = 1 := Units.ext hρ.one
    simp [adR, h1]
  mul a ha b hb := by
    have h1 : ρ (a * b) = ρ a * ρ b := Units.ext (hρ.mul a ha b hb)
    rw [adR, adR, adR, h1, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, Matrix.transpose_mul,
      ← Matrix.mul_kronecker_mul]
  cts k := (hρ.cts k).imp fun U hU => ⟨hU.1, fun g hg gH ab cd => by
    have h1 := hU.2 g hg gH
    have h2 := inv_sub_dvd (ρ g) _ h1
    have e : (adR ρ g - 1) ab cd = ((ρ g).val - 1) ab.1 cd.1 * (ρ g)⁻¹.val cd.2 ab.2 +
        (1 : Matrix (Fin m) (Fin m) A) ab.1 cd.1 * ((ρ g)⁻¹.val - 1) cd.2 ab.2 := by
      simp only [adR, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply,
        Prod.ext_iff]
      split_ifs <;> simp_all <;> ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (h1 _ _) _) (dvd_mul_of_dvd_right (h2 _ _) _)⟩

theorem fD_eps {E : PadicCoeffField p} (δ g : Γ p) :
    G.fD p (δ⁻¹ ((algebraMap ℤ_[p] (OE E) ((chU g ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) : OE E) : Qp p)) =
      G.fD p (epsL g : Qp p) := by
  rw [zpow_one, cyclotomicCharacter_val_eq_algebraMap]
  have e : ((algebraMap ℤ_[p] (OE E) (chU g : ℤ_[p]) : OE E) : Qp p) = algebraMap ℤ_[p] (Qp p) (chU g : ℤ_[p]) := rfl
  rw [e, galois_apply_algebraMap_padicInt]
  rfl

theorem eps_split (g : Γ p) (a b : ℤ) :
    G.fD p ((epsL g ^ (a - b - 1) : (Qp p)ˣ) : Qp p) =
      G.fD p ((epsL g ^ (-1 : ℤ) : (Qp p)ˣ) : Qp p) *
        (G.fD p ((epsL g ^ a : (Qp p)ˣ) : Qp p) * G.fD p ((epsL g ^ (-b) : (Qp p)ˣ) : Qp p)) := by
  rw [← map_mul, ← map_mul, ← Units.val_mul, ← Units.val_mul, ← _root_.zpow_add, ← _root_.zpow_add]
  congr 3
  ring

theorem hasIntegralEigenbasis_cyclotomicTwist_adjoint {E : PadicCoeffField p} (ρ : Γ p → GL (Fin m) (OE E)) (δ : Γ p) (w : Fin m → ℤ) (h : PhiModuleTheory.T.DBs (toL ρ) δ w) :
    HasBdRPlusEigenbasis (cyclotomicTwist₂ 1 (adR ρ)) δ (fun ab => w ab.1 - w ab.2 - 1) := by
  obtain ⟨U, M, hU, hM⟩ := h
  have hMM : M.val ⊗ₖ (M⁻¹.val)ᵀ * (M⁻¹.val ⊗ₖ M.valᵀ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Units.mul_inv, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
      Matrix.one_kronecker_one]
  have hMM' : M⁻¹.val ⊗ₖ M.valᵀ * (M.val ⊗ₖ (M⁻¹.val)ᵀ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Units.inv_mul, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one,
      Matrix.one_kronecker_one]
  let M2 : GL (Fin m × Fin m) (BdRPlus p) := ⟨M.val ⊗ₖ (M⁻¹.val)ᵀ, M⁻¹.val ⊗ₖ M.valᵀ, hMM, hMM'⟩
  refine ⟨U, M2, hU, fun g hg => ?_⟩
  have e1 := hM g hg
  set κ : OE E →+* BdRPlus p := ((G.fD p).comp (δ⁻¹ : Γ p).toRingEquiv.toRingHom).comp (OE E).val.toRingHom with hκ
  set P := (ρ g).val.map κ with hPd
  set P' := (ρ g)⁻¹.val.map κ with hP'd
  have hP : (toL ρ g).val.map (fun x => G.fD p (δ⁻¹ x)) = P := rfl
  rw [hP] at e1
  have hPP : P * P' = 1 := by
    rw [hPd, hP'd, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero κ) (map_one κ)]
  set σ := σDp (p := p) g
  set Ms := M.val.map σ with hMsd
  set Mis := M⁻¹.val.map σ with hMisd
  have hMs : Ms * Mis = 1 := by
    rw [hMsd, hMisd, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero σ) (map_one σ)]
  set D := diagonal fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p) with hDd
  set Di := diagonal fun l => G.fD p ((epsL g ^ (-w l) : (Qp p)ˣ) : Qp p) with hDid
  have hD : D * Di = 1 := by
    rw [hDd, hDid, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext l
    rw [← map_mul, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one, map_one]
  have key : M.val * (Di * Mis * P') = 1 := by
    rw [← e1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D, hD, Matrix.one_mul, ← Matrix.mul_assoc Ms, hMs, Matrix.one_mul, hPP]
  have e2 : M⁻¹.val = Di * Mis * P' := by
    calc M⁻¹.val = M⁻¹.val * (M.val * (Di * Mis * P')) := by rw [key, Matrix.mul_one]
      _ = Di * Mis * P' := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have e3 : (M⁻¹.val)ᵀ = P'ᵀ * Misᵀ * Di := by
    rw [e2, Matrix.transpose_mul, Matrix.transpose_mul, hDid, diagonal_transpose, Matrix.mul_assoc]
  have hV : (cyclotomicTwist₂ 1 (adR ρ) g).map (fun x => G.fD p (δ⁻¹ ((x : OE E) : Qp p))) =
      G.fD p (epsL g : Qp p) • (P ⊗ₖ P'ᵀ) := by
    ext ab cd
    simp only [Matrix.map_apply, cyclotomicTwist₂, adR, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, hPd, hP'd]
    rw [← fD_eps (E := E) δ g]
    simp [κ, map_mul]
  have hM2 : M2.val.map σ = Ms ⊗ₖ Misᵀ := by
    ext ab cd
    simp [M2, Ms, Mis, Matrix.kroneckerMap_apply, map_mul]
  have hDg : (diagonal fun ab : Fin m × Fin m => G.fD p ((epsL g ^ (w ab.1 - w ab.2 - 1) : (Qp p)ˣ) : Qp p)) =
      G.fD p ((epsL g ^ (-1 : ℤ) : (Qp p)ˣ) : Qp p) • (D ⊗ₖ Di) := by
    rw [hDd, hDid, diagonal_kronecker_diagonal, ← diagonal_smul]
    congr 1
    funext ab
    rw [eps_split]
    rfl
  have hε : G.fD p ((epsL g ^ (-1 : ℤ) : (Qp p)ˣ) : Qp p) * G.fD p (epsL g : Qp p) = 1 := by
    rw [← map_mul, _root_.zpow_neg, zpow_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  rw [hV, hM2, hDg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hε, one_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, e1, ← e3]

end
end AdjointTwistEigenbasis
end PeriodModule
end

import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.LefschetzShift
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
section

open scoped Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.CyclotomicModPSquared
variable {p : ℕ} [Fact p.Prime]

def vEps (p : ℕ) [Fact p.Prime] : Subgroup (Γ p) where
  carrier := {g | ‖((epsL g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ 2}
  one_mem' := by simp [cyclotomicCharacter_map_one]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    have h1 : ‖((epsL a : (Qp p)ˣ) : Qp p)‖ = 1 :=
      GaloisActionNearOne.norm_eq_one_of (ha.trans_lt (GaloisActionNearOne.norm_p_sq_lt.trans GaloisActionNearOne.norm_p_lt_one))
    have e : ((epsL (a * b) : (Qp p)ˣ) : Qp p) - 1 =
        (epsL a : Qp p) * ((epsL b : Qp p) - 1) + ((epsL a : Qp p) - 1) := by
      rw [cyclotomicCharacter_map_mul, Units.val_mul]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ha)
    rw [norm_mul, h1, one_mul]; exact hb
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    have h1 : ‖((epsL a : (Qp p)ˣ) : Qp p)‖ = 1 :=
      GaloisActionNearOne.norm_eq_one_of (ha.trans_lt (GaloisActionNearOne.norm_p_sq_lt.trans GaloisActionNearOne.norm_p_lt_one))
    have hi : epsL a⁻¹ = (epsL a)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← cyclotomicCharacter_map_mul, inv_mul_cancel, cyclotomicCharacter_map_one])
    have e : ((epsL a⁻¹ : (Qp p)ˣ) : Qp p) - 1 = -(((epsL a)⁻¹ : (Qp p)ˣ) : Qp p) * ((epsL a : Qp p) - 1) := by
      rw [hi, neg_mul, mul_sub, Units.inv_mul, mul_one]; ring
    rw [e, norm_mul, norm_neg, Units.val_inv_eq_inv_val, norm_inv, h1, inv_one, one_mul]; exact ha

theorem vEps_open : IsOpen (vEps p : Set (Γ p)) := by
  have c : Continuous fun g : Γ p => ((epsL g : (Qp p)ˣ) : Qp p) := by
    simpa using PadicHodge.W.cont_eps (p := p) 1
  have : (vEps p : Set (Γ p)) = (fun g : Γ p => ((epsL g : (Qp p)ˣ) : Qp p)) ⁻¹' Metric.closedBall 1 (‖(p : Qp p)‖ ^ 2) := by
    ext g; simp [vEps, dist_eq_norm]
  rw [this]
  exact (IsUltrametricDist.isOpen_closedBall _ (pow_ne_zero _ GaloisActionNearOne.norm_p_pos.ne')).preimage c

theorem trans_emb {j₀ j : Qb →+* Qp p} {P₀ : Ideal Zb} {s : G} (hP₀ : P₀.IsMaximal) (h₀ : Ind j₀ P₀)
    (h : Ind j (s • P₀)) : ∃ δ : Γ p, ∀ g : Γ p, res j (δ * g * δ⁻¹) = s * res j₀ g * s⁻¹ := by
  obtain ⟨δ, hδ⟩ := LarsenPink.exists_gal hP₀ h₀ (PadicHodge.Ind.smul h)
  refine ⟨δ, fun g => ?_⟩
  have e1 := LarsenPink.res_conj hδ (δ * g * δ⁻¹)
  rw [res_comp, show δ⁻¹ * (δ * g * δ⁻¹) * δ = g by group] at e1
  rw [← e1]; group

theorem epsL_conj (s g : Γ p) : epsL (s * g * s⁻¹) = epsL g := by
  rw [cyclotomicCharacter_map_mul, cyclotomicCharacter_map_mul, mul_right_comm, ← cyclotomicCharacter_map_mul, mul_inv_cancel, cyclotomicCharacter_map_one, one_mul]

theorem kap_mul {κ : Γ p → (Qp p)ˣ} {u : Qp p} {e : Γ p → ℤ} (hκ : SemistableCompatibility.IsIntegralCrystallineCharacter ⊤ κ u e) (a b : Γ p) :
    κ (a * b) = κ a * κ b := by
  have := congrArg (fun M : GL (Fin 1) (Qp p) => M.val 0 0) (hκ.1.1.2.1 a trivial b trivial)
  simp [SemistableCompatibility.ch1, dgL, Matrix.mul_apply] at this
  exact Units.ext (by simpa using this)

theorem kap_conj {κ : Γ p → (Qp p)ˣ} {u : Qp p} {e : Γ p → ℤ} (hκ : SemistableCompatibility.IsIntegralCrystallineCharacter ⊤ κ u e) (s g : Γ p) :
    κ (s * g * s⁻¹) = κ g := by
  have k1 : κ 1 = 1 := by
    have := kap_mul hκ 1 1
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  rw [kap_mul hκ, kap_mul hκ, mul_right_comm, ← kap_mul hκ, mul_inv_cancel, k1, one_mul]

theorem isRepL_conj {n : ℕ} {H H' : Subgroup (Γ p)} {ρ : LRep p n} (s : Γ p) (h : IsRepL H ρ)
    (o : IsOpen (H' : Set (Γ p))) (hs : ∀ g ∈ H', s * g * s⁻¹ ∈ H) : IsRepL H' fun g => ρ (s * g * s⁻¹) := by
  refine ⟨o, fun a ha b hb => ?_, ?_⟩
  · show ρ (s * (a * b) * s⁻¹) = ρ (s * a * s⁻¹) * ρ (s * b * s⁻¹)
    rw [← h.2.1 _ (hs a ha) _ (hs b hb)]
    congr 1; group
  · exact h.2.2.comp (by fun_prop : Continuous fun g : Γ p => s * g * s⁻¹).continuousOn fun g hg => hs g hg

theorem hodgeTate_conj {n : ℕ} {ρ : LRep p n} (s δ : Γ p) {a : Fin n → ℤ} (h : W.HasWeightEigenbasis₂ ρ (δ * s⁻¹) a) :
    W.HasWeightEigenbasis₂ (fun g => ρ (s * g * s⁻¹)) δ a :=
  W.HasWeightEigenbasis₂.res (H' := ⊤) (X := 1) (s := s⁻¹) isOpen_univ (fun g _ => by simp) h

theorem open_iInf {T : Type} [Finite T] (K : T → Subgroup (Γ p)) (h : ∀ t, IsOpen (K t : Set (Γ p))) :
    IsOpen ((⨅ t, K t : Subgroup (Γ p)) : Set (Γ p)) := by
  rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite h

theorem dgL_rankOne_conj (ψ : Γ p → (Qp p)ˣ) (s : Γ p) :
    (dgL fun _ : Fin 1 => fun h => ψ (s * h * s⁻¹)) = fun h => dgL (fun _ : Fin 1 => ψ) (s * h * s⁻¹) := rfl

end SemistableCompatibility.CyclotomicModPSquared

end
end
section

open scoped Matrix Classical
open PadicHodge PadicHodge.Z

namespace SemistableCompatibility.InertialStrictTriangular
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem prod_succ {N : ℕ} (α : Fin N → Qp p) (j : Fin N) :
    (∏ l : Fin N, if l.val < j.succ.val then α l else 1) =
      (∏ l : Fin N, if l.val < j.castSucc.val then α l else 1) * α j := by
  have e : ∀ l : Fin N, (if l.val < j.succ.val then α l else 1) =
      (if l.val < j.castSucc.val then α l else 1) * (if l = j then α l else 1) := fun l => by
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases h1 : l.val < j.val
    · have : l ≠ j := fun e => by rw [e] at h1; exact lt_irrefl _ h1
      simp [h1, this, Nat.lt_succ_of_lt h1]
    · by_cases h2 : l = j
      · subst h2; simp
      · have : ¬ l.val < j.val + 1 := fun h => h2 (Fin.ext (by omega))
        simp [h1, h2, this]
  rw [Finset.prod_congr rfl fun l _ => e l, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

theorem conj_key {n : ℕ} (Y0 Z : GL (Fin n) (Qp p)) (M M' : Matrix (Fin n) (Fin n) (Qp p))
    (e : M * Y0.val = Y0.val * M') : (Y0 * Z)⁻¹.val * M * (Y0 * Z).val = Z⁻¹.val * M' * Z.val := by
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]
  calc Z⁻¹.val * Y0⁻¹.val * M * (Y0.val * Z.val) = Z⁻¹.val * (Y0⁻¹.val * (M * Y0.val)) * Z.val := by
        simp only [Matrix.mul_assoc]
    _ = Z⁻¹.val * (Y0⁻¹.val * (Y0.val * M')) * Z.val := by rw [e]
    _ = Z⁻¹.val * M' * Z.val := by rw [← Matrix.mul_assoc Y0⁻¹.val, Units.inv_mul, Matrix.one_mul]

theorem flag_of_model (hW : T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {f n : ℕ} {x : LRep p n}
    {r₀ : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N₀ : Matrix (Fin n) (Fin n) (Qp p)} (hwd : IsWeilDeligneRepOf H x r₀ N₀)
    (h0 : ∀ g ∈ H, Deg g 0 0 → r₀ g = 1) (Z : GL (Fin n) (Qp p)) (α : Fin n → Qp p)
    (hZ : ∀ g ∈ H, Deg g 0 f → Z⁻¹.val * r₀ g * Z.val = Matrix.diagonal α)
    (hN1 : (Z⁻¹.val * N₀ * Z.val).BlockTriangular id) (hN2 : ∀ j, (Z⁻¹.val * N₀ * Z.val) j j = 0) :
    IsSemistableWithWeilDeligneFlag H f x fun i => ∏ l : Fin n, if l.val < i.val then α l else 1 := by
  have hS : SSt H x := hW.sst n H x r₀ N₀ hwd h0
  refine ⟨hS, fun r N hrN => ⟨((PadicHodge.weilDeligneProperties_holds p).cris n H x r N hrN).2.1 hS, ?_⟩⟩
  obtain ⟨Y0, hY0N, hY0r⟩ := hW.uq n H x r₀ N₀ r N hwd hrN
  refine ⟨Y0 * Z, fun g hg hd => ?_, ?_, ?_⟩
  · rw [conj_key Y0 Z _ _ (hY0r g hg ⟨0, f, hd⟩), hZ g hg hd]
    exact ⟨Matrix.blockTriangular_diagonal _, fun j => by
      rw [Matrix.diagonal_apply_eq]; exact (prod_succ α j).symm⟩
  · rw [conj_key Y0 Z _ _ hY0N]; exact hN1
  · intro j; rw [conj_key Y0 Z _ _ hY0N]; exact hN2 j

theorem conj_back {n : ℕ} (Z : GL (Fin n) (Qp p)) {M D : Matrix (Fin n) (Fin n) (Qp p)}
    (e : Z⁻¹.val * M * Z.val = D) : M = Z.val * D * Z⁻¹.val := by
  rw [← e]; simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem inert_of (hW : T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {f n : ℕ} {x : LRep p n}
    {r₀ : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N₀ : Matrix (Fin n) (Fin n) (Qp p)} (hwd : IsWeilDeligneRepOf H x r₀ N₀)
    (hH : IsOpen (H : Set (Γ p))) (hRD : PeriodModule.RDx H f) (Z : GL (Fin n) (Qp p)) (D : Matrix (Fin n) (Fin n) (Qp p))
    (hZ : ∀ g ∈ H, Deg g 0 f → Z⁻¹.val * r₀ g * Z.val = D) : ∀ g ∈ H, Deg g 0 0 → r₀ g = 1 := by
  intro h hh hd
  obtain ⟨F, hF, hdF⟩ := FrobeniusElementResidueDegree.frob_ex hH hRD
  have str := hW.str n H x r₀ N₀ hwd
  have hm := str.2.2.1 h hh F hF ⟨0, 0, hd⟩ ⟨0, f, hdF⟩
  have e1 := conj_back Z (hZ _ (H.mul_mem hh hF) (FrobeniusElementResidueDegree.deg_mul hd hdF))
  have e2 := conj_back Z (hZ F hF hdF)
  have hu : IsUnit (r₀ F) := str.2.1 F hF ⟨0, f, hdF⟩
  have : r₀ h * r₀ F = 1 * r₀ F := by rw [← hm, e1, e2, Matrix.one_mul]
  exact (hu.mul_left_inj).1 this

theorem strict_tri {N : ℕ} (M : Matrix (Fin N) (Fin N) (Qp p)) (h : ∀ i j, M i j ≠ 0 → i < j) :
    M.BlockTriangular id ∧ ∀ j, M j j = 0 :=
  ⟨fun i j hij => by by_contra hne; exact lt_asymm hij (h _ _ hne),
    fun j => by by_contra hne; exact lt_irrefl _ (h _ _ hne)⟩

end
end SemistableCompatibility.InertialStrictTriangular
end

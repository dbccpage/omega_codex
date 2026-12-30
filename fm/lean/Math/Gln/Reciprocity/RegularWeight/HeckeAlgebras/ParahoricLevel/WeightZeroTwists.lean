import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.IntegralCrystallineCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TypesByRanks
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.SymmetricPowerPurity
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.ConjugatePartition
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility.HodgeTateWeightTwist
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem cast_P (P : ∀ k, LRep p k → Prop) {k : ℕ} (hk : n = k) (x : LRep p n)
    (h : P k fun g => Units.map (Matrix.reindexAlgEquiv (Qp p) (Qp p) (finCongr hk)).toMonoidHom (x g)) : P n x := by
  subst hk
  convert h using 1
  funext g
  apply Units.ext
  ext i j
  simp

theorem ht_tw {H : Subgroup (Γ p)} {κ : Γ p → (Qp p)ˣ} {u : Qp p} {x x' : LRep p n} {γ : Γ p} {M : Multiset ℤ}
    (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0) (ho : IsOpen (H : Set (Γ p)))
    (e : ∀ g, (x' g).val = ((κ g : (Qp p)ˣ) : Qp p) • (x g).val) (hx : IsHodgeTateLocal H x) (h : HasHT H x γ M) :
    HasHT H x' γ M := by
  have hc := (IntegralCrystallineCharacter.chrB_restrict hκ ho).1
  have hl := (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws p).cris_dR _ _ _ hc)
  have h0 : HasHT H (ch1 κ) γ {0} := by
    have := W.HasWeightEigenbasis₂.has ((PhiModuleTheory.T.deRhamBasis_laws p).hb _ _ _ _ (hκ.2.2.2.1 γ)) hc.1
    simpa using this
  refine cast_P (fun k y => HasHT H y γ M) (Nat.mul_one n).symm x' ?_
  have T := (local_admissibility_laws p).tens n 1 H x (ch1 κ)
    (fun g => Units.map (Matrix.reindexAlgEquiv (Qp p) (Qp p) (finCongr (Nat.mul_one n).symm)).toMonoidHom (x' g))
    fun g _ => by
    ext i j
    simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply, e g, dgL]
    have hi : ∀ i : Fin (n * 1), Fin.cast (Nat.mul_one n) i = i.divNat := fun i => Fin.ext (by simp [Fin.divNat])
    rw [hi, hi, Subsingleton.elim j.modNat i.modNat, Matrix.diagonal_apply_eq, mul_comm]
  have := (T.2.2 hx hl).2 γ M {0} h h0
  simp only [Multiset.map_singleton, add_zero] at this
  rwa [Multiset.bind_singleton, Multiset.map_id'] at this

theorem ht0 {H : Subgroup (Γ p)} {κ : Γ p → (Qp p)ˣ} {u : Qp p} (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0)
    (ho : IsOpen (H : Set (Γ p))) (γ : Γ p) : HasHT H (ch1 κ) γ {0} := by
  have := W.HasWeightEigenbasis₂.has ((PhiModuleTheory.T.deRhamBasis_laws p).hb _ _ _ _ (hκ.2.2.2.1 γ)) (IntegralCrystallineCharacter.chrB_restrict hκ ho).1.1
  simpa using this

theorem crystalline_character_mul {H : Subgroup (Γ p)} {ψ κ : Γ p → (Qp p)ˣ} (c : Crys H (ch1 ψ)) (c' : Crys H (ch1 κ)) :
    Crys H (ch1 fun g => ψ g * κ g) := (ConjugationStepCharacters.chr_mul (local_admissibility_laws p) c c' (γ := 1) (a := 0) (b := 0)).1

theorem crystalline_diagonal_twist {H : Subgroup (Γ p)} {κ : Γ p → (Qp p)ˣ} {u : Qp p} (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0)
    (ho : IsOpen (H : Set (Γ p))) {χ : Fin n → Γ p → (Qp p)ˣ} (h : Crys H (dgL χ)) :
    Crys H (dgL fun a g => χ a g * κ g) :=
  ((local_admissibility_laws p).diag n H (fun a g => χ a g * κ g) ho).1.2 fun l =>
    crystalline_character_mul (((local_admissibility_laws p).diag n H χ ho).1.1 h l) (IntegralCrystallineCharacter.chrB_restrict hκ ho).1

theorem rel_tw {H : Subgroup (Γ p)} {κ : Γ p → (Qp p)ˣ} {u : Qp p} (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0)
    (ho : IsOpen (H : Set (Γ p))) {χ : Fin n → Γ p → (Qp p)ˣ} (hc : ∀ l, Crys H (ch1 (χ l))) :
    Rel (dgL χ) (dgL fun a g => χ a g * κ g) := by
  obtain ⟨a, ha⟩ := ConjugationStepCharacters.chr_of (local_admissibility_laws p) hc
  have hκc := (IntegralCrystallineCharacter.chrB_restrict hκ ho).1
  refine PhiModuleTheory.P.same p n H H χ _ a ha fun l => ⟨crystalline_character_mul (ha l).1 hκc, fun γ => ?_⟩
  have := (ConjugationStepCharacters.chr_mul (local_admissibility_laws p) (ha l).1 hκc (γ := γ)).2 ((ha l).2 γ) (ht0 hκ ho γ)
  simpa using this

theorem rel_diagonal_twist {H : Subgroup (Γ p)} {κ : Γ p → (Qp p)ˣ} {u : Qp p} (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0)
    (ho : IsOpen (H : Set (Γ p))) {χ : Fin n → Γ p → (Qp p)ˣ} (hc : Crys H (dgL χ)) :
    Rel (dgL χ) (dgL fun a g => χ a g * κ g) :=
  rel_tw hκ ho (((local_admissibility_laws p).diag n H χ ho).1.1 hc)

variable {n₀ m : ℕ}

theorem sumCharTensor_ten (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : LRep p m) (g : Γ p) :
    (sumCharTensor χ (fun _ => C) g).val = reindexedKronecker₂ (dgL χ g).val (C g).val := by
  ext i j
  simp [sumCharTensor, reindexedKronecker₂, dgL, Matrix.blockDiagonal'_apply, Matrix.reindex_apply, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply]

theorem relN_sumCharTensor {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {χ χ' : Fin n₀ → Γ p → (Qp p)ˣ}
    (hC : SSt H C) (hCi : IsIntegralRepOn H C) (hCt : TyL J H C) (hr : Rel (dgL χ) (dgL χ')) :
    OrbitConnected (reindexedKronecker₂ 1 J) (sumCharTensor χ fun _ => C) (sumCharTensor χ' fun _ => C) := by
  have := (SemistableCompatibility.Main0.relL p).tens n₀ m 0 J H (dgL χ) (dgL χ') C _ _ hC hCi hCt (fun g _ => sumCharTensor_ten χ C g)
    (fun g _ => sumCharTensor_ten χ' C g) ((SemistableCompatibility.Main0.relL p).cris _ _ _ hr)
  have e : reindexedKronecker₂ (0 : Matrix (Fin n₀) (Fin n₀) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ) = 0 := by
    ext i j; simp [reindexedKronecker₂]
  rwa [e, zero_add] at this

theorem genData_tw {H : Subgroup (Γ p)} {κ : Γ p → (Qp p)ˣ} {u : Qp p} (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0)
    (ho : IsOpen (H : Set (Γ p))) {C : LRep p m} {χ : Fin n₀ → Γ p → (Qp p)ˣ} (h : GenData H C χ) :
    GenData H C fun a g => χ a g * κ g := by
  obtain ⟨wC, a, hC, hHB, hgen, hwt⟩ := h
  have hκr : IsRepL H (ch1 κ) := (IntegralCrystallineCharacter.chrB_restrict hκ ho).1.1
  have hb0 : ∀ δ, W.HasWeightEigenbasis₂ (ch1 κ) δ ![0] := fun δ => (PhiModuleTheory.T.deRhamBasis_laws p).hb _ _ _ _ (hκ.2.2.2.1 δ)
  refine ⟨wC, a, hC, fun δ => ⟨(hHB δ).1, fun a' => ⟨ScalarTwistIntegral.rep_tw ((hHB δ).2 a').1 hκr (IntegralCrystallineCharacter.ch1_mul _ κ),
    ScalarTwistIntegral.hodgeTate_twist_weight_zero (hb0 δ) (IntegralCrystallineCharacter.ch1_mul _ κ) ((hHB δ).2 a').2⟩⟩, fun a' b e he hne U hU => ?_, hwt⟩
  obtain ⟨g, hgU, hgH, hg⟩ := hgen a' b e he hne U hU
  exact ⟨g, hgU, hgH, fun h => hg (by rw [← mul_assoc] at h; exact mul_right_cancel h)⟩

theorem deRham_twist {H : Subgroup (Γ p)} {κ : Γ p → (Qp p)ˣ} {u : Qp p} {x x' : LRep p n} (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0)
    (e : ∀ g, (x' g).val = ((κ g : (Qp p)ˣ) : Qp p) • (x g).val) (h : DeR H x) : DeR H x' := by
  obtain ⟨hr, hw⟩ := ((PhiModuleTheory.T.deRhamBasis_laws p).dR n H x).1 h
  refine ((PhiModuleTheory.T.deRhamBasis_laws p).dR n H x').2 ⟨ScalarTwistIntegral.rep_tw hr (IntegralCrystallineCharacter.chrB_restrict hκ hr.1).1.1 e, fun δ => ?_⟩
  obtain ⟨w, hw⟩ := hw δ
  exact ⟨w, ScalarTwistIntegral.dBs_of_character_twist (hκ.2.2.2.1 δ) e hw⟩

theorem isTauDeRham_tw {H : Subgroup (Γ p)} {κ : Γ p → (Qp p)ˣ} {u : Qp p} {x x' : LRep p n} {δ : Γ p} {a b : ℤ}
    (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0) (e : ∀ g, (x' g).val = ((κ g : (Qp p)ˣ) : Qp p) • (x g).val)
    (h : PhiModuleTheory.T.IsTauDeRham H x δ a b) : PhiModuleTheory.T.IsTauDeRham H x' δ a b := by
  obtain ⟨hr, w, hb, hw⟩ := h
  exact ⟨ScalarTwistIntegral.rep_tw hr (IntegralCrystallineCharacter.chrB_restrict hκ hr.1).1.1 e, w, hb, ScalarTwistIntegral.dBs_of_character_twist (hκ.2.2.2.1 δ) e hw⟩

end
end SemistableCompatibility.HodgeTateWeightTwist
end
section

open scoped Matrix Pointwise Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.RowTypeRankChoice

def blocksAtWitness {N : ℕ} {T : Finset (Ideal Zb)} (β : T → SymplecticTransfer.Blocks N) (w₀ : T) (pr : T → Prop) : SymplecticTransfer.Blocks N :=
  if h : ∃ w : T, pr w then β h.choose else β w₀

def pick {N : ℕ} (K : Fld) (T : Finset (Ideal Zb)) (β : T → SymplecticTransfer.Blocks N) (w₀ : T) (P : Ideal Zb) : SymplecticTransfer.Blocks N :=
  blocksAtWitness β w₀ fun w => Same K w.1 P

theorem pick_inv {N : ℕ} (K : Fld) (T : Finset (Ideal Zb)) (β : T → SymplecticTransfer.Blocks N) (w₀ : T) :
    SemistableCompatibility.RowInv K (pick K T β w₀) := fun g hg P => by
  have e : (fun w : T => Same K w.1 (g • P)) = fun w : T => Same K w.1 P := funext fun w => propext
    ⟨fun h => h.trans (Same.symm ⟨g, hg, rfl⟩), fun h => h.trans ⟨g, hg, rfl⟩⟩
  unfold pick
  exact congrArg (blocksAtWitness β w₀) e

theorem pick_same {N : ℕ} {K : Fld} {T : Finset (Ideal Zb)} (h2 : ∀ P ∈ T, ∀ P' ∈ T, Same K P P' → P = P')
    (β : T → SymplecticTransfer.Blocks N) (w₀ : T) {w : T} {P : Ideal Zb} (hw : Same K w.1 P) : pick K T β w₀ P = β w := by
  have h : ∃ w : T, Same K w.1 P := ⟨w, hw⟩
  have e : h.choose = w := Subtype.ext (h2 _ h.choose.2 _ w.2 (h.choose_spec.trans hw.symm))
  unfold pick blocksAtWitness
  rw [dif_pos h, e]

theorem rowTy_rk {N : ℕ} {β : SymplecticTransfer.Blocks N} {J J' : Matrix (Fin N) (Fin N) ℤ} (h : SemistableCompatibility.IsRowType β J)
    (e : ∀ i, rkJ J i = rkJ J' i) : SemistableCompatibility.IsRowType β J' := by
  obtain ⟨lam, a, b, c, d⟩ := h
  exact ⟨lam, a, fun k => (e k) ▸ b k, c, d⟩

theorem exists_open_tyL_kronecker {l n₀ m : ℕ} [Fact l.Prime] {H' : Subgroup (Γ l)} {C : LRep l m} {J : Matrix (Fin m) (Fin m) ℤ}
    {χ' χ : Fin n₀ → Γ l → (Qp l)ˣ} {c Ks : ℕ} {cls : Γ l → Fin Ks} {S : Fin Ks → SemistableCompatibility.WeightChangeStepData l n₀ m} (hKs : 0 < Ks)
    (yo : SemistableCompatibility.LocalWeightChangeConclusion H' C (fun _ => C) J χ' χ c Ks cls S) {ρ : LRep l (n₀ * m)}
    (rR : SemistableCompatibility.OrbitConnected (SemistableCompatibility.reindexedKronecker₂ (1 : Matrix (Fin n₀) (Fin n₀) ℤ) J) ρ (SemistableCompatibility.sumCharTensor χ fun _ => C)) :
    ∃ H : Subgroup (Γ l), IsOpen (H : Set (Γ l)) ∧ SemistableCompatibility.TyL (SemistableCompatibility.reindexedKronecker₂ (1 : Matrix (Fin n₀) (Fin n₀) ℤ) J) H ρ := by
  let kL : Fin Ks := ⟨Ks - 1, by omega⟩
  have hL : kL.val + 1 = Ks := by simp only [kL]; omega
  have r1 := yo.2.2.2.2.2.1 kL hL
  have pr := yo.2.2.2.2.2.2.2.2.2.2 kL _ (Set.mem_insert_of_mem _ rfl)
  have r2 := r1.trans ((SemistableCompatibility.Main0.relL l).symm _ _ _ _ rR)
  obtain ⟨H, -, -, hT, -, -⟩ := (SemistableCompatibility.Main0.relL l).wt _ _ _ _ H' pr.1 pr.2.2.1 pr.2.1 r2
  obtain ⟨r, hw⟩ := hT
  exact ⟨H, hw.1.1, r, hw⟩

end SemistableCompatibility.RowTypeRankChoice
end
end

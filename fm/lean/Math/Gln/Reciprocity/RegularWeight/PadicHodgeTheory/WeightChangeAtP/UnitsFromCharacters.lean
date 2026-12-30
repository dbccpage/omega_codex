import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CrystallineCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCase
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.ResidueDegrees
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.DecompositionGroupTwist
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.FirstBlockPeriods
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility.IntegralUnitsOfCharacters
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_OE_iff₂ {E : PadicCoeffField p} {x : Qp p} : x ∈ OE E ↔ x ∈ E ∧ ‖x‖ ≤ 1 := Iff.rfl

def uE (E : PadicCoeffField p) (x : (Qp p)ˣ) : (OE E)ˣ :=
  if h : (x : Qp p) ∈ OE E ∧ ((x⁻¹ : (Qp p)ˣ) : Qp p) ∈ OE E then
    ⟨⟨x, h.1⟩, ⟨_, h.2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  else 1

def cU (E : PadicCoeffField p) : (OE E)ˣ →* (Qp p)ˣ := Units.map (OE E).val.toMonoidHom

theorem integralUnitEmbedding_val (E : PadicCoeffField p) (u : (OE E)ˣ) : ((cU E u : (Qp p)ˣ) : Qp p) = ((u : OE E) : Qp p) := rfl

theorem cU_uE_eq_self {E : PadicCoeffField p} {x : (Qp p)ˣ} (h1 : (x : Qp p) ∈ OE E) (h2 : ((x⁻¹ : (Qp p)ˣ) : Qp p) ∈ OE E) :
    cU E (uE E x) = x := by
  apply Units.ext
  rw [integralUnitEmbedding_val, uE, dif_pos ⟨h1, h2⟩]

theorem mem_mono {E E' : PadicCoeffField p} (le : E ≤ E') {x : Qp p} (h : x ∈ OE E) : x ∈ OE E' :=
  ⟨le h.1, h.2⟩

theorem dvd_of_norm {E : PadicCoeffField p} (x : OE E) (hx : ‖(x : Qp p)‖ ≤ ‖(p : Qp p)‖) : (p : OE E) ∣ x := by
  have hp0 : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 hp0
  have hpE : (p : Qp p) ∈ E := E.natCast_mem p
  have hy : (x : Qp p) / p ∈ OE E := by
    refine ⟨E.div_mem x.2.1 hpE, ?_⟩
    rw [norm_div]
    exact (div_le_one hpn).2 hx
  refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
  have : ((p : OE E) : Qp p) = (p : Qp p) := by simp
  simp only [Subalgebra.coe_mul, this]
  field_simp

def dU {R : Type} [CommRing R] {N : ℕ} (u : Fin N → Rˣ) : GL (Fin N) R :=
  ⟨Matrix.diagonal fun s => (u s : R), Matrix.diagonal fun s => (((u s)⁻¹ : Rˣ) : R),
    by rw [Matrix.diagonal_mul_diagonal]; simp, by rw [Matrix.diagonal_mul_diagonal]; simp⟩

theorem dU_val_eq_diagonal {R : Type} [CommRing R] {N : ℕ} (u : Fin N → Rˣ) :
    (dU u).val = Matrix.diagonal fun s => (u s : R) := rfl

theorem dU_inv_val_eq_diagonal {R : Type} [CommRing R] {N : ℕ} (u : Fin N → Rˣ) :
    (dU u)⁻¹.val = Matrix.diagonal fun s => (((u s)⁻¹ : Rˣ) : R) := rfl

def pmR (R : Type) [CommRing R] {N : ℕ} (σ : Fin N ≃ Fin N) : GL (Fin N) R :=
  ⟨σ.toPEquiv.toMatrix, σ.symm.toPEquiv.toMatrix, by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext i j; simp [Matrix.one_apply],
    by rw [PEquiv.toMatrix_toPEquiv_mul]; ext i j; simp [Matrix.one_apply]⟩

theorem permutationMatrix_eq {n₀ m : ℕ} (σ : Fin (n₀ * m) ≃ Fin (n₀ * m)) : EichlerShimuraIwahori.CharacterTupleKronecker.pm (p := p) σ = pmR (Qp p) σ := rfl

theorem map_pmR {E : PadicCoeffField p} {N : ℕ} (σ : Fin N ≃ Fin N) :
    Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (pmR (OE E) σ) = pmR (Qp p) σ := by
  apply Units.ext
  ext i j
  simp only [Matrix.GeneralLinearGroup.map, pmR]
  simp [PEquiv.toMatrix_apply]
  split_ifs <;> simp

theorem toL_conj_eq_map_conj {E : PadicCoeffField p} {N : ℕ} (ρ : Γ p → GL (Fin N) (OE E)) (Y : GL (Fin N) (OE E)) (g : Γ p) :
    toL (fun h => Y * ρ h * Y⁻¹) g =
      Matrix.GeneralLinearGroup.map (OE E).val.toRingHom Y * toL ρ g *
        (Matrix.GeneralLinearGroup.map (OE E).val.toRingHom Y)⁻¹ := by
  simp only [toL, map_mul, map_inv]

theorem isRepL_congr {N : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p N} (e : ∀ g ∈ H, ρ g = ρ' g) (h : IsRepL H ρ) :
    IsRepL H ρ' := by
  refine ⟨h.1, fun a ha b hb => ?_, ?_⟩
  · rw [← e _ (H.mul_mem ha hb), ← e a ha, ← e b hb]; exact h.2.1 a ha b hb
  · exact h.2.2.congr fun g hg => by show _ = (ρ g).val; rw [e g hg]

end
end SemistableCompatibility.IntegralUnitsOfCharacters
end
section

open scoped Matrix
open PadicHodge

namespace SemistableCompatibility.LocalRepresentationPoints
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dBs_of_blockwise_character_twist {n₀ N : ℕ} (c : Fin N → Fin n₀) {κ : Fin n₀ → Γ p → (Qp p)ˣ} {x x' : LRep p N} {δ : Γ p}
    {w : Fin N → ℤ} (hκ : ∀ a, PhiModuleTheory.T.DBs (ch1 (κ a)) δ ![0])
    (hb : ∀ g s t, c s ≠ c t → (x g).val s t = 0)
    (e : ∀ g s t, (x' g).val s t = ((κ (c s) g : (Qp p)ˣ) : Qp p) * (x g).val s t)
    (h : PhiModuleTheory.T.DBs x δ w) : PhiModuleTheory.T.DBs x' δ w := by
  obtain ⟨U, M, hU, hM⟩ := h
  choose V m hV hm using hκ
  refine ⟨U ⊓ ⨅ a, V a, IntegralUnitsOfCharacters.dU (fun s => ScalarTwistIntegral.u11 (m (c s))) * M, ?_, fun g hg => ?_⟩
  · rw [Subgroup.coe_inf]; exact hU.inter (PeriodModule.CharacterTupleUnits.isOpen_iInf V hV)
  have hg1 : g ∈ U := hg.1
  have hg2 : ∀ a, g ∈ V a := fun a => Subgroup.mem_iInf.1 hg.2 a
  have h2 : ∀ a, G.fD p (δ⁻¹ ((κ a g : (Qp p)ˣ) : Qp p)) * σDp g ((m a).val 0 0) = (m a).val 0 0 := fun a => by
    have := congrFun (congrFun (hm a g (hg2 a)) 0) 0
    simpa [Matrix.mul_apply, dgL] using this
  have e1 : (x' g).val.map (fun y => G.fD p (δ⁻¹ y)) =
      Matrix.diagonal (fun s => G.fD p (δ⁻¹ ((κ (c s) g : (Qp p)ˣ) : Qp p))) * (x g).val.map (fun y => G.fD p (δ⁻¹ y)) := by
    ext s t; simp [Matrix.diagonal_mul, e g s t]
  have e2 : (IntegralUnitsOfCharacters.dU (fun s => ScalarTwistIntegral.u11 (m (c s))) * M).val.map (σDp g) =
      Matrix.diagonal (fun s => σDp g ((m (c s)).val 0 0)) * M.val.map (σDp g) := by
    rw [Units.val_mul, Matrix.map_mul, IntegralUnitsOfCharacters.dU_val_eq_diagonal]; simp [ScalarTwistIntegral.u11]
  have e3 : (x g).val.map (fun y => G.fD p (δ⁻¹ y)) * Matrix.diagonal (fun s => σDp g ((m (c s)).val 0 0)) =
      Matrix.diagonal (fun s => σDp g ((m (c s)).val 0 0)) * (x g).val.map (fun y => G.fD p (δ⁻¹ y)) := by
    ext s t; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hst : c s = c t
    · rw [hst, mul_comm]
    · simp [Matrix.map_apply, hb g s t hst]
  rw [e1, e2, Units.val_mul, IntegralUnitsOfCharacters.dU_val_eq_diagonal]
  calc _ = Matrix.diagonal (fun s => G.fD p (δ⁻¹ ((κ (c s) g : (Qp p)ˣ) : Qp p))) *
        ((x g).val.map (fun y => G.fD p (δ⁻¹ y)) * Matrix.diagonal (fun s => σDp g ((m (c s)).val 0 0))) *
        M.val.map (σDp g) * Matrix.diagonal (fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [e3]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.diagonal_mul_diagonal, Matrix.mul_assoc _ ((x g).val.map _), Matrix.mul_assoc, hM g hg1]
      simp only [ScalarTwistIntegral.u11]
      congr 1
      congr 1
      funext s
      exact h2 (c s)

theorem dBs_character_pow {κ : Γ p → (Qp p)ˣ} {δ : Γ p} (hκ : PhiModuleTheory.T.DBs (ch1 κ) δ ![0]) (k : ℕ) :
    PhiModuleTheory.T.DBs (ch1 fun g => κ g ^ k) δ ![0] := by
  induction k with
  | zero =>
    refine ⟨⊤, 1, isOpen_univ, fun g _ => ?_⟩
    ext i j
    fin_cases i; fin_cases j
    simp [dgL, Matrix.mul_apply]
  | succ k ih =>
    refine ScalarTwistIntegral.dBs_of_character_twist hκ (fun g => ?_) ih
    ext i j
    fin_cases i; fin_cases j
    simp [dgL, pow_succ, mul_comm]

variable {n₀ m : ℕ}

theorem pt_apply (S : WeightChangeStepData p n₀ m) (C : Fin n₀ → LRep p m) (k : ℕ) (g : Γ p) (s t : Fin (n₀ * m)) :
    (S.pt C k g).val s t =
      ((S.θ (finProdFinEquiv.symm s).1 g : (Qp p)ˣ) : Qp p) ^ k * (S.pt C 0 g).val s t := by
  simp only [WeightChangeStepData.pt, WeightChangeStepData.chi, PeriodModule.CharacterTupleUnits.sumCharTensor_apply₂]
  split_ifs <;> simp [mul_assoc, mul_left_comm, mul_comm]

theorem pt_blk (S : WeightChangeStepData p n₀ m) (C : Fin n₀ → LRep p m) (k : ℕ) (g : Γ p) (s t : Fin (n₀ * m))
    (h : (finProdFinEquiv.symm s).1 ≠ (finProdFinEquiv.symm t).1) : (S.pt C k g).val s t = 0 := by
  simp only [WeightChangeStepData.pt, PeriodModule.CharacterTupleUnits.sumCharTensor_apply₂, if_neg h]

theorem isRepL_mono {N : ℕ} {H H' : Subgroup (Γ p)} {ρ : LRep p N} (h : IsRepL H ρ) (le : H' ≤ H)
    (ho : IsOpen (H' : Set (Γ p))) : IsRepL H' ρ :=
  ⟨ho, fun a ha b hb => h.2.1 a (le ha) b (le hb), h.2.2.mono fun _ hg => le hg⟩

theorem rep_pt (S : WeightChangeStepData p n₀ m) {H : Subgroup (Γ p)} {C : LRep p m} (hχ : ∀ a, IsRepL H (ch1 (S.χ a)))
    (hθ : ∀ a, IsRepL H (ch1 (S.θ a))) (hC : IsRepL H C) (k : ℕ) : IsRepL H (S.pt (fun _ => C) k) := by
  refine ⟨hC.1, PeriodModule.CharacterTupleUnits.sumCharTensor_mul₂ _ _ (fun a x hx y hy => ?_) (fun _ => hC.2.1),
    PeriodModule.CharacterTupleUnits.sumCharTensor_cont _ _ (fun a => ?_) (fun _ => hC.2.2)⟩
  · apply Units.ext
    simp only [WeightChangeStepData.chi, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [LocalCharacterContinuity.chr_mul (hχ a) x hx y hy, LocalCharacterContinuity.chr_mul (hθ a) x hx y hy]
    ring
  · simp only [WeightChangeStepData.chi, Units.val_mul, Units.val_pow_eq_pow_val]
    exact (LocalCharacterContinuity.chr_cont (hχ a)).mul ((LocalCharacterContinuity.chr_cont (hθ a)).pow k)

end
end SemistableCompatibility.LocalRepresentationPoints
end
section

open scoped Matrix
open PadicHodge

namespace SemistableCompatibility.IntegralCharacterProducts
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ} (S : WeightChangeStepData p n₀ m) (E : PadicCoeffField p)

def thE (a : Fin n₀) (g : Γ p) : (OE E)ˣ := IntegralUnitsOfCharacters.uE E (S.θ a g)

def IsIntegralUnitValued (g : Γ p) : Prop := ∀ a, ((S.θ a g : (Qp p)ˣ) : Qp p) ∈ OE E ∧ (((S.θ a g)⁻¹ : (Qp p)ˣ) : Qp p) ∈ OE E

variable {S E}

theorem cU_thE_eq_theta {g : Γ p} (hg : IsIntegralUnitValued S E g) (a : Fin n₀) : IntegralUnitsOfCharacters.cU E (thE S E a g) = S.θ a g :=
  IntegralUnitsOfCharacters.cU_uE_eq_self (hg a).1 (hg a).2

variable (S E)
def thp (k i : ℕ) (g : Γ p) : (OE E)ˣ := ∏ a, thE S E a g ^ (k * S.cnt i a)

variable {S E}
theorem cU_thp_eq_prod_theta_pow {g : Γ p} (hg : IsIntegralUnitValued S E g) (k i : ℕ) :
    IntegralUnitsOfCharacters.cU E (thp S E k i g) = ∏ a, S.θ a g ^ (k * S.cnt i a) := by
  simp only [thp, map_prod, map_pow, cU_thE_eq_theta hg]

variable (S E)
def etB (k : ℕ) (η : ℕ → Γ p → (OE E)ˣ) (i : ℕ) (g : Γ p) : (OE E)ˣ :=
  if i ≤ n₀ * m then η i g * (thp S E k i g)⁻¹ else 1
def etP (k : ℕ) (η : ℕ → Γ p → (OE E)ˣ) (i : ℕ) (g : Γ p) : (OE E)ˣ :=
  if i ≤ n₀ * m then η i g else thp S E k i g
def etT (i : ℕ) (g : Γ p) : (Qp p)ˣ := if i ≤ n₀ * m then S.η i g else 1

variable {S E}

theorem val_eq {u : (OE E)ˣ} {v : (Qp p)ˣ} (h : IntegralUnitsOfCharacters.cU E u = v) : (((u : OE E) : Qp p)) = (v : Qp p) := by
  rw [← IntegralUnitsOfCharacters.integralUnitEmbedding_val, h]

theorem cU_eq_of_coe_eq {u : (OE E)ˣ} {v : (Qp p)ˣ} (h : (((u : OE E) : Qp p)) = (v : Qp p)) : IntegralUnitsOfCharacters.cU E u = v :=
  Units.ext (by rw [IntegralUnitsOfCharacters.integralUnitEmbedding_val, h])

theorem coe_etB_eq_etT {k : ℕ} {η : ℕ → Γ p → (OE E)ˣ} {g : Γ p} (hg : IsIntegralUnitValued S E g)
    (he : ∀ i ≤ n₀ * m, (((η i g : (OE E)ˣ) : OE E) : Qp p) = S.eta k i g) (i : ℕ) :
    (((etB S E k η i g : (OE E)ˣ) : OE E) : Qp p) = etT S i g := by
  apply val_eq
  unfold etB etT
  split_ifs with hi
  · rw [map_mul, map_inv, cU_eq_of_coe_eq (he i hi), cU_thp_eq_prod_theta_pow hg, WeightChangeStepData.eta, mul_inv_cancel_right]
  · simp

theorem coe_etB_eq_eta_zero {k : ℕ} {η : ℕ → Γ p → (OE E)ˣ} {g : Γ p} (hg : IsIntegralUnitValued S E g)
    (he : ∀ i ≤ n₀ * m, (((η i g : (OE E)ˣ) : OE E) : Qp p) = S.eta k i g) (i : ℕ) (hi : i ≤ n₀ * m) :
    (((etB S E k η i g : (OE E)ˣ) : OE E) : Qp p) = S.eta 0 i g := by
  rw [coe_etB_eq_etT hg he, etT, if_pos hi, WeightChangeStepData.eta]
  simp

theorem etB_eq_one_of_lt {k : ℕ} {η : ℕ → Γ p → (OE E)ˣ} (i : ℕ) (hi : n₀ * m < i) : etB S E k η i = 1 := by
  funext g; simp [etB, if_neg (not_le.2 hi)]

theorem coe_etP_eq_etT_mul_prod {k : ℕ} {η : ℕ → Γ p → (OE E)ˣ} {g : Γ p} (hg : IsIntegralUnitValued S E g)
    (he : ∀ i ≤ n₀ * m, (((η i g : (OE E)ˣ) : OE E) : Qp p) = S.eta k i g) (i : ℕ) :
    (((etP S E k η i g : (OE E)ˣ) : OE E) : Qp p) =
      etT S i g * ∏ a, S.θ a g ^ (k * (Finset.univ.filter fun l : Fin (n₀ * m) => l.val < i ∧ (S.ord l).1 = a).card) := by
  rw [← Units.val_mul]
  apply val_eq
  have hc : ∀ a, (Finset.univ.filter fun l : Fin (n₀ * m) => l.val < i ∧ (S.ord l).1 = a).card = S.cnt i a :=
    fun a => rfl
  simp only [hc]
  unfold etP etT
  split_ifs with hi
  · rw [cU_eq_of_coe_eq (he i hi), WeightChangeStepData.eta]
  · rw [cU_thp_eq_prod_theta_pow hg, one_mul]

theorem etP_eq_of_le {k : ℕ} {η : ℕ → Γ p → (OE E)ˣ} (i : ℕ) (hi : i ≤ n₀ * m) : etP S E k η i = η i := by
  funext g; simp [etP, if_pos hi]

variable (S E)
def rB (k : ℕ) (ρ : Γ p → GL (Fin (n₀ * m)) (OE E)) : Γ p → GL (Fin (n₀ * m)) (OE E) :=
  fun g => (IntegralUnitsOfCharacters.dU fun s => thE S E (finProdFinEquiv.symm s).1 g ^ k)⁻¹ * ρ g

variable {S E}
theorem toL_rB_eq_pt_zero {C : Fin n₀ → LRep p m} {k : ℕ} {ρ : Γ p → GL (Fin (n₀ * m)) (OE E)} {g : Γ p} (hg : IsIntegralUnitValued S E g)
    (he : toL ρ g = S.pt C k g) : toL (rB S E k ρ) g = S.pt C 0 g := by
  apply Units.ext
  ext s t
  have h1 : (toL (rB S E k ρ) g).val = ((IntegralUnitsOfCharacters.dU fun s => thE S E (finProdFinEquiv.symm s).1 g ^ k)⁻¹.val).map
      (fun x : OE E => (x : Qp p)) * (toL ρ g).val := by
    simp only [rB, toL, map_mul, Units.val_mul]; rfl
  rw [h1, he, IntegralUnitsOfCharacters.dU_inv_val_eq_diagonal, Matrix.diagonal_map (by simp), Matrix.diagonal_mul, LocalRepresentationPoints.pt_apply S C k g s t]
  have : ((((thE S E (finProdFinEquiv.symm s).1 g ^ k)⁻¹ : (OE E)ˣ) : OE E) : Qp p) =
      (((S.θ (finProdFinEquiv.symm s).1 g ^ k)⁻¹ : (Qp p)ˣ) : Qp p) :=
    val_eq (by rw [map_inv, map_pow, cU_thE_eq_theta hg])
  rw [this, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem prime_dvd_rB_sub_one {C : Fin n₀ → LRep p m} {k : ℕ} {ρ : Γ p → GL (Fin (n₀ * m)) (OE E)} {g : Γ p} (hg : IsIntegralUnitValued S E g)
    (he : toL ρ g = S.pt C k g) (hn : ∀ a b, ‖((S.pt C 0 g).val - 1) a b‖ ≤ ‖(p : Qp p)‖) :
    ∀ a b, (p : OE E) ∣ ((rB S E k ρ g).val - 1) a b := by
  intro a b
  apply IntegralUnitsOfCharacters.dvd_of_norm
  convert hn a b using 2
  rw [← toL_rB_eq_pt_zero hg he]
  simp only [toL, Matrix.sub_apply, Matrix.one_apply]
  split_ifs <;> simp [*]

end
end SemistableCompatibility.IntegralCharacterProducts
end
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility.CharacterCurve
noncomputable section

theorem curveCondition (p : ℕ) [Fact p.Prime] (n₀ m : ℕ) (S : WeightChangeStepData p n₀ m) (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ)
  (G c : ℕ) (γ : Fin m → Qp p) (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (b : Fin n₀ → Qp p) (a : Fin n₀ → Γ p → ℤ)
  (Eθ : PadicCoeffField p)
    (hE : FiniteDimensional ℚ_[p] Eθ)
    (hL : LocS)
    (hB1 : T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m))
    (hC : T.TuplePeriodsTwistInvariant p (n₀ := n₀) (m := m))
    (hA : T.TupleSortedAdmissible p (n₀ := n₀) (m := m))
    (hBC : T.BasePointConjInvariant p)
    (hAC : T.AdmConj p)
    (hop : IsOpen (H : Set (Γ p)))
    (hgC : IsRealisedByMonodromyDatum H C J G)
    (hgD : HasGoodDatumOnOpenSubgroups H C J G γ)
    (hch : ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → ChainC H' f C γ blk lev)
    (hγ : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j)
    (hmono : Monotone blk)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j')
    (hemb : Classicality.EmbeddingRepresentatives H S.f S.T S.π)
    (hχ : ∀ x, IsIntegralCrystallineCharacter H (S.χ x) (b x) (a x))
    (hθ : ∀ x, IsIntegralCrystallineCharacter H (S.θ x) (S.bθ x) (S.dθ x))
    (hdθ : ∀ x δ, ¬ S.IsB δ → S.dθ x δ = 0)
    (hOE : ∀ x, ∀ g ∈ H, ((S.θ x g : (Qp p)ˣ) : Qp p) ∈ OE Eθ ∧ (((S.θ x g)⁻¹ : (Qp p)ˣ) : Qp p) ∈ OE Eθ)
    (hcong : ∀ x, (∀ h ∈ H, ‖((S.θ x h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) ∧
    ‖S.bθ x ^ S.f / ∏ δ ∈ S.T, S.π δ ^ S.dθ x δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖)
    (hgen : IsGenericFrobeniusValues b β)
    (hgen' : IsGenericFrobeniusValues (fun x => b x * S.bθ x) β)
    (hord : OrdMono S.ord)
    (hsort : ∀ δ, S.IsB δ → ∀ k : ℕ, k ≤ 1 → OrdSort S.ord (fun x => a x δ + k * S.dθ x δ) G)
    (hinj : ∀ δ, ¬ S.IsB δ → Function.Injective fun l : Fin (n₀ * m) => a (S.ord l).1 δ + (S.ord l).2.val * G)
    (hβ : ∀ l, S.β l = b (S.ord l).1 * γ (S.ord l).2)
    (hw : ∀ δ l, S.w δ l = a (S.ord l).1 δ + (S.ord l).2.val * G)
    (hη : ∀ i ≤ n₀ * m, IsIntegralCrystallineCharacter H (S.η i) (∏ l : Fin (n₀ * m), if l.val < i then S.β l else 1) (S.ew i))
    (hinv : ∀ δ, ∀ s ∈ H, (S.IsB (δ * s) ↔ S.IsB δ) ∧ (∀ x, a x (δ * s) = a x δ ∧ S.dθ x (δ * s) = S.dθ x δ) ∧
    (∀ i, S.ew i (δ * s) = S.ew i δ ∧ S.kB i (δ * s) = S.kB i δ) ∧ S.lo (δ * s) = S.lo δ ∧ S.hi (δ * s) = S.hi δ)
    (hkB : ∀ k ≤ 1, ∀ i δ, 1 ≤ i → i ≤ n₀ * m → S.IsB δ → (S.kB i δ : ℤ) = S.g + PeriodModule.partialWeightSum (S.wt k δ) i - S.shiftedStepWeight k i δ)
    (hewt : ∀ k ≤ 1, ∀ i δ (T' : Finset (Fin (n₀ * m))), 1 ≤ i → T'.card = i → S.shiftedStepWeight k i δ ≤ S.g + ∑ l ∈ T', S.wt k δ l)
    (hkB0 : ∀ i δ, ¬ S.IsB δ → S.kB i δ = 0)
    (hpole : ∀ i δ, 1 ≤ i → i ≤ n₀ * m → ¬ S.IsB δ → S.ew i δ ≤ S.g + i * S.lo δ)
    (hbox : ∀ δ l, ¬ S.IsB δ → S.lo δ + (n₀ * m : ℕ) ≤ S.w δ l ∧ S.w δ l + (n₀ * m : ℕ) ≤ S.hi δ)
    (hgen1 : m = 1 → ∀ k ≤ 1, ∀ f, 0 < f → ∀ x y, x ≠ y → S.twistedFrobeniusEigenvalue k x ^ f ≠ (p : Qp p) ^ f * S.twistedFrobeniusEigenvalue k y ^ f)
    (hbase : ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ k ≤ 1, ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) →
    ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E)) (η : ℕ → Γ p → (OE E)ˣ), E₀ ≤ E → PeriodModule.Big H' E → (∀ h ∈ H', toL ρ h = S.pt (fun _ => C) k h) →
    (∀ i ≤ n₀ * m, ∀ h ∈ H', (((η i h : (OE E)ˣ) : OE E) : Qp p) = S.eta k i h) → (∀ i, n₀ * m < i → η i = 1) →
    (∀ h ∈ H', ∀ a b, (p : OE E) ∣ ((ρ h).val - 1) a b) → (∀ h ∈ H', (p : ℤ_[p]) ∣ PadicHodge.chi h - 1) →
    PeriodModule.BasePointHypotheses H' (n₀ * m) S.g (fun σ => S.IsB (dOf σ)) (fun i σ => S.kB i (dOf σ)) (fun δ => ¬ S.IsB δ) S.lo S.hi ρ η
      (S.wt k) fun i => if i ≤ n₀ * m then S.shiftedStepWeight k i else 0) :
    ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ k : ℕ, ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) →
    ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E)) (η : ℕ → Γ p → (OE E)ˣ), E₀ ≤ E → PeriodModule.Big H' E → (∀ h ∈ H', toL ρ h = S.pt (fun _ => C) k h) →
    (∀ i ≤ n₀ * m, ∀ h ∈ H', (((η i h : (OE E)ˣ) : OE E) : Qp p) = S.eta k i h) →
    (∀ h ∈ H', ∀ a b, ‖((S.pt (fun _ => C) 0 h).val - 1) a b‖ ≤ ‖(p : Qp p)‖) → (∀ h ∈ H', (p : ℤ_[p]) ∣ PadicHodge.chi h - 1) →
    (∀ i, 1 ≤ i → i ≤ n₀ * m → PeriodModule.HasPer H' (PeriodModule.twistedExteriorPower₂ i (fun h => (ρ h).val) (η i)) (AlgHom.id ℤ_[p] (OE E)) S.g
      fun σ => S.kB i (dOf σ)) ∧ ∀ δ, ¬ S.IsB δ → PhiModuleTheory.T.IsTauDeRham H' (toL ρ) δ (S.lo δ) (S.hi δ) := by
  obtain ⟨Eb, hEb, hb⟩ := hbase
  have := hEb
  have := hE
  refine ⟨Eb ⊔ Eθ, inferInstance, ?_⟩
  intro k H' hH' ho' E _ ρ η hle hBig hρ hηE hn hchi
  have le1 : Eb ≤ E := le_sup_left.trans hle
  have le2 : Eθ ≤ E := le_sup_right.trans hle
  have hI : ∀ g ∈ H', IntegralCharacterProducts.IsIntegralUnitValued S E g := fun g hg x =>
    ⟨IntegralUnitsOfCharacters.mem_mono le2 (hOE x g (hH' hg)).1, IntegralUnitsOfCharacters.mem_mono le2 (hOE x g (hH' hg)).2⟩
  have hηv : ∀ g ∈ H', ∀ i ≤ n₀ * m, (((η i g : (OE E)ˣ) : OE E) : Qp p) = S.eta k i g :=
    fun g hg i hi => hηE i hi g hg
  have hρb : ∀ h ∈ H', toL (IntegralCharacterProducts.rB S E k ρ) h = S.pt (fun _ => C) 0 h := fun h hh =>
    IntegralCharacterProducts.toL_rB_eq_pt_zero (hI h hh) (hρ h hh)
  have hbo := hb 0 (Nat.zero_le 1) H' hH' ho' E (IntegralCharacterProducts.rB S E k ρ) (IntegralCharacterProducts.etB S E k η) le1 hBig hρb
    (fun i hi h hh => IntegralCharacterProducts.coe_etB_eq_eta_zero (hI h hh) (hηv h hh) i hi) (fun i hi => IntegralCharacterProducts.etB_eq_one_of_lt i hi)
    (fun h hh => IntegralCharacterProducts.prime_dvd_rB_sub_one (hI h hh) (hρ h hh) (hn h hh)) hchi
  refine ⟨fun i hi1 hi2 => ?_, fun δ hδ => ?_⟩
  · have chi0 : S.chi 0 = S.χ := by funext x h; simp [WeightChangeStepData.chi]
    have hper0 := hbo.2.2.2.2.2.2.2.2.2.2.1 i hi1 hi2
    have hper1 := (hBC E H' (n₀ * m) S.g (IntegralCharacterProducts.rB S E k ρ)
      (fun h => IntegralUnitsOfCharacters.pmR (OE E) (S.ord.trans finProdFinEquiv) * IntegralCharacterProducts.rB S E k ρ h *
        (IntegralUnitsOfCharacters.pmR (OE E) (S.ord.trans finProdFinEquiv))⁻¹) (IntegralUnitsOfCharacters.pmR (OE E) (S.ord.trans finProdFinEquiv))
      (fun h _ => rfl)).1 i _ _ hper0
    have tT : ∀ i ≤ n₀ * m, IsIntegralCrystallineCharacter H (IntegralCharacterProducts.etT S i)
        (∏ l : Fin (n₀ * m), if l.val < i then b (S.ord l).1 * γ (S.ord l).2 else 1) (S.ew i) := by
      intro i hi
      have e : IntegralCharacterProducts.etT S i = S.η i := funext fun g => by simp [IntegralCharacterProducts.etT, if_pos hi]
      have := hη i hi
      simp only [hβ] at this
      rw [e]; exact this
    have hper2 := hC H (fun _ => C) S.χ S.θ b S.bθ a S.dθ S.ord (IntegralCharacterProducts.etT S) β (fun _ => γ) (fun _ => blk)
      (fun _ => lev) S.g S.kB k S.ew (fun x => ⟨hχ x, hθ x⟩) hgen (fun _ j => hγ j) (fun _ => hgC.1.1)
      (fun _ => hch) tT H' hH' ho' E
      (fun h => IntegralUnitsOfCharacters.pmR (OE E) (S.ord.trans finProdFinEquiv) * IntegralCharacterProducts.rB S E k ρ h *
        (IntegralUnitsOfCharacters.pmR (OE E) (S.ord.trans finProdFinEquiv))⁻¹)
      (fun h => IntegralUnitsOfCharacters.pmR (OE E) (S.ord.trans finProdFinEquiv) * ρ h *
        (IntegralUnitsOfCharacters.pmR (OE E) (S.ord.trans finProdFinEquiv))⁻¹)
      (IntegralCharacterProducts.etB S E k η) (IntegralCharacterProducts.etP S E k η) hBig
      (fun h hh => by
        rw [IntegralUnitsOfCharacters.toL_conj_eq_map_conj, IntegralUnitsOfCharacters.map_pmR, hρb h hh, EichlerShimuraIwahori.CharacterTupleKronecker.sumCharTensorOrdered_conj, IntegralUnitsOfCharacters.permutationMatrix_eq, WeightChangeStepData.pt, chi0])
      (fun h hh => by
        rw [IntegralUnitsOfCharacters.toL_conj_eq_map_conj, IntegralUnitsOfCharacters.map_pmR, hρ h hh, EichlerShimuraIwahori.CharacterTupleKronecker.sumCharTensorOrdered_conj, IntegralUnitsOfCharacters.permutationMatrix_eq]; rfl)
      (fun i h hh => IntegralCharacterProducts.coe_etB_eq_etT (hI h hh) (hηv h hh) i) (fun i h hh => IntegralCharacterProducts.coe_etP_eq_etT_mul_prod (hI h hh) (hηv h hh) i)
      i hi1 hi2 hper1
    rw [IntegralCharacterProducts.etP_eq_of_le i hi2] at hper2
    exact (hBC E H' (n₀ * m) S.g _ ρ (IntegralUnitsOfCharacters.pmR (OE E) (S.ord.trans finProdFinEquiv))⁻¹
      (fun h _ => by simp [mul_assoc])).1 i _ _ hper2
  · obtain ⟨_, w, hw, hdb⟩ := hbo.2.2.2.2.2.2.2.1 δ hδ
    refine ⟨IntegralUnitsOfCharacters.isRepL_congr (fun g hg => (hρ g hg).symm) (LocalRepresentationPoints.isRepL_mono
      (LocalRepresentationPoints.rep_pt S (fun x => (hχ x).1.1) (fun x => (hθ x).1.1) hgC.1.1 k) hH' ho'), w, hw, ?_⟩
    have d0 : PhiModuleTheory.T.DBs (S.pt (fun _ => C) 0) δ w := PeriodModule.WedgeCloseness.deRhamBasis_congr_of_eqOn ho' hρb hdb
    have dk : PhiModuleTheory.T.DBs (S.pt (fun _ => C) k) δ w :=
      LocalRepresentationPoints.dBs_of_blockwise_character_twist (fun s => (finProdFinEquiv.symm s).1) (κ := fun x g => S.θ x g ^ k)
        (fun x => LocalRepresentationPoints.dBs_character_pow (by have := (hθ x).2.2.2.1 δ; rwa [hdθ x δ hδ] at this) k)
        (fun g s t hst => LocalRepresentationPoints.pt_blk S _ 0 g s t hst) (fun g s t => by rw [LocalRepresentationPoints.pt_apply]; simp) d0
    exact PeriodModule.WedgeCloseness.deRhamBasis_congr_of_eqOn ho' (fun g hg => (hρ g hg).symm) dk

end
end SemistableCompatibility.CharacterCurve
end

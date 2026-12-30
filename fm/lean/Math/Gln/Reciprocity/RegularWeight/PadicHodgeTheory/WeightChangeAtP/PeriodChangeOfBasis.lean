import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.DeformedFamily
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.WeightBounds
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CharacterHodgeTateWeights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.GenericElementForTuples
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.UnitsFromCharacters
section

open scoped Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility
namespace PeriodBasisChange
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι]
  [DecidableEq ι]

def tv (M : Matrix ι ι A) (x : ι → BmaxPlusWithCoefficients p A) : ι → BmaxPlusWithCoefficients p A := M.map (BreuilKisin.aB A) *ᵥ x

theorem periodTransport_apply (M : Matrix ι ι A) (x : ι → BmaxPlusWithCoefficients p A) (i : ι) :
    tv M x i = ∑ j, BreuilKisin.aB A (M i j) * x j := by
  simp [tv, Matrix.mulVec, dotProduct]

theorem tv_tv_of_left_inverse {M M' : Matrix ι ι A} (h : M' * M = 1) (x : ι → BmaxPlusWithCoefficients p A) : tv M' (tv M x) = x := by
  rw [tv, tv, Matrix.mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mulVec]

theorem periodTransport_smul (M : Matrix ι ι A) (c : BmaxPlusWithCoefficients p A) (x : ι → BmaxPlusWithCoefficients p A) : tv M (c • x) = c • tv M x :=
  Matrix.mulVec_smul _ _ _

theorem tv_mul_apply (M : Matrix ι ι A) (c : BmaxPlusWithCoefficients p A) (z : ι → BmaxPlusWithCoefficients p A) (i : ι) :
    tv M (fun j => c * z j) i = c * tv M z i := by
  simp only [periodTransport_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem map_tv_of_fixes_scalars (M : Matrix ι ι A) (f : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A) (hf : ∀ a, f (BreuilKisin.aB A a) = BreuilKisin.aB A a)
    (x : ι → BmaxPlusWithCoefficients p A) (i : ι) : f (tv M x i) = tv M (fun j => f (x j)) i := by
  rw [periodTransport_apply, periodTransport_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hf]

theorem tv_ne_zero₂ {M M' : Matrix ι ι A} (h : M' * M = 1) {x : ι → BmaxPlusWithCoefficients p A} (hx : x ≠ 0) : tv M x ≠ 0 := by
  intro h0
  apply hx
  rw [← tv_tv_of_left_inverse h x, h0]
  simp [tv]

theorem conj_mulVec_tv {M M' : Matrix ι ι A} (h : M' * M = 1) (V : Matrix ι ι A) (z : ι → BmaxPlusWithCoefficients p A) :
    (M * V * M').map (BreuilKisin.aB A) *ᵥ tv M z = tv M (V.map (BreuilKisin.aB A) *ᵥ z) := by
  rw [tv, tv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul,
    show M * V * M' * M = M * V by rw [Matrix.mul_assoc, h, Matrix.mul_one]]

theorem iota_dvd (d e : BdRPlusWithCoefficients p A) (M : Matrix ι ι A) (x : ι → BmaxPlusWithCoefficients p A)
    (hx : ∀ j, d ∣ e * iota p A (x j)) (i : ι) : d ∣ e * iota p A (tv M x i) := by
  rw [periodTransport_apply]
  unfold PadicHodge.iota
  split_ifs with hi
  · rw [map_sum, Finset.mul_sum]
    refine Finset.dvd_sum fun j _ => ?_
    have hj := hx j
    unfold PadicHodge.iota at hj
    rw [dif_pos hi] at hj
    rw [map_mul, mul_left_comm]
    exact Dvd.dvd.mul_left hj _
  · simp

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {V V' : Γ p → Matrix ι ι A}
  {M M' : Matrix ι ι A}

theorem per_tr {o : OE E →ₐ[ℤ_[p]] A} {g : ℕ} {k : Sg E → ℕ} (hM : M' * M = 1)
    (hV : ∀ h ∈ H, V' h = M * V h * M') {x : ι → BmaxPlusWithCoefficients p A} (hx : PeriodModule.Per H V o g k x) :
    PeriodModule.Per H V' o g k (tv M x) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨fun i => ?_, fun h hh => ?_, fun σ i => iota_dvd _ _ M x (fun j => h3 σ j) i⟩
  · rw [map_tv_of_fixes_scalars M _ BreuilKisin.DeformedFamilies.frobenius_coefficient_eq]
    simp only [h1]
    exact tv_mul_apply M _ x i
  · rw [hV h hh, show (fun i => BreuilKisin.gB A h (tv M x i)) = tv M (fun i => BreuilKisin.gB A h (x i)) from
      funext fun i => map_tv_of_fixes_scalars M _ (BreuilKisin.DeformedFamilies.galois_coefficient h) x i, conj_mulVec_tv hM, h2 h hh, periodTransport_smul]

theorem hasPer_tr {o : OE E →ₐ[ℤ_[p]] A} {g : ℕ} {k : Sg E → ℕ} (hM : M' * M = 1)
    (hV : ∀ h ∈ H, V' h = M * V h * M') (hx : PeriodModule.HasPer H V o g k) : PeriodModule.HasPer H V' o g k :=
  let ⟨x, hx, h0⟩ := hx
  ⟨tv M x, per_tr hM hV hx, tv_ne_zero₂ hM h0⟩

theorem jord_of_conj {g : ℕ} (hM : M' * M = 1) (hV : ∀ h ∈ H, V' h = M * V h * M') (hJ : PeriodModule.IsFrobeniusJordanBlock H V g) :
    PeriodModule.IsFrobeniusJordanBlock H V' g := by
  obtain ⟨x, y, h0, hx, hy, hgx, hgy⟩ := hJ
  refine ⟨tv M x, tv M y, tv_ne_zero₂ hM h0, fun i => ?_, fun i => ?_, fun h hh => ?_, fun h hh => ?_⟩
  · rw [map_tv_of_fixes_scalars M _ BreuilKisin.DeformedFamilies.frobenius_coefficient_eq]
    simp only [hx]
    exact tv_mul_apply M _ x i
  · rw [map_tv_of_fixes_scalars M _ BreuilKisin.DeformedFamilies.frobenius_coefficient_eq]
    simp only [hy]
    refine (tv_mul_apply M _ (fun j => y j + x j) i).trans ?_
    congr 1
    rw [periodTransport_apply, periodTransport_apply, periodTransport_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
  · rw [hV h hh, show (fun i => BreuilKisin.gB A h (tv M x i)) = tv M (fun i => BreuilKisin.gB A h (x i)) from
      funext fun i => map_tv_of_fixes_scalars M _ (BreuilKisin.DeformedFamilies.galois_coefficient h) x i, conj_mulVec_tv hM, hgx h hh, periodTransport_smul]
  · rw [hV h hh, show (fun i => BreuilKisin.gB A h (tv M y i)) = tv M (fun i => BreuilKisin.gB A h (y i)) from
      funext fun i => map_tv_of_fixes_scalars M _ (BreuilKisin.DeformedFamilies.galois_coefficient h) y i, conj_mulVec_tv hM, hgy h hh, periodTransport_smul]

theorem lin_tr (M : Matrix ι ι A) {c c' : BmaxPlusWithCoefficients p A} {u u' : ι → BmaxPlusWithCoefficients p A}
    (h : (fun l => c * u l) = fun l => c' * u' l) : (fun l => c * tv M u l) = fun l => c' * tv M u' l := by
  funext l
  rw [← tv_mul_apply, ← tv_mul_apply, h]

end

end
end PeriodBasisChange
end SemistableCompatibility
end
section

open scoped Matrix Classical Kronecker
open PadicHodge

namespace SemistableCompatibility
namespace PeriodConjugationTransport
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {N : ℕ} {H : Subgroup (Γ p)}
  {ρ ρ' : Γ p → GL (Fin N) (OE E)}

theorem cmp_inv (i : ℕ) (Z : GL (Fin N) (OE E)) : PeriodModule.cmp i (Z⁻¹).val * PeriodModule.cmp i Z.val = 1 := by
  rw [← PeriodModule.compound_laws.mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, PeriodModule.compound_laws.one]

theorem cmp_inv' (i : ℕ) (Z : GL (Fin N) (OE E)) : PeriodModule.cmp i Z.val * PeriodModule.cmp i (Z⁻¹).val = 1 := by
  rw [← PeriodModule.compound_laws.mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, PeriodModule.compound_laws.one]

theorem wedge_conj (i : ℕ) (η : Γ p → (OE E)ˣ) (Z : GL (Fin N) (OE E)) (hZ : ∀ h ∈ H, ρ' h = Z * ρ h * Z⁻¹) :
    ∀ h ∈ H, PeriodModule.twistedExteriorPower₂ i (fun h => (ρ' h).val) η h =
      PeriodModule.cmp i Z.val * PeriodModule.twistedExteriorPower₂ i (fun h => (ρ h).val) η h * PeriodModule.cmp i (Z⁻¹).val := by
  intro h hh
  simp only [PeriodModule.twistedExteriorPower₂, hZ h hh, Units.val_mul, PeriodModule.compound_laws.mul, Matrix.mul_smul, Matrix.smul_mul]

theorem kronecker_inv_transpose_mul_eq_one (Z : GL (Fin N) (OE E)) :
    ((Z⁻¹).val ⊗ₖ Z.valᵀ) * (Z.val ⊗ₖ (Z⁻¹).valᵀ) = 1 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_kronecker_one]

theorem adjoint_twist_conj (Z : GL (Fin N) (OE E)) (hZ : ∀ h ∈ H, ρ' h = Z * ρ h * Z⁻¹) :
    ∀ h ∈ H, PeriodModule.cyclotomicTwist₂ 1 (PeriodModule.adR ρ') h =
      (Z.val ⊗ₖ (Z⁻¹).valᵀ) * PeriodModule.cyclotomicTwist₂ 1 (PeriodModule.adR ρ) h * ((Z⁻¹).val ⊗ₖ Z.valᵀ) := by
  intro h hh
  rw [PeriodModule.cyclotomicTwist₂, PeriodModule.cyclotomicTwist₂, Matrix.mul_smul, Matrix.smul_mul, PeriodModule.adR, PeriodModule.adR, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, hZ h hh]
  simp only [mul_inv_rev, inv_inv, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]

theorem dvd_conj {c : OE E} (A B D : Matrix (Fin N) (Fin N) (OE E)) (hD : ∀ a b, c ∣ D a b) :
    ∀ a b, c ∣ (A * D * B) a b := by
  intro a b
  simp only [Matrix.mul_apply]
  refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (hD l j) _) _

theorem toL_eq_conj_of_conj (Z : GL (Fin N) (OE E)) (hZ : ∀ h ∈ H, ρ' h = Z * ρ h * Z⁻¹) :
    ∀ h ∈ H, toL ρ' h = Matrix.GeneralLinearGroup.map (OE E).val.toRingHom Z * toL ρ h *
      (Matrix.GeneralLinearGroup.map (OE E).val.toRingHom Z)⁻¹ := by
  intro h hh
  simp only [toL, hZ h hh, map_mul, map_inv]

theorem baseOK_of_conjugate {g : ℕ} {IsB : Sg E → Prop} {kB : ℕ → Sg E → ℕ} {IsA : Γ p → Prop} {lo hi : Γ p → ℤ}
    {η : ℕ → Γ p → (OE E)ˣ} {wt : Γ p → Fin N → ℤ} {ew : ℕ → Γ p → ℤ} (Y : GL (Fin N) (OE E))
    (hY : ∀ h ∈ H, ρ' h = Y * ρ h * Y⁻¹) (ho : IsOpen (H : Set (Γ p)))
    (hB : PeriodModule.BasePointHypotheses H N g IsB kB IsA lo hi ρ η wt ew) : PeriodModule.BasePointHypotheses H N g IsB kB IsA lo hi ρ' η wt ew := by
  have hY' : ∀ h ∈ H, ρ h = Y⁻¹ * ρ' h * Y⁻¹⁻¹ := fun h hh => by rw [hY h hh]; group
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hB
  have eL := toL_eq_conj_of_conj Y hY
  have hR : IsRepL H (toL ρ) := h1.1
  have hD' : DeR H (toL ρ') := ((PadicHodge.local_admissibility_laws p).res N H H (toL ρ) (toL ρ') _ 1 ho
    (fun g hg => by simpa using hg) (fun g hg => by simpa using eL g hg)).2.2.1 h1
  have dbs : ∀ δ w, PhiModuleTheory.T.DBs (toL ρ) δ w → PhiModuleTheory.T.DBs (toL ρ') δ w := fun δ w hd =>
    (PhiModuleTheory.T.deRhamBasis_laws p).res N H (toL ρ) (toL ρ') _ 1 δ w ho (fun g hg => by simpa using eL g hg) ⟨H, hR⟩
      (by simpa using hd)
  refine ⟨hD', fun h hh a b => ?_, h3, fun δ => dbs δ _ (h4 δ), h5, h6, h7,
    fun δ hA => ⟨hD'.1, (h8 δ hA).2.imp fun w hw => ⟨hw.1, dbs δ w hw.2⟩⟩, h9, h10,
    fun i hi hi' => PeriodBasisChange.hasPer_tr (cmp_inv i Y) (wedge_conj i (η i) Y hY) (h11 i hi hi'),
    fun i σ hi hi' hb hp => h12 i σ hi hi' hb
      (PeriodBasisChange.hasPer_tr (cmp_inv i Y⁻¹) (wedge_conj i (η i) Y⁻¹ hY') hp),
    fun i hi hi' hJ => h13 i hi hi' (PeriodBasisChange.jord_of_conj (cmp_inv i Y⁻¹) (wedge_conj i (η i) Y⁻¹ hY') hJ),
    fun i hi hi' x x' hx hx' => ?_,
    fun g' hp => h15 g' (PeriodBasisChange.hasPer_tr (kronecker_inv_transpose_mul_eq_one Y⁻¹) (adjoint_twist_conj Y⁻¹ hY') hp)⟩
  · have hYY : Y.val * (Y⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have e1 : (ρ' h).val - 1 = Y.val * ((ρ h).val - 1) * (Y⁻¹).val := by
      rw [hY h hh, Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hYY]
    rw [e1]
    exact dvd_conj _ _ _ (h2 h hh) a b
  · obtain ⟨a, b, hab, he⟩ := h14 i hi hi' _ _
      (PeriodBasisChange.per_tr (cmp_inv i Y⁻¹) (wedge_conj i (η i) Y⁻¹ hY') hx)
      (PeriodBasisChange.per_tr (cmp_inv i Y⁻¹) (wedge_conj i (η i) Y⁻¹ hY') hx')
    refine ⟨a, b, hab, ?_⟩
    have e2 := PeriodBasisChange.lin_tr (PeriodModule.cmp i Y.val) he
    rwa [PeriodBasisChange.tv_tv_of_left_inverse (cmp_inv' i Y), PeriodBasisChange.tv_tv_of_left_inverse (cmp_inv' i Y)] at e2

end
end PeriodConjugationTransport

theorem baseCj (p : ℕ) [Fact p.Prime] : T.BasePointConjInvariant p := by
  intro E _ H N g ρ ρ' Y hY
  exact ⟨fun i η k hp => PeriodBasisChange.hasPer_tr (PeriodConjugationTransport.cmp_inv i Y) (PeriodConjugationTransport.wedge_conj i η Y hY) hp,
    fun IsB kB IsA lo hi η wt ew ho hB => PeriodConjugationTransport.baseOK_of_conjugate Y hY ho hB⟩

end SemistableCompatibility
end
section

open PadicHodge

namespace SemistableCompatibility
namespace LocalCharacterEquality
open EichlerShimuraIwahori.ShrunkSubgroupWeightSum EichlerShimuraIwahori.LocalCharacterIngredients EichlerShimuraIwahori.StepCharacterWeights EichlerShimuraIwahori.StepCharacterOrderMonotone

variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ} {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ}
  {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ} {c Ks : ℕ} {cls : Γ p → Fin Ks}

theorem chi_eq (I : LocalChoiceData H C J G χ' χ c Ks cls) (k : Fin Ks) (s : ℕ) (hs : s ≤ 1) :
    (step I k).chi s = chS I (k.val + s) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl
  · funext x h; simp [WeightChangeStepData.chi, step]
  · funext x h; rw [chS_succ_eq_mul]; simp [WeightChangeStepData.chi, step]

end LocalCharacterEquality

theorem genT {p : ℕ} [Fact p.Prime] {n₀ m : ℕ} : EichlerShimuraIwahori.SwapPointRelationStatements.TupleGenericData (p := p) (n₀ := n₀) (m := m) := by
  intro H C J G χ' χ c Ks cls I hL hRN hGD _ k s hs
  rw [LocalCharacterEquality.chi_eq I k s hs]
  exact hGD n₀ m I.H' C J G _ (EichlerShimuraIwahori.StepCharacterWeights.bS I (k.val + s)) (fun x δ => EichlerShimuraIwahori.StepCharacterWeights.aS I (k.val + s) x δ) I.β hL hRN
    I.op I.gC (fun x => EichlerShimuraIwahori.StepCharacterOrderMonotone.crystallineChar_chS I _ x) (I.gen _ (by omega)) (fun δ => EichlerShimuraIwahori.StepCharacterOrderMonotone.aS_inj I _ δ)
    (fun δ => EichlerShimuraIwahori.StepCharacterOrderMonotone.aS_sep I _ δ)

end SemistableCompatibility
end
section

open scoped Matrix Classical
open PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace PermutationMatrixBase
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem ord_chain (S : WeightChangeStepData p n₀ m) {blk lev : Fin m → ℕ} (hord : OrdMono S.ord)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') (l l' : Fin (n₀ * m)) (h1 : (S.ord l).1 = (S.ord l').1)
    (h2 : blk (S.ord l).2 = blk (S.ord l').2) (h3 : lev (S.ord l).2 < lev (S.ord l').2) : l < l' := by
  rw [hord l l' h1]
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h | h
  · exact absurd (hlev _ _ h2.symm h) (not_lt.2 h3.le)
  · rw [h] at h3; exact lt_irrefl _ h3

theorem isGenericFrobeniusValues_mul_pow (S : WeightChangeStepData p n₀ m) {b : Fin n₀ → Qp p} {β : ℕ → Qp p} (hgen : IsGenericFrobeniusValues b β)
    (hgen' : IsGenericFrobeniusValues (fun x => b x * S.bθ x) β) (k : ℕ) (hk : k ≤ 1) : IsGenericFrobeniusValues (fun x => b x * S.bθ x ^ k) β := by
  interval_cases k
  · simpa using hgen
  · simpa using hgen'

theorem pt_conj (S : WeightChangeStepData p n₀ m) (C : LRep p m) (k : ℕ) (g : Γ p) :
    S.pt (fun _ => C) k g = (EichlerShimuraIwahori.CharacterTupleKronecker.pm (S.ord.trans finProdFinEquiv))⁻¹ * sumCharTensorOrdered S.ord (S.chi k) (fun _ => C) g *
      (EichlerShimuraIwahori.CharacterTupleKronecker.pm (S.ord.trans finProdFinEquiv))⁻¹⁻¹ := by
  rw [EichlerShimuraIwahori.CharacterTupleKronecker.sumCharTensorOrdered_conj]
  simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  rfl

theorem adm (p : ℕ) [Fact p.Prime] (n₀ m : ℕ) (S : WeightChangeStepData p n₀ m) (H : Subgroup (Γ p)) (C : LRep p m)
    (J : Matrix (Fin m) (Fin m) ℤ) (G c : ℕ) (γ : Fin m → Qp p) (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (b : Fin n₀ → Qp p)
    (a : Fin n₀ → Γ p → ℤ) (Eθ : PadicCoeffField p) (hE : FiniteDimensional ℚ_[p] Eθ)
    (hL : LocS) (hB1 : T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m)) (hC : T.TuplePeriodsTwistInvariant p (n₀ := n₀) (m := m))
    (hA : T.TupleSortedAdmissible p (n₀ := n₀) (m := m)) (hBC : T.BasePointConjInvariant p) (hAC : T.AdmConj p)
    (hop : IsOpen (H : Set (Γ p))) (hgC : IsRealisedByMonodromyDatum H C J G) (hgD : HasGoodDatumOnOpenSubgroups H C J G γ)
    (hch : ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → ChainC H' f C γ blk lev)
    (hγ : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) (hmono : Monotone blk)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j')
    (hemb : Classicality.EmbeddingRepresentatives H S.f S.T S.π)
    (hχ : ∀ x, IsIntegralCrystallineCharacter H (S.χ x) (b x) (a x)) (hθ : ∀ x, IsIntegralCrystallineCharacter H (S.θ x) (S.bθ x) (S.dθ x))
    (hdθ : ∀ x δ, ¬ S.IsB δ → S.dθ x δ = 0)
    (hOE : ∀ x, ∀ g ∈ H, ((S.θ x g : (Qp p)ˣ) : Qp p) ∈ OE Eθ ∧ (((S.θ x g)⁻¹ : (Qp p)ˣ) : Qp p) ∈ OE Eθ)
    (hcong : ∀ x, (∀ h ∈ H, ‖((S.θ x h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) ∧
      ‖S.bθ x ^ S.f / ∏ δ ∈ S.T, S.π δ ^ S.dθ x δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖)
    (hgen : IsGenericFrobeniusValues b β) (hgen' : IsGenericFrobeniusValues (fun x => b x * S.bθ x) β)
    (hord : OrdMono S.ord) (hsort : ∀ δ, S.IsB δ → ∀ k : ℕ, k ≤ 1 → OrdSort S.ord (fun x => a x δ + k * S.dθ x δ) G)
    (hinj : ∀ δ, ¬ S.IsB δ → Function.Injective fun l : Fin (n₀ * m) => a (S.ord l).1 δ + (S.ord l).2.val * G)
    (hβ : ∀ l, S.β l = b (S.ord l).1 * γ (S.ord l).2) (hw : ∀ δ l, S.w δ l = a (S.ord l).1 δ + (S.ord l).2.val * G)
    (hη : ∀ i ≤ n₀ * m, IsIntegralCrystallineCharacter H (S.η i) (∏ l : Fin (n₀ * m), if l.val < i then S.β l else 1) (S.ew i))
    (hinv : ∀ δ, ∀ s ∈ H, (S.IsB (δ * s) ↔ S.IsB δ) ∧ (∀ x, a x (δ * s) = a x δ ∧ S.dθ x (δ * s) = S.dθ x δ) ∧
      (∀ i, S.ew i (δ * s) = S.ew i δ ∧ S.kB i (δ * s) = S.kB i δ) ∧ S.lo (δ * s) = S.lo δ ∧ S.hi (δ * s) = S.hi δ)
    (hkB : ∀ k ≤ 1, ∀ i δ, 1 ≤ i → i ≤ n₀ * m → S.IsB δ → (S.kB i δ : ℤ) = S.g + PeriodModule.partialWeightSum (S.wt k δ) i - S.shiftedStepWeight k i δ)
    (hewt : ∀ k ≤ 1, ∀ i δ (T' : Finset (Fin (n₀ * m))), 1 ≤ i → T'.card = i → S.shiftedStepWeight k i δ ≤ S.g + ∑ l ∈ T', S.wt k δ l)
    (hkB0 : ∀ i δ, ¬ S.IsB δ → S.kB i δ = 0)
    (hpole : ∀ i δ, 1 ≤ i → i ≤ n₀ * m → ¬ S.IsB δ → S.ew i δ ≤ S.g + i * S.lo δ)
    (hbox : ∀ δ l, ¬ S.IsB δ → S.lo δ + (n₀ * m : ℕ) ≤ S.w δ l ∧ S.w δ l + (n₀ * m : ℕ) ≤ S.hi δ)
    (hgen1 : m = 1 → ∀ k ≤ 1, ∀ f, 0 < f → ∀ x y, x ≠ y → S.twistedFrobeniusEigenvalue k x ^ f ≠ (p : Qp p) ^ f * S.twistedFrobeniusEigenvalue k y ^ f) :
    ∀ k ≤ 1, ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f →
      IsStableFlagFrobeniusEigenvalues H' f (S.pt (fun _ => C) k) fun l => S.twistedFrobeniusEigenvalue k l ^ f := by
  intro k _ H' hH' ho f hf
  have h1 := hA H H' f (fun _ => C) (fun _ => γ) (fun _ => blk) (fun _ => lev) (S.chi k) (fun x => b x * S.bθ x ^ k)
    (fun x δ => a x δ + k * S.dθ x δ) S.ord hH' ho hf (fun _ => ⟨hgC.1.1, hch H' hH' ho f hf⟩)
    (chrB_chi S hop hχ hθ k) (ord_chain S hord hlev)
  have h2 := hAC (n₀ * m) f H' _ (S.pt (fun _ => C) k) (EichlerShimuraIwahori.CharacterTupleKronecker.pm (S.ord.trans finProdFinEquiv))⁻¹ _
    (fun g _ => pt_conj S C k g) h1
  convert h2 using 2 with l
  simp only [WeightChangeStepData.twistedFrobeniusEigenvalue, WeightChangeStepData.blk, hβ]
  ring

end PermutationMatrixBase
end SemistableCompatibility
end
end
section

open scoped Matrix Classical
open PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace PermutationMatrixBase
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem wt_eq (S : WeightChangeStepData p n₀ m) {a : Fin n₀ → Γ p → ℤ} {G : ℕ}
    (hw : ∀ δ l, S.w δ l = a (S.ord l).1 δ + (S.ord l).2.val * G) (k : ℕ) :
    S.wt k = fun δ l => (a (S.ord l).1 δ + k * S.dθ (S.ord l).1 δ) + (S.ord l).2.val * G := by
  funext δ l; simp only [WeightChangeStepData.wt, WeightChangeStepData.blk, hw]; ring

theorem endpoint_isBasePoint (p : ℕ) [Fact p.Prime] (n₀ m : ℕ) (S : WeightChangeStepData p n₀ m) (H : Subgroup (Γ p)) (C : LRep p m)
    (J : Matrix (Fin m) (Fin m) ℤ) (G c : ℕ) (γ : Fin m → Qp p) (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (b : Fin n₀ → Qp p)
    (a : Fin n₀ → Γ p → ℤ) (Eθ : PadicCoeffField p) (hE : FiniteDimensional ℚ_[p] Eθ)
    (hL : LocS) (hB1 : T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m)) (hC : T.TuplePeriodsTwistInvariant p (n₀ := n₀) (m := m))
    (hA : T.TupleSortedAdmissible p (n₀ := n₀) (m := m)) (hBC : T.BasePointConjInvariant p) (hAC : T.AdmConj p)
    (hop : IsOpen (H : Set (Γ p))) (hgC : IsRealisedByMonodromyDatum H C J G) (hgD : HasGoodDatumOnOpenSubgroups H C J G γ)
    (hch : ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → ChainC H' f C γ blk lev)
    (hγ : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) (hmono : Monotone blk)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j')
    (hemb : Classicality.EmbeddingRepresentatives H S.f S.T S.π)
    (hχ : ∀ x, IsIntegralCrystallineCharacter H (S.χ x) (b x) (a x)) (hθ : ∀ x, IsIntegralCrystallineCharacter H (S.θ x) (S.bθ x) (S.dθ x))
    (hdθ : ∀ x δ, ¬ S.IsB δ → S.dθ x δ = 0)
    (hOE : ∀ x, ∀ g ∈ H, ((S.θ x g : (Qp p)ˣ) : Qp p) ∈ OE Eθ ∧ (((S.θ x g)⁻¹ : (Qp p)ˣ) : Qp p) ∈ OE Eθ)
    (hcong : ∀ x, (∀ h ∈ H, ‖((S.θ x h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) ∧
      ‖S.bθ x ^ S.f / ∏ δ ∈ S.T, S.π δ ^ S.dθ x δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖)
    (hgen : IsGenericFrobeniusValues b β) (hgen' : IsGenericFrobeniusValues (fun x => b x * S.bθ x) β)
    (hord : OrdMono S.ord) (hsort : ∀ δ, S.IsB δ → ∀ k : ℕ, k ≤ 1 → OrdSort S.ord (fun x => a x δ + k * S.dθ x δ) G)
    (hinj : ∀ δ, ¬ S.IsB δ → Function.Injective fun l : Fin (n₀ * m) => a (S.ord l).1 δ + (S.ord l).2.val * G)
    (hβ : ∀ l, S.β l = b (S.ord l).1 * γ (S.ord l).2) (hw : ∀ δ l, S.w δ l = a (S.ord l).1 δ + (S.ord l).2.val * G)
    (hη : ∀ i ≤ n₀ * m, IsIntegralCrystallineCharacter H (S.η i) (∏ l : Fin (n₀ * m), if l.val < i then S.β l else 1) (S.ew i))
    (hinv : ∀ δ, ∀ s ∈ H, (S.IsB (δ * s) ↔ S.IsB δ) ∧ (∀ x, a x (δ * s) = a x δ ∧ S.dθ x (δ * s) = S.dθ x δ) ∧
      (∀ i, S.ew i (δ * s) = S.ew i δ ∧ S.kB i (δ * s) = S.kB i δ) ∧ S.lo (δ * s) = S.lo δ ∧ S.hi (δ * s) = S.hi δ)
    (hkB : ∀ k ≤ 1, ∀ i δ, 1 ≤ i → i ≤ n₀ * m → S.IsB δ → (S.kB i δ : ℤ) = S.g + PeriodModule.partialWeightSum (S.wt k δ) i - S.shiftedStepWeight k i δ)
    (hewt : ∀ k ≤ 1, ∀ i δ (T' : Finset (Fin (n₀ * m))), 1 ≤ i → T'.card = i → S.shiftedStepWeight k i δ ≤ S.g + ∑ l ∈ T', S.wt k δ l)
    (hkB0 : ∀ i δ, ¬ S.IsB δ → S.kB i δ = 0)
    (hpole : ∀ i δ, 1 ≤ i → i ≤ n₀ * m → ¬ S.IsB δ → S.ew i δ ≤ S.g + i * S.lo δ)
    (hbox : ∀ δ l, ¬ S.IsB δ → S.lo δ + (n₀ * m : ℕ) ≤ S.w δ l ∧ S.w δ l + (n₀ * m : ℕ) ≤ S.hi δ)
    (hgen1 : m = 1 → ∀ k ≤ 1, ∀ f, 0 < f → ∀ x y, x ≠ y → S.twistedFrobeniusEigenvalue k x ^ f ≠ (p : Qp p) ^ f * S.twistedFrobeniusEigenvalue k y ^ f) (k : ℕ) (hk : k ≤ 1) :
    ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) →
    ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E)) (η : ℕ → Γ p → (OE E)ˣ), E₀ ≤ E → PeriodModule.Big H' E → (∀ h ∈ H', toL ρ h = S.pt (fun _ => C) k h) →
    (∀ i ≤ n₀ * m, ∀ h ∈ H', (((η i h : (OE E)ˣ) : OE E) : Qp p) = S.eta k i h) → (∀ i, n₀ * m < i → η i = 1) →
    (∀ h ∈ H', ∀ x y, (p : OE E) ∣ ((ρ h).val - 1) x y) → (∀ h ∈ H', (p : ℤ_[p]) ∣ PadicHodge.chi h - 1) →
    PeriodModule.BasePointHypotheses H' (n₀ * m) S.g (fun σ => S.IsB (dOf σ)) (fun i σ => S.kB i (dOf σ)) (fun δ => ¬ S.IsB δ) S.lo S.hi ρ η
      (S.wt k) fun i => if i ≤ n₀ * m then S.shiftedStepWeight k i else 0 := by
  have hwt := wt_eq S hw k
  obtain ⟨E₀, hE₀, hB⟩ := hB1 H C J G γ (S.chi k) (fun x => b x * S.bθ x ^ k) (fun x δ => a x δ + k * S.dθ x δ) S.ord
    S.IsB (S.eta k) (fun i => if i ≤ n₀ * m then S.shiftedStepWeight k i else 0) S.g S.kB S.lo S.hi hgC hgD (chrB_chi S hop hχ hθ k)
    hord (fun δ hδ => hsort δ hδ k hk)
    (fun δ hδ => by simpa only [hdθ _ δ hδ, mul_zero, add_zero] using hinj δ hδ)
    (fun H' hH' ho f hf => hA H H' f (fun _ => C) (fun _ => γ) (fun _ => blk) (fun _ => lev) (S.chi k)
      (fun x => b x * S.bθ x ^ k) (fun x δ => a x δ + k * S.dθ x δ) S.ord hH' ho hf
      (fun _ => ⟨hgC.1.1, hch H' hH' ho f hf⟩) (chrB_chi S hop hχ hθ k) (ord_chain S hord hlev))
    ⟨β, blk, lev, isGenericFrobeniusValues_mul_pow S hgen hgen' k hk, hγ, hmono, hlev⟩
    (fun i hi => by
      show IsIntegralCrystallineCharacter H _ _ (if i ≤ n₀ * m then S.shiftedStepWeight k i else 0)
      rw [if_pos hi]; exact chrB_eta S hop hθ hβ hη k i hi)
    (fun i δ hi => by
      show (if i ≤ n₀ * m then S.shiftedStepWeight k i else 0) δ = 0
      rw [if_neg (by omega)]; rfl)
    (fun δ s hs => by
      obtain ⟨h1, h2, h3, -, -⟩ := hinv δ s hs
      have h2' : ∀ x, S.dθ x (δ * s) = S.dθ x δ := fun x => (h2 x).2
      refine ⟨h1, fun x => by simp only [(h2 x).1, (h2 x).2], fun i => ⟨?_, (h3 i).2⟩⟩
      by_cases hi : i ≤ n₀ * m
      · simp only [if_pos hi, WeightChangeStepData.shiftedStepWeight, (h3 i).1, h2']
      · simp only [if_neg hi]; rfl)
    (fun i δ h1 h2 h3 => by
      have e := hkB k hk i δ h1 h2 h3
      rw [hwt] at e
      simpa only [if_pos h2] using e)
    (fun i δ T' h1 h2 => by
      have hi : i ≤ n₀ * m := h2 ▸ (by simpa using T'.card_le_univ)
      have e := hewt k hk i δ T' h1 h2
      rw [hwt] at e
      simpa only [if_pos hi] using e)
    hkB0
    (fun δ hδ l => by
      obtain ⟨h1, h2⟩ := hbox δ l hδ
      rw [hw] at h1 h2
      rw [hdθ _ δ hδ]
      have hN : (0 : ℤ) ≤ ((n₀ * m : ℕ) : ℤ) := Int.natCast_nonneg _
      constructor <;> linarith)
  refine ⟨E₀, hE₀, fun H' hH' ho E _ ρ η hle norms_le_uniformBound hρ hηE hη1 hd hchi => ?_⟩
  have hB' := hB H' hH' ho E (fun h => permMatrixIntegralGL E (S.ord.trans finProdFinEquiv) * ρ h * (permMatrixIntegralGL E (S.ord.trans finProdFinEquiv))⁻¹)
    η hle norms_le_uniformBound (fun h hh => Units.ext (by rw [toL_permMatrix_conj, hρ h hh]; rfl)) hηE hη1
    (fun h hh x y => dvd_conj E _ ρ h (hd h hh) x y) hchi
  have hB2 := (hBC E H' (n₀ * m) S.g _ ρ (permMatrixIntegralGL E (S.ord.trans finProdFinEquiv))⁻¹
    (fun h _ => by simp [mul_assoc])).2 _ _ _ _ _ _ _ _ ho hB'
  rw [hwt]; exact hB2

theorem base (p : ℕ) [Fact p.Prime] (n₀ m : ℕ) (S : WeightChangeStepData p n₀ m) (H : Subgroup (Γ p)) (C : LRep p m)
    (J : Matrix (Fin m) (Fin m) ℤ) (G c : ℕ) (γ : Fin m → Qp p) (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (b : Fin n₀ → Qp p)
    (a : Fin n₀ → Γ p → ℤ) (Eθ : PadicCoeffField p) (hE : FiniteDimensional ℚ_[p] Eθ)
    (hL : LocS) (hB1 : T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m)) (hC : T.TuplePeriodsTwistInvariant p (n₀ := n₀) (m := m))
    (hA : T.TupleSortedAdmissible p (n₀ := n₀) (m := m)) (hBC : T.BasePointConjInvariant p) (hAC : T.AdmConj p)
    (hop : IsOpen (H : Set (Γ p))) (hgC : IsRealisedByMonodromyDatum H C J G) (hgD : HasGoodDatumOnOpenSubgroups H C J G γ)
    (hch : ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → ChainC H' f C γ blk lev)
    (hγ : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) (hmono : Monotone blk)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j')
    (hemb : Classicality.EmbeddingRepresentatives H S.f S.T S.π)
    (hχ : ∀ x, IsIntegralCrystallineCharacter H (S.χ x) (b x) (a x)) (hθ : ∀ x, IsIntegralCrystallineCharacter H (S.θ x) (S.bθ x) (S.dθ x))
    (hdθ : ∀ x δ, ¬ S.IsB δ → S.dθ x δ = 0)
    (hOE : ∀ x, ∀ g ∈ H, ((S.θ x g : (Qp p)ˣ) : Qp p) ∈ OE Eθ ∧ (((S.θ x g)⁻¹ : (Qp p)ˣ) : Qp p) ∈ OE Eθ)
    (hcong : ∀ x, (∀ h ∈ H, ‖((S.θ x h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) ∧
      ‖S.bθ x ^ S.f / ∏ δ ∈ S.T, S.π δ ^ S.dθ x δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖)
    (hgen : IsGenericFrobeniusValues b β) (hgen' : IsGenericFrobeniusValues (fun x => b x * S.bθ x) β)
    (hord : OrdMono S.ord) (hsort : ∀ δ, S.IsB δ → ∀ k : ℕ, k ≤ 1 → OrdSort S.ord (fun x => a x δ + k * S.dθ x δ) G)
    (hinj : ∀ δ, ¬ S.IsB δ → Function.Injective fun l : Fin (n₀ * m) => a (S.ord l).1 δ + (S.ord l).2.val * G)
    (hβ : ∀ l, S.β l = b (S.ord l).1 * γ (S.ord l).2) (hw : ∀ δ l, S.w δ l = a (S.ord l).1 δ + (S.ord l).2.val * G)
    (hη : ∀ i ≤ n₀ * m, IsIntegralCrystallineCharacter H (S.η i) (∏ l : Fin (n₀ * m), if l.val < i then S.β l else 1) (S.ew i))
    (hinv : ∀ δ, ∀ s ∈ H, (S.IsB (δ * s) ↔ S.IsB δ) ∧ (∀ x, a x (δ * s) = a x δ ∧ S.dθ x (δ * s) = S.dθ x δ) ∧
      (∀ i, S.ew i (δ * s) = S.ew i δ ∧ S.kB i (δ * s) = S.kB i δ) ∧ S.lo (δ * s) = S.lo δ ∧ S.hi (δ * s) = S.hi δ)
    (hkB : ∀ k ≤ 1, ∀ i δ, 1 ≤ i → i ≤ n₀ * m → S.IsB δ → (S.kB i δ : ℤ) = S.g + PeriodModule.partialWeightSum (S.wt k δ) i - S.shiftedStepWeight k i δ)
    (hewt : ∀ k ≤ 1, ∀ i δ (T' : Finset (Fin (n₀ * m))), 1 ≤ i → T'.card = i → S.shiftedStepWeight k i δ ≤ S.g + ∑ l ∈ T', S.wt k δ l)
    (hkB0 : ∀ i δ, ¬ S.IsB δ → S.kB i δ = 0)
    (hpole : ∀ i δ, 1 ≤ i → i ≤ n₀ * m → ¬ S.IsB δ → S.ew i δ ≤ S.g + i * S.lo δ)
    (hbox : ∀ δ l, ¬ S.IsB δ → S.lo δ + (n₀ * m : ℕ) ≤ S.w δ l ∧ S.w δ l + (n₀ * m : ℕ) ≤ S.hi δ)
    (hgen1 : m = 1 → ∀ k ≤ 1, ∀ f, 0 < f → ∀ x y, x ≠ y → S.twistedFrobeniusEigenvalue k x ^ f ≠ (p : Qp p) ^ f * S.twistedFrobeniusEigenvalue k y ^ f) :
    ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ k ≤ 1, ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) →
    ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E)) (η : ℕ → Γ p → (OE E)ˣ), E₀ ≤ E → PeriodModule.Big H' E → (∀ h ∈ H', toL ρ h = S.pt (fun _ => C) k h) →
    (∀ i ≤ n₀ * m, ∀ h ∈ H', (((η i h : (OE E)ˣ) : OE E) : Qp p) = S.eta k i h) → (∀ i, n₀ * m < i → η i = 1) →
    (∀ h ∈ H', ∀ x y, (p : OE E) ∣ ((ρ h).val - 1) x y) → (∀ h ∈ H', (p : ℤ_[p]) ∣ PadicHodge.chi h - 1) →
    PeriodModule.BasePointHypotheses H' (n₀ * m) S.g (fun σ => S.IsB (dOf σ)) (fun i σ => S.kB i (dOf σ)) (fun δ => ¬ S.IsB δ) S.lo S.hi ρ η
      (S.wt k) fun i => if i ≤ n₀ * m then S.shiftedStepWeight k i else 0 := by
  obtain ⟨E0, hE0, h0⟩ := endpoint_isBasePoint p n₀ m S H C J G c γ β blk lev b a Eθ hE hL hB1 hC hA hBC hAC hop hgC hgD hch hγ hmono hlev hemb hχ hθ hdθ hOE hcong hgen hgen' hord hsort hinj hβ hw hη hinv hkB hewt hkB0 hpole hbox hgen1 0 (Nat.zero_le _)
  obtain ⟨E1, hE1, h1⟩ := endpoint_isBasePoint p n₀ m S H C J G c γ β blk lev b a Eθ hE hL hB1 hC hA hBC hAC hop hgC hgD hch hγ hmono hlev hemb hχ hθ hdθ hOE hcong hgen hgen' hord hsort hinj hβ hw hη hinv hkB hewt hkB0 hpole hbox hgen1 1 le_rfl
  haveI := hE0
  haveI := hE1
  refine ⟨E0 ⊔ E1, IntermediateField.finiteDimensional_sup E0 E1, fun k hk H' hH' ho E _ ρ η hle => ?_⟩
  interval_cases k
  · exact h0 H' hH' ho E ρ η (le_sup_left.trans hle)
  · exact h1 H' hH' ho E ρ η (le_sup_right.trans hle)

end PermutationMatrixBase
end SemistableCompatibility
end
end
section

open scoped Matrix Classical
open PadicHodge

noncomputable section
namespace SemistableCompatibility

theorem stepProperties_holds (p : ℕ) [Fact p.Prime] : T.StepPropertiesOfData p := by
  intro n₀ m S H C J G c γ β blk lev b a Eθ hE hL hB1 hC hA hBC hAC hop hgC hgD hch hγ hmono hlev hemb hχ hθ hdθ hOE hcong hgen hgen' hord hsort hinj hβ hw hη hinv hkB hewt hkB0 hpole hbox hgen1
  have hbase := PermutationMatrixBase.base p n₀ m S H C J G c γ β blk lev b a Eθ hE hL hB1 hC hA hBC hAC hop hgC hgD hch hγ hmono hlev hemb hχ hθ hdθ hOE hcong hgen hgen' hord hsort hinj hβ hw hη hinv hkB hewt hkB0 hpole hbox hgen1
  exact
    { op := hop
      emb := hemb
      cong := hcong
      inv := fun δ s hs => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hinv δ s hs
        exact ⟨h1, funext fun l => by rw [hw, hw, (h2 _).1], fun x => (h2 x).2, h3, h4, h5⟩
      repC := fun _ => ⟨hgC.1.1, hgC.2.1⟩
      repχ := fun x => ⟨(hχ x).1.1, (hχ x).2.1⟩
      th := fun x => ⟨hθ x, fun δ hδ => hdθ x δ hδ⟩
      et := hη
      pole := hpole
      box := hbox
      gen := hgen1
      base := hbase
      curveCondition := CharacterCurve.curveCondition p n₀ m S H C J G c γ β blk lev b a Eθ hE hL hB1 hC hA hBC hAC hop hgC hgD hch hγ hmono hlev hemb hχ hθ hdθ hOE hcong hgen hgen' hord hsort hinj hβ hw hη hinv hkB hewt hkB0 hpole hbox hgen1 hbase
      adm := PermutationMatrixBase.adm p n₀ m S H C J G c γ β blk lev b a Eθ hE hL hB1 hC hA hBC hAC hop hgC hgD hch hγ hmono hlev hemb hχ hθ hdθ hOE hcong hgen hgen' hord hsort hinj hβ hw hη hinv hkB hewt hkB0 hpole hbox hgen1 }

end SemistableCompatibility
end
end

import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.BasePoint
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.DeRhamEigenbasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.NonpolarisedIwahoriLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.SemistableImpliesDeRham
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.RootsOfUnityResidues
section

open scoped TensorProduct Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace UnipotentCompoundMatrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def SUp {R : Type} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) : Prop := ∀ a b, b ≤ a → M a b = 0

theorem sup_mul {R : Type} [CommRing R] {m : ℕ} {M M' : Matrix (Fin m) (Fin m) R} (h : SUp M)
    (h' : M'.BlockTriangular id) : SUp (M * M') := by
  intro a b hab
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c ≤ a
  · rw [h a c hc, zero_mul]
  · replace hc := not_le.1 hc
    rw [h' (show id b < id c from lt_of_le_of_lt hab hc), mul_zero]

theorem blockTriangular_of_strictUpper₂ {R : Type} [CommRing R] {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (h : SUp M) :
    M.BlockTriangular id := fun a b hab => h a b (le_of_lt hab)

theorem sup_pow {R : Type} [CommRing R] {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (h : SUp M) (k : ℕ) :
    SUp (M ^ (k + 1)) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ']; exact sup_mul h (blockTriangular_of_strictUpper₂ ih)

theorem blockTriangular_pow_of_strictUpper {R : Type} [CommRing R] {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (h : SUp M) (k : ℕ) :
    (M ^ k).BlockTriangular id := by
  cases k with
  | zero => rw [pow_zero]; exact Matrix.blockTriangular_one
  | succ k => exact blockTriangular_of_strictUpper₂ (sup_pow h k)

theorem blockTriangular_nexp {R : Type} [CommRing R] {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (h : SUp M) :
    (SemistableCompatibility.nilpotentExp M).BlockTriangular id := by
  unfold SemistableCompatibility.nilpotentExp
  intro a b hab
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.smul_apply, blockTriangular_pow_of_strictUpper h k hab, smul_zero]

theorem nexp_apply_self_eq_one {R : Type} [CommRing R] {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (h : SUp M)
    (hn : IsNilpotent M) (a : Fin m) :
    SemistableCompatibility.nilpotentExp M a a = 1 := by
  unfold SemistableCompatibility.nilpotentExp
  rw [Matrix.sum_apply]
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have : Nonempty (Fin m) := ⟨a⟩
  have hpos : 0 < nilpotencyClass M := pos_nilpotencyClass_iff.2 hn
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Matrix.smul_apply, sup_pow h j a a le_rfl, smul_zero]
  · intro h0; exact absurd (Finset.mem_range.2 hpos) h0

theorem mem_initialSegmentSubset {m i : ℕ} (hi : i ≤ m) (a : Fin m) : a ∈ (SemistableCompatibility.initialSegmentSubset m i hi).1 ↔ a.val < i := by
  simp only [SemistableCompatibility.initialSegmentSubset, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨b, rfl⟩; exact b.2
  · intro h; exact ⟨⟨a.val, h⟩, rfl⟩

theorem compound_nexp_initialSegment {R : Type} [CommRing R] {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (h : SUp M)
    (hn : IsNilpotent M) {i : ℕ} (hi : i ≤ m) (s : Sub m i) :
    cmp i (SemistableCompatibility.nilpotentExp M) s (SemistableCompatibility.initialSegmentSubset m i hi) = if s = SemistableCompatibility.initialSegmentSubset m i hi then 1 else 0 := by
  rw [compound_laws.tri R m i _ s (SemistableCompatibility.initialSegmentSubset m i hi) (blockTriangular_nexp h) fun a ha b hb => by
    rw [mem_initialSegmentSubset] at ha ⊢; omega]
  split_ifs
  · exact Finset.prod_eq_one fun a _ => nexp_apply_self_eq_one h hn a
  · rfl

theorem cmp_col {R : Type} [CommRing R] {m i : ℕ} (A C : Matrix (Sub m i) (Sub m i) R) (u : Sub m i)
    (hC : ∀ s, C s u = if s = u then 1 else 0) (s : Sub m i) : (A * C) s u = A s u := by
  rw [Matrix.mul_apply, Finset.sum_eq_single u]
  · rw [hC, if_pos rfl, mul_one]
  · intro b _ hb; rw [hC, if_neg hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ u) h

theorem prod_idem {R ι κ : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (e : ι → R) (a : ι → κ → R)
    (ho : ∀ j j', j ≠ j' → e j * e j' = 0) (hi : ∀ j, e j * e j = e j) (hs : ∑ j, e j = 1) (S : Finset κ) :
    ∏ l ∈ S, ∑ j, e j * a j l = ∑ j, e j * ∏ l ∈ S, a j l := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hs]
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, ih, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j, Finset.prod_insert hx]
    · rw [show e j * a j x * (e j * ∏ l ∈ S, a j l) = (e j * e j) * (a j x * ∏ l ∈ S, a j l) by ring, hi]
    · intro j' _ hj'
      rw [show e j' * a j' x * (e j * ∏ l ∈ S, a j l) = (e j' * e j) * (a j' x * ∏ l ∈ S, a j l) by ring,
        ho j' j hj', zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem n_sup (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) : SUp N := by
  intro a b hab
  rw [hG.mon, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.smul_apply, Matrix.map_apply, hG.upper j a b hab, map_zero, smul_zero]

theorem strictUpper_smul_monodromy (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (c : BmaxPlusWithCoefficients p (OE E)) : SUp (c • N) := by
  intro a b hab; rw [Matrix.smul_apply, n_sup hG a b hab, smul_zero]

def dA (ε : ZMod F → AinfWithCoefficients p (OE E)) (α : ZMod F → Fin m → OE E) (l : Fin m) : BmaxPlusWithCoefficients p (OE E) :=
  ∑ j, rB p _ (ε j) * BreuilKisin.aB _ (α j l)

theorem a0_diag (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) : δ.A0.val = Matrix.diagonal (dA ε α) := by
  rw [hG.A0]
  ext a b
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp [dA, Matrix.diagonal_apply_eq]
  · simp [hab]

def om (δ : Dat lam (inc (le_refl E))) (i : ℕ) (hi : i ≤ m) : Sub m i → BmaxPlusWithCoefficients p (OE E) :=
  fun s => cmp i δ.P s (SemistableCompatibility.initialSegmentSubset m i hi)

theorem col_map {R : Type} [CommRing R] {m i : ℕ} (X Y : Matrix (Sub m i) (Sub m i) R) (g : R →+* R) (u : Sub m i) :
    (fun s => (X * Y.map g) s u) = X *ᵥ fun s => g (Y s u) := by
  funext s; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem compound_mulVec_wedgeVector_invariant (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin m) (OE E)}
    (hN : SemistableCompatibility.GalN δ N H ρ) (i : ℕ) (hi : i ≤ m) (h : Γ p) (hh : h ∈ H) :
    cmp i ((ρ h).val.map (BreuilKisin.aB _)) *ᵥ (fun s => BreuilKisin.gB _ h (om δ i hi s)) = om δ i hi := by
  have e := congrArg (cmp i) (hN.inv h hh)
  rw [compound_laws.mul, compound_laws.mul, compound_laws.map _ _ (BreuilKisin.gB _ h)] at e
  have e2 := congrArg (fun M => fun s => M s (SemistableCompatibility.initialSegmentSubset m i hi)) e
  rw [col_map] at e2
  unfold om
  rw [e2]
  funext s
  exact cmp_col _ _ _ (compound_nexp_initialSegment (strictUpper_smul_monodromy hG _) (hN.mon.nil.smul _) hi) s

theorem eps_o (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) :
    (∀ j j', j ≠ j' → rB p _ (ε j) * rB p _ (ε j') = 0) ∧ (∀ j, rB p _ (ε j) * rB p _ (ε j) = rB p _ (ε j)) ∧
      ∑ j, rB p _ (ε j) = 1 := by
  have he := hG.eps.idem.map (rB p (OE E))
  refine ⟨fun j j' h => he.ortho h, fun j => (he.idem j).eq, ?_⟩
  simpa using he.complete

theorem fB_om_eq_mul_sum (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (i : ℕ) (hi : i ≤ m) :
    (fun s => BreuilKisin.fB _ (om δ i hi s)) =
      fun s => om δ i hi s * ∑ j, rB p _ (ε j) * BreuilKisin.aB _ (∏ l ∈ (SemistableCompatibility.initialSegmentSubset m i hi).1, α j l) := by
  have e := congrArg (cmp i) δ.phi
  rw [compound_laws.map _ _ (BreuilKisin.fB _), compound_laws.mul, a0_diag hG, compound_laws.diag] at e
  funext s
  have e2 := congrFun (congrFun e s) (SemistableCompatibility.initialSegmentSubset m i hi)
  rw [Matrix.map_apply, Matrix.mul_diagonal] at e2
  unfold om
  rw [e2]
  congr 1
  obtain ⟨ho, hid, hs⟩ := eps_o hG
  unfold dA
  rw [prod_idem _ _ ho hid hs]
  simp only [map_prod]

end dat

end
end UnipotentCompoundMatrix
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace FrobeniusEigenvalueNonzero
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mul_comm_eq_smul_one_of_nonZeroDivisor {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι R) (u : R)
    (hu : u ∈ nonZeroDivisors R) (h : P * Q = u • 1) : Q * P = u • 1 := by
  have hd : P.det * Q.det = u ^ Fintype.card ι := by
    rw [← Matrix.det_mul, h, Matrix.det_smul, Matrix.det_one, mul_one]
  have hQ : Q.det ∈ nonZeroDivisors R := by
    have := pow_mem hu (Fintype.card ι)
    rw [← hd] at this
    exact (mul_mem_nonZeroDivisors.1 this).2
  have e1 : (Q * P - u • 1) * Q = 0 := by
    rw [sub_mul, Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have e2 : (Q * P - u • 1) * (Q * Q.adjugate) = 0 := by rw [← Matrix.mul_assoc, e1, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at e2
  have e3 : Q * P - u • 1 = 0 := by
    ext a b
    have := congrFun (congrFun e2 a) b
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
    exact (mem_nonZeroDivisors_iff.1 hQ).1 _ this
  exact sub_eq_zero.1 e3

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem alpha_ne (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (j : ZMod F) (l : Fin m) : α j l ≠ 0 := by
  intro h0
  obtain ⟨ho, hid, hs⟩ := UnipotentCompoundMatrix.eps_o hG
  have h1 : (δ.A0.val * δ.A0⁻¹.val) l l = 1 := by rw [← Units.val_mul, mul_inv_cancel]; simp
  rw [UnipotentCompoundMatrix.a0_diag hG, Matrix.diagonal_mul] at h1
  have h2 : rB p _ (ε j) * UnipotentCompoundMatrix.dA ε α l = 0 := by
    unfold UnipotentCompoundMatrix.dA
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [h0, map_zero, mul_zero, mul_zero]
    · intro j' _ hj'; rw [← mul_assoc, ho j j' (Ne.symm hj'), zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h3 : rB p _ (ε j) = 0 := by
    rw [← mul_one (rB p _ (ε j)), ← h1, ← mul_assoc, h2, zero_mul]
  have h4 : ε j = 0 := PadicHodge.completedAinf_to_bmaxPlus_injective (PadicHodge.integers_isCoefficientRing E) (by rw [h3, map_zero])
  have := hG.eps.ne j 1 (by rw [h4, zero_mul])
  exact one_ne_zero this

end dat

end
end FrobeniusEigenvalueNonzero
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace WedgeDeRhamWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

def phD (δ : Γ p) : OE E →+* BdRPlus p :=
  (G.fD p).comp (((δ⁻¹ : Γ p) : Qp p ≃ₐ[ℚ_[p]] Qp p).toRingEquiv.toRingHom.comp (OE E).val.toRingHom)

theorem phD_apply (δ : Γ p) (x : OE E) : phD δ x = G.fD p (δ⁻¹ ((x : OE E) : Qp p)) := rfl

theorem extendScalars_map_embedding {m : ℕ} (ρ : Γ p → GL (Fin m) (OE E)) (δ g : Γ p) :
    (toL ρ g).val.map (fun x => G.fD p (δ⁻¹ x)) = (ρ g).val.map (phD δ) := by
  ext a b; rfl

theorem smul_mul_smul_mul_smul {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (a b d : R) (X Y Z : Matrix ι ι R) :
    (a • X) * (b • Y) * (d • Z) = (a * b * d) • (X * Y * Z) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1; ring

theorem zpow_sum_eq_prod {G' κ : Type} [CommGroup G'] (x : G') (w : κ → ℤ) (s : Finset κ) :
    x ^ (∑ l ∈ s, w l) = ∏ l ∈ s, x ^ w l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

theorem bdRPlusEigenbasis_wedge_twist {m : ℕ} (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ) (δ : Γ p) (w : Fin m → ℤ) (e : ℤ)
    (i : ℕ) (hρ : PhiModuleTheory.T.DBs (toL ρ) δ w) (hη : PhiModuleTheory.T.DBs (chL η) δ ![e]) :
    HasBdRPlusEigenbasis (twistedExteriorPower₂ i (fun h => (ρ h).val) η) δ (fun s => ∑ l ∈ s.1, w l - e) := by
  obtain ⟨U₁, M₁, o₁, e₁⟩ := hρ
  obtain ⟨U₂, M₂, o₂, e₂⟩ := CharacterGroupOperations.deRhamBasis_char_inv η δ e hη
  set c : BdRPlus p := M₂.val 0 0
  have hc : c * M₂⁻¹.val 0 0 = 1 := by
    rw [← CharacterGroupOperations.m1_mul, ← Units.val_mul, mul_inv_cancel]; rfl
  have hM : (c • cmp i M₁.val) * (M₂⁻¹.val 0 0 • cmp i M₁⁻¹.val) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← compound_laws.mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, compound_laws.one, hc, one_smul]
  refine ⟨U₁ ⊓ U₂, ⟨_, _, hM, mul_eq_one_comm.1 hM⟩, o₁.inter o₂, fun g hg => ?_⟩
  have a₁ := e₁ g hg.1
  have a₂ := congrFun (congrFun (e₂ g hg.2) 0) 0
  rw [CharacterGroupOperations.deRhamBasis_char_entry] at a₂
  rw [extendScalars_map_embedding] at a₁
  have hw : (twistedExteriorPower₂ i (fun h => (ρ h).val) η g).map (fun x : OE E => G.fD p (δ⁻¹ ((x : OE E) : Qp p))) =
      phD δ (((η g)⁻¹ : (OE E)ˣ) : OE E) • cmp i ((ρ g).val.map (phD δ)) := by
    unfold twistedExteriorPower₂; rw [compound_laws.map _ _ (phD δ)]; ext a b; simp [phD_apply]
  have hs : (c • cmp i M₁.val).map (σDp g) = σDp g c • cmp i (M₁.val.map (σDp g)) := by
    rw [compound_laws.map _ _ (σDp g)]; ext a b; simp
  have hd : (Matrix.diagonal fun s : Sub m i => G.fD p ((epsL g ^ (∑ l ∈ s.1, w l - e) : (Qp p)ˣ) : Qp p)) =
      G.fD p ((epsL g ^ (-e) : (Qp p)ˣ) : Qp p) •
        cmp i (Matrix.diagonal fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) := by
    rw [compound_laws.diag, ← Matrix.diagonal_smul]
    congr 1; funext s
    rw [Pi.smul_apply, smul_eq_mul]
    rw [sub_eq_add_neg, zpow_add, zpow_sum_eq_prod, Units.val_mul, map_mul, Units.coe_prod, map_prod, mul_comm]
  show _ = c • cmp i M₁.val
  rw [hw, hs, hd, smul_mul_smul_mul_smul, ← compound_laws.mul, ← compound_laws.mul, a₁]
  congr 1

end
end WedgeDeRhamWeights
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace WedgePeriodExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem t_pow_mem_nonZeroDivisors₃ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (k : ℕ) : tB p (OE E) ^ k ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E)) :=
  pow_mem (PadicHodge.max (OE E) (PadicHodge.integers_isCoefficientRing E)).t_nzd k

theorem periodRing_one_ne_zero {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {F : ℕ} [NeZero F] {ε : ZMod F → AinfWithCoefficients p (OE E)}
    (h : SemistableCompatibility.Eps E F ε) : (1 : BmaxPlusWithCoefficients p (OE E)) ≠ 0 := by
  intro h1
  have h2 : (1 : AinfWithCoefficients p (OE E)) = 0 := PadicHodge.completedAinf_to_bmaxPlus_injective (PadicHodge.integers_isCoefficientRing E) (by rw [map_one, map_zero, h1])
  have h3 : ε 0 * aR p _ (1 : OE E) = 0 := by rw [← mul_one (ε 0 * _), h2, mul_zero]
  exact one_ne_zero (h.ne 0 1 h3)

def cI {E : PadicCoeffField p} {m F : ℕ} [NeZero F] (α : ZMod F → Fin m → OE E) (i : ℕ) : OE E :=
  ∏ l : Fin m, if l.val < i then ∏ j, α j l else 1

theorem initialProduct_eq_prod_prod {E : PadicCoeffField p} {m F : ℕ} [NeZero F] (α : ZMod F → Fin m → OE E) (i : ℕ) (hi : i ≤ m) :
    cI α i = ∏ j, ∏ l ∈ (SemistableCompatibility.initialSegmentSubset m i hi).1, α j l := by
  rw [Finset.prod_comm, cI, ← Finset.prod_filter]
  congr 1
  ext l; simp [UnipotentCompoundMatrix.mem_initialSegmentSubset]

theorem wedgeVector_ne_zero {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
    (δ : Dat lam (inc (le_refl E))) (i : ℕ) (hi : i ≤ m) (hnt : (1 : BmaxPlusWithCoefficients p (OE E)) ≠ 0) :
    UnipotentCompoundMatrix.om δ i hi ≠ 0 := by
  intro h0
  have hqp := FrobeniusEigenvalueNonzero.mul_comm_eq_smul_one_of_nonZeroDivisor _ _ _ (t_pow_mem_nonZeroDivisors₃ E δ.c) δ.PQ
  have e := congrArg (cmp i) hqp
  rw [compound_laws.mul, compound_laws.smul, compound_laws.one] at e
  have e2 := congrFun (congrFun e (SemistableCompatibility.initialSegmentSubset m i hi)) (SemistableCompatibility.initialSegmentSubset m i hi)
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e2
  have e3 : ∑ u, cmp i δ.Q (SemistableCompatibility.initialSegmentSubset m i hi) u * cmp i δ.P u (SemistableCompatibility.initialSegmentSubset m i hi) = 0 :=
    Finset.sum_eq_zero fun u _ => by
      rw [show cmp i δ.P u (SemistableCompatibility.initialSegmentSubset m i hi) = UnipotentCompoundMatrix.om δ i hi u from rfl, h0, Pi.zero_apply, mul_zero]
  rw [e3, ← pow_mul] at e2
  have := (mem_nonZeroDivisors_iff.1 (t_pow_mem_nonZeroDivisors₃ E (δ.c * i))).1 1 (by rw [mul_one]; exact e2.symm)
  exact hnt this

theorem wedge_map_coefficient {E : PadicCoeffField p} {m : ℕ} (i : ℕ) (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ) (h : Γ p) :
    (twistedExteriorPower₂ i (fun h => (ρ h).val) η h).map (BreuilKisin.aB (p := p) _) =
      BreuilKisin.aB (p := p) _ (((η h)⁻¹ : (OE E)ˣ) : OE E) • cmp i ((ρ h).val.map (BreuilKisin.aB (p := p) _)) := by
  unfold twistedExteriorPower₂; rw [compound_laws.map _ _ (BreuilKisin.aB _)]; ext a b; simp

theorem invariant_wedgeVector_mul {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {H : Subgroup (Γ p)} (i : ℕ)
    (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ) (om : Sub m i → BmaxPlusWithCoefficients p (OE E)) (z : BmaxPlusWithCoefficients p (OE E)) (n : ℕ)
    (hom : ∀ h ∈ H, cmp i ((ρ h).val.map (BreuilKisin.aB _)) *ᵥ (fun s => BreuilKisin.gB _ h (om s)) = om)
    (hz : IsTwistedInvariantPeriod p H η⁻¹ n z) :
    IsTwistedInvariant H (twistedExteriorPower₂ i (fun h => (ρ h).val) η) n (fun s => om s * z) := by
  intro h hh
  rw [wedge_map_coefficient]
  have e1 : (fun s => BreuilKisin.gB _ h (om s * z)) = BreuilKisin.gB _ h z • fun s => BreuilKisin.gB _ h (om s) := by
    funext s; rw [map_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e1, Matrix.mulVec_smul]
  simp only [Matrix.smul_mulVec]
  rw [hom h hh, smul_smul]
  have e2 := hz h hh
  rw [Pi.inv_apply] at e2
  rw [mul_comm, e2]
  funext s; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem cI_ne {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
    {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
    {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
    {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i} (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (i : ℕ) : cI α i ≠ 0 := by
  unfold cI
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  split_ifs
  · exact Finset.prod_ne_zero_iff.2 fun j _ => FrobeniusEigenvalueNonzero.alpha_ne hG j l
  · exact one_ne_zero

theorem per_ex (hPE : PerChrE p) (hO : InvariantGivesPeriod p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m g G : ℕ}
    {H : Subgroup (Γ p)} {lam : Sg E → Fin m → ℕ} {δ : Dat lam (inc (le_refl E))}
    {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
    {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
    {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i} {ρ₀ : Γ p → GL (Fin m) (OE E)} {η : Γ p → (OE E)ˣ}
    {ew : Γ p → ℤ} {k : Sg E → ℕ}
    (hB : Big H E) (hH : IsOpen (H : Set (Γ p))) (hR : RDx H F) (hεH : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j)
    (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (hN : SemistableCompatibility.GalN δ N H ρ₀) (hrp : Rp H (fun h => (ρ₀ h).val))
    (hw : ∀ d, PhiModuleTheory.T.DBs (toL ρ₀) d (fun l => ((l.val * G : ℕ) : ℤ))) (i : ℕ) (hi : i ≤ m)
    (hη : CharacterGroupOperations.IsCrystallineCharacter₂ H F η ((cI α i : OE E) : Qp p) ew)
    (hk : ∀ d σ, Cmp d σ → (k σ : ℤ) = g + (G * (i * (i - 1) / 2) : ℕ) - ew d)
    (hew : ∀ d, ew d ≤ g + (G * (i * (i - 1) / 2) : ℕ)) :
    HasPer H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η) (AlgHom.id ℤ_[p] (OE E)) g k := by
  set g' := g + G * (i * (i - 1) / 2) with hg'
  set b : ZMod F → OE E := fun j => ∏ l ∈ (SemistableCompatibility.initialSegmentSubset m i hi).1, α j l with hb
  have hb0 : ∀ j, b j ≠ 0 := fun j => Finset.prod_ne_zero_iff.2 fun l _ => FrobeniusEigenvalueNonzero.alpha_ne hG j l
  have hη' := CharacterGroupOperations.isCrystallineCharacter_inv hη
  have hβ : ((cI α i : OE E) : Qp p)⁻¹ * ∏ j, ((b j : OE E) : Qp p) = 1 := by
    have e : ∏ j, ((b j : OE E) : Qp p) = ((cI α i : OE E) : Qp p) := by
      rw [initialProduct_eq_prod_prod α i hi, hb]; push_cast; rfl
    rw [e, inv_mul_cancel₀]
    exact fun h => cI_ne hG i (Subtype.ext h)
  obtain ⟨-, hnz, hline⟩ := hPE E H F g' ε b η⁻¹ ((cI α i : OE E) : Qp p)⁻¹ (-ew) hB hH hR hG.eps hεH hb0
    hη'.1 hη'.2.1 hη'.2.2
  obtain ⟨-, -, hex⟩ := hline hβ
  obtain ⟨z, hz0, hzI, hzφ⟩ := hex fun d => by
    have := hew d; rw [Pi.neg_apply]; push_cast at this ⊢; linarith
  refine hO E (Sub m i) H (twistedExteriorPower₂ i (fun h => (ρ₀ h).val) η) g g' k
    (fun d s => ∑ l ∈ s.1, ((l.val * G : ℕ) : ℤ) - ew d) (fun s => UnipotentCompoundMatrix.om δ i hi s * z) hB
    (WedgeTwistCrystalline.isContinuousRep_wedgeTwist_of_crystalline i ρ₀ η hrp hη.1) (fun d => WedgeDeRhamWeights.bdRPlusEigenbasis_wedge_twist ρ₀ η d _ (ew d) i (hw d) (hη.2.2 d)) ?_ ?_
    (Nat.le_add_right _ _) ?_ (invariant_wedgeVector_mul i ρ₀ η _ z g' (fun h hh => UnipotentCompoundMatrix.compound_mulVec_wedgeVector_invariant hG hN i hi h hh) hzI) ?_
  · intro d s; have h1 := LinearWeightUniqueness.sub_sum s G; have h2 := hew d; push_cast at h1 h2 ⊢; linarith
  · intro d σ s hd; rw [hk d σ hd]; have h1 := LinearWeightUniqueness.sub_sum s G; push_cast at h1 ⊢; linarith
  · intro h0
    apply wedgeVector_ne_zero δ i hi (periodRing_one_ne_zero hG.eps)
    funext s
    exact (mem_nonZeroDivisors_iff.1 (hnz z hz0 hzI hzφ)).2 _ (congrFun h0 s)
  · intro s
    show BreuilKisin.fB _ (UnipotentCompoundMatrix.om δ i hi s * z) = _
    rw [map_mul, congrFun (UnipotentCompoundMatrix.fB_om_eq_mul_sum hG i hi) s, mul_assoc, hzφ, mul_left_comm]

end
end WedgePeriodExistence
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace InvariantColumnVector
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gSp_mulVec_eq_pow_add_smul {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (cP cQ : Matrix ι ι (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) (c' d : ℕ)
    (h : cP * cQ = SemistableCompatibility.tSp p (OE E) ^ c' • (1 : Matrix ι ι _)) (V : Matrix ι ι (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) (g : Γ p)
    (hP : V * cP.map (SemistableCompatibility.galoisActionPolynomial _ g) = cP) (v : ι → SemistableCompatibility.SemistablePeriodRing₂ p (OE E))
    (hv : V *ᵥ (fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s)) = (C (W.zB p (OE E) (chi g)) ^ d) • v) :
    (fun s => SemistableCompatibility.galoisActionPolynomial _ g ((cQ *ᵥ v) s)) = (C (W.zB p (OE E) (chi g)) ^ (c' + d)) • (cQ *ᵥ v) := by
  have ht : SemistableCompatibility.tSp p (OE E) ^ c' ∈ nonZeroDivisors (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) := SemistableCompatibility.AdmissibleWeightRange.t_pow_mem_nonZeroDivisors c'
  have hqp := FrobeniusEigenvalueNonzero.mul_comm_eq_smul_one_of_nonZeroDivisor _ _ _ ht h
  have e1 : cP *ᵥ (fun s => SemistableCompatibility.galoisActionPolynomial _ g ((cQ *ᵥ v) s)) =
      (C (W.zB p (OE E) (chi g)) ^ (c' + d) * SemistableCompatibility.tSp p (OE E) ^ c') • v := by
    have a1 : (fun s => SemistableCompatibility.galoisActionPolynomial _ g ((cQ *ᵥ v) s)) = cQ.map (SemistableCompatibility.galoisActionPolynomial _ g) *ᵥ fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s) := by
      funext s; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    have a2 : cP.map (SemistableCompatibility.galoisActionPolynomial _ g) * cQ.map (SemistableCompatibility.galoisActionPolynomial _ g) =
        (C (W.zB p (OE E) (chi g)) ^ c' * SemistableCompatibility.tSp p (OE E) ^ c') • (1 : Matrix ι ι _) := by
      rw [← Matrix.map_mul, h]; ext a b
      by_cases hab : a = b
      · subst hab; simp [SemistableCompatibility.AdmissibleWeightRange.galoisActionPolynomial_t_pow]
      · simp [hab]
    rw [a1, ← hP, Matrix.mulVec_mulVec, Matrix.mul_assoc, a2, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mulVec, hv, smul_smul, pow_add]
    ring_nf
  have e2 : cP *ᵥ ((C (W.zB p (OE E) (chi g)) ^ (c' + d)) • (cQ *ᵥ v)) =
      (C (W.zB p (OE E) (chi g)) ^ (c' + d) * SemistableCompatibility.tSp p (OE E) ^ c') • v := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  have e3 : cQ *ᵥ (cP *ᵥ ((fun s => SemistableCompatibility.galoisActionPolynomial _ g ((cQ *ᵥ v) s)) - (C (W.zB p (OE E) (chi g)) ^ (c' + d)) • (cQ *ᵥ v))) = 0 := by
    rw [Matrix.mulVec_sub, e1, e2, sub_self, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, hqp, Matrix.smul_mulVec, Matrix.one_mulVec] at e3
  funext s
  have e4 := congrFun e3 s
  rw [Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.zero_apply] at e4
  have := (mem_nonZeroDivisors_iff.1 ht).1 _ e4
  rw [sub_eq_zero] at this
  rw [this, Pi.smul_apply, smul_eq_mul]

theorem mulVec_column_eq_t_pow_mul (hI : SemistableCompatibility.T.PeriodInvariants₂ p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K) (cP cQ : Matrix ι ι (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) (c' d : ℕ)
    (h : cP * cQ = SemistableCompatibility.tSp p (OE E) ^ c' • (1 : Matrix ι ι _)) (V : Γ p → Matrix ι ι (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)))
    (hP : ∀ g ∈ K.fixingSubgroup, V g * cP.map (SemistableCompatibility.galoisActionPolynomial _ g) = cP) (v : ι → SemistableCompatibility.SemistablePeriodRing₂ p (OE E))
    (hv : ∀ g ∈ K.fixingSubgroup, V g *ᵥ (fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s)) = (C (W.zB p (OE E) (chi g)) ^ d) • v) :
    ∀ s, ∃ b ∈ K0 (OE E) K, (cQ *ᵥ v) s = C (tB p (OE E) ^ (c' + d) * b) := by
  have ff : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  intro s
  refine hI.inv (OE E) K (c' + d) _ ff hK fun g hg => ?_
  exact congrFun (gSp_mulVec_eq_pow_add_smul cP cQ c' d h (V g) g (hP g hg) v (hv g hg)) s

end
end InvariantColumnVector
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge Polynomial

namespace PeriodModule
namespace DualNumberEvaluation₂
noncomputable section

def evD (R : Type) [CommRing R] : R[X] →+* DualNumber R :=
  eval₂RingHom (TrivSqZeroExt.inlHom R R) DualNumber.eps

theorem dualEval_C {R : Type} [CommRing R] (a : R) : evD R (C a) = TrivSqZeroExt.inl a := by
  simp [evD]

theorem dualEval_X {R : Type} [CommRing R] : evD R X = DualNumber.eps := by
  simp [evD]

theorem dualEval_apply {R : Type} [CommRing R] (f : R[X]) :
    evD R f = TrivSqZeroExt.inl (f.coeff 0) + TrivSqZeroExt.inr (f.coeff 1) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, hf, hg, coeff_add, coeff_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]; ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, dualEval_C, dualEval_X, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    rcases n with _ | _ | n
    · simp
    · rw [pow_one, if_neg (by omega), if_pos rfl, TrivSqZeroExt.inl_zero, zero_add, DualNumber.eps,
        TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
    · rw [pow_succ, pow_succ, mul_assoc (DualNumber.eps ^ n), DualNumber.eps_mul_eps, mul_zero, mul_zero,
        if_neg (by omega), if_neg (by omega), TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero, add_zero]

theorem dualEval_snd {R : Type} [CommRing R] (f : R[X]) : (evD R f).snd = f.coeff 1 := by
  rw [dualEval_apply]; simp

theorem dualEval_fst {R : Type} [CommRing R] (f : R[X]) : (evD R f).fst = f.coeff 0 := by
  rw [dualEval_apply]; simp

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem nexp_eps_smul_eq_one_add {p : ℕ} [Fact p.Prime] (hE : SemistableCompatibility.T.NilpotentExpLaws p) {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    SemistableCompatibility.nilpotentExp ((DualNumber.eps : DualNumber R) • M.map (TrivSqZeroExt.inlHom R R)) =
      1 + (DualNumber.eps : DualNumber R) • M.map (TrivSqZeroExt.inlHom R R) := by
  have h2 : ((DualNumber.eps : DualNumber R) • M.map (TrivSqZeroExt.inlHom R R)) ^ 2 = 0 := by
    rw [_root_.smul_pow, pow_two (DualNumber.eps : DualNumber R), DualNumber.eps_mul_eps, zero_smul]
  rw [hE.sum _ n 2 _ h2, Finset.sum_range_succ, Finset.sum_range_one]
  simp

theorem cmpDer_eq {R : Type} [CommRing R] {m : ℕ} (i : ℕ) (M : Matrix (Fin m) (Fin m) R) :
    SemistableCompatibility.cmpDer i M = (cmp i (1 + (DualNumber.eps : DualNumber R) • M.map (TrivSqZeroExt.inlHom R R))).map
      fun x : DualNumber R => x.snd := by
  have e : ((1 : Matrix (Fin m) (Fin m) R[X]) + (X : R[X]) • M.map C).map (evD R) =
      1 + (DualNumber.eps : DualNumber R) • M.map (TrivSqZeroExt.inlHom R R) := by
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
    congr 1
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, dualEval_X, dualEval_C]
    rfl
  rw [← e, compound_laws.map _ _ (evD R)]
  unfold SemistableCompatibility.cmpDer
  ext a b
  simp only [Matrix.map_apply, dualEval_snd]
  rfl

theorem snd_mulVec {R ι : Type} [CommRing R] [Fintype ι] (M : Matrix ι ι (DualNumber R)) (v : ι → R) (s : ι) :
    ((M *ᵥ fun t => TrivSqZeroExt.inlHom R R (v t)) s).snd = (M.map (fun x : DualNumber R => x.snd) *ᵥ v) s := by
  simp [Matrix.mulVec, dotProduct, TrivSqZeroExt.snd_sum, mul_comm]

theorem fst_mulVec {R ι : Type} [CommRing R] [Fintype ι] (M : Matrix ι ι (DualNumber R)) (v : ι → R) (s : ι) :
    ((M *ᵥ fun t => TrivSqZeroExt.inlHom R R (v t)) s).fst = (M.map (TrivSqZeroExt.fstHom R R R) *ᵥ v) s := by
  simp [Matrix.mulVec, dotProduct, TrivSqZeroExt.fst_sum]

end
end DualNumberEvaluation₂
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace CompoundDualStructure
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {H : Subgroup (Γ p)}
  {ρ₀ : Γ p → GL (Fin m) (OE E)}

omit [FiniteDimensional ℚ_[p] E] in
theorem fS (hE : SemistableCompatibility.T.NilpotentExpLaws p) (i : ℕ) : IsUnit ((i.factorial : ℕ) : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) := by
  simpa using (hE.facB (OE E) i).1.map (C : BmaxPlusWithCoefficients p (OE E) →+* SemistableCompatibility.SemistablePeriodRing₂ p (OE E))

def pT (δ : Dat lam (inc (le_refl E))) (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) :
    Matrix (Fin m) (Fin m) (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) := δ.P.map C * SemistableCompatibility.nilpotentExp (-((X : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) • N.map C))

def qT (δ : Dat lam (inc (le_refl E))) (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) :
    Matrix (Fin m) (Fin m) (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) := SemistableCompatibility.nilpotentExp ((X : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) • N.map C) * δ.Q.map C

theorem periodMatrixMul_T (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hn : IsNilpotent N) :
    pT δ N * qT δ N = SemistableCompatibility.tSp p (OE E) ^ δ.c • (1 : Matrix (Fin m) (Fin m) _) := by
  have nS : IsNilpotent (N.map (C : BmaxPlusWithCoefficients p (OE E) →+* SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) := hn.map C.mapMatrix
  unfold pT qT
  rw [mul_assoc, ← mul_assoc (SemistableCompatibility.nilpotentExp _), ← neg_smul, SemistableCompatibility.HodgeTateWeightsRealisation.nilpotentExp_neg_smul_mul_smul hE (fS hE) nS, one_mul,
    ← Matrix.map_mul, δ.PQ, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _), map_pow]

omit [FiniteDimensional ℚ_[p] E] in
theorem map_C_mulVec_C {ι : Type} [Fintype ι] (M : Matrix ι ι (BmaxPlusWithCoefficients p (OE E))) (w : ι → BmaxPlusWithCoefficients p (OE E)) :
    M.map (C : BmaxPlusWithCoefficients p (OE E) →+* SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) *ᵥ (fun s => C (w s)) = fun s => C ((M *ᵥ w) s) := by
  funext s; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

omit [FiniteDimensional ℚ_[p] E] in
theorem compound_map_dualEval (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hn : IsNilpotent N) (i : ℕ) :
    (cmp i (SemistableCompatibility.nilpotentExp ((X : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) • N.map C))).map (DualNumberEvaluation₂.evD (BmaxPlusWithCoefficients p (OE E))) =
      cmp i (1 + (DualNumber.eps : DualNumber (BmaxPlusWithCoefficients p (OE E))) • N.map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E)))) := by
  have nS : IsNilpotent (N.map (C : BmaxPlusWithCoefficients p (OE E) →+* SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) := hn.map C.mapMatrix
  have e : N.map (⇑(DualNumberEvaluation₂.evD (BmaxPlusWithCoefficients p (OE E))) ∘ ⇑(C : BmaxPlusWithCoefficients p (OE E) →+* SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) =
      N.map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))) := by
    refine Matrix.ext fun a b => ?_; simp [DualNumberEvaluation₂.dualEval_C]
  rw [← compound_laws.map, SemistableCompatibility.HodgeTateWeightsRealisation.nilpotentExp_smul_map hE _ (fS hE) nS, DualNumberEvaluation₂.dualEval_X, Matrix.map_map, e, DualNumberEvaluation₂.nexp_eps_smul_eq_one_add hE]

theorem struct1 (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p) (hN : SemistableCompatibility.GalN δ N H ρ₀) (i : ℕ)
    (x : Sub m i → BmaxPlusWithCoefficients p (OE E)) (u : BmaxPlusWithCoefficients p (OE E)) (hu : u ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E))) (d : ℕ)
    (hxu : ∀ h ∈ H, cmp i ((ρ₀ h).val.map (BreuilKisin.aB _)) *ᵥ (fun s => BreuilKisin.gB _ h (x s * u)) =
      W.zB p (OE E) (chi h) ^ d • (fun s => x s * u)) :
    SemistableCompatibility.cmpDer i N *ᵥ (cmp i δ.Q *ᵥ x) = 0 ∧ ∀ h ∈ H, ∀ s, BreuilKisin.gB _ h ((cmp i δ.Q *ᵥ x) s * u) =
      W.zB p (OE E) (chi h) ^ (δ.c * i + d) * ((cmp i δ.Q *ᵥ x) s * u) := by
  obtain ⟨K, hK, hKH⟩ := SemistableCompatibility.RootsOfUnityResidueClasses.open_fix hN.op
  set cP := cmp i (pT δ N) with hcP
  set cQ := cmp i (qT δ N) with hcQ
  have hPQ : cP * cQ = SemistableCompatibility.tSp p (OE E) ^ (δ.c * i) • (1 : Matrix (Sub m i) (Sub m i) _) := by
    rw [hcP, hcQ, ← compound_laws.mul, periodMatrixMul_T hE hN.mon.nil, compound_laws.smul, compound_laws.one, ← pow_mul]
  have hInv := hI.ofN (OE E) H m m ρ₀ δ.P N hN.mon.nil hN.fixN hN.inv
  set V : Γ p → Matrix (Sub m i) (Sub m i) (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) :=
    fun g => (cmp i ((ρ₀ g).val.map (BreuilKisin.aB _))).map C with hV
  have hP : ∀ g ∈ H, V g * cP.map (SemistableCompatibility.galoisActionPolynomial _ g) = cP := fun g hg => by
    have e := congrArg (cmp i) (hInv g hg)
    rw [compound_laws.mul, compound_laws.map _ _ (SemistableCompatibility.galoisActionPolynomial _ g)] at e
    show (cmp i ((ρ₀ g).val.map (BreuilKisin.aB _))).map C * (cmp i (pT δ N)).map (SemistableCompatibility.galoisActionPolynomial _ g) = cmp i (pT δ N)
    rw [← compound_laws.map _ _ C, Matrix.map_map]
    exact e
  set v : Sub m i → SemistableCompatibility.SemistablePeriodRing₂ p (OE E) := fun s => C (x s * u) with hv'
  have hv : ∀ g ∈ H, V g *ᵥ (fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s)) = (C (W.zB p (OE E) (chi g)) ^ d) • v := fun g hg => by
    have e1 : (fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s)) = fun s => C (BreuilKisin.gB _ g (x s * u)) := by
      funext s; simp [hv', SemistableCompatibility.galoisActionPolynomial]
    rw [e1, map_C_mulVec_C, hxu g hg]
    funext s; simp [hv', map_mul, map_pow]
  have hw := InvariantColumnVector.mulVec_column_eq_t_pow_mul hI hK cP cQ (δ.c * i) d hPQ V (fun g hg => hP g (hKH hg)) v (fun g hg => hv g (hKH hg))
  have hgw := fun g hg => InvariantColumnVector.gSp_mulVec_eq_pow_add_smul cP cQ (δ.c * i) d hPQ (V g) g (hP g hg) v (hv g hg)
  have hQd : cQ = cmp i (SemistableCompatibility.nilpotentExp ((X : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) • N.map C)) * (cmp i δ.Q).map C := by
    rw [hcQ, qT, compound_laws.mul, compound_laws.map _ _ C]
  set yu := cmp i δ.Q *ᵥ (fun s => x s * u) with hyu
  have hwv : cQ *ᵥ v = cmp i (SemistableCompatibility.nilpotentExp ((X : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) • N.map C)) *ᵥ (fun s => C (yu s)) := by
    rw [hQd, ← Matrix.mulVec_mulVec, hv', map_C_mulVec_C]
  set M1 := cmp i (1 + (DualNumber.eps : DualNumber (BmaxPlusWithCoefficients p (OE E))) • N.map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E)))) with hM1
  have hev : ∀ s, DualNumberEvaluation₂.evD _ ((cQ *ᵥ v) s) = (M1 *ᵥ (fun t => TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E)) (yu t))) s := by
    intro s
    rw [hwv, RingHom.map_mulVec, compound_map_dualEval hE hN.mon.nil]
    congr 1; funext t; simp [DualNumberEvaluation₂.dualEval_C]
  have hfst : M1.map (TrivSqZeroExt.fstHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))) = 1 := by
    rw [hM1]
    change (cmp i _).map (TrivSqZeroExt.fstHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))).toRingHom = 1
    rw [← compound_laws.map]
    have : (1 + (DualNumber.eps : DualNumber (BmaxPlusWithCoefficients p (OE E))) • N.map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E)))).map
        (TrivSqZeroExt.fstHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))).toRingHom = 1 := by
      refine Matrix.ext fun a b => ?_
      have e0 : ∀ y : DualNumber (BmaxPlusWithCoefficients p (OE E)),
          (TrivSqZeroExt.fstHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))).toRingHom y = y.fst := fun y => rfl
      rw [Matrix.map_apply, e0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul, add_zero, Matrix.one_apply, Matrix.one_apply]
      split_ifs
      · exact TrivSqZeroExt.fst_one
      · exact TrivSqZeroExt.fst_zero
    rw [this, compound_laws.one]
  have hconst : ∀ s, (cQ *ᵥ v) s = C (yu s) := by
    intro s
    obtain ⟨b, -, hb⟩ := hw s
    have e1 := congrArg (fun z => (DualNumberEvaluation₂.evD _ z).fst) hb
    simp only [DualNumberEvaluation₂.dualEval_C, TrivSqZeroExt.fst_inl] at e1
    rw [hev, DualNumberEvaluation₂.fst_mulVec, hfst, Matrix.one_mulVec] at e1
    rw [hb, e1]
  have hder : SemistableCompatibility.cmpDer i N *ᵥ yu = 0 := by
    funext s
    have e1 := congrArg (fun z => (DualNumberEvaluation₂.evD _ z).snd) (hconst s)
    simp only [DualNumberEvaluation₂.dualEval_C, TrivSqZeroExt.snd_inl] at e1
    rw [hev, DualNumberEvaluation₂.snd_mulVec, ← DualNumberEvaluation₂.cmpDer_eq] at e1
    exact e1
  have hyu2 : yu = fun s => (cmp i δ.Q *ᵥ x) s * u := by
    rw [hyu]; funext s; simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  refine ⟨?_, fun h hh s => ?_⟩
  · funext s
    have e1 := congrFun hder s
    rw [hyu2] at e1
    have e2 : (SemistableCompatibility.cmpDer i N *ᵥ fun s => (cmp i δ.Q *ᵥ x) s * u) s = (SemistableCompatibility.cmpDer i N *ᵥ (cmp i δ.Q *ᵥ x)) s * u := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    rw [e2] at e1
    exact (mem_nonZeroDivisors_iff.1 hu).2 _ e1
  · have e1 := congrFun (hgw h hh) s
    rw [Pi.smul_apply, smul_eq_mul, hconst s] at e1
    simp only [SemistableCompatibility.galoisActionPolynomial, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply] at e1
    rw [← C_pow, ← C_mul] at e1
    have e2 := C_injective e1
    have e3 : yu s = (cmp i δ.Q *ᵥ x) s * u := by rw [hyu2]
    rw [← e3]; exact e2

end

end
end CompoundDualStructure
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace TwistedInvariantColumn
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gSp_mulVec_eq_pow_add_sub_smul {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (cP cQ : Matrix ι ι (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) (c' d a : ℕ) (had : a ≤ c' + d)
    (h : cP * cQ = SemistableCompatibility.tSp p (OE E) ^ c' • (1 : Matrix ι ι _)) (V : Matrix ι ι (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) (g : Γ p)
    (hP : V * cP.map (SemistableCompatibility.galoisActionPolynomial _ g) = (C (W.zB p (OE E) (chi g)) ^ a) • cP) (v : ι → SemistableCompatibility.SemistablePeriodRing₂ p (OE E))
    (hv : V *ᵥ (fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s)) = (C (W.zB p (OE E) (chi g)) ^ d) • v) :
    (fun s => SemistableCompatibility.galoisActionPolynomial _ g ((cQ *ᵥ v) s)) = (C (W.zB p (OE E) (chi g)) ^ (c' + d - a)) • (cQ *ᵥ v) := by
  have ht : SemistableCompatibility.tSp p (OE E) ^ c' ∈ nonZeroDivisors (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) := SemistableCompatibility.AdmissibleWeightRange.t_pow_mem_nonZeroDivisors c'
  have hqp := FrobeniusEigenvalueNonzero.mul_comm_eq_smul_one_of_nonZeroDivisor _ _ _ ht h
  set z := C (W.zB p (OE E) (chi g))
  have hz : IsUnit z := ((Units.isUnit (cyclotomicCharacter (Qp p) p g.toRingEquiv)).map (W.zB p (OE E))).map C
  have e1 : (z ^ a) • (cP *ᵥ (fun s => SemistableCompatibility.galoisActionPolynomial _ g ((cQ *ᵥ v) s))) = (z ^ (c' + d) * SemistableCompatibility.tSp p (OE E) ^ c') • v := by
    have a1 : (fun s => SemistableCompatibility.galoisActionPolynomial _ g ((cQ *ᵥ v) s)) = cQ.map (SemistableCompatibility.galoisActionPolynomial _ g) *ᵥ fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s) := by
      funext s; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    have a2 : cP.map (SemistableCompatibility.galoisActionPolynomial _ g) * cQ.map (SemistableCompatibility.galoisActionPolynomial _ g) = (z ^ c' * SemistableCompatibility.tSp p (OE E) ^ c') • (1 : Matrix ι ι _) := by
      rw [← Matrix.map_mul, h]; ext a b
      by_cases hab : a = b
      · subst hab; simp [z, SemistableCompatibility.AdmissibleWeightRange.galoisActionPolynomial_t_pow]
      · simp [hab]
    rw [← Matrix.smul_mulVec, ← hP, a1, Matrix.mulVec_mulVec, Matrix.mul_assoc, a2,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, hv, smul_smul, pow_add]
    ring_nf
  have e2 : (z ^ a) • (cP *ᵥ ((z ^ (c' + d - a)) • (cQ *ᵥ v))) = (z ^ (c' + d) * SemistableCompatibility.tSp p (OE E) ^ c') • v := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, smul_smul,
      ← pow_add, Nat.add_sub_cancel' had]
  set D := (fun s => SemistableCompatibility.galoisActionPolynomial _ g ((cQ *ᵥ v) s)) - (z ^ (c' + d - a)) • (cQ *ᵥ v) with hD
  have e3' : (z ^ a) • (cP *ᵥ D) = 0 := by rw [hD, Matrix.mulVec_sub, smul_sub, e1, e2, sub_self]
  have e3 : (z ^ a) • (cQ *ᵥ (cP *ᵥ D)) = 0 := by rw [← Matrix.mulVec_smul, e3', Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, hqp, Matrix.smul_mulVec, Matrix.one_mulVec] at e3
  funext s
  have e4 := congrFun e3 s
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at e4
  have e5 : SemistableCompatibility.tSp p (OE E) ^ c' * (SemistableCompatibility.galoisActionPolynomial _ g ((cQ *ᵥ v) s) - z ^ (c' + d - a) * (cQ *ᵥ v) s) = 0 :=
    (hz.pow a).mul_right_eq_zero.1 e4
  have := (mem_nonZeroDivisors_iff.1 ht).1 _ e5
  rw [sub_eq_zero] at this
  rw [this, Pi.smul_apply, smul_eq_mul]

theorem exists_column_eq_t_pow_mul (hI : SemistableCompatibility.T.PeriodInvariants₂ p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K) (cP cQ : Matrix ι ι (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) (c' d a : ℕ)
    (had : a ≤ c' + d)
    (h : cP * cQ = SemistableCompatibility.tSp p (OE E) ^ c' • (1 : Matrix ι ι _)) (V : Γ p → Matrix ι ι (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)))
    (hP : ∀ g ∈ K.fixingSubgroup, V g * cP.map (SemistableCompatibility.galoisActionPolynomial _ g) = (C (W.zB p (OE E) (chi g)) ^ a) • cP)
    (v : ι → SemistableCompatibility.SemistablePeriodRing₂ p (OE E))
    (hv : ∀ g ∈ K.fixingSubgroup, V g *ᵥ (fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s)) = (C (W.zB p (OE E) (chi g)) ^ d) • v) :
    ∀ s, ∃ b ∈ K0 (OE E) K, (cQ *ᵥ v) s = C (tB p (OE E) ^ (c' + d - a) * b) := by
  have ff : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  intro s
  refine hI.inv (OE E) K (c' + d - a) _ ff hK fun g hg => ?_
  exact congrFun (gSp_mulVec_eq_pow_add_sub_smul cP cQ c' d a had h (V g) g (hP g hg) v (hv g hg)) s

end
end TwistedInvariantColumn
end PeriodModule
end

import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.FirstOrderPoints
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.ComponentEigenvectors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.GaloisAction
section

open scoped Matrix Classical

namespace PhiModuleTheory.X.IndependenceBaseChange₂
open PadicHodge

theorem indep_map {K L X Y κ : Type} [Field K] [Field L] [Algebra K L] [Fintype κ]
    (v : κ → X → Y → K) (hv : LinearIndependent K v) :
    LinearIndependent L (fun k x y => algebraMap K L (v k x y)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc k
  let b := Module.Basis.ofVectorSpace K L
  have key : ∀ j i, b.repr (c i) j = 0 := by
    intro j
    apply hv (fun i => b.repr (c i) j)
    funext x y
    have h1 := congrFun (congrFun hc x) y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
    have h2 := congrArg (fun w => b.repr w j) h1
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_zero, Finsupp.zero_apply] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (c i), ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  apply b.repr.injective
  ext j
  simpa using key j k

variable {p : ℕ} [Fact p.Prime]

theorem isRt_bot_one_prime : PhiModuleTheory.I.IsRootOfPrimeExtension p (⊥ : PadicCoeffField p) 1 (p : OE (⊥ : PadicCoeffField p)) := by
  refine ⟨one_pos, pow_one _, ?_, IntermediateField.finrank_bot⟩
  symm
  rw [IntermediateField.adjoin_simple_eq_bot_iff]
  have : ((p : OE (⊥ : PadicCoeffField p)) : Qp p) = algebraMap ℚ_[p] (Qp p) (p : ℚ_[p]) := by simp
  rw [this]
  exact IntermediateField.algebraMap_mem _ _

theorem le_fixingSubgroup_bot (H : Subgroup (Γ p)) : H ≤ conjugatesFixer (⊥ : PadicCoeffField p) := by
  intro g _ σ a
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp a.2
  have ha : a = algebraMap ℚ_[p] (⊥ : PadicCoeffField p) r := Subtype.ext hr.symm
  rw [ha, AlgHom.commutes]
  exact g.commutes r

theorem coe_cyclotomicCoeff (E : PadicCoeffField p) (g : Γ p) :
    ((cyclotomicCharacterCoeffField E g : E) : Qp p) = algebraMap ℚ_[p] (Qp p) ((cyclotomicCharacter (Qp p) p g.toRingEquiv).val : ℤ_[p]) := rfl

theorem val_bot (E : PadicCoeffField p) (x : (⊥ : PadicCoeffField p)) :
    ((algebraMap ℚ_[p] E (IntermediateField.botEquiv ℚ_[p] (Qp p) x) : E) : Qp p) = (x : Qp p) := by
  obtain ⟨r, rfl⟩ := (IntermediateField.botEquiv ℚ_[p] (Qp p)).symm.surjective x
  rw [AlgEquiv.apply_symm_apply, IntermediateField.botEquiv_symm]
  rfl

theorem botEquiv_cyclotomicCoeff (g : Γ p) :
    IntermediateField.botEquiv ℚ_[p] (Qp p) (cyclotomicCharacterCoeffField (⊥ : PadicCoeffField p) g) =
      ((cyclotomicCharacter (Qp p) p g.toRingEquiv).val : ℤ_[p]) :=
  IntermediateField.botEquiv_def _

theorem twi_const_one_mulVec {F : PadicCoeffField p} (δ : Γ p → F) (a : Γ p) (w : Unit → F) :
    twistAux₂ δ (fun _ => (1 : Matrix Unit Unit F)) a *ᵥ w = δ a • w := by
  simp [twistAux₂, Matrix.smul_mulVec]

theorem finsum_bot (h : Nat.card (Sg (⊥ : PadicCoeffField p)) = 1) : ∑ᶠ _ : Sg (⊥ : PadicCoeffField p), (1 : ℕ) = 1 := by
  obtain ⟨h1, h2⟩ := Nat.card_eq_one_iff_unique.mp h
  letI : Unique (Sg (⊥ : PadicCoeffField p)) := { default := h2.some, uniq := fun _ => Subsingleton.elim _ _ }
  exact finsum_unique _

end PhiModuleTheory.X.IndependenceBaseChange₂
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
open PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace BaseFieldKummerSetting

theorem sett_bot_const_one {B : Type} [CommRing B] [Algebra (⊥ : PadicCoeffField p) B] (R : SemistablePeriodData (⊥ : PadicCoeffField p) B) (hB : PeriodDataBasicProperties R)
    (he : R.e = 1) (E : PadicCoeffField p) (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p)))
    (hsm : ∀ g ∈ H, ‖(cyclotomicCharacterCoeffField E g - 1 : E).1‖ ≤ ‖(p : Qp p)‖) :
    CocycleCountSetting R H (fun _ => (1 : Matrix Unit Unit (⊥ : PadicCoeffField p))) (fun _ => 1) R.t (cyclotomicCharacterCoeffField (⊥ : PadicCoeffField p)) := by
  have hc : ∀ g, ((cyclotomicCharacterCoeffField (⊥ : PadicCoeffField p) g - 1 : (⊥ : PadicCoeffField p)) : Qp p) = ((cyclotomicCharacterCoeffField E g - 1 : E) : Qp p) := by
    intro g
    rfl
  refine ⟨IndependenceBaseChange₂.le_fixingSubgroup_bot H, ⟨hH, rfl, fun a _ b _ => (mul_one 1).symm, ?_⟩, ?_, ⟨1, fun g _ => by simp⟩,
    ?_, hB.fst, ⟨fun g _ => hB.chi.eq g trivial, hB.chi.one, fun a _ b _ => hB.chi.mul a trivial b trivial, ?_⟩,
    fun g hg => (hc g).symm ▸ hsm g hg, fun g hg => (hc g).symm ▸ hsm g hg⟩
  · intro ε hε
    exact ⟨⊤, by simp, fun g _ _ i => by simp [hε.le]⟩
  · intro g _ i j
    simp
  · rw [IndependenceBaseChange₂.finsum_bot (hB.card.trans he)]
    exact one_pos
  · intro ε hε
    obtain ⟨U, hU, h⟩ := hB.chi.ct ε hε
    exact ⟨U, hU, fun g _ hg i => h g trivial hg i⟩

theorem rInv_one {F : PadicCoeffField p} (H : Subgroup (Γ p)) : rInv H (fun _ => (1 : Matrix Unit Unit F)) = ⊤ :=
  Submodule.eq_top_iff'.2 fun a _ _ => Matrix.one_mulVec a

end BaseFieldKummerSetting

variable (p) in
theorem kummerCocycleLowerBound_of (hp : PerEx p) (hl : CocycleLowerBound p) (hb : Bas p) : KummerCocycleLowerBound p := by
  intro E H hH hsm
  obtain ⟨_, R, _, hR, he, -⟩ := hp ⊥ 1 (p : OE (⊥ : PadicCoeffField p)) IndependenceBaseChange₂.isRt_bot_one_prime
  have hB : PeriodDataBasicProperties R := hb _ _ R hR
  obtain ⟨κ, _, y, hy, hY, hc⟩ := hl _ _ R hR Unit H _ _ _ _ (BaseFieldKummerSetting.sett_bot_const_one R hB he E H hH hsm)
  have hcard : Fintype.card κ = H.index + 2 := by
    rw [hc, he, BaseFieldKummerSetting.rInv_one]
    simp
    omega
  let eq := (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin (H.index + 2) → Γ p → Unit → ℚ_[p] :=
    fun k g u => IntermediateField.botEquiv ℚ_[p] (Qp p) (y (eq k) g u)
  have hv : LinearIndependent ℚ_[p] v := by
    let L := LinearEquiv.piCongrRight fun _ : Γ p => LinearEquiv.piCongrRight fun _ : Unit =>
      (IntermediateField.botEquiv ℚ_[p] (Qp p)).toLinearEquiv
    exact (hy.comp eq eq.injective).map' L.toLinearMap L.ker
  refine ⟨fun k g u => algebraMap ℚ_[p] E (v k g u), IndependenceBaseChange₂.indep_map v hv, fun k => ?_⟩
  obtain ⟨h0, hmul, hct⟩ := (hY (eq k)).1.1
  refine ⟨fun g hg => ?_, fun a ha b hb' => ?_, fun ε hε => ?_⟩
  · funext u
    simp [v, h0 g hg]
  · rw [IndependenceBaseChange₂.twi_const_one_mulVec]
    funext u
    cases u
    have := congrFun (hmul a ha b hb') ()
    rw [IndependenceBaseChange₂.twi_const_one_mulVec] at this
    simp only [v, this, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, IndependenceBaseChange₂.botEquiv_cyclotomicCoeff]
    rfl
  · obtain ⟨U, hU, h⟩ := hct ε hε
    refine ⟨U, hU, fun g hg hgU i => ?_⟩
    simp only [v, IndependenceBaseChange₂.val_bot]
    exact h g hg hgU i

end
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace ConstantPeriodAction
open PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

def constDeRhamTensor (E : PadicCoeffField p) : Qp p →+* DDr E :=
  (RingHom.pi fun _ : Sg E => G.fD p : Qp p →+* (Sg E → BdRPlus p))

theorem constDeRhamTensor_apply (a : Qp p) (σ : Sg E) : constDeRhamTensor E a σ = G.fD p a := rfl
theorem deRhamTensor_algebraMap_apply (c : E) (σ : Sg E) : algebraMap E (DDr E) c σ = G.fD p (σ c) := rfl
theorem permutedGalois_apply (g : Γ p) (x : DDr E) (σ : Sg E) :
    permutingGaloisAction E g x σ = σDp g (x (((g⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp σ)) := rfl
theorem deRhamTensor_add_apply (x y : DDr E) (σ : Sg E) : (x + y) σ = x σ + y σ := rfl
theorem deRhamTensor_mul_apply (x y : DDr E) (σ : Sg E) : (x * y) σ = x σ * y σ := rfl
theorem deRhamTensor_sum_apply {α : Type} (s : Finset α) (f : α → DDr E) (σ : Sg E) :
    (∑ k ∈ s, f k) σ = ∑ k ∈ s, f k σ := Finset.sum_apply σ s f
theorem deRhamTensor_smul_apply₂ (c : E) (x : DDr E) (σ : Sg E) : (c • x) σ = G.fD p (σ c) * x σ := by
  rw [Algebra.smul_def]; rfl

theorem permutedGalois_algebraMap (g : Γ p) (c : E) : permutingGaloisAction E g (algebraMap E (DDr E) c) = algebraMap E (DDr E) c := by
  funext σ
  show σDp g (G.fD p ((((g⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp σ) c)) = G.fD p (σ c)
  rw [G.galois_algClosureToBdRPlus]; congr 1
  show g (g⁻¹ (σ c)) = σ c
  simp

theorem permutedGalois_constDeRhamTensor (g : Γ p) (a : Qp p) : permutingGaloisAction E g (constDeRhamTensor E a) = constDeRhamTensor E (g a) := by
  funext σ; exact G.galois_algClosureToBdRPlus g a

theorem permutedGalois_mul (g h : Γ p) (x : DDr E) : permutingGaloisAction E (g * h) x = permutingGaloisAction E g (permutingGaloisAction E h x) := by
  funext σ
  rw [permutedGalois_apply, permutedGalois_apply, permutedGalois_apply, G.σDp_mul]
  congr 3

theorem comp_fix {g : Γ p} (hg : g ∈ conjugatesFixer E) (σ : Sg E) :
    ((g⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp σ = σ := by
  ext a; exact (conjugatesFixer E).inv_mem hg σ a

theorem permutedGalois_apply_of_fixes {g : Γ p} (hg : g ∈ conjugatesFixer E) (x : DDr E) (σ : Sg E) : permutingGaloisAction E g x σ = σDp g (x σ) := by
  rw [permutedGalois_apply, comp_fix hg]

theorem permutedGalois_smul (g : Γ p) (c : E) (x : DDr E) : permutingGaloisAction E g (c • x) = c • permutingGaloisAction E g x := by
  rw [Algebra.smul_def, map_mul, permutedGalois_algebraMap, ← Algebra.smul_def]

section
variable {J : Type} [Fintype J]

theorem firstOrderDeRhamAction_apply (U : Γ p → Matrix J J E) (g : Γ p) (x : J → DDr E) (k : J) :
    firstOrderDeRhamAction U g x k = ∑ j, algebraMap E (DDr E) (U g k j) * permutingGaloisAction E g (x j) := rfl

theorem firstOrderDeRhamAction_add (U : Γ p → Matrix J J E) (g : Γ p) (x y : J → DDr E) :
    firstOrderDeRhamAction U g (x + y) = firstOrderDeRhamAction U g x + firstOrderDeRhamAction U g y := by
  funext k; simp only [firstOrderDeRhamAction_apply, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem firstOrderDeRhamAction_zero (U : Γ p → Matrix J J E) (g : Γ p) : firstOrderDeRhamAction U g 0 = 0 := by
  funext k; simp [firstOrderDeRhamAction_apply]

theorem firstOrderDeRhamAction_sum (U : Γ p → Matrix J J E) (g : Γ p) {α : Type} (s : Finset α) (f : α → J → DDr E) :
    firstOrderDeRhamAction U g (∑ a ∈ s, f a) = ∑ a ∈ s, firstOrderDeRhamAction U g (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [firstOrderDeRhamAction_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, firstOrderDeRhamAction_add, ih]

theorem firstOrderDeRhamAction_const_mul (U : Γ p → Matrix J J E) (g : Γ p) (a : Qp p) (x : J → DDr E) :
    firstOrderDeRhamAction U g (fun j => constDeRhamTensor E a * x j) = fun k => constDeRhamTensor E (g a) * firstOrderDeRhamAction U g x k := by
  funext k; simp only [firstOrderDeRhamAction_apply, map_mul, permutedGalois_constDeRhamTensor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem firstOrderDeRhamAction_smul (U : Γ p → Matrix J J E) (g : Γ p) (c : E) (x : J → DDr E) :
    firstOrderDeRhamAction U g (c • x) = c • firstOrderDeRhamAction U g x := by
  funext k; simp only [firstOrderDeRhamAction_apply, Pi.smul_apply, permutedGalois_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring

theorem firstOrderDeRhamAction_mul {U : Γ p → Matrix J J E} {a b : Γ p} (hU : U (a * b) = U a * U b) (x : J → DDr E) :
    firstOrderDeRhamAction U (a * b) x = firstOrderDeRhamAction U a (firstOrderDeRhamAction U b x) := by
  funext k
  simp only [firstOrderDeRhamAction_apply, map_sum, map_mul, permutedGalois_algebraMap, permutedGalois_mul, hU, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem firstOrderDeRhamAction_apply_of_fixes (U : Γ p → Matrix J J E) {g : Γ p} (hg : g ∈ conjugatesFixer E) (x : J → DDr E) (k : J) (σ : Sg E) :
    firstOrderDeRhamAction U g x k σ = ∑ j, G.fD p (σ (U g k j)) * σDp g (x j σ) := by
  rw [firstOrderDeRhamAction_apply, deRhamTensor_sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deRhamTensor_mul_apply, deRhamTensor_algebraMap_apply, permutedGalois_apply_of_fixes hg]
end

end
end ConstantPeriodAction
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace ComponentEigenvector
open PadicHodge NormedDualRepresentation ConstantPeriodAction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

def placeInComponent {J : Type} (σ0 : Sg E) (v : J → BdRPlus p) : J → DDr E := fun j => (Pi.single σ0 (v j) : DDr E)

theorem placeInComponent_same {J : Type} (σ0 : Sg E) (v : J → BdRPlus p) (j : J) : placeInComponent σ0 v j σ0 = v j := Pi.single_eq_same _ _
theorem placeInComponent_ne {J : Type} {σ0 σ : Sg E} (h : σ ≠ σ0) (v : J → BdRPlus p) (j : J) : placeInComponent σ0 v j σ = 0 :=
  Pi.single_eq_of_ne h _

theorem sig_chi (σ : Sg E) (g : Γ p) : σ (cyclotomicCharacterCoeffField E g) = (epsL g : Qp p) := by
  rw [cyclotomicCharacterCoeffField, AlgHom.commutes, epsL, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem placeInComponent_eig (σ0 : Sg E) {g : Γ p} (hg : g ∈ conjugatesFixer E) (V : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E)
    (hρ : extensionRep V y g * extensionRep V y g⁻¹ = 1) {h : ℕ} (h1 : 1 ≤ h) (v : ι ⊕ Fin s → BdRPlus p)
    (hv : (fun j => σDp g (v j)) = G.fD p (epsL g : Qp p) ^ (h - 1) •
      (v ᵥ* (extensionRep V y g).map ((G.fD p).comp σ0.toRingHom))) :
    firstOrderDeRhamAction (dExt V y) g (placeInComponent σ0 v) = cyclotomicCharacterCoeffField E g ^ h • placeInComponent σ0 v := by
  funext k σ
  rw [firstOrderDeRhamAction_apply_of_fixes _ hg, Pi.smul_apply, deRhamTensor_smul_apply₂]
  by_cases hσ : σ = σ0
  · subst hσ
    set f := (G.fD p).comp σ.toRingHom
    have key : (v ᵥ* (extensionRep V y g).map f) ᵥ* (extensionRep V y g⁻¹).map f = v := by
      rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, hρ, Matrix.map_one _ (map_zero f) (map_one f),
        Matrix.vecMul_one]
    have hk := congrFun key k
    simp only [Matrix.vecMul, dotProduct] at hk
    have hvj : ∀ j, σDp g (v j) = G.fD p (epsL g : Qp p) ^ (h - 1) *
        (v ᵥ* (extensionRep V y g).map f) j := fun j => by
      have := congrFun hv j; simpa using this
    simp only [placeInComponent_same, hvj]
    have e1 : ∀ j, G.fD p (σ (dExt V y g k j)) =
        G.fD p (epsL g : Qp p) * f ((extensionRep V y g⁻¹) j k) := fun j => by
      simp [dExt, twistAux₂, dualMatrixRep₃, Matrix.smul_apply, sig_chi, f]
    simp only [e1, map_pow, sig_chi]
    conv_rhs => rw [← hk]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.map_apply, Matrix.vecMul, dotProduct]
    have : h = (h - 1) + 1 := by omega
    rw [this, pow_succ, Nat.add_sub_cancel]
    ring
  · simp [placeInComponent_ne hσ]
end

end ComponentEigenvector
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace EigenFamilyIndependence
open PadicHodge NormedDualRepresentation ConstantPeriodAction ComponentEigenvectors ComponentEigenvector
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ}

def componentIndexedVector (ME : Sg E → GL ι (BdRPlus p)) (ZD : Fin s → Sg E → ι → BdRPlus p) (w : Sg E → ι → ℤ) (h : ℕ)
    (z : Sg E × ι) : ι ⊕ Fin s → DDr E :=
  placeInComponent z.1 (Sum.elim (eigenvectorLeftPart (ME z.1) (W.tD p) (h - 1 - (w z.1 z.2).toNat) z.2)
    (eigenvectorRightPart (ME z.1) (W.tD p) (h - 1 - (w z.1 z.2).toNat) z.2 (fun l => ZD l z.1)))

theorem eps_pow (g : Γ p) {a : ℤ} (ha : 0 ≤ a) {m n : ℕ} (hmn : m + a.toNat = n) :
    G.fD p (epsL g : Qp p) ^ m * G.fD p ((epsL g ^ a : (Qp p)ˣ) : Qp p) = G.fD p (epsL g : Qp p) ^ n := by
  have e : a = (a.toNat : ℤ) := (Int.toNat_of_nonneg ha).symm
  rw [e, zpow_natCast, Units.val_pow_eq_pow_val, map_pow, ← pow_add, hmn]

theorem fam_eig (V : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E) (w : Sg E → ι → ℤ)
    (ME : Sg E → GL ι (BdRPlus p)) (ZD : Fin s → Sg E → ι → BdRPlus p) {h : ℕ} (h1 : 1 ≤ h) {g : Γ p}
    (hg : g ∈ conjugatesFixer E) (hρ : extensionRep V y g * extensionRep V y g⁻¹ = 1)
    (hME : ∀ σ : Sg E, (V g).map (fun a => G.fD p (σ a)) * (ME σ).val.map (σDp g) *
      Matrix.diagonal (fun l => G.fD p ((epsL g ^ w σ l : (Qp p)ˣ) : Qp p)) = (ME σ).val)
    (hZD : ∀ l σ, (fun i => G.fD p (σ (y l g i))) =
      (V g).map (fun a => G.fD p (σ a)) *ᵥ (fun i => σDp g (ZD l σ i)) - ZD l σ)
    (z : Sg E × ι) (hw : 0 ≤ w z.1 z.2) (hwh : (w z.1 z.2).toNat ≤ h - 1) :
    firstOrderDeRhamAction (dExt V y) g (componentIndexedVector ME ZD w h z) = cyclotomicCharacterCoeffField E g ^ h • componentIndexedVector ME ZD w h z := by
  obtain ⟨σ, i⟩ := z
  refine placeInComponent_eig σ hg V y hρ h1 _ ?_
  set f := (G.fD p).comp σ.toRingHom
  have hf : (⇑f : E → BdRPlus p) = fun a => G.fD p (σ a) := rfl
  have hρm : (extensionRep V y g).map f = Matrix.fromBlocks ((V g).map f) ((Matrix.of fun i l => y l g i).map f) 0 1 := by
    rw [extensionRep, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero f), Matrix.map_one _ (map_zero f) (map_one f)]
  rw [hρm]
  refine v_eq (σDp g) ((V g).map f) (ME σ) (fun l => G.fD p ((epsL g ^ w σ l : (Qp p)ˣ) : Qp p)) (W.tD p)
    (G.fD p (epsL g : Qp p)) _ _ i _ (fun l => ZD l σ) (by rw [hf]; exact hME σ) (W.galois_tBdRPlus g)
    (eps_pow g hw (by omega)) fun l k => ?_
  have := congrFun (hZD l σ) k
  rw [hf]
  simpa using this

theorem prime_tD : Prime (W.tD p) := (W.tBdRPlus_associated_xi (p := p)).symm.prime G.prime_xB

theorem tD_nonZeroDivisors (x : BdRPlus p) (hx : W.tD p * x = 0) : x = 0 := by
  obtain ⟨u, hu⟩ := W.tBdRPlus_associated_xi (p := p)
  refine G.eq_zero_of_xB_mul_eq_zero x ?_
  rw [← hu, mul_comm (W.tD p), mul_assoc, hx, mul_zero]

theorem apply_dvd_apply_of_dvd {a b : DDr E} (h : a ∣ b) (σ : Sg E) : a σ ∣ b σ := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d σ, by rw [hd]; rfl⟩

theorem deRhamTensorPeriodT_pow_apply (h : ℕ) (σ : Sg E) : (deRhamTensorPeriodT E ^ h) σ = W.tD p ^ h := by
  induction h with
  | zero => rfl
  | succ n ih => rw [pow_succ, deRhamTensor_mul_apply, ih, pow_succ]; rfl

theorem fam_inl (ME : Sg E → GL ι (BdRPlus p)) (ZD : Fin s → Sg E → ι → BdRPlus p) (w : Sg E → ι → ℤ) (h : ℕ)
    (z : Sg E × ι) (j : ι) (σ0 : Sg E) : componentIndexedVector ME ZD w h z (Sum.inl j) σ0 =
      if z.1 = σ0 then W.tD p ^ (h - 1 - (w z.1 z.2).toNat) * ((ME z.1)⁻¹ : GL ι (BdRPlus p)).val z.2 j else 0 := by
  by_cases hz : z.1 = σ0
  · subst hz; rw [if_pos rfl]; simp only [componentIndexedVector, placeInComponent_same]; rfl
  · rw [if_neg hz]; exact placeInComponent_ne (Ne.symm hz) _ _

theorem fam_ind [FiniteDimensional ℚ_[p] E] (ME : Sg E → GL ι (BdRPlus p)) (ZD : Fin s → Sg E → ι → BdRPlus p) (w : Sg E → ι → ℤ) {h : ℕ}
    (h1 : 1 ≤ h) (c : {z : Sg E × ι // 0 ≤ w z.1 z.2} → Qp p)
    (hc : ∀ i, deRhamTensorPeriodT E ^ h ∣ ∑ z, constDeRhamTensor E (c z) * componentIndexedVector ME ZD w h z.1 (Sum.inl i)) : c = 0 := by
  funext ⟨⟨σ0, i0⟩, hz⟩
  by_contra hne
  let C : Sg E × ι → Qp p := fun z => if hz : 0 ≤ w z.1 z.2 then c ⟨z, hz⟩ else 0
  let m : Sg E × ι → ℕ := fun z => h - 1 - (w z.1 z.2).toNat
  let u : ι → BdRPlus p := fun k => G.fD p (C (σ0, k)) * W.tD p ^ m (σ0, k)
  have hu : ∀ j, W.tD p ^ h ∣ (u ᵥ* ((ME σ0)⁻¹ : GL ι (BdRPlus p)).val) j := fun j => by
    have := apply_dvd_apply_of_dvd (hc j) σ0
    rw [deRhamTensorPeriodT_pow_apply, deRhamTensor_sum_apply] at this
    let F : Sg E × ι → BdRPlus p := fun z => G.fD p (C z) *
      (if z.1 = σ0 then W.tD p ^ m z * ((ME z.1)⁻¹ : GL ι (BdRPlus p)).val z.2 j else 0)
    have e1 : ∑ z : {z : Sg E × ι // 0 ≤ w z.1 z.2}, (constDeRhamTensor E (c z) * componentIndexedVector ME ZD w h z.1 (Sum.inl j)) σ0 =
        ∑ z : {z : Sg E × ι // 0 ≤ w z.1 z.2}, F z.1 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [deRhamTensor_mul_apply, constDeRhamTensor_apply, fam_inl]
      simp only [F, C, dif_pos z.2]
      rfl
    have e2 : ∑ z : {z : Sg E × ι // 0 ≤ w z.1 z.2}, F z.1 = ∑ z, F z := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun z : Sg E × ι => 0 ≤ w z.1 z.2) (by simp) F]
      refine Finset.sum_filter_of_ne fun z _ hF => ?_
      by_contra hn
      exact hF (by simp [F, C, dif_neg hn])
    have e3 : ∑ z, F z = (u ᵥ* ((ME σ0)⁻¹ : GL ι (BdRPlus p)).val) j := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single σ0]
      · simp only [F, Matrix.vecMul, dotProduct, u, ↓reduceIte]
        refine Finset.sum_congr rfl fun k _ => by ring
      · intro σ _ hσ; simp [F, if_neg hσ]
      · simp
    rw [e1, e2, e3] at this
    exact this
  have hd := dvd_row (ME σ0) _ u hu i0
  have hC : C (σ0, i0) ≠ 0 := by simp only [C, dif_pos hz]; exact hne
  exact CharacterSpanExtraction.not_dvd prime_tD tD_nonZeroDivisors ((IsUnit.mk0 _ hC).map (G.fD p)) (m := m (σ0, i0)) (by simp only [m]; omega) hd

end
end EigenFamilyIndependence
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace SubgroupCharacterAction
open PadicHodge NormedDualRepresentation ConstantPeriodAction
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ}

def cyclotomicTwistedAction₅ (V : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E) (h : ℕ) (g : Γ p) (x : ι ⊕ Fin s → DDr E) :
    ι ⊕ Fin s → DDr E := (cyclotomicCharacterCoeffField E g ^ h)⁻¹ • firstOrderDeRhamAction (dExt V y) g x

variable (V : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E) (h : ℕ)

theorem cyclotomicTwistedAction_eq_self_of_eq_smul {g : Γ p} {x : ι ⊕ Fin s → DDr E} (hx : firstOrderDeRhamAction (dExt V y) g x = cyclotomicCharacterCoeffField E g ^ h • x) :
    cyclotomicTwistedAction₅ V y h g x = x := by
  rw [cyclotomicTwistedAction₅, hx, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (CyclotomicInvariantDimension.chi_ne g)), one_smul]

theorem eq_smul_of_cyclotomicTwistedAction_eq_self {g : Γ p} {x : ι ⊕ Fin s → DDr E} (hx : cyclotomicTwistedAction₅ V y h g x = x) :
    firstOrderDeRhamAction (dExt V y) g x = cyclotomicCharacterCoeffField E g ^ h • x := by
  conv_rhs => rw [← hx, cyclotomicTwistedAction₅, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (CyclotomicInvariantDimension.chi_ne g)), one_smul]

theorem cyclotomicTwistedAction_mul₂ {H : Subgroup (Γ p)} (hV : IsContinuousRepOn H V) (hy : ∀ l, IsContinuousCocycleOn H V (y l)) {a b : Γ p} (ha : a ∈ H)
    (hb : b ∈ H) (x : ι ⊕ Fin s → DDr E) : cyclotomicTwistedAction₅ V y h (a * b) x = cyclotomicTwistedAction₅ V y h a (cyclotomicTwistedAction₅ V y h b x) := by
  have hU : IsContinuousRepOn H (dExt V y) :=
    isContinuousRepOn_twist (isContinuousRepOn_dualMatrixRep (isContinuousRepOn_extensionRep hV hy)) (DeRhamTensorComponents.cyclotomicCharacterCoeffField_one E) (fun a _ b _ => DeRhamTensorComponents.cyclotomicCharacterCoeffField_mul E a b)
      (CyclotomicInvariantDimension.continuityCondition_cyclotomic_sub_one H)
  rw [cyclotomicTwistedAction₅, cyclotomicTwistedAction₅, cyclotomicTwistedAction₅, firstOrderDeRhamAction_mul (hU.mul a ha b hb), firstOrderDeRhamAction_smul, smul_smul, DeRhamTensorComponents.cyclotomicCharacterCoeffField_mul, mul_pow, mul_inv]

theorem cyclotomicTwistedAction_const_mul (g : Γ p) (a : Qp p) (x : ι ⊕ Fin s → DDr E) :
    cyclotomicTwistedAction₅ V y h g (fun j => constDeRhamTensor E a * x j) = fun j => constDeRhamTensor E (g a) * cyclotomicTwistedAction₅ V y h g x j := by
  rw [cyclotomicTwistedAction₅, firstOrderDeRhamAction_const_mul]
  funext j
  simp only [cyclotomicTwistedAction₅, Pi.smul_apply, mul_smul_comm]

theorem cyclotomicTwistedAction_add (g : Γ p) (x z : ι ⊕ Fin s → DDr E) : cyclotomicTwistedAction₅ V y h g (x + z) = cyclotomicTwistedAction₅ V y h g x + cyclotomicTwistedAction₅ V y h g z := by
  rw [cyclotomicTwistedAction₅, cyclotomicTwistedAction₅, cyclotomicTwistedAction₅, firstOrderDeRhamAction_add, smul_add]

theorem cyclotomicTwistedAction_sum (g : Γ p) {α : Type} (t : Finset α) (f : α → ι ⊕ Fin s → DDr E) :
    cyclotomicTwistedAction₅ V y h g (∑ a ∈ t, f a) = ∑ a ∈ t, cyclotomicTwistedAction₅ V y h g (f a) := by
  rw [cyclotomicTwistedAction₅, firstOrderDeRhamAction_sum, Finset.smul_sum]; rfl

section
variable {H U : Subgroup (Γ p)}

def leftCosetRepresentative (q : H ⧸ U.subgroupOf H) : Γ p := ((Quotient.out q : H) : Γ p)

theorem rep_mem (q : H ⧸ U.subgroupOf H) : leftCosetRepresentative q ∈ H := (Quotient.out q : H).2

def traceH [Fintype (H ⧸ U.subgroupOf H)] (x : ι ⊕ Fin s → DDr E) : ι ⊕ Fin s → DDr E := ∑ q : H ⧸ U.subgroupOf H, cyclotomicTwistedAction₅ V y h (leftCosetRepresentative q) x

theorem cyclotomicTwistedAction_trace [Fintype (H ⧸ U.subgroupOf H)] (hV : IsContinuousRepOn H V) (hy : ∀ l, IsContinuousCocycleOn H V (y l)) {x : ι ⊕ Fin s → DDr E}
    (hx : ∀ u ∈ U, cyclotomicTwistedAction₅ V y h u x = x) {g : Γ p} (hg : g ∈ H) : cyclotomicTwistedAction₅ V y h g (traceH V y h (H := H) (U := U) x) = traceH V y h (H := H) (U := U) x := by
  rw [traceH, cyclotomicTwistedAction_sum]
  have key : ∀ q : H ⧸ U.subgroupOf H,
      cyclotomicTwistedAction₅ V y h g (cyclotomicTwistedAction₅ V y h (leftCosetRepresentative q) x) = cyclotomicTwistedAction₅ V y h (leftCosetRepresentative ((⟨g, hg⟩ : H) • q)) x := fun q => by
    have hq : ((Quotient.out ((⟨g, hg⟩ : H) • q) : H) : H ⧸ U.subgroupOf H) =
        ((⟨g, hg⟩ : H) * Quotient.out q : H) := by
      rw [QuotientGroup.out_eq']; conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have hu := (QuotientGroup.eq.1 hq)
    set r := Quotient.out ((⟨g, hg⟩ : H) • q)
    have hmem : (r : Γ p)⁻¹ * (g * leftCosetRepresentative q) ∈ U := by
      have := Subgroup.mem_subgroupOf.1 hu
      simpa [leftCosetRepresentative, mul_assoc] using this
    have e : g * leftCosetRepresentative q = (r : Γ p) * ((r : Γ p)⁻¹ * (g * leftCosetRepresentative q)) := by group
    rw [← cyclotomicTwistedAction_mul₂ V y h hV hy hg (rep_mem q), e, cyclotomicTwistedAction_mul₂ V y h hV hy r.2 (H.mul_mem (H.inv_mem r.2)
      (H.mul_mem hg (rep_mem q))), hx _ hmem]
    rfl
  simp only [key]
  exact Equiv.sum_comp (MulAction.toPerm (⟨g, hg⟩ : H)) (fun q => cyclotomicTwistedAction₅ V y h (leftCosetRepresentative q) x)

def cosetFixedFieldCharacter (q : H ⧸ U.subgroupOf H) : IntermediateField.fixedField U →* Qp p where
  toFun a := leftCosetRepresentative q (a : Qp p)
  map_one' := by simp
  map_mul' a b := by simp

theorem cosetFixedFieldCharacter_injective (hUo : IsOpen (U : Set (Γ p))) : Function.Injective (cosetFixedFieldCharacter (H := H) (U := U)) := by
  intro q q' hqq
  have hfix : (leftCosetRepresentative q)⁻¹ * leftCosetRepresentative q' ∈ U := by
    have e := InfiniteGalois.fixingSubgroup_fixedField (⟨U, Subgroup.isClosed_of_isOpen U hUo⟩ : ClosedSubgroup (Γ p))
    have hm : (leftCosetRepresentative q)⁻¹ * leftCosetRepresentative q' ∈ (IntermediateField.fixedField U).fixingSubgroup :=
      (mem_fixingSubgroup_iff _).2 fun a ha => by
        have := congrArg (fun f : IntermediateField.fixedField U →* Qp p => f ⟨a, ha⟩) hqq
        simp only [cosetFixedFieldCharacter, MonoidHom.coe_mk, OneHom.coe_mk] at this
        show (leftCosetRepresentative q)⁻¹ (leftCosetRepresentative q' a) = a
        rw [← this]; simp
    rw [e] at hm; exact hm
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
  exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by simpa [leftCosetRepresentative] using hfix))
end

end
end SubgroupCharacterAction
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace PeriodDescent
open PadicHodge NormedDualRepresentation ConstantPeriodAction SubgroupCharacterAction
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem descend (V : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E) (h : ℕ) {H U : Subgroup (Γ p)}
    (hV : IsContinuousRepOn H V) (hy : ∀ l, IsContinuousCocycleOn H V (y l)) (hUo : IsOpen (U : Set (Γ p))) {n : ℕ}
    (x : Fin n → ι ⊕ Fin s → DDr E) (hx : ∀ k, ∀ u ∈ U, cyclotomicTwistedAction₅ V y h u (x k) = x k)
    (hli : ∀ c : Fin n → Qp p, (∀ i, deRhamTensorPeriodT E ^ h ∣ ∑ k, constDeRhamTensor E (c k) * x k (Sum.inl i)) → c = 0) :
    ∃ z : Fin n → ι ⊕ Fin s → DDr E, (∀ k, ∀ g ∈ H, cyclotomicTwistedAction₅ V y h g (z k) = z k) ∧
      ∀ c : Fin n → Qp p, (∀ i, deRhamTensorPeriodT E ^ h ∣ ∑ k, constDeRhamTensor E (c k) * z k (Sum.inl i)) → c = 0 := by
  haveI : Finite (Γ p ⧸ U) := Subgroup.quotient_finite_of_isOpen U hUo
  haveI : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : Fintype (H ⧸ U.subgroupOf H) := Fintype.ofFinite _
  letI : Module (Qp p) (ι ⊕ Fin s → DDr E) := Module.compHom _ (constDeRhamTensor E)
  have smul_def : ∀ (c : Qp p) (v : ι ⊕ Fin s → DDr E), c • v = fun j => constDeRhamTensor E c * v j := fun _ _ => rfl
  let S : Submodule (Qp p) (ι ⊕ Fin s → DDr E) :=
    { carrier := {v | ∀ i, deRhamTensorPeriodT E ^ h ∣ v (Sum.inl i)}
      add_mem' := fun ha hb i => dvd_add (ha i) (hb i)
      zero_mem' := fun _ => dvd_zero _
      smul_mem' := fun c v hv i => by rw [smul_def]; exact dvd_mul_of_dvd_right (hv i) _ }
  have linearIndependent_iff_map_twist : ∀ v : Fin n → ι ⊕ Fin s → DDr E, LinearIndependent (Qp p) (S.mkQ ∘ v) ↔
      ∀ c : Fin n → Qp p, (∀ i, deRhamTensorPeriodT E ^ h ∣ ∑ k, constDeRhamTensor E (c k) * v k (Sum.inl i)) → c = 0 := by
    intro v
    have e : ∀ c : Fin n → Qp p, ∑ k, c k • (S.mkQ ∘ v) k = S.mkQ (∑ k, c k • v k) := fun c => by
      simp [map_sum]
    have e2 : ∀ (c : Fin n → Qp p) i, (∑ k, c k • v k) (Sum.inl i) = ∑ k, constDeRhamTensor E (c k) * v k (Sum.inl i) :=
      fun c i => by rw [Finset.sum_apply]; rfl
    rw [Fintype.linearIndependent_iff]
    constructor
    · intro H c hc
      funext k
      refine H c ?_ k
      rw [e, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      intro i; rw [e2]; exact hc i
    · intro H c hc k
      rw [e, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
      exact congrFun (H c fun i => by rw [← e2]; exact hc i) k
  let T : Set (ι ⊕ Fin s → DDr E) := {v | ∀ g ∈ H, cyclotomicTwistedAction₅ V y h g v = v}
  have hspan : ∀ k, x k ∈ Submodule.span (Qp p) T := by
    intro k
    let Θ := Fintype.linearCombination (Qp p) (fun q : H ⧸ U.subgroupOf H => cyclotomicTwistedAction₅ V y h (leftCosetRepresentative q) (x k))
    let v : IntermediateField.fixedField U → (H ⧸ U.subgroupOf H → Qp p) := fun a q => cosetFixedFieldCharacter q a
    have hsp := CharacterSpanExtraction.span_chars (cosetFixedFieldCharacter (H := H) (U := U)) (cosetFixedFieldCharacter_injective hUo)
    have hΘ : ∀ a, Θ (v a) ∈ T := fun a => by
      have e : Θ (v a) = traceH V y h (H := H) (U := U) (fun j => constDeRhamTensor E (a : Qp p) * x k j) := by
        simp only [Θ, Fintype.linearCombination_apply, traceH, cyclotomicTwistedAction_const_mul, smul_def, v]
        rfl
      rw [e]
      intro g hg
      refine cyclotomicTwistedAction_trace V y h hV hy (fun u hu => ?_) hg
      rw [cyclotomicTwistedAction_const_mul, hx k u hu, (IntermediateField.mem_fixedField_iff _ _).1 a.2 u hu]
    let q0 : H ⧸ U.subgroupOf H := QuotientGroup.mk 1
    have hq0 : leftCosetRepresentative q0 ∈ U := by
      have := QuotientGroup.eq.1 (QuotientGroup.out_eq' q0)
      rw [mul_one] at this
      have := Subgroup.mem_subgroupOf.1 (Subgroup.inv_mem _ this)
      simpa [leftCosetRepresentative] using this
    have e1 : x k = Θ (Pi.single q0 1) := by
      simp only [Θ, Fintype.linearCombination_apply]
      rw [Finset.sum_eq_single q0 (fun q _ hq => by simp [Pi.single_eq_of_ne hq]) (by simp), Pi.single_eq_same,
        one_smul, hx k _ hq0]
    rw [e1]
    have hm : Pi.single q0 1 ∈ Submodule.span (Qp p) (Set.range v) := by rw [hsp]; trivial
    have h2 := Submodule.mem_map_of_mem (f := Θ) hm
    rw [Submodule.map_span] at h2
    exact Submodule.span_mono (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact hΘ a) h2
  obtain ⟨z, hzT, hzli⟩ := CharacterSpanExtraction.extract S T x ((linearIndependent_iff_map_twist x).2 hli) hspan
  exact ⟨z, hzT, (linearIndependent_iff_map_twist z).1 hzli⟩

end
end PeriodDescent
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace InvariantVectorFamily
open PadicHodge ConstantPeriodAction SubgroupCharacterAction
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem padic_smul_eq_constDeRhamTensor_mul (q : ℚ_[p]) (x : DDr E) : algebraMap ℚ_[p] E q • x = constDeRhamTensor E (algebraMap ℚ_[p] (Qp p) q) * x := by
  rw [Algebra.smul_def]
  congr 1
  funext σ
  show G.fD p (σ (algebraMap ℚ_[p] E q)) = G.fD p (algebraMap ℚ_[p] (Qp p) q)
  rw [AlgHom.commutes]

theorem step3 (V : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E) (h : ℕ) {H : Subgroup (Γ p)} {n r : ℕ}
    (z : Fin n → ι ⊕ Fin s → DDr E) (hz : ∀ k, ∀ g ∈ H, cyclotomicTwistedAction₅ V y h g (z k) = z k)
    (hli : ∀ c : Fin n → Qp p, (∀ i, deRhamTensorPeriodT E ^ h ∣ ∑ k, constDeRhamTensor E (c k) * z k (Sum.inl i)) → c = 0)
    (bK : Fin r → Qp p) (hbK : ∀ m, ∀ g ∈ H, g (bK m) = bK m) (hbli : LinearIndependent ℚ_[p] bK) :
    Fam H V y h (r * n) := by
  let F : Fin r × Fin n → ι ⊕ Fin s → DDr E := fun mk j => constDeRhamTensor E (bK mk.1) * z mk.2 j
  refine ⟨fun k => F (finProdFinEquiv.symm k), fun k g hg => ?_, fun a ha => ?_⟩
  · refine eq_smul_of_cyclotomicTwistedAction_eq_self V y h ?_
    show cyclotomicTwistedAction₅ V y h g (fun j => constDeRhamTensor E (bK _) * z _ j) = fun j => constDeRhamTensor E (bK _) * z _ j
    rw [cyclotomicTwistedAction_const_mul, hz _ g hg, hbK _ g hg]
  · let a' : Fin r × Fin n → ℚ_[p] := fun mk => a (finProdFinEquiv mk)
    let c : Fin n → Qp p := fun k => ∑ m, algebraMap ℚ_[p] (Qp p) (a' (m, k)) * bK m
    have hc : c = 0 := hli c fun i => by
      have := ha i
      have e : ∑ k, algebraMap ℚ_[p] E (a k) • F (finProdFinEquiv.symm k) (Sum.inl i) =
          ∑ k, constDeRhamTensor E (c k) * z k (Sum.inl i) := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Equiv.symm_apply_apply, padic_smul_eq_constDeRhamTensor_mul, F, c, a', map_sum, map_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [e] at this; exact this
    have ha' : a' = 0 := by
      funext ⟨m, k⟩
      have hk := congrFun hc k
      have := Fintype.linearIndependent_iff.1 hbli (fun m => a' (m, k)) (by
        simpa [c, Algebra.smul_def] using hk)
      exact this m
    funext k
    have := congrFun ha' (finProdFinEquiv.symm k)
    simp only [a', Equiv.apply_symm_apply] at this
    exact this

end
end InvariantVectorFamily
end PhiModuleTheory.X
end

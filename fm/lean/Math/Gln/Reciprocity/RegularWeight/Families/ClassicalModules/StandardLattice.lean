import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.FamilyFibre
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.LatticeMinorModelWeight
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.FibreVanishing
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.LocalDataComparison
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.PlaceStatements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.PolynomialMatrixFunction NumberField

namespace ChangeOfWeight.LoSl

theorem asmCore (hW : T.WeightDatumAssembly) {E : Type} [Field E] [CharZero E] {O : Subring E} [IsLocalRing O] (LB : LocalDataAtP O)
    (s : ℕ) (ϖ : O) (hL : LocalHypotheses₂ LB s ϖ) (lam : LB.Emb → Fin LB.m → ℤ) (hlam : ∀ e, Antitone (lam e))
    {A : Type} [CommRing A] [IsLocalRing A] [Algebra O A] (I : Ideal A) (V' : ProfiniteCoefficientModule A LB.UniformiserPowerDetMonoid)
    (hV : IsStdH LB s lam I V') (L : CharactersWithLocalConditions.Fld) [NumberField L] [IsCMField L] (N : ℕ) (hN : LB.m = N)
    (σ : LB.Emb ≃ (L →+* ℂ)) (j : E →+* ℂ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq L N)) (gs : Γ → LB.UniformiserPowerDetMonoid)
    (hgs : ∀ γ e a b, j (LB.τ e ((gs γ).1 a b) : E) = σ e ((γ : ArithmeticGroupCohomology.GLq L N).val (a.cast hN) (b.cast hN)))
    (hdet : ∀ γ, IsUnit (gs γ).1.det) :
    ∃ (d : ℕ) (Wm : Γ →* Matrix (Fin d) (Fin d) O) (ρC : Representation ℂ (ArithmeticGroupCohomology.GLq L N) (Fin d → ℂ))
      (eV : V'.X ≃ₗ[A] (Fin d → A ⧸ I)),
      AutomorphicCohomology.IsWt (fun τ i => lam (σ.symm τ) (i.cast hN.symm)) ρC ∧
      (∀ (γ : Γ) v, ρC γ v = (j.comp O.subtype).mapMatrix (Wm γ) *ᵥ v) ∧
      ∀ γ x, eV (V'.act (gs γ) x) = (Wm γ).map (algebraMap O (A ⧸ I)) *ᵥ eV x := by
  subst hN
  set σ' : ↥(Finset.univ : Finset LB.Emb) ≃ (L →+* ℂ) := (Equiv.subtypeUnivEquiv Finset.mem_univ).trans σ
    with hσ'
  set h : ↥(Finset.univ : Finset LB.Emb) → ArithmeticGroupCohomology.GLq L LB.m →* GL (Fin LB.m) ℂ :=
    fun e => Matrix.GeneralLinearGroup.map (σ' e) with hh
  set lamC : ↥(Finset.univ : Finset LB.Emb) → Fin LB.m → ℤ := fun e => lam e with hlamC
  obtain ⟨d, Wm, eV, C, C', hCC, hC'C, key, hact⟩ := core clRelCHolds productIndependence_holds independenceBaseChange_holds LB s ϖ hL lam I V' hV
    j Γ h gs (fun γ e a b => hgs γ e a b) hdet
  obtain ⟨w, eqv, hwa, hent⟩ := hW L LB.m _ σ' lamC (fun e => hlam e)
  set R : ArithmeticGroupCohomology.GLq L LB.m → Matrix (Fin d) (Fin d) ℂ := fun γ => C * tensorMinorMatrix lamC (fun e => h e γ) * C' with hR
  have hR1 : R 1 = 1 := by
    have : (fun e => h e (1 : ArithmeticGroupCohomology.GLq L LB.m)) = 1 := by funext e; simp
    rw [hR]; dsimp only; rw [this, tensorMinorMatrix_one, Matrix.mul_one, hCC]
  have hRm : ∀ γ γ', R (γ * γ') = R γ * R γ' := by
    intro γ γ'
    have : (fun e => h e (γ * γ')) = (fun e => h e γ) * (fun e => h e γ') := by funext e; simp
    rw [hR]; dsimp only; rw [this, tensorMinorMatrix_mul]
    calc C * (tensorMinorMatrix lamC (fun e => h e γ) * tensorMinorMatrix lamC (fun e => h e γ')) * C' =
        C * tensorMinorMatrix lamC (fun e => h e γ) * (C' * C) * tensorMinorMatrix lamC (fun e => h e γ') * C' := by
          rw [hC'C, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  let ρC : Representation ℂ (ArithmeticGroupCohomology.GLq L LB.m) (Fin d → ℂ) :=
    { toFun := fun γ => Matrix.toLin' (R γ)
      map_one' := by rw [hR1, Matrix.toLin'_one]; rfl
      map_mul' := fun γ γ' => by rw [hRm, Matrix.toLin'_mul]; rfl }
  refine ⟨d, Wm, ρC, eV, ?_, ?_, hact⟩
  · classical
    let eL : (Fin d → ℂ) ≃ₗ[ℂ] (w.δ → ℂ) :=
      { toFun := fun v p => (C' *ᵥ v) (eqv p)
        invFun := fun u => C *ᵥ (fun P => u (eqv.symm P))
        map_add' := fun v v' => by funext p; simp only [Matrix.mulVec_add, Pi.add_apply]
        map_smul' := fun c v => by funext p; simp only [Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply]
        left_inv := fun v => by
          simp only [Equiv.apply_symm_apply]
          show C *ᵥ (C' *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, hCC, Matrix.one_mulVec]
        right_inv := fun u => by
          funext p
          show (C' *ᵥ (C *ᵥ (fun P => u (eqv.symm P)))) (eqv p) = u p
          rw [Matrix.mulVec_mulVec, hC'C, Matrix.one_mulVec, Equiv.symm_apply_apply] }
    refine ⟨w, eL, ?_, fun γ v p => ?_⟩
    · rw [hwa]; rfl
    · show (C' *ᵥ ((C * tensorMinorMatrix lamC (fun e => h e γ) * C') *ᵥ v)) (eqv p) =
        ∑ q, w.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) p q * (C' *ᵥ v) (eqv q)
      simp only [hent]
      have e1 : C' * (C * tensorMinorMatrix lamC (fun e => h e γ) * C') = tensorMinorMatrix lamC (fun e => h e γ) * C' := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hC'C, Matrix.one_mul]
      rw [Matrix.mulVec_mulVec, e1, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      exact (Equiv.sum_comp eqv (fun Q => tensorMinorMatrix lamC (fun e => h e γ) (eqv p) Q * (fun i => ∑ x, C' i x * v x) Q)).symm
  · intro γ v
    show R γ *ᵥ v = _
    rw [key γ]
end ChangeOfWeight.LoSl
end
end
section

open scoped Classical Matrix

noncomputable section
namespace ChangeOfWeight
namespace PlaceResidueDegrees
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E}

def evalAtPlace (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LC) (v : LC.V) : LB.Op →+* LC.K v :=
  (LC.Ov v).toSubring.subtype.comp ((Pi.evalRingHom (fun v => LC.Ov v) v).comp Dc.op.toRingHom)

theorem evalAtPlace_apply (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LC) (v : LC.V) (x : LB.Op) :
    evalAtPlace Dc v x = (Dc.op x v : LC.K v) := rfl

theorem det_phi (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LC) (δ : LB.IwahoriTorusMonoid) (v : LC.V) :
    ((Dc.φ δ : LC.G LB.m) v).val.det = evalAtPlace Dc v (δ : LB.IntegralMatrix₂).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [evalAtPlace_apply, Dc.φ_eq]

theorem det_tor {N : ℕ} (a : LC.V → Fin N → ℤ) (v : LC.V) :
    ((LC.tor a : LC.G N) v).val.det = ((LC.ϖ v ^ (∑ i, a v i) : (LC.K v)ˣ) : LC.K v) := by
  have key : ∀ s : Finset (Fin N), ∏ i ∈ s, (LC.ϖ v ^ a v i : (LC.K v)ˣ) = LC.ϖ v ^ (∑ i ∈ s, a v i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]
  rw [← key, Units.coe_prod]
  simp [Classicality.LocalDataAtPrime.tor, Matrix.det_diagonal]

def DetAssociatedAtPlaces (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LC) (δ δ' : LB.IwahoriTorusMonoid) : Prop :=
  ∀ v, ∃ u : (LC.Ov v)ˣ, evalAtPlace Dc v (δ' : LB.IntegralMatrix₂).det = ((u : LC.Ov v) : LC.K v) * evalAtPlace Dc v (δ : LB.IntegralMatrix₂).det

theorem detAssociatedAtPlaces_of_doubleCosetRel (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LC) {δ δ' : LB.IwahoriTorusMonoid} (h : LB.DcR δ δ') : DetAssociatedAtPlaces Dc δ δ' := by
  obtain ⟨k, hk, k', hk', e⟩ := h
  intro v
  have h1 : IsUnit (Dc.op k.det v) := (hk.1.map Dc.op).map (Pi.evalRingHom (fun v => LC.Ov v) v)
  have h2 : IsUnit (Dc.op k'.det v) := (hk'.1.map Dc.op).map (Pi.evalRingHom (fun v => LC.Ov v) v)
  refine ⟨h1.unit * h2.unit, ?_⟩
  rw [e, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul]
  simp only [Units.val_mul, IsUnit.unit_spec, evalAtPlace_apply, MulMemClass.coe_mul]
  ring

theorem detAssociatedAtPlaces_of_eqvGen (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LC) {δ δ' : LB.IwahoriTorusMonoid} (h : Relation.EqvGen LB.DcR δ δ') : DetAssociatedAtPlaces Dc δ δ' := by
  induction h with
  | rel x y h => exact detAssociatedAtPlaces_of_doubleCosetRel Dc h
  | refl x => exact fun v => ⟨1, by simp⟩
  | symm x y _ ih =>
    intro v
    obtain ⟨u, hu⟩ := ih v
    refine ⟨u⁻¹, ?_⟩
    rw [hu, ← mul_assoc]
    have : ((((u⁻¹ : (LC.Ov v)ˣ) : LC.Ov v) : LC.K v) * ((u : LC.Ov v) : LC.K v)) = 1 := by
      rw [← MulMemClass.coe_mul]; simp
    rw [this, one_mul]
  | trans x y z _ _ ih1 ih2 =>
    intro v
    obtain ⟨u, hu⟩ := ih1 v
    obtain ⟨u', hu'⟩ := ih2 v
    refine ⟨u' * u, ?_⟩
    rw [hu', hu, Units.val_mul, MulMemClass.coe_mul, mul_assoc]

theorem detAssociatedAtPlaces_of_cls_eq (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LC) {δ δ' : LB.IwahoriTorusMonoid} (h : LB.cls δ = LB.cls δ') : DetAssociatedAtPlaces Dc δ δ' :=
  detAssociatedAtPlaces_of_eqvGen Dc (Quot.eqvGen_exact h)

theorem zpow_unit' (v : LC.V) (k : ℤ) (h1 : ((LC.ϖ v ^ k : (LC.K v)ˣ) : LC.K v) ∈ LC.Ov v)
    (h2 : (((LC.ϖ v ^ k)⁻¹ : (LC.K v)ˣ) : LC.K v) ∈ LC.Ov v) : k = 0 := by
  have hm := LC.mem v
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rcases j with _ | j
    · rfl
    · exfalso
      apply hm.2
      have e : (LC.ϖ v)⁻¹ = LC.ϖ v ^ (j : ℤ) * (LC.ϖ v ^ ((j + 1 : ℕ) : ℤ))⁻¹ := by push_cast; group
      rw [e, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
      exact mul_mem (pow_mem hm.1 j) h2
  · rcases j with _ | j
    · rfl
    · exfalso
      apply hm.2
      have e : (LC.ϖ v)⁻¹ = LC.ϖ v ^ (j : ℤ) * LC.ϖ v ^ (-((j + 1 : ℕ) : ℤ)) := by push_cast; group
      rw [e, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
      exact mul_mem (pow_mem hm.1 j) h1

theorem zpow_unit (v : LC.V) (k : ℤ) (u : (LC.Ov v)ˣ)
    (h : ((LC.ϖ v ^ k : (LC.K v)ˣ) : LC.K v) = ((u : LC.Ov v) : LC.K v)) : k = 0 := by
  refine zpow_unit' v k (h ▸ (u : LC.Ov v).2) ?_
  have e1 : ((((u⁻¹ : (LC.Ov v)ˣ) : LC.Ov v) : LC.K v)) * ((u : LC.Ov v) : LC.K v) = 1 := by
    rw [← MulMemClass.coe_mul]; simp
  rw [Units.val_inv_eq_inv_val, h, ← eq_inv_of_mul_eq_one_left e1]
  exact ((u⁻¹ : (LC.Ov v)ˣ) : LC.Ov v).2

theorem sum_eq (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LC) {δ δ' : LB.IwahoriTorusMonoid} (h : LB.cls δ = LB.cls δ') (a b : LC.V → Fin LB.m → ℤ)
    (ha : (Dc.φ δ : LC.G LB.m) = LC.tor a) (hb : (Dc.φ δ' : LC.G LB.m) = LC.tor b) (v : LC.V) :
    ∑ i, a v i = ∑ i, b v i := by
  obtain ⟨u, hu⟩ := detAssociatedAtPlaces_of_cls_eq Dc h v
  rw [← det_phi, ← det_phi, ha, hb, det_tor, det_tor] at hu
  have : ((LC.ϖ v ^ (∑ i, b v i - ∑ i, a v i) : (LC.K v)ˣ) : LC.K v) = ((u : LC.Ov v) : LC.K v) := by
    rw [zpow_sub, Units.val_mul, hu, Units.val_inv_eq_inv_val, mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), mul_one]
  have := zpow_unit v _ u this
  omega

end PlaceResidueDegrees
end ChangeOfWeight
end
end
section

open scoped Classical Matrix

noncomputable section
namespace ChangeOfWeight
namespace PlaceResidueDegrees

theorem card_lt (m i : ℕ) (h : i ≤ m) : (Finset.univ.filter (fun a : Fin m => a.val < i)).card = i := by
  have : Finset.univ.filter (fun a : Fin m => a.val < i) = (Finset.univ : Finset (Fin i)).map (Fin.castLEEmb h) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun ha => ⟨⟨a.val, ha⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.2⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

def fundamentalCoweightAt {V : Type} (m : ℕ) (v : V) (i : ℕ) : V → Fin m → ℤ := fun v' a => if v' = v ∧ a.val < i then 1 else 0

theorem ind_dom {V : Type} (m : ℕ) (v : V) (i : ℕ) (v' : V) : Antitone (fundamentalCoweightAt m v i v') ∧ 0 ≤ fundamentalCoweightAt m v i v' := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · simp only [fundamentalCoweightAt]
    split_ifs with h1 h2 <;> first | exact le_refl _ | omega | (exfalso; exact h2 ⟨h1.1, lt_of_le_of_lt (Fin.le_def.1 hab) h1.2⟩)
  · simp only [fundamentalCoweightAt, Pi.zero_apply]; split_ifs <;> omega

theorem sum_ind {V : Type} (m : ℕ) (v : V) (i : ℕ) (hi : i ≤ m) (v' : V) :
    ∑ a, fundamentalCoweightAt m v i v' a = if v' = v then (i : ℤ) else 0 := by
  by_cases h : v' = v
  · simp only [fundamentalCoweightAt, h, true_and, if_true]
    rw [Finset.sum_boole, card_lt m i hi]
  · simp [fundamentalCoweightAt, h]

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E}

def DominantTorusInImage (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LC) : Prop :=
  ∀ a : LC.V → Fin LB.m → ℤ, (∀ v, Antitone (a v) ∧ 0 ≤ a v) → ∃ δ : LB.IwahoriTorusMonoid, (Dc.φ δ : LC.G LB.m) = LC.tor a
def HasDominantTorusRepresentatives (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LC) : Prop :=
  ∀ t : LB.IwahoriDoubleCoset₃, ∃ (δ : LB.IwahoriTorusMonoid) (a : LC.V → Fin LB.m → ℤ), LB.cls δ = t ∧ (∀ v, Antitone (a v) ∧ 0 ≤ a v) ∧
    (Dc.φ δ : LC.G LB.m) = LC.tor a

variable (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LC)

def uniformizerDiagonalRepresentative (hA : DominantTorusInImage Dc) (v : LC.V) (i : ℕ) : LB.IwahoriTorusMonoid := (hA (fundamentalCoweightAt LB.m v i) (ind_dom LB.m v i)).choose

theorem phi_uniformizerDiagonalRepresentative (hA : DominantTorusInImage Dc) (v : LC.V) (i : ℕ) :
    (Dc.φ (uniformizerDiagonalRepresentative Dc hA v i) : LC.G LB.m) = LC.tor (fundamentalCoweightAt LB.m v i) :=
  (hA (fundamentalCoweightAt LB.m v i) (ind_dom LB.m v i)).choose_spec

def torusElementClass (hA : DominantTorusInImage Dc) (v : LC.V) (i : ℕ) : LB.IwahoriDoubleCoset₃ := LB.cls (uniformizerDiagonalRepresentative Dc hA v i)

theorem tUc_inj (hA : DominantTorusInImage Dc) {v v' : LC.V} {i i' : ℕ} (hi : i ≤ LB.m) (hi' : i' ≤ LB.m)
    (h : torusElementClass Dc hA v i = torusElementClass Dc hA v' i') : i = i' ∧ (i = 0 ∨ v = v') := by
  have s := sum_eq Dc h _ _ (phi_uniformizerDiagonalRepresentative Dc hA v i) (phi_uniformizerDiagonalRepresentative Dc hA v' i')
  have s1 := s v
  have s2 := s v'
  rw [sum_ind _ _ _ hi, sum_ind _ _ _ hi'] at s1 s2
  by_cases hv : v = v'
  · subst hv
    simp only [if_true] at s1
    exact ⟨by exact_mod_cast s1, Or.inr rfl⟩
  · have hv' : v' ≠ v := fun e => hv e.symm
    simp only [hv, hv', if_true, if_false] at s1 s2
    exact ⟨by omega, Or.inl (by omega)⟩

end PlaceResidueDegrees
end ChangeOfWeight
end
end
section

open scoped Classical Matrix

noncomputable section
namespace ChangeOfWeight
namespace PlaceResidueDegrees

def aExt {m : ℕ} (a : Fin m → ℤ) (k : ℕ) : ℤ := if h : k < m then a ⟨k, h⟩ else 0
def consecutiveJump {m : ℕ} (a : Fin m → ℤ) (i : Fin (m + 1)) : ℕ :=
  if i.val = 0 then 0 else (aExt a (i.val - 1) - aExt a i.val).toNat

theorem sum_range_ite_telescope (f : ℕ → ℤ) (k : ℕ) : ∀ n, ∑ i ∈ Finset.range (n + 1), (if k < i then f (i - 1) - f i else 0) =
    if k < n then f k - f n else 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
    split_ifs <;> first | omega | (have : k = n := by omega); subst this; ring

theorem sum_dif {m : ℕ} (a : Fin m → ℤ) (ha : Antitone a) (h0 : 0 ≤ a) (k : Fin m) :
    ∑ i : Fin (m + 1), (if k.val < i.val then (consecutiveJump a i : ℤ) else 0) = a k := by
  have e : ∀ i : Fin (m + 1), (if k.val < i.val then (consecutiveJump a i : ℤ) else 0) =
      if k.val < i.val then aExt a (i.val - 1) - aExt a i.val else 0 := by
    intro i
    split_ifs with hk
    · have hi0 : i.val ≠ 0 := by omega
      simp only [consecutiveJump, hi0, if_false]
      apply Int.toNat_of_nonneg
      have hlt : i.val - 1 < m := by omega
      simp only [aExt, hlt, dite_true]
      by_cases him : i.val < m
      · simp only [him, dite_true, sub_nonneg]
        exact ha (Fin.mk_le_mk.2 (by omega))
      · simp only [him, dite_false, sub_zero]
        exact h0 _
    · rfl
  rw [Finset.sum_congr rfl fun i _ => e i]
  rw [Fin.sum_univ_eq_sum_range (fun i => if k.val < i then aExt a (i - 1) - aExt a i else 0), sum_range_ite_telescope]
  simp [aExt, k.2]

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LC)

def exFn (hA : DominantTorusInImage Dc) (hT : HasDominantTorusRepresentatives Dc) (t : LB.IwahoriDoubleCoset₃) (v' : LC.V) (i' : Fin (LB.m + 1)) : ℕ :=
  if h : ∃ v i, 0 < i ∧ i ≤ LB.m ∧ t = torusElementClass Dc hA v i then
    (if v' = h.choose ∧ i'.val = h.choose_spec.choose then 1 else 0)
  else if ∃ v, t = torusElementClass Dc hA v 0 then 0
  else consecutiveJump ((hT t).choose_spec.choose v') i'

theorem exFn_torusElementClass (hA : DominantTorusInImage Dc) (hT : HasDominantTorusRepresentatives Dc) (v : LC.V) (i : ℕ) (hi0 : 0 < i) (hi : i ≤ LB.m) (v' : LC.V)
    (i' : Fin (LB.m + 1)) : exFn Dc hA hT (torusElementClass Dc hA v i) v' i' = if v' = v ∧ i'.val = i then 1 else 0 := by
  have h : ∃ v₀ i₀, 0 < i₀ ∧ i₀ ≤ LB.m ∧ torusElementClass Dc hA v i = torusElementClass Dc hA v₀ i₀ := ⟨v, i, hi0, hi, rfl⟩
  rw [exFn, dif_pos h]
  obtain ⟨_, h2, h3⟩ := h.choose_spec.choose_spec
  obtain ⟨e1, e2⟩ := tUc_inj Dc hA hi h2 h3
  rcases e2 with e2 | e2
  · omega
  · rw [← e1, ← e2]

theorem exFn_torusElementClass_zero (hA : DominantTorusInImage Dc) (hT : HasDominantTorusRepresentatives Dc) (v v' : LC.V) (i' : Fin (LB.m + 1)) :
    exFn Dc hA hT (torusElementClass Dc hA v 0) v' i' = 0 := by
  rw [exFn, dif_neg, if_pos ⟨v, rfl⟩]
  rintro ⟨v₀, i₀, h1, h2, h3⟩
  have := (tUc_inj Dc hA (Nat.zero_le _) h2 h3).1
  omega

theorem exFn_apply_zero (hA : DominantTorusInImage Dc) (hT : HasDominantTorusRepresentatives Dc) (t : LB.IwahoriDoubleCoset₃) (v' : LC.V) : exFn Dc hA hT t v' 0 = 0 := by
  unfold exFn
  split_ifs with h1 h2 h3
  · have := h1.choose_spec.choose_spec.1
    simp only [Fin.val_zero] at h2
    omega
  · rfl
  · rfl
  · simp [consecutiveJump]

theorem exists_cls_eq_and_phi_eq_tor_exFn (hA : DominantTorusInImage Dc) (hT : HasDominantTorusRepresentatives Dc) (t : LB.IwahoriDoubleCoset₃) : ∃ δ : LB.IwahoriTorusMonoid, LB.cls δ = t ∧
    (Dc.φ δ : LC.G LB.m) = LC.tor fun v' a => ∑ i : Fin (LB.m + 1),
      if a.val < i.val then (exFn Dc hA hT t v' i : ℤ) else 0 := by
  by_cases h1 : ∃ v i, 0 < i ∧ i ≤ LB.m ∧ t = torusElementClass Dc hA v i
  · obtain ⟨v, i, hi0, hi, rfl⟩ := h1
    refine ⟨uniformizerDiagonalRepresentative Dc hA v i, rfl, ?_⟩
    rw [phi_uniformizerDiagonalRepresentative]
    congr 1
    funext v' a
    simp only [exFn_torusElementClass Dc hA hT v i hi0 hi]
    rw [Finset.sum_eq_single (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (LB.m + 1))]
    · simp only [fundamentalCoweightAt]
      split_ifs <;> simp_all
    · intro b _ hb
      have : b.val ≠ i := fun e => hb (Fin.ext e)
      simp [this]
    · simp
  · by_cases h2 : ∃ v, t = torusElementClass Dc hA v 0
    · obtain ⟨v, rfl⟩ := h2
      refine ⟨uniformizerDiagonalRepresentative Dc hA v 0, rfl, ?_⟩
      rw [phi_uniformizerDiagonalRepresentative]
      congr 1
      funext v' a
      simp [exFn_torusElementClass_zero, fundamentalCoweightAt]
    · obtain ⟨h3, h4, h5⟩ := (hT t).choose_spec.choose_spec
      refine ⟨(hT t).choose, h3, ?_⟩
      rw [h5]
      congr 1
      funext v' k
      have e : exFn Dc hA hT t v' = consecutiveJump ((hT t).choose_spec.choose v') := by
        funext i
        rw [exFn, dif_neg h1, if_neg h2]
      rw [e]
      exact (sum_dif _ (h4 v').1 (h4 v').2 k).symm

end PlaceResidueDegrees
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical Pointwise

noncomputable section
namespace ChangeOfWeight
namespace PlaceResidueDegrees
variable {l : ℕ} [Fact l.Prime]

theorem res_dec (j : Qb →+* Ql l) (P : Ideal Zb) (hP : PadicHodge.Ind j P) (γ : PadicHodge.Γ l) : PadicHodge.res j γ ∈ Dec P := by
  rw [Dec, MulAction.mem_stabilizer_iff]
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hP, hP, ← map_inv, coe_smul]
  show ‖j ((PadicHodge.res j γ⁻¹) (x : Qb))‖ < 1 ↔ ‖j (x : Qb)‖ < 1
  rw [PadicHodge.res_spec, PadicHodge.norm_gal]

theorem mem_locH_iff_fixes (j : Qb →+* Ql l) (k : Fld) (P : Ideal Zb) (hP : PadicHodge.Ind j P) (γ : PadicHodge.Γ l) :
    γ ∈ PadicHodge.localGaloisComap j k P ↔ ∀ x ∈ k, γ (j x) = j x := by
  rw [PadicHodge.localGaloisComap, Subgroup.mem_comap, AutomorphyLiftingStatement.loc, Subgroup.mem_inf, Gal, IntermediateField.mem_fixingSubgroup_iff]
  simp only [res_dec j P hP γ, true_and]
  refine forall₂_congr fun x _ => ?_
  rw [← PadicHodge.res_spec]
  exact j.injective.eq_iff.symm

end PlaceResidueDegrees
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical

noncomputable section
namespace ChangeOfWeight
namespace PlaceResidueDegrees
variable {l : ℕ} [Fact l.Prime] {K : Type} [Field K] [Algebra ℚ_[l] K] (Φ : K →ₐ[ℚ_[l]] Ql l) (S : Set (Ql l))

theorem range_eq (hS1 : S ⊆ Φ.fieldRange) (hS2 : ∀ y, Φ y ∈ IntermediateField.adjoin ℚ_[l] S) :
    Φ.fieldRange = IntermediateField.adjoin ℚ_[l] S := by
  refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 hS1)
  rintro _ ⟨y, rfl⟩
  exact hS2 y

theorem fd_range [FiniteDimensional ℚ_[l] K] : FiniteDimensional ℚ_[l] Φ.fieldRange :=
  (AlgEquiv.ofInjectiveField Φ).toLinearEquiv.finiteDimensional

theorem fix_eq (hS1 : S ⊆ Φ.fieldRange) (hS2 : ∀ y, Φ y ∈ IntermediateField.adjoin ℚ_[l] S)
    (H : Subgroup (PadicHodge.Γ l)) (hH : ∀ γ, γ ∈ H ↔ ∀ s ∈ S, γ s = s) : H = Φ.fieldRange.fixingSubgroup := by
  apply le_antisymm
  · rw [← IntermediateField.le_iff_le, range_eq Φ S hS1 hS2, IntermediateField.adjoin_le_iff]
    intro s hs
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro h hh
    exact (hH h).1 hh s hs
  · intro γ hγ
    rw [hH]
    intro s hs
    exact (IntermediateField.mem_fixingSubgroup_iff _ γ).1 hγ s (hS1 hs)

theorem fixed_mem (hS1 : S ⊆ Φ.fieldRange) (hS2 : ∀ y, Φ y ∈ IntermediateField.adjoin ℚ_[l] S)
    (H : Subgroup (PadicHodge.Γ l)) (hH : ∀ γ, γ ∈ H ↔ ∀ s ∈ S, γ s = s) (a : Ql l) (ha : ∀ h ∈ H, h a = a) :
    a ∈ Φ.fieldRange := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup Φ.fieldRange, ← fix_eq Φ S hS1 hS2 H hH,
    IntermediateField.mem_fixedField_iff]
  exact ha

theorem open_H [FiniteDimensional ℚ_[l] K] (hS1 : S ⊆ Φ.fieldRange)
    (hS2 : ∀ y, Φ y ∈ IntermediateField.adjoin ℚ_[l] S)
    (H : Subgroup (PadicHodge.Γ l)) (hH : ∀ γ, γ ∈ H ↔ ∀ s ∈ S, γ s = s) : IsOpen (H : Set (PadicHodge.Γ l)) := by
  have := fd_range Φ
  rw [fix_eq Φ S hS1 hS2 H hH]
  exact IntermediateField.fixingSubgroup_isOpen _

theorem ext_gal (ψ : K →ₐ[ℚ_[l]] Ql l) : ∃ δ : PadicHodge.Γ l, ∀ y, δ (Φ y) = ψ y := by
  let φ : Φ.fieldRange →ₐ[ℚ_[l]] Ql l := ψ.comp (AlgEquiv.ofInjectiveField Φ).symm.toAlgHom
  let f : Ql l →ₐ[ℚ_[l]] Ql l := φ.liftNormal (Ql l)
  refine ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), fun y => ?_⟩
  have e : (⟨Φ y, y, rfl⟩ : Φ.fieldRange) = AlgEquiv.ofInjectiveField Φ y := rfl
  show f (algebraMap Φ.fieldRange (Ql l) ⟨Φ y, y, rfl⟩) = ψ y
  rw [AlgHom.liftNormal_commutes]
  simp only [φ, e, Algebra.algebraMap_self, RingHom.id_apply]
  exact congrArg ψ ((AlgEquiv.ofInjectiveField Φ).symm_apply_apply y)

end PlaceResidueDegrees
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsDedekindDomain
open AdelicSymplecticBasics (Fv)
open scoped Classical Pointwise

set_option linter.unusedSectionVars false
noncomputable section
namespace ChangeOfWeight
namespace PlaceResidueDegrees
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {m : ℕ}
  {LA : Classicality.LocalDataAtPrime l (OE E) E} {pa : LA.V → AdelicSymplecticBasics.Pl L} {κa : ∀ v, LA.K v ≃+* Fv L (pa v)} {D : GlobalLiftingData l E m} {cx : G}
  (j₀ : D.T → Bool → Qb →+* Ql l) (hj₀ : ∀ P : D.T, (l : Zb) ∈ P.1 → ∀ b, PadicHodge.Ind (j₀ P b) P.1)
  (hF : PlaceLocalFieldProperties LA pa κa D cx)

def ΦTv (v : LA.V) : LA.K v →ₐ[ℚ_[l]] Ql l := (hF.cpl v (embeddingOfPlace j₀ hF v) (mem_asIdeal_iff_norm_embeddingOfPlace_lt_one j₀ hj₀ hF v)).choose

theorem ΦT_one (v : LA.V) (x : L) : ΦTv j₀ hj₀ hF v ((κa v).symm (algebraMap L _ x)) = embeddingOfPlace j₀ hF v x :=
  (hF.cpl v (embeddingOfPlace j₀ hF v) (mem_asIdeal_iff_norm_embeddingOfPlace_lt_one j₀ hj₀ hF v)).choose_spec.1 x

theorem ΦT_two (v : LA.V) (y : LA.K v) :
    ΦTv j₀ hj₀ hF v y ∈ IntermediateField.adjoin ℚ_[l] (Set.range fun x : L => embeddingOfPlace j₀ hF v x) :=
  (hF.cpl v (embeddingOfPlace j₀ hF v) (mem_asIdeal_iff_norm_embeddingOfPlace_lt_one j₀ hj₀ hF v)).choose_spec.2 y

theorem sub_range (v : LA.V) :
    (Set.range fun x : L => embeddingOfPlace j₀ hF v x) ⊆ (ΦTv j₀ hj₀ hF v).fieldRange := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ΦT_one j₀ hj₀ hF v x⟩

abbrev HTv (v : LA.V) : Subgroup (PadicHodge.Γ l) := PadicHodge.localGaloisComap (j₀ (primeOverPlace hF v) (blockOfPlace hF v)) L (primeOverPlace hF v).1

include hj₀ in
theorem mem_HT (hc : AutomorphicRepresentationsGL.IsCx cx) (v : LA.V) (γ : PadicHodge.Γ l) :
    γ ∈ HTv j₀ hF v ↔ ∀ s ∈ Set.range (fun x : L => embeddingOfPlace j₀ hF v x), γ s = s := by
  rw [mem_locH_iff_fixes _ _ _ (hj₀ _ (l_pT hF v) (blockOfPlace hF v))]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, embeddingOfPlace_apply]
  cases blockOfPlace hF v
  · simp only [Bool.false_eq_true, if_false]
    constructor
    · intro h x
      exact h _ (isCx_apply_mem_cmField₂ hc x.2)
    · intro h y hy
      have := h ⟨cx y, isCx_apply_mem_cmField₂ hc hy⟩
      simp only at this
      rwa [show cx (cx y) = y from isCx_apply_apply hc ⟨y, hy⟩] at this
  · simp only [if_true]
    exact ⟨fun h x => h _ x.2, fun h y hy => h ⟨y, hy⟩⟩

theorem HT_eq (hc : AutomorphicRepresentationsGL.IsCx cx) (v : LA.V) : HTv j₀ hF v = (ΦTv j₀ hj₀ hF v).fieldRange.fixingSubgroup :=
  fix_eq _ _ (sub_range j₀ hj₀ hF v) (ΦT_two j₀ hj₀ hF v) _ (mem_HT j₀ hj₀ hF hc v)

theorem fixed_HT (hc : AutomorphicRepresentationsGL.IsCx cx) (v : LA.V) (a : Ql l) (ha : ∀ h ∈ HTv j₀ hF v, h a = a) :
    a ∈ (ΦTv j₀ hj₀ hF v).fieldRange :=
  fixed_mem _ _ (sub_range j₀ hj₀ hF v) (ΦT_two j₀ hj₀ hF v) _ (mem_HT j₀ hj₀ hF hc v) a ha

theorem fix_ΦT (hc : AutomorphicRepresentationsGL.IsCx cx) (v w : LA.V) (hw : w = v) (y : LA.K w) (h : PadicHodge.Γ l) (hh : h ∈ HTv j₀ hF v) :
    h (ΦTv j₀ hj₀ hF w y) = ΦTv j₀ hj₀ hF w y := by
  subst hw
  rw [HT_eq j₀ hj₀ hF hc] at hh
  exact (IntermediateField.mem_fixingSubgroup_iff _ h).1 hh _ ⟨y, rfl⟩

include hj₀ in
theorem open_HT (hc : AutomorphicRepresentationsGL.IsCx cx) (v : LA.V) : IsOpen (HTv j₀ hF v : Set (PadicHodge.Γ l)) := by
  have := finiteDimensional_localField LA v
  exact open_H _ _ (sub_range j₀ hj₀ hF v) (ΦT_two j₀ hj₀ hF v) _ (mem_HT j₀ hj₀ hF hc v)

end PlaceResidueDegrees
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsDedekindDomain
open AdelicSymplecticBasics (Fv)
open scoped Classical Pointwise

set_option linter.unusedSectionVars false
noncomputable section
namespace ChangeOfWeight
namespace PlaceResidueDegrees
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {m : ℕ}
  {LA : Classicality.LocalDataAtPrime l (OE E) E} {pa : LA.V → AdelicSymplecticBasics.Pl L} {κa : ∀ v, LA.K v ≃+* Fv L (pa v)} {D : GlobalLiftingData l E m} {cx : G}
  (j₀ : D.T → Bool → Qb →+* Ql l) (hj₀ : ∀ P : D.T, (l : Zb) ∈ P.1 → ∀ b, PadicHodge.Ind (j₀ P b) P.1)
  (hF : PlaceLocalFieldProperties LA pa κa D cx)
  (hinj : ∀ e e', LA.pl e = LA.pl e' → (∀ x : ∀ v, LA.K v, LA.τ e (x _) = LA.τ e' (x _)) → e = e')
  (hcard : ∀ v, (Finset.univ.filter fun e => LA.pl e = v).card = LA.d v)

def ψTv (δ : PadicHodge.Γ l) (w : LA.V) : LA.K w →ₐ[ℚ_[l]] Ql l := (δ : Ql l ≃ₐ[ℚ_[l]] Ql l).toAlgHom.comp (ΦTv j₀ hj₀ hF w)

def embeddingOverPlace (v : LA.V) (δ : PadicHodge.Γ l) : LA.Emb := (emb_ex LA hinj hcard (ψTv j₀ hj₀ hF δ) v).choose

theorem pl_embeddingOverPlace (v : LA.V) (δ : PadicHodge.Γ l) : LA.pl (embeddingOverPlace j₀ hj₀ hF hinj hcard v δ) = v :=
  (emb_ex LA hinj hcard (ψTv j₀ hj₀ hF δ) v).choose_spec.1

theorem embeddingOverPlace_apply (v : LA.V) (δ : PadicHodge.Γ l) (y : LA.K (LA.pl (embeddingOverPlace j₀ hj₀ hF hinj hcard v δ))) :
    ((LA.τ (embeddingOverPlace j₀ hj₀ hF hinj hcard v δ) y : E) : Ql l) = δ (ΦTv j₀ hj₀ hF _ y) :=
  (emb_ex LA hinj hcard (ψTv j₀ hj₀ hF δ) v).choose_spec.2 y

theorem embeddingOverPlace_eq_of_apply (v : LA.V) (δ : PadicHodge.Γ l) (e : LA.Emb) (he : LA.pl e = v)
    (hs : ∀ y : LA.K (LA.pl e), ((LA.τ e y : E) : Ql l) = δ (ΦTv j₀ hj₀ hF _ y)) :
    embeddingOverPlace j₀ hj₀ hF hinj hcard v δ = e :=
  emb_uniq LA hinj (ψTv j₀ hj₀ hF δ) ((pl_embeddingOverPlace j₀ hj₀ hF hinj hcard v δ).trans he.symm)
    (embeddingOverPlace_apply j₀ hj₀ hF hinj hcard v δ) hs

theorem same_of_em (hc : AutomorphicRepresentationsGL.IsCx cx) (v : LA.V) (δ δ' : PadicHodge.Γ l)
    (h : embeddingOverPlace j₀ hj₀ hF hinj hcard v δ = embeddingOverPlace j₀ hj₀ hF hinj hcard v δ') : Classicality.SameFixedFieldEmbedding (HTv j₀ hF v) δ δ' := by
  intro a ha
  obtain ⟨y, rfl⟩ := fixed_HT j₀ hj₀ hF hc v a ha
  have s1 := embeddingOverPlace_apply j₀ hj₀ hF hinj hcard v δ
  have s2 := embeddingOverPlace_apply j₀ hj₀ hF hinj hcard v δ'
  rw [← h] at s2
  have key : ∀ w (hw : LA.pl (embeddingOverPlace j₀ hj₀ hF hinj hcard v δ) = w) (y : LA.K w),
      δ (ΦTv j₀ hj₀ hF w y) = δ' (ΦTv j₀ hj₀ hF w y) := by
    intro w hw
    subst hw
    intro y
    rw [← s1, ← s2]
  exact key v (pl_embeddingOverPlace j₀ hj₀ hF hinj hcard v δ) y

theorem em_of_same (hc : AutomorphicRepresentationsGL.IsCx cx) (v : LA.V) (δ δ' : PadicHodge.Γ l) (h : Classicality.SameFixedFieldEmbedding (HTv j₀ hF v) δ δ') :
    embeddingOverPlace j₀ hj₀ hF hinj hcard v δ = embeddingOverPlace j₀ hj₀ hF hinj hcard v δ' := by
  apply embeddingOverPlace_eq_of_apply j₀ hj₀ hF hinj hcard v δ _ (pl_embeddingOverPlace j₀ hj₀ hF hinj hcard v δ')
  intro y
  rw [embeddingOverPlace_apply j₀ hj₀ hF hinj hcard v δ']
  exact (h _ fun h' hh' => fix_ΦT j₀ hj₀ hF hc v _ (pl_embeddingOverPlace j₀ hj₀ hF hinj hcard v δ') y h' hh').symm

theorem exists_embeddingOverPlace_eq (v : LA.V) (e : LA.Emb) (he : LA.pl e = v) : ∃ δ, embeddingOverPlace j₀ hj₀ hF hinj hcard v δ = e := by
  have := finiteDimensional_localField LA v
  obtain ⟨δ, hδ⟩ := ext_gal (ΦTv j₀ hj₀ hF v) (localEmbedding LA v ⟨e, he⟩)
  refine ⟨δ, embeddingOverPlace_eq_of_apply j₀ hj₀ hF hinj hcard v δ e he ?_⟩
  subst he
  intro y
  rw [hδ]
  rfl

def embeddingOverPlaceSection (v : LA.V) (e : LA.Emb) : PadicHodge.Γ l :=
  if h : ∃ δ, embeddingOverPlace j₀ hj₀ hF hinj hcard v δ = e then h.choose else 1

theorem embeddingOverPlace_section (v : LA.V) (e : LA.Emb) (he : LA.pl e = v) :
    embeddingOverPlace j₀ hj₀ hF hinj hcard v (embeddingOverPlaceSection j₀ hj₀ hF hinj hcard v e) = e := by
  rw [embeddingOverPlaceSection, dif_pos (exists_embeddingOverPlace_eq j₀ hj₀ hF hinj hcard v e he)]
  exact (exists_embeddingOverPlace_eq j₀ hj₀ hF hinj hcard v e he).choose_spec

def TTv (v : LA.V) : Finset (PadicHodge.Γ l) :=
  (Finset.univ.filter fun e => LA.pl e = v).image (embeddingOverPlaceSection j₀ hj₀ hF hinj hcard v)

theorem rep_TT (hc : AutomorphicRepresentationsGL.IsCx cx) (v : LA.V) (δ : PadicHodge.Γ l) :
    ∃! δ', δ' ∈ TTv j₀ hj₀ hF hinj hcard v ∧ Classicality.SameFixedFieldEmbedding (HTv j₀ hF v) δ δ' := by
  refine ⟨embeddingOverPlaceSection j₀ hj₀ hF hinj hcard v (embeddingOverPlace j₀ hj₀ hF hinj hcard v δ),
    ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, pl_embeddingOverPlace j₀ hj₀ hF hinj hcard v δ⟩),
      same_of_em j₀ hj₀ hF hinj hcard hc v _ _
        (embeddingOverPlace_section j₀ hj₀ hF hinj hcard v _ (pl_embeddingOverPlace j₀ hj₀ hF hinj hcard v δ)).symm⟩, ?_⟩
  rintro δ' ⟨hmem, hs⟩
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hmem
  have hpl := (Finset.mem_filter.1 he).2
  have := em_of_same j₀ hj₀ hF hinj hcard hc v _ _ hs
  rw [embeddingOverPlace_section j₀ hj₀ hF hinj hcard v e hpl] at this
  rw [this]

theorem card_TT (v : LA.V) : (TTv j₀ hj₀ hF hinj hcard v).card = LA.d v := by
  rw [TTv, Finset.card_image_of_injOn, hcard]
  intro e he e' he' h
  have h1 := embeddingOverPlace_section j₀ hj₀ hF hinj hcard v e (Finset.mem_filter.1 he).2
  have h2 := embeddingOverPlace_section j₀ hj₀ hF hinj hcard v e' (Finset.mem_filter.1 he').2
  rw [← h1, ← h2, h]

include hj₀ hinj hcard in
theorem big_TT (hc : AutomorphicRepresentationsGL.IsCx cx) (v : LA.V) : PeriodModule.Big (HTv j₀ hF v) E := by
  intro a ha γ
  obtain ⟨y, rfl⟩ := fixed_HT j₀ hj₀ hF hc v a ha
  have key : ∀ w (hw : LA.pl (embeddingOverPlace j₀ hj₀ hF hinj hcard v γ) = w) (y : LA.K w), γ (ΦTv j₀ hj₀ hF w y) ∈ E := by
    intro w hw
    subst hw
    intro y
    rw [← embeddingOverPlace_apply]
    exact SetLike.coe_mem _
  exact key v (pl_embeddingOverPlace j₀ hj₀ hF hinj hcard v γ) y

end PlaceResidueDegrees
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsDedekindDomain
open AdelicSymplecticBasics (Fv)
open scoped Classical Pointwise

set_option linter.unusedSectionVars false
noncomputable section
namespace ChangeOfWeight
namespace PlaceResidueDegrees
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {m : ℕ}
  {LA : Classicality.LocalDataAtPrime l (OE E) E} {pa : LA.V → AdelicSymplecticBasics.Pl L} {κa : ∀ v, LA.K v ≃+* Fv L (pa v)} {D : GlobalLiftingData l E m} {cx : G}
  (j₀ : D.T → Bool → Qb →+* Ql l) (hj₀ : ∀ P : D.T, (l : Zb) ∈ P.1 → ∀ b, PadicHodge.Ind (j₀ P b) P.1)
  (hF : PlaceLocalFieldProperties LA pa κa D cx)

def InducedPrimeAtPlace (v : LA.V) : Ideal Zb :=
  if blockOfPlace hF v then (primeOverPlace hF v).1 else (primeOverPlace hF v).1.comap (MulSemiringAction.toRingHom G Zb cx)

include hj₀ in
theorem ind_embeddingOfPlace_inducedPrimeAtPlace (v : LA.V) : PadicHodge.Ind (embeddingOfPlace j₀ hF v) (InducedPrimeAtPlace hF v) := by
  intro x
  unfold InducedPrimeAtPlace
  rw [embeddingOfPlace_apply]
  have h0 := hj₀ _ (l_pT hF v) (blockOfPlace hF v)
  revert h0
  cases blockOfPlace hF v
  · intro h0
    simp only [Bool.false_eq_true, if_false]
    rw [Ideal.mem_comap, h0]
    show ‖j₀ _ _ ((cx • x : Zb) : Qb)‖ < 1 ↔ _
    rw [coe_smul]
  · intro h0
    simp only [if_true]
    exact h0 x

include hj₀ in
theorem locH_embeddingOfPlace_eq (hc : AutomorphicRepresentationsGL.IsCx cx) (v : LA.V) : PadicHodge.localGaloisComap (embeddingOfPlace j₀ hF v) L (InducedPrimeAtPlace hF v) = HTv j₀ hF v := by
  ext γ
  rw [mem_locH_iff_fixes _ _ _ (ind_embeddingOfPlace_inducedPrimeAtPlace j₀ hj₀ hF v), mem_HT j₀ hj₀ hF hc v]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨fun h x => h _ x.2, fun h y hy => h ⟨y, hy⟩⟩

def residueDegreeAtPlace (v : LA.V) : ℕ := (hF.card v).choose

theorem card_residue_eq_pow_residueDegreeAtPlace (v : LA.V) :
    Nat.card (LA.Ov v ⧸ Ideal.span {(⟨LA.ϖ v, (LA.mem v).1⟩ : LA.Ov v)}) = l ^ residueDegreeAtPlace hF v :=
  (hF.card v).choose_spec

include hj₀ in
theorem rdx_residueDegreeAtPlace (hc : AutomorphicRepresentationsGL.IsCx cx) (v : LA.V) : PeriodModule.RDx (HTv j₀ hF v) (residueDegreeAtPlace hF v) := by
  rw [← locH_embeddingOfPlace_eq j₀ hj₀ hF hc v]
  exact (hF.rd v _ _ _ (mem_asIdeal_iff_norm_embeddingOfPlace_lt_one j₀ hj₀ hF v) (ind_embeddingOfPlace_inducedPrimeAtPlace j₀ hj₀ hF v) (card_residue_eq_pow_residueDegreeAtPlace hF v)).1

include hj₀ in
theorem abs_T (v : LA.V) (e : LA.Emb) (he : LA.pl e = v) :
    ‖((LA.τ e (LA.ϖ (LA.pl e) : LA.K (LA.pl e)) : E) : Ql l)‖ ^ LA.d v = ‖(l : Ql l)‖ ^ residueDegreeAtPlace hF v :=
  (hF.rd v _ _ _ (mem_asIdeal_iff_norm_embeddingOfPlace_lt_one j₀ hj₀ hF v) (ind_embeddingOfPlace_inducedPrimeAtPlace j₀ hj₀ hF v) (card_residue_eq_pow_residueDegreeAtPlace hF v)).2 e he

end PlaceResidueDegrees
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsDedekindDomain
open AdelicSymplecticBasics (Fv)
open scoped Classical Pointwise

noncomputable section
namespace ChangeOfWeight
open PlaceResidueDegrees in
theorem placeDatum_exists_holds : ChangeOfWeight.T.PlaceDataExists := by
  intro l _ E _ L _ _ O' LB LA pa κa Dc D cx j₀ hj₀ hOk hL hA hc _ _ hinj hT0 hA0 hcard hF
  have hAa : DominantTorusInImage Dc := hA0
  have hT : HasDominantTorusRepresentatives Dc := hT0
  let Pd : PlacesOverPData l LB.m D.R₀.R LB.Emb LB.IwahoriDoubleCoset₃ :=
    { V := LA.V
      k := L
      P := fun v => (primeOverPlace hF v).1
      j := fun v => j₀ (primeOverPlace hF v) (blockOfPlace hF v)
      f := residueDegreeAtPlace hF
      T := TTv j₀ hj₀ hF hinj hcard
      π := fun v δ => (((LB.τ (Dc.em.symm (embeddingOverPlace j₀ hj₀ hF hinj hcard v δ)) LB.ϖp : O') : E) : Ql l)
      em := fun v δ => Dc.em.symm (embeddingOverPlace j₀ hj₀ hF hinj hcard v δ)
      tU := fun v i => torusElementClass Dc hAa v i
      ex := exFn Dc hAa hT
      ρ := fun v h => if blockOfPlace hF v then (D.ρ (Sum.inl (primeOverPlace hF v)) h).toBlocks₁₁
        else (D.ρ (Sum.inl (primeOverPlace hF v)) h).toBlocks₂₂ }
  have hπ : ∀ v δ, Pd.π v δ = ((LA.τ (embeddingOverPlace j₀ hj₀ hF hinj hcard v δ)
      (LA.ϖ (LA.pl (embeddingOverPlace j₀ hj₀ hF hinj hcard v δ)) : LA.K (LA.pl (embeddingOverPlace j₀ hj₀ hF hinj hcard v δ))) : E) : Ql l) := by
    intro v δ
    show (((LB.τ (Dc.em.symm (embeddingOverPlace j₀ hj₀ hF hinj hcard v δ)) LB.ϖp : O') : E) : Ql l) = _
    rw [Dc.τ_eq, Equiv.apply_symm_apply, Dc.op_ϖ]
  let C : PlaceComparison Dc Pd :=
    { pv := Equiv.refl _
      tU := fun v i _ => ⟨uniformizerDiagonalRepresentative Dc hAa v i, rfl, by rw [phi_uniformizerDiagonalRepresentative]; rfl⟩
      ex := fun t => ⟨fun v => exFn_apply_zero Dc hAa hT t v, exists_cls_eq_and_phi_eq_tor_exFn Dc hAa hT t⟩
      em := fun v => by
        refine ⟨fun δ _ => ?_, fun δ hδ δ' hδ' h => ?_, fun e he => ?_⟩
        · show LA.pl (Dc.em (Dc.em.symm _)) = v
          rw [Equiv.apply_symm_apply, pl_embeddingOverPlace]
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hδ
          obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hδ'
          have h' := Dc.em.symm.injective h
          rw [embeddingOverPlace_section j₀ hj₀ hF hinj hcard v e (Finset.mem_filter.1 he).2,
            embeddingOverPlace_section j₀ hj₀ hF hinj hcard v e' (Finset.mem_filter.1 he').2] at h'
          rw [h']
        · refine ⟨embeddingOverPlaceSection j₀ hj₀ hF hinj hcard v (Dc.em e),
            Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩), ?_⟩
          show Dc.em.symm _ = e
          rw [embeddingOverPlace_section j₀ hj₀ hF hinj hcard v _ he, Equiv.symm_apply_apply]
      π := fun v δ _ => rfl
      q := fun v => card_residue_eq_pow_residueDegreeAtPlace hF v }
  let Gl : PlaceGaloisData pa κa Dc D cx Pd C :=
    { PT := primeOverPlace hF
      b := blockOfPlace hF
      jj := embeddingOfPlace j₀ hF
      hL := hL
      hk := rfl
      hP := fun v => rfl
      hρ := fun v h => rfl
      hj := fun v x => embeddingOfPlace_apply j₀ hF v x
      pl := fun v x => mem_asIdeal_iff_norm_embeddingOfPlace_lt_one j₀ hj₀ hF v x
      epl := fun v δ => by
        show LA.pl (Dc.em (Dc.em.symm _)) = v
        rw [Equiv.apply_symm_apply, pl_embeddingOverPlace]
      val := fun v δ x => by
        show ((LA.τ (Dc.em (Dc.em.symm (embeddingOverPlace j₀ hj₀ hF hinj hcard v δ))) _ : E) : Ql l) = _
        rw [Equiv.apply_symm_apply, embeddingOverPlace_apply, ΦT_one, pl_embeddingOverPlace]
      pair := fun v => by
        obtain ⟨v', h, _⟩ := pT_uniq j₀ hj₀ hOk hL hA hc hF (primeOverPlace hF v) (l_pT hF v) (!blockOfPlace hF v)
        exact ⟨v', h.1, h.2⟩ }
  refine ⟨Pd, C, Gl, ?_, fun v => rfl, l_pT hF, pT_uniq j₀ hj₀ hOk hL hA hc hF, ?_, ?_, ?_, ?_, ?_⟩
  · exact
      { ind := fun v => hj₀ _ (l_pT hF v) (blockOfPlace hF v)
        fd := inferInstanceAs (FiniteDimensional ℚ L)
        big := fun v => big_TT j₀ hj₀ hF hinj hcard hc v
        emb := fun v =>
          { op := open_HT j₀ hj₀ hF hc v
            rd := rdx_residueDegreeAtPlace j₀ hj₀ hF hc v
            rep := rep_TT j₀ hj₀ hF hinj hcard hc v
            abs := fun δ _ => by
              rw [hπ, card_TT]
              exact abs_T j₀ hj₀ hF v _ (pl_embeddingOverPlace j₀ hj₀ hF hinj hcard v δ) }
        mem := fun v δ _ => SetLike.coe_mem _
        same := fun v δ δ' h => congrArg Dc.em.symm (em_of_same j₀ hj₀ hF hinj hcard hc v δ δ' h) }
  · intro v δ δ' h
    exact same_of_em j₀ hj₀ hF hinj hcard hc v δ δ' (Dc.em.symm.injective h)
  · intro v δ _
    rw [hπ]
    intro h0
    rw [ZeroMemClass.coe_eq_zero] at h0
    exact Units.ne_zero _ ((map_eq_zero_iff _ (RingHom.injective (LA.τ (embeddingOverPlace j₀ hj₀ hF hinj hcard v δ)).toRingHom)).1 h0)
  · intro v v' i i' hi h
    obtain ⟨e1, e2⟩ := tUc_inj Dc hAa (Nat.lt_succ_iff.1 i.2) (Nat.lt_succ_iff.1 i'.2) h
    rcases e2 with e2 | e2
    · omega
    · exact ⟨e2, Fin.ext e1⟩
  · intro v i v' i' hi
    show exFn Dc hAa hT (torusElementClass Dc hAa v i) v' i' = _
    rw [exFn_torusElementClass Dc hAa hT v i hi (Nat.lt_succ_iff.1 i.2)]
    simp only [Fin.ext_iff]
  · intro v v' i'
    exact exFn_torusElementClass_zero Dc hAa hT v v' i'

end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical Matrix

noncomputable section
namespace ChangeOfWeight.LoSl
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
  [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)

def MatchesRationalMatrix (γ : GLq L Rank.r) (g : LB.IntegralMatrix₂) : Prop :=
  ∀ v a b, (W.j (rationalToAdelicGL₅ L Rank.r γ) v).val a b = (W.D.op (g a b) v : W.LA.K v)

theorem int_ent {J' : LvJ L Rank.r} (hJ' : ∀ w ∈ UnitaryTraceFormula.ovP L l, J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r))
    (γ : NormFunctor.levelArithmeticSubgroup l J') (v : W.LA.V) (a b : Fin LB.m) :
    (W.j (rationalToAdelicGL₅ L Rank.r γ) v).val a b ∈ W.LA.Ov v := by
  rw [W.loc.int, W.hj]
  have hw : W.pa v ∈ UnitaryTraceFormula.ovP L l := (W.loc.mem _).2 ⟨v, rfl⟩
  have hγ := γ.2
  simp only [NormFunctor.levelArithmeticSubgroup, Subgroup.mem_iInf] at hγ
  have h1 := hγ (W.pa v) hw
  rw [Subgroup.mem_comap] at h1
  rw [hJ' _ hw] at h1
  have h2 := (SymplecticTransfer.mem_integralGLSubgroup.1 h1).1 (a.cast W.rk) (b.cast W.rk)
  exact Valued.toNormedField.norm_le_one_iff.1 h2

variable {J' : LvJ L Rank.r} (hJ' : ∀ w ∈ UnitaryTraceFormula.ovP L l, J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r))

def matchingIntegralMatrix (γ : NormFunctor.levelArithmeticSubgroup l J') : LB.IntegralMatrix₂ :=
  fun a b => W.D.op.symm (fun v => ⟨(W.j (rationalToAdelicGL₅ L Rank.r γ) v).val a b, int_ent W hJ' γ v a b⟩)

theorem matchesRationalMatrix_gOfM (γ : NormFunctor.levelArithmeticSubgroup l J') : MatchesRationalMatrix W γ (matchingIntegralMatrix W hJ' γ) := by
  intro v a b
  simp only [matchingIntegralMatrix, RingEquiv.apply_symm_apply]

theorem matchesRationalMatrix_unique {γ : GLq L Rank.r} {g g' : LB.IntegralMatrix₂} (h : MatchesRationalMatrix W γ g) (h' : MatchesRationalMatrix W γ g') : g = g' := by
  ext a b
  apply W.D.op.injective
  funext v
  apply Subtype.ext
  rw [← h v a b, ← h' v a b]

theorem matchesRationalMatrix_mul {γ γ' : GLq L Rank.r} {g g' : LB.IntegralMatrix₂} (h : MatchesRationalMatrix W γ g) (h' : MatchesRationalMatrix W γ' g') :
    MatchesRationalMatrix W (γ * γ') (g * g') := by
  intro v a b
  rw [map_mul, map_mul, Pi.mul_apply, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  simp only [map_mul, Finset.sum_apply, Pi.mul_apply]
  push_cast
  simp only [h v, h' v]

theorem matchesRationalMatrix_one : MatchesRationalMatrix W (1 : GLq L Rank.r) (1 : LB.IntegralMatrix₂) := by
  intro v a b
  rw [map_one, map_one, Pi.one_apply, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem gOf_unit (γ : NormFunctor.levelArithmeticSubgroup l J') : IsUnit (matchingIntegralMatrix W hJ' γ).det := by
  have h1 := matchesRationalMatrix_mul W (matchesRationalMatrix_gOfM W hJ' γ) (matchesRationalMatrix_gOfM W hJ' γ⁻¹)
  have e : ((γ : GLq L Rank.r) * ((γ⁻¹ : NormFunctor.levelArithmeticSubgroup l J') : GLq L Rank.r)) = 1 := by
    rw [Subgroup.coe_inv, mul_inv_cancel]
  rw [e] at h1
  have h2 := matchesRationalMatrix_unique W h1 (matchesRationalMatrix_one W)
  exact IsUnit.of_mul_eq_one (matchingIntegralMatrix W hJ' γ⁻¹).det (by rw [← Matrix.det_mul, h2, Matrix.det_one])

theorem gOf_mem (γ : NormFunctor.levelArithmeticSubgroup l J') : matchingIntegralMatrix W hJ' γ ∈ LB.UniformiserPowerDetMonoid :=
  ⟨0, by rw [pow_zero]; exact (gOf_unit W hJ' γ).dvd⟩
omit [IsCMField L] in
theorem cmp_rat_ent (w : AdelicSymplecticBasics.Pl L) (γ : GLq L Rank.r) (r s : Fin Rank.r) :
    (localComponentGL w (rationalToAdelicGL₅ L Rank.r γ)).val r s = algebraMap L (Fv L w) (γ.val r s) := rfl

theorem tau_apply_eq_of_matchesRationalMatrix (eb : LB.Emb ≃ (L →+* Ql l))
    (heb : ∀ e (x : L), eb e x = ((W.LA.τ (W.D.em e) ((W.κa _).symm (algebraMap L _ x)) : E) : Ql l))
    {γ : GLq L Rank.r} {g : LB.IntegralMatrix₂} (h : MatchesRationalMatrix W γ g) (e : LB.Emb) (a b : Fin LB.m) :
    (((LB.τ e (g a b) : O') : E) : Ql l) = eb e (γ.val (a.cast W.rk) (b.cast W.rk)) := by
  have key : (W.j (rationalToAdelicGL₅ L Rank.r γ) (W.LA.pl (W.D.em e))).val a b =
      (W.κa _).symm (algebraMap L _ (γ.val (a.cast W.rk) (b.cast W.rk))) := by
    apply (W.κa _).injective
    rw [RingEquiv.apply_symm_apply, W.hj]
    exact cmp_rat_ent _ _ _ _
  rw [heb, W.D.τ_eq, ← h, key]
end
end ChangeOfWeight.LoSl
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ)

noncomputable section
namespace ChangeOfWeight

theorem stdLatHolds : T.StdLat := by
  have hW : T.WeightDatumAssembly := weightDatumAssembly_holds
  intro _ l _ E L _ _ q U Λ 𝒬 J J' hA _ O' _ LB 𝔇 W ι eb s ϖ A _ _ _ I lam V' hL hlam heb hJ' hV
  have : CharZero E := (algebraMap E (Ql l)).charZero
  set j : E →+* ℂ := (ι : Ql l →+* ℂ).comp (algebraMap E (Ql l)) with hj
  let post : (L →+* Ql l) ≃ (L →+* ℂ) :=
    { toFun := fun f => (ι : Ql l →+* ℂ).comp f
      invFun := fun f => (ι.symm : ℂ →+* Ql l).comp f
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp }
  set σ : LB.Emb ≃ (L →+* ℂ) := eb.trans post with hσ
  let gs : NormFunctor.levelArithmeticSubgroup l J' → LB.UniformiserPowerDetMonoid := fun γ => ⟨LoSl.matchingIntegralMatrix W hJ' γ, LoSl.gOf_mem W hJ' γ⟩
  have hgs : ∀ γ e a b, j (LB.τ e ((gs γ).1 a b) : E) =
      σ e ((γ : GLq L Rank.r).val (a.cast W.rk) (b.cast W.rk)) := by
    intro γ e a b
    have := LoSl.tau_apply_eq_of_matchesRationalMatrix W eb heb (LoSl.matchesRationalMatrix_gOfM W hJ' γ) e a b
    exact congrArg ι this
  obtain ⟨d, Wm, ρC, eV, hwt, hlat, hact⟩ := LoSl.asmCore hW LB s ϖ hL lam hlam I V' hV L Rank.r W.rk σ j _ gs hgs
    (fun γ => LoSl.gOf_unit W hJ' γ)
  let Wmf : NormFunctor.levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E) :=
    ((W.D.oe.symm : O' →+* OE E).mapMatrix).toMonoidHom.comp Wm
  have hjx : ∀ x : O', j (x : E) = ι ((W.D.oe.symm x : OE E) : Ql l) := by
    intro x
    conv_lhs => rw [← W.D.oe.apply_symm_apply x]
    rw [W.D.coe_integerMap_eq_algebraMap]
    rfl
  refine ⟨d, Wmf, ρC, fun τ i => lam (σ.symm τ) (i.cast W.rk.symm), eV, hwt, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨LinearEquiv.refl ℂ _, fun γ v => ?_⟩
    simp only [LinearEquiv.refl_apply]
    rw [hlat γ v]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.comp_apply, Subring.coe_subtype, Wmf,
      MonoidHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact hjx _
  · intro e i
    show lam (σ.symm (σ e)) _ = _
    rw [Equiv.symm_apply_apply]
  · intro τ i i' h
    exact hlam _ (by rw [Fin.le_def] at h ⊢; simpa using h)
  · intro B hB τ i
    exact hB _ _
  · intro γ g hg x
    have e1 : g = gs γ := Subtype.ext (LoSl.matchesRationalMatrix_unique W hg (LoSl.matchesRationalMatrix_gOfM W hJ' γ))
    subst e1
    rw [hact γ x]
    congr 1
    ext a b
    simp only [Matrix.map_apply, Wmf, MonoidHom.coe_comp, Function.comp_apply]
    exact congrArg (algebraMap O' (A ⧸ I)) (W.D.oe.apply_symm_apply (Wm γ a b)).symm

end ChangeOfWeight

end
end

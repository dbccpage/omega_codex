import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks
section

open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel)
open scoped Classical

noncomputable section
namespace UnitaryCusps
namespace IwahoriCompletionComparison
def iwahoriGenerators₂ {K : Type} [Field K] (O : ValuationSubring K) (ϖ : Kˣ) (n : ℕ) : Set (GL (Fin n) K) :=
  {g | ∀ i j, g.val i j ∈ O ∧ g⁻¹.val i j ∈ O ∧ (j < i → g.val i j * ((ϖ⁻¹ : Kˣ) : K) ∈ O)}

theorem one_mem_iwahoriGenerators {K : Type} [Field K] (O : ValuationSubring K) (ϖ : Kˣ) (n : ℕ) : (1 : GL (Fin n) K) ∈ iwahoriGenerators₂ O ϖ n := by
  intro i j
  refine ⟨?_, ?_, fun h => ?_⟩
  · by_cases h : i = j <;> simp [h, O.one_mem, O.zero_mem]
  · by_cases h : i = j <;> simp [h, O.one_mem, O.zero_mem]
  · simp [(ne_of_lt h).symm, O.zero_mem]

theorem mem_iwahori_pi_iff {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (Lc : Classicality.LocalDataAtPrime p O E)
    (n : ℕ) (x : Lc.G n) : x ∈ Lc.SemilocalIwahoriSubgroup n ↔ ∀ v, x v ∈ Subgroup.closure (iwahoriGenerators₂ (Lc.Ov v) (Lc.ϖ v) n) := by
  constructor
  · intro h
    have hle : Lc.SemilocalIwahoriSubgroup n ≤ Subgroup.pi Set.univ fun v => Subgroup.closure (iwahoriGenerators₂ (Lc.Ov v) (Lc.ϖ v) n) := by
      refine Subgroup.closure_le _ |>.2 fun g hg v _ => Subgroup.subset_closure fun i j => hg v i j
    exact fun v => hle h v (Set.mem_univ v)
  · intro h
    have hle : Subgroup.pi Set.univ (fun v => Subgroup.closure (iwahoriGenerators₂ (Lc.Ov v) (Lc.ϖ v) n)) ≤ Lc.SemilocalIwahoriSubgroup n := by
      rw [Subgroup.pi_le_iff]
      intro v
      rw [MonoidHom.map_closure]
      refine Subgroup.closure_le _ |>.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      refine Subgroup.subset_closure fun u i j => ?_
      by_cases hu : u = v
      · subst hu; simpa using hg i j
      · simpa [Pi.mulSingle_eq_of_ne hu] using one_mem_iwahoriGenerators (Lc.Ov u) (Lc.ϖ u) n i j
    exact hle fun v _ => h v

section map
variable {L : Fld} [NumberField L] {w : Pl L} {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} (κ : K ≃+* Fv L w)
  (hint : ∀ x, x ∈ O ↔ Valued.v (κ x) ≤ 1) (hϖ : ‖κ (ϖ : K)‖ = (SymplecticTransfer.qv w)⁻¹)
include hint hϖ

theorem map_mem_integral_iwahori_of_mem_iwGen {n : ℕ} {g : GL (Fin n) K} (hg : g ∈ iwahoriGenerators₂ O ϖ n) :
    GeneralLinearGroup.map κ.toRingHom g ∈ {g | g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧ ∀ a b, b < a → ‖g.val a b‖ < 1} := by
  have hn : ∀ x, x ∈ O → ‖κ x‖ ≤ 1 := fun x hx => (Valued.toNormedField.norm_le_one_iff).2 ((hint x).1 hx)
  refine ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => hn _ (hg i j).1, fun i j => ?_⟩, fun a b hab => ?_⟩
  · rw [← map_inv]; exact hn _ (hg i j).2.1
  · have e : g.val a b = (g.val a b * ((ϖ⁻¹ : Kˣ) : K)) * (ϖ : K) := by
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    show ‖κ (g.val a b)‖ < 1
    rw [e, map_mul, norm_mul, hϖ]
    calc _ ≤ 1 * (SymplecticTransfer.qv w)⁻¹ := mul_le_mul_of_nonneg_right (hn _ ((hg a b).2.2 hab)) (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le)
      _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)

theorem map_symm_mem_iwGen {n : ℕ} {g : GL (Fin n) (Fv L w)} (hg : g ∈ {g | g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧ ∀ a b, b < a → ‖g.val a b‖ < 1}) :
    GeneralLinearGroup.map κ.symm.toRingHom g ∈ iwahoriGenerators₂ O ϖ n := by
  have hn : ∀ y : Fv L w, ‖y‖ ≤ 1 → κ.symm y ∈ O := fun y hy =>
    (hint _).2 (by rw [RingEquiv.apply_symm_apply]; exact (Valued.toNormedField.norm_le_one_iff).1 hy)
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hg.1
  refine fun i j => ⟨hn _ (h1 i j), ?_, fun hji => ?_⟩
  · rw [← map_inv]; exact hn _ (h2 i j)
  · refine (hint _).2 ((Valued.toNormedField.norm_le_one_iff).1 ?_)
    show ‖κ (κ.symm (g.val i j) * ((ϖ⁻¹ : Kˣ) : K))‖ ≤ 1
    have hu : κ ((ϖ⁻¹ : Kˣ) : K) = (κ (ϖ : K))⁻¹ := by
      rw [← map_inv₀, Units.val_inv_eq_inv_val]
    rw [map_mul, RingEquiv.apply_symm_apply, hu, norm_mul, norm_inv, hϖ, inv_inv]
    have := (SymplecticTransfer.norm_lt_one_iff _).1 (hg.2 i j hji)
    calc _ ≤ (SymplecticTransfer.qv w)⁻¹ * SymplecticTransfer.qv w := mul_le_mul_of_nonneg_right this (SymplecticTransfer.residueCard_pos₃ w).le
      _ = 1 := inv_mul_cancel₀ (SymplecticTransfer.residueCard_ne_zero₄ w)

theorem mem_closure_iwahoriGenerators_iff_map_mem {n : ℕ} (x : GL (Fin n) K) :
    x ∈ Subgroup.closure (iwahoriGenerators₂ O ϖ n) ↔ GeneralLinearGroup.map κ.toRingHom x ∈ AutomorphicRepresentationsGL.Iw w n := by
  constructor
  · intro hx
    have : GeneralLinearGroup.map κ.toRingHom x ∈ (Subgroup.closure (iwahoriGenerators₂ O ϖ n)).map (GeneralLinearGroup.map κ.toRingHom) :=
      ⟨x, hx, rfl⟩
    rw [MonoidHom.map_closure] at this
    refine Subgroup.closure_mono ?_ this
    rintro _ ⟨g, hg, rfl⟩
    exact map_mem_integral_iwahori_of_mem_iwGen κ hint hϖ hg
  · intro hx
    have : GeneralLinearGroup.map κ.symm.toRingHom (GeneralLinearGroup.map κ.toRingHom x) ∈
        (AutomorphicRepresentationsGL.Iw w n).map (GeneralLinearGroup.map κ.symm.toRingHom) := ⟨_, hx, rfl⟩
    have e : GeneralLinearGroup.map κ.symm.toRingHom (GeneralLinearGroup.map κ.toRingHom x) = x := by
      ext i j; simp [GeneralLinearGroup.map]
    rw [e, AutomorphicRepresentationsGL.Iw, MonoidHom.map_closure] at this
    refine Subgroup.closure_mono ?_ this
    rintro _ ⟨g, hg, rfl⟩
    exact map_symm_mem_iwGen κ hint hϖ hg
end map
end IwahoriCompletionComparison
end UnitaryCusps
end
end
section

open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel)
open scoped Classical

noncomputable section
namespace UnitaryCusps
namespace IwahoriCompletionComparison
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]

theorem siegelIndex_inl (i : Fin Rank.r) : IwahoriModel.VH.ix4 (Sum.inl i) = Classicality.posB Rank.r false i := by
  ext; simp [IwahoriModel.VH.ix4, Classicality.posB]

theorem siegelIndex_inr (i : Fin Rank.r) : IwahoriModel.VH.ix4 (Sum.inr i) = Classicality.posB Rank.r true i.rev := by
  ext; simp [IwahoriModel.VH.ix4, Classicality.posB]; omega

theorem cmpUU_val_posB (w : Pl L) (g : UUa L) (b b' : Bool) (i j : Fin Rank.r) :
    (unitaryLocalComponent w g).val (Classicality.posB Rank.r b i) (Classicality.posB Rank.r b' j) =
      AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g (if b then Sum.inr i.rev else Sum.inl i) (if b' then Sum.inr j.rev else Sum.inl j)) := by
  have e : ∀ (c : Bool) (k : Fin Rank.r), Classicality.posB Rank.r c k = IwahoriModel.VH.ix4 (if c then Sum.inr k.rev else Sum.inl k) := by
    intro c k; cases c <;> simp [siegelIndex_inl, siegelIndex_inr]
  rw [e b i, e b' j]
  show AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g (IwahoriModel.VH.ix4.symm (IwahoriModel.VH.ix4 _)) (IwahoriModel.VH.ix4.symm (IwahoriModel.VH.ix4 _))) = _
  simp only [Equiv.symm_apply_apply]

omit [Rank] in
theorem ev_star (w : Pl L) (x : AutomorphicRepresentationsGL.FiniteAdeles₄ L) : AutomorphicRepresentationsGL.ev w (star x) = UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ w) (AutomorphicRepresentationsGL.ev (cP w) x) :=
  DefiniteUnitaryGroup.c_apply _ (UnitaryLift.conjPlace_conjPlace₆ w) x

theorem blk_D (X : UUa L) (h21 : (UnitaryLift.mat X).toBlocks₂₁ = 0) (g : GLa L Rank.r)
    (hA : ∀ i j, UnitaryLift.mat X (Sum.inl i) (Sum.inl j) = g.val i j) (a b : Fin Rank.r) :
    UnitaryLift.mat X (Sum.inr a) (Sum.inr b) = star ((g⁻¹).val b a) := by
  have hU : UnitaryLift.mat X * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ L) * (UnitaryLift.mat X)ᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := X.2
  have z21 : ∀ i j, UnitaryLift.mat X (Sum.inr i) (Sum.inl j) = 0 := fun i j => congrFun (congrFun h21 i) j
  set D : Matrix (Fin Rank.r) (Fin Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := fun a b => UnitaryLift.mat X (Sum.inr a) (Sum.inr b)
  have hDA : D * (g.val)ᴴ = 1 := by
    refine Matrix.ext fun a c => ?_
    have := congrFun (congrFun hU (Sum.inr a)) (Sum.inl c)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, UnitaryLift.EvenFormMatrix, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.conjTranspose_apply, z21, hA, zero_mul,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero, star_zero] at this
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [D, Matrix.conjTranspose_apply] using this
  have hinv : (g.val)ᴴ * ((g⁻¹).val)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.conjTranspose_one]
  have : D = ((g⁻¹).val)ᴴ := by
    calc D = D * ((g.val)ᴴ * ((g⁻¹).val)ᴴ) := by rw [hinv, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hDA, Matrix.one_mul]
  exact (congrFun (congrFun this a) b).trans (Matrix.conjTranspose_apply _ _ _)

section glob
variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] {Lc : Classicality.LocalDataAtPrime l O E}
  {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (𝒢 : Classicality.Glob Lc pv κ)

theorem sA_A (g : GLa L Rank.r) (i j : Fin Rank.r) : UnitaryLift.mat (𝒢.sA g).1 (Sum.inl i) (Sum.inl j) = g.val i j := by
  rw [← 𝒢.isSiegelProjectionA]; rw [(𝒢.hsA g).1]

theorem sA_D (g : GLa L Rank.r) (a b : Fin Rank.r) : UnitaryLift.mat (𝒢.sA g).1 (Sum.inr a) (Sum.inr b) = star ((g⁻¹).val b a) :=
  blk_D _ (𝒢.sA g).2 g (sA_A 𝒢 g) a b

theorem leviComponent_false_val (g : GLa L Rank.r) (v : Lc.V) (i j : Fin Rank.r) :
    (𝒢.jG g (v, false)).val i j = (κ v).symm ((localComponentGL (pv v) g).val i j) := by
  rw [𝒢.hjG, 𝒢.hjU]
  show (κ v).symm ((unitaryLocalComponent (pv v) (𝒢.sA g).1).val _ _) = _
  rw [cmpUU_val_posB]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [sA_A]; rfl

theorem leviComponent_true_val (g : GLa L Rank.r) (v : Lc.V) (i j : Fin Rank.r) :
    (𝒢.jG g (v, true)).val i j = (κ v).symm (UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ (pv v)) ((localComponentGL (cP (pv v)) g⁻¹).val j.rev i.rev)) := by
  rw [𝒢.hjG, 𝒢.hjU]
  show (κ v).symm ((unitaryLocalComponent (pv v) (𝒢.sA g).1).val _ _) = _
  rw [cmpUU_val_posB]
  simp only [↓reduceIte]
  rw [sA_D, ev_star]; rfl
end glob
end IwahoriCompletionComparison
end UnitaryCusps
end
end
section

open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel)
open scoped Classical

noncomputable section
namespace UnitaryCusps
namespace IwahoriCompletionComparison
section tauC
variable {L : Fld} [NumberField L] [IsCMField L] {u w : Pl L} (h : cP u = w) {n : ℕ}
def conjAntitranspose (M : Matrix (Fin n) (Fin n) (Fv L u)) : Matrix (Fin n) (Fin n) (Fv L w) := fun i j => UnitaryLift.cL h (M j.rev i.rev)

theorem tau_mul (M N : Matrix (Fin n) (Fin n) (Fv L u)) : conjAntitranspose h (M * N) = conjAntitranspose h N * conjAntitranspose h M := by
  refine Matrix.ext fun i j => ?_
  simp only [conjAntitranspose, Matrix.mul_apply, map_sum, map_mul]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

theorem tau_one : conjAntitranspose h (1 : Matrix (Fin n) (Fin n) (Fv L u)) = 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij; simp [conjAntitranspose]
  · have : j.rev ≠ i.rev := fun e => hij (Fin.rev_injective e).symm
    simp [conjAntitranspose, this, hij]

def conjAntitransposeInv : GL (Fin n) (Fv L u) →* GL (Fin n) (Fv L w) where
  toFun y := ⟨conjAntitranspose h (y⁻¹).val, conjAntitranspose h y.val, by rw [← tau_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, tau_one],
    by rw [← tau_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, tau_one]⟩
  map_one' := Units.ext (by simp [tau_one])
  map_mul' a b := Units.ext (by simp [_root_.mul_inv_rev, tau_mul])

theorem psi_val (y : GL (Fin n) (Fv L u)) : (conjAntitransposeInv h y).val = conjAntitranspose h (y⁻¹).val := rfl
theorem psi_inv_val (y : GL (Fin n) (Fv L u)) : ((conjAntitransposeInv h y)⁻¹).val = conjAntitranspose h y.val := rfl

theorem psi_psi (h' : cP w = u) (y : GL (Fin n) (Fv L u)) : conjAntitransposeInv h' (conjAntitransposeInv h y) = y := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [psi_val, psi_inv_val]
  simp only [conjAntitranspose, Fin.rev_rev]
  exact UnitaryLift.cL_cL' h h' _

theorem psi_S {y : GL (Fin n) (Fv L u)} (hy : y ∈ {g | g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) ∧ ∀ a b, b < a → ‖g.val a b‖ < 1}) :
    (conjAntitransposeInv h y)⁻¹ ∈ {g | g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧ ∀ a b, b < a → ‖g.val a b‖ < 1} := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hy.1
  refine ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩, fun a b hab => ?_⟩
  · rw [psi_inv_val]; simp only [conjAntitranspose, UnitaryLift.norm_cL]; exact h1 _ _
  · rw [inv_inv, psi_val]; simp only [conjAntitranspose, UnitaryLift.norm_cL]; exact h2 _ _
  · rw [psi_inv_val]; simp only [conjAntitranspose, UnitaryLift.norm_cL]; exact hy.2 _ _ (Fin.rev_lt_rev.2 hab)

theorem conjAntitransposeInv_mem_iwahori {y : GL (Fin n) (Fv L u)} (hy : y ∈ AutomorphicRepresentationsGL.Iw u n) : conjAntitransposeInv h y ∈ AutomorphicRepresentationsGL.Iw w n := by
  induction hy using Subgroup.closure_induction with
  | mem x hx =>
    have := inv_mem (show (conjAntitransposeInv h x)⁻¹ ∈ AutomorphicRepresentationsGL.Iw w n from Subgroup.subset_closure (psi_S h hx))
    rwa [inv_inv] at this
  | one => rw [map_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [map_inv]; exact inv_mem hx

theorem conjAntitransposeInv_mem_iwahori_iff (y : GL (Fin n) (Fv L u)) : conjAntitransposeInv h y ∈ AutomorphicRepresentationsGL.Iw w n ↔ y ∈ AutomorphicRepresentationsGL.Iw u n := by
  refine ⟨fun hy => ?_, conjAntitransposeInv_mem_iwahori h⟩
  have h' : cP w = u := by rw [← h, UnitaryLift.conjPlace_conjPlace₆]
  simpa [psi_psi h h'] using conjAntitransposeInv_mem_iwahori h' hy

omit [IsCMField L] in
theorem iwahori_le_integral₃ (w : Pl L) (n : ℕ) : AutomorphicRepresentationsGL.Iw w n ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1
end tauC

section glob
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] {Lc : Classicality.LocalDataAtPrime l O E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (𝒢 : Classicality.Glob Lc pv κ)

theorem norm_ϖ (hL : Classicality.IsLoc Lc pv κ) (v : Lc.V) : ‖κ v (Lc.ϖ v : Lc.K v)‖ = (SymplecticTransfer.qv (pv v))⁻¹ := by
  set t := κ v (Lc.ϖ v : Lc.K v) with ht
  have hq := SymplecticTransfer.one_lt_residueCard₇ (pv v)
  have ht0 : t ≠ 0 := by simp [t]
  have hpos : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have h1 : ‖t‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2 ((hL.int v _).1 (Lc.mem v).1)
  have hlt : ‖t‖ < 1 := by
    have h2 := (Lc.mem v).2
    rw [hL.int] at h2
    have : ¬ ‖t⁻¹‖ ≤ 1 := by
      rw [Valued.toNormedField.norm_le_one_iff]
      simpa [t, map_inv₀, Units.val_inv_eq_inv_val] using h2
    rw [norm_inv, not_le, one_lt_inv₀ hpos] at this
    exact this
  have hle : ‖t‖ ≤ (SymplecticTransfer.qv (pv v))⁻¹ := (SymplecticTransfer.norm_lt_one_iff _).1 hlt
  obtain ⟨k, u, hu1, hu2, he⟩ := Lc.fac v (Units.mk0 ((κ v).symm (SymplecticTransfer.unif (pv v) : Fv L (pv v))) (by simp))
  have hu : ‖κ v (u : Lc.K v)‖ = 1 := by
    have a1 : ‖κ v (u : Lc.K v)‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2 ((hL.int v _).1 hu1)
    have a2 : ‖κ v ((u⁻¹ : (Lc.K v)ˣ) : Lc.K v)‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2 ((hL.int v _).1 hu2)
    have a3 : ‖κ v (u : Lc.K v)‖ * ‖κ v ((u⁻¹ : (Lc.K v)ˣ) : Lc.K v)‖ = 1 := by
      rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    nlinarith [norm_nonneg (κ v (u : Lc.K v)), norm_nonneg (κ v ((u⁻¹ : (Lc.K v)ˣ) : Lc.K v))]
  have hn : (SymplecticTransfer.qv (pv v))⁻¹ = ‖t‖ ^ k := by
    have := congrArg (fun x : (Lc.K v)ˣ => ‖κ v (x : Lc.K v)‖) he
    simp only [Units.val_mk0, RingEquiv.apply_symm_apply, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul,
      map_zpow₀, norm_mul, norm_zpow, SymplecticTransfer.norm_unif, hu, mul_one] at this
    exact this
  have hk : 1 ≤ k := by
    by_contra hk
    have : 1 ≤ ‖t‖ ^ k := one_le_zpow_of_nonpos₀ hpos h1 (by omega)
    have : (SymplecticTransfer.qv (pv v))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    linarith
  have : ‖t‖ ^ k ≤ ‖t‖ ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ hpos h1 hk
  rw [zpow_one] at this
  linarith

omit [Rank] [IsCMField L] in
theorem mem_prodGL {n : ℕ} (J : ∀ w : Pl L, Subgroup (GL (Fin n) (Fv L w))) (g : GLa L n) :
    g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp [prodGL, Subgroup.mem_iInf]

theorem mem_unitaryProductLevel (J : AutomorphicCohomology.LocalLevelFamily L) (g : UUa L) : g ∈ unitaryProductLevel₂ J ↔ ∀ w, unitaryLocalComponent w g ∈ J w := by
  simp [unitaryProductLevel₂, Subgroup.mem_iInf]

theorem jG_mem_Iw_iff (hL : Classicality.IsLoc Lc pv κ) (g : GLa L Rank.r) : 𝒢.jG g ∈ Lc.dbl.SemilocalIwahoriSubgroup Rank.r ↔
    ∀ v, localComponentGL (pv v) g ∈ AutomorphicRepresentationsGL.Iw (pv v) Rank.r ∧ localComponentGL (cP (pv v)) g ∈ AutomorphicRepresentationsGL.Iw (cP (pv v)) Rank.r := by
  have h1 : ∀ v b, 𝒢.jG g (v, b) ∈ Subgroup.closure (iwahoriGenerators₂ (Lc.Ov v) (Lc.ϖ v) Rank.r) ↔
      GeneralLinearGroup.map (κ v).toRingHom (𝒢.jG g (v, b)) ∈ AutomorphicRepresentationsGL.Iw (pv v) Rank.r := fun v b =>
    mem_closure_iwahoriGenerators_iff_map_mem (κ v) (hL.int v) (norm_ϖ hL v) _
  have e0 : ∀ v, GeneralLinearGroup.map (κ v).toRingHom (𝒢.jG g (v, false)) = localComponentGL (pv v) g := fun v =>
    Units.ext (Matrix.ext fun i j => by
      show κ v ((𝒢.jG g (v, false)).val i j) = _
      rw [leviComponent_false_val, RingEquiv.apply_symm_apply])
  have e1 : ∀ v, GeneralLinearGroup.map (κ v).toRingHom (𝒢.jG g (v, true)) =
      conjAntitransposeInv (UnitaryLift.conjPlace_conjPlace₆ (pv v)) (localComponentGL (cP (pv v)) g) := fun v =>
    Units.ext (Matrix.ext fun i j => by
      show κ v ((𝒢.jG g (v, true)).val i j) = _
      rw [leviComponent_true_val, RingEquiv.apply_symm_apply, map_inv]; rfl)
  rw [mem_iwahori_pi_iff]
  constructor
  · intro H v
    refine ⟨?_, ?_⟩
    · rw [← e0]; exact (h1 v false).1 (H (v, false))
    · rw [← conjAntitransposeInv_mem_iwahori_iff (UnitaryLift.conjPlace_conjPlace₆ (pv v)), ← e1]; exact (h1 v true).1 (H (v, true))
  · rintro H ⟨v, b⟩
    cases b
    · exact (h1 v false).2 (by rw [e0]; exact (H v).1)
    · exact (h1 v true).2 (by rw [e1, conjAntitransposeInv_mem_iwahori_iff]; exact (H v).2)

theorem gl_part (hL : Classicality.IsLoc Lc pv κ) (J : LvJ L Rank.r) (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) (g : GLa L Rank.r) :
    g ∈ prodGL J ↔ g ∈ levelAwayFromPrime l J ∧ 𝒢.jG g ∈ Lc.dbl.SemilocalIwahoriSubgroup Rank.r := by
  rw [jG_mem_Iw_iff 𝒢 hL, mem_prodGL, NormFunctor.levelAwayFromPrime, mem_prodGL]
  have hp : ∀ v, pv v ∈ UnitaryTraceFormula.ovP L l := fun v => (hL.mem _).2 ⟨v, Or.inl rfl⟩
  have hc : ∀ v, cP (pv v) ∈ UnitaryTraceFormula.ovP L l := fun v => (hL.mem _).2 ⟨v, Or.inr rfl⟩
  constructor
  · intro H
    refine ⟨fun w => ?_, fun v => ⟨?_, ?_⟩⟩
    · split_ifs
      · exact Subgroup.mem_top _
      · exact H w
    · rw [← hJ _ (hp v)]; exact H _
    · rw [← hJ _ (hc v)]; exact H _
  · rintro ⟨H1, H2⟩ w
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · obtain ⟨v, rfl | rfl⟩ := (hL.mem _).1 hw
      · rw [hJ _ hw]; exact (H2 v).1
      · rw [hJ _ hw]; exact (H2 v).2
    · simpa [hw] using H1 w
end glob
end IwahoriCompletionComparison
end UnitaryCusps
end
end
section

open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel)
open scoped Classical

noncomputable section
namespace UnitaryCusps
namespace IwahoriCompletionComparison
section lev
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]

omit [Rank] [IsCMField L] in
theorem mem_max {w : Pl L} (z : w.adicCompletionIntegers L) :
    z ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers L) ↔ ‖(z : Fv L w)‖ < 1 := by
  have hz1 : ‖(z : Fv L w)‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 z.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hu
    refine lt_of_le_of_ne hz1 fun h1 => hu ?_
    have hz0 : (z : Fv L w) ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hi : ((z : Fv L w))⁻¹ ∈ w.adicCompletionIntegers L := (SymplecticTransfer.mem_int_iff _).2 (by rw [norm_inv, h1, inv_one])
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : w.adicCompletionIntegers L) (Subtype.ext (mul_inv_cancel₀ hz0))
  · rintro hlt ⟨u, hu⟩
    have h3 : ‖((u : w.adicCompletionIntegers L) : Fv L w)‖ * ‖(((u⁻¹ : (w.adicCompletionIntegers L)ˣ) :
        w.adicCompletionIntegers L) : Fv L w)‖ = 1 := by
      rw [← norm_mul]
      have : ((u : w.adicCompletionIntegers L) * ((u⁻¹ : (w.adicCompletionIntegers L)ˣ) : w.adicCompletionIntegers L)) = 1 :=
        Units.mul_inv u
      rw [← Subring.coe_mul, this]; simp
    have h4 := (SymplecticTransfer.mem_int_iff _).1 ((u⁻¹ : (w.adicCompletionIntegers L)ˣ) : w.adicCompletionIntegers L).2
    rw [hu] at h3
    nlinarith [norm_nonneg (z : Fv L w), norm_nonneg ((((u⁻¹ : (w.adicCompletionIntegers L)ˣ) :
      w.adicCompletionIntegers L) : Fv L w))]

omit [Rank] [IsCMField L] in
theorem lower_inv {w : Pl L} {n : ℕ} {x : GL (Fin n) (Fv L w)} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n))
    (hl : ∀ a b, b < a → ‖x.val a b‖ < 1) : ∀ a b, b < a → ‖(x⁻¹).val a b‖ < 1 := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hx
  let A : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers L) := fun i j => ⟨x.val i j, (SymplecticTransfer.mem_int_iff _).2 (h1 i j)⟩
  let B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers L) := fun i j => ⟨(x⁻¹).val i j, (SymplecticTransfer.mem_int_iff _).2 (h2 i j)⟩
  have hAB : A * B = 1 := by
    have h : (w.adicCompletionIntegers L).toSubring.subtype.mapMatrix (A * B) =
        (w.adicCompletionIntegers L).toSubring.subtype.mapMatrix 1 := by
      rw [map_mul, map_one]; exact x.mul_inv
    exact Matrix.map_injective Subtype.val_injective h
  let f := (IsLocalRing.residue (w.adicCompletionIntegers L)).mapMatrix (m := Fin n)
  have hf : f A * f B = 1 := by rw [← map_mul, hAB, map_one]
  have tri : (f A).BlockTriangular id := fun i j hij => by
    show IsLocalRing.residue _ (A i j) = 0
    rw [IsLocalRing.residue_eq_zero_iff, mem_max]
    exact hl i j hij
  haveI : Invertible (f A) := Matrix.invertibleOfIsUnitDet _ (Matrix.isUnit_det_of_right_inverse hf)
  have hinv : (f A)⁻¹ = f B := Matrix.inv_eq_right_inv hf
  have triB : (f B).BlockTriangular id := hinv ▸ Matrix.blockTriangular_inv_of_blockTriangular tri
  intro a b hab
  have := triB hab
  have e : IsLocalRing.residue _ (B a b) = 0 := this
  rw [IsLocalRing.residue_eq_zero_iff, mem_max] at e
  exact e

omit [Rank] [IsCMField L] in
theorem lower_mul {w : Pl L} {n : ℕ} {x y : GL (Fin n) (Fv L w)} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n))
    (hlx : ∀ a b, b < a → ‖x.val a b‖ < 1) (hy : y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (hly : ∀ a b, b < a → ‖y.val a b‖ < 1) :
    ∀ a b, b < a → ‖(x * y).val a b‖ < 1 := by
  intro a b hab
  rw [SymplecticTransfer.norm_lt_one_iff, Units.val_mul, Matrix.mul_apply]
  have hq : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ := inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ hq fun k _ => ?_
  rw [norm_mul]
  by_cases hk : k < a
  · exact (mul_le_mul ((SymplecticTransfer.norm_lt_one_iff _).1 (hlx a k hk)) ((SymplecticTransfer.mem_integralGLSubgroup.1 hy).1 k b) (norm_nonneg _) hq).trans
      (by rw [mul_one])
  · have hkb : b < k := lt_of_lt_of_le hab (not_lt.1 hk)
    exact (mul_le_mul ((SymplecticTransfer.mem_integralGLSubgroup.1 hx).1 a k) ((SymplecticTransfer.norm_lt_one_iff _).1 (hly k b hkb)) (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul])

omit [Rank] [IsCMField L] in
theorem mem_iwahori_iff_norm_lt_one {w : Pl L} {n : ℕ} (g : GL (Fin n) (Fv L w)) :
    g ∈ AutomorphicRepresentationsGL.Iw w n ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧ ∀ a b, b < a → ‖g.val a b‖ < 1 := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  let H : Subgroup (GL (Fin n) (Fv L w)) :=
    { carrier := {g | g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧ ∀ a b, b < a → ‖g.val a b‖ < 1}
      one_mem' := ⟨one_mem _, fun a b hab => by simp [Matrix.one_apply, (ne_of_lt hab).symm]⟩
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, lower_mul hx.1 hx.2 hy.1 hy.2⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, lower_inv hx.1 hx.2⟩ }
  exact (Subgroup.closure_le H).2 (fun g hg => hg) h

theorem cmpUU_val_ix4₂ (w : Pl L) (Y : UUa L) (p q) : (unitaryLocalComponent w Y).val (IwahoriModel.VH.ix4 p) (IwahoriModel.VH.ix4 q) = AutomorphicRepresentationsGL.ev w (UnitaryLift.mat Y p q) := by
  show AutomorphicRepresentationsGL.ev w (UnitaryLift.mat Y (IwahoriModel.VH.ix4.symm (IwahoriModel.VH.ix4 p)) (IwahoriModel.VH.ix4.symm (IwahoriModel.VH.ix4 q))) = _
  simp only [Equiv.symm_apply_apply]

omit [Rank] [IsCMField L] in
theorem hyperbolicForm_mul_mul_hyperbolicForm_apply {A : Type} [CommRing A] (n : ℕ) (M : Matrix (UnitaryLift.EvenUnitaryIndex n) (UnitaryLift.EvenUnitaryIndex n) A) (q p : UnitaryLift.EvenUnitaryIndex n) :
    (UnitaryLift.EvenFormMatrix n A * M * UnitaryLift.EvenFormMatrix n A) q p = M q.swap p.swap := by
  rcases q with q | q <;> rcases p with p | p <;> simp [UnitaryLift.EvenFormMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem conjTranspose_mat_eq_hyperbolicForm_conj_inv (Y : UUa L) : (UnitaryLift.mat Y)ᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ L) * UnitaryLift.mat Y⁻¹ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := by
  have hU : UnitaryLift.mat Y * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ L) * (UnitaryLift.mat Y)ᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := Y.2
  have einv : UnitaryLift.mat Y⁻¹ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ L) * (UnitaryLift.mat Y)ᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    show UnitaryLift.mat Y * _ = 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, UnitaryLift.evenFormMatrix_mul_self]
  rw [einv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul, Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one]

theorem integral_component_conjPlace (w : Pl L) (Y : UUa L) (hY : unitaryLocalComponent w Y⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) :
    SymplecticTransfer.IsIntegralMatrix₃ (cP w) (unitaryLocalComponent (cP w) Y).val := fun a b => by
  have est : ∀ x : AutomorphicRepresentationsGL.FiniteAdeles₄ L, AutomorphicRepresentationsGL.ev (cP w) (star x) = UnitaryLift.cL rfl (AutomorphicRepresentationsGL.ev w x) := fun x => DefiniteUnitaryGroup.c_apply _ rfl x
  show ‖AutomorphicRepresentationsGL.ev (cP w) (UnitaryLift.mat Y (IwahoriModel.VH.ix4.symm a) (IwahoriModel.VH.ix4.symm b))‖ ≤ 1
  have e : ∀ p q, UnitaryLift.mat Y p q = star ((UnitaryLift.mat Y)ᴴ q p) := fun p q => by
    rw [Matrix.conjTranspose_apply, star_star]
  rw [e, est, UnitaryLift.norm_cL, conjTranspose_mat_eq_hyperbolicForm_conj_inv, hyperbolicForm_mul_mul_hyperbolicForm_apply, ← cmpUU_val_ix4₂]
  exact (SymplecticTransfer.mem_integralGLSubgroup.1 hY).1 _ _

theorem cmpUU_cP_mem_integralGL (X : UUa L) (w : Pl L) (h : unitaryLocalComponent w X ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) :
    unitaryLocalComponent (cP w) X ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)) := by
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨integral_component_conjPlace w X (by rw [map_inv]; exact inv_mem h), ?_⟩
  rw [← map_inv]
  exact integral_component_conjPlace w X⁻¹ (by rw [inv_inv]; exact h)

omit [IsCMField L] in
theorem siegelIndex_inl_val (i : Fin Rank.r) : (IwahoriModel.VH.ix4 (Sum.inl i)).val = i := by
  rw [siegelIndex_inl]; simp [Classicality.posB]

omit [IsCMField L] in
theorem siegelIndex_inr_val (i : Fin Rank.r) : (IwahoriModel.VH.ix4 (Sum.inr i)).val = Rank.r + (Rank.r - 1 - i) := by
  rw [siegelIndex_inr]; simp [Classicality.posB, Fin.val_rev]; omega

omit [Rank] [IsCMField L] in
theorem principalCongruenceSubgroupGL_one_le_Iw (w : Pl L) (n : ℕ) : SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) 1 ≤ AutomorphicRepresentationsGL.Iw w n := fun k hk => by
  refine Subgroup.subset_closure ⟨SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 1 hk, fun a b hab => ?_⟩
  have := (SymplecticTransfer.mem_principalCongruenceSubgroupGL.1 hk).1 a b
  simp only [Matrix.sub_apply, Matrix.one_apply, (ne_of_lt hab).symm, if_false, sub_zero, pow_one] at this
  exact lt_of_le_of_lt this (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w))

end lev
end IwahoriCompletionComparison
end UnitaryCusps
end
end
section

open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel)
open scoped Classical

noncomputable section
namespace UnitaryCusps
namespace IwahoriCompletionComparison
section lev
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]
variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] {Lc : Classicality.LocalDataAtPrime l O E}
  {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (𝒢 : Classicality.Glob Lc pv κ)

theorem jU_mem_Iw_iff (hL : Classicality.IsLoc Lc pv κ) (g : UUa L) :
    𝒢.jU g ∈ Lc.SemilocalIwahoriSubgroup (2 * Rank.r) ↔ ∀ v, unitaryLocalComponent (pv v) g ∈ AutomorphicRepresentationsGL.Iw (pv v) (2 * Rank.r) := by
  rw [mem_iwahori_pi_iff]
  refine forall_congr' fun v => ?_
  rw [mem_closure_iwahoriGenerators_iff_map_mem (κ v) (hL.int v) (norm_ϖ hL v)]
  have : GeneralLinearGroup.map (κ v).toRingHom (𝒢.jU g v) = unitaryLocalComponent (pv v) g :=
    Units.ext (Matrix.ext fun i j => by
      show κ v ((𝒢.jU g v).val i j) = _
      rw [𝒢.hjU]; simp)
  rw [this]

def leviCongruenceLevel (J : LvJ L Rank.r) (N : ℕ) (w : Pl L) : Subgroup (GL (Fin (2 * Rank.r)) (Fv L w)) :=
  Subgroup.closure (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) N ∪ {x | ∃ g ∈ prodGL J, x = unitaryLocalComponent w (𝒢.sA g).1})

def unitaryLevelFamily (S : Finset (Pl L)) (J : LvJ L Rank.r) (N : Pl L → ℕ) : AutomorphicCohomology.LocalLevelFamily L := fun w =>
  if ∃ v, w = pv v then AutomorphicRepresentationsGL.Iw w (2 * Rank.r) else if ∃ v, w = cP (pv v) then SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))
  else if w ∈ S then leviCongruenceLevel 𝒢 J (N w) w else SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))

variable {𝒢}

theorem unitaryLevelFamily_pv (hL : Classicality.IsLoc Lc pv κ) (S : Finset (Pl L)) (J : LvJ L Rank.r) (N : Pl L → ℕ) (v : Lc.V) :
    unitaryLevelFamily 𝒢 S J N (pv v) = AutomorphicRepresentationsGL.Iw (pv v) (2 * Rank.r) := by
  simp [unitaryLevelFamily]

theorem unitaryLevelFamily_cP_pv (hL : Classicality.IsLoc Lc pv κ) (S : Finset (Pl L)) (J : LvJ L Rank.r) (N : Pl L → ℕ) (v : Lc.V) :
    unitaryLevelFamily 𝒢 S J N (cP (pv v)) = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)) := by
  have : ¬ ∃ v', cP (pv v) = pv v' := fun ⟨v', e⟩ => hL.sep v v' e
  simp only [unitaryLevelFamily, this, if_false]
  rw [if_pos ⟨v, rfl⟩]

theorem unitaryLevelFamily_off (hL : Classicality.IsLoc Lc pv κ) (S : Finset (Pl L)) (J : LvJ L Rank.r) (N : Pl L → ℕ) (w : Pl L)
    (hw : w ∉ UnitaryTraceFormula.ovP L l) (hS : w ∈ S) : unitaryLevelFamily 𝒢 S J N w = leviCongruenceLevel 𝒢 J (N w) w := by
  have h1 : ¬ ∃ v, w = pv v := fun ⟨v, e⟩ => hw ((hL.mem w).2 ⟨v, Or.inl e⟩)
  have h2 : ¬ ∃ v, w = cP (pv v) := fun ⟨v, e⟩ => hw ((hL.mem w).2 ⟨v, Or.inr e⟩)
  simp [unitaryLevelFamily, h1, h2, hS]

theorem unitaryLevelFamily_out (hL : Classicality.IsLoc Lc pv κ) (S : Finset (Pl L)) (J : LvJ L Rank.r) (N : Pl L → ℕ) (w : Pl L)
    (hw : w ∉ UnitaryTraceFormula.ovP L l) (hS : w ∉ S) : unitaryLevelFamily 𝒢 S J N w = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)) := by
  have h1 : ¬ ∃ v, w = pv v := fun ⟨v, e⟩ => hw ((hL.mem w).2 ⟨v, Or.inl e⟩)
  have h2 : ¬ ∃ v, w = cP (pv v) := fun ⟨v, e⟩ => hw ((hL.mem w).2 ⟨v, Or.inr e⟩)
  simp [unitaryLevelFamily, h1, h2, hS]

theorem mem_prodUU_unitaryLevelFamily_iff (hL : Classicality.IsLoc Lc pv κ) (S : Finset (Pl L)) (J : LvJ L Rank.r) (N : Pl L → ℕ) (g : UUa L) :
    g ∈ unitaryProductLevel₂ (unitaryLevelFamily 𝒢 S J N) ↔ g ∈ Classicality.levelFullAtPrime l (unitaryLevelFamily 𝒢 S J N) ∧ 𝒢.jU g ∈ Lc.SemilocalIwahoriSubgroup (2 * Rank.r) := by
  rw [jU_mem_Iw_iff 𝒢 hL, mem_unitaryProductLevel, Classicality.levelFullAtPrime, mem_unitaryProductLevel]
  constructor
  · intro H
    refine ⟨fun w => ?_, fun v => ?_⟩
    · split_ifs
      · exact Subgroup.mem_top _
      · exact H w
    · simpa [unitaryLevelFamily_pv hL] using H (pv v)
  · rintro ⟨H1, H2⟩ w
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · obtain ⟨v, rfl | rfl⟩ := (hL.mem _).1 hw
      · rw [unitaryLevelFamily_pv hL]; exact H2 v
      · rw [unitaryLevelFamily_cP_pv hL]; exact cmpUU_cP_mem_integralGL g _ (iwahori_le_integral₃ _ _ (H2 v))
    · simpa [hw] using H1 w

theorem sA_ent (J : LvJ L Rank.r) (hJ : IsLev J) {g : GLa L Rank.r} (hg : g ∈ prodGL J) (w : Pl L) (p q) :
    ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat (𝒢.sA g).1 p q)‖ ≤ 1 := by
  have hK : ∀ u, localComponentGL u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin Rank.r) := fun u => (hJ.1 u).2 ((mem_prodGL J g).1 hg u)
  have hK' : ∀ u, localComponentGL u g⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin Rank.r) := fun u => (hJ.1 u).2 ((mem_prodGL J g⁻¹).1 (inv_mem hg) u)
  rcases p with i | i <;> rcases q with j | j
  · rw [sA_A]; exact (SymplecticTransfer.mem_integralGLSubgroup.1 (hK w)).1 i j
  · have : UnitaryLift.mat (𝒢.sA g).1 (Sum.inl i) (Sum.inr j) = 0 := congrFun (congrFun (𝒢.hsA g).2 i) j
    rw [this, map_zero, norm_zero]; exact zero_le_one
  · have : UnitaryLift.mat (𝒢.sA g).1 (Sum.inr i) (Sum.inl j) = 0 := congrFun (congrFun (𝒢.sA g).2 i) j
    rw [this, map_zero, norm_zero]; exact zero_le_one
  · rw [sA_D, ev_star, UnitaryLift.norm_cL]; exact (SymplecticTransfer.mem_integralGLSubgroup.1 (hK' (cP w))).1 j i

theorem sA_integralGLSubgroup (J : LvJ L Rank.r) (hJ : IsLev J) {g : GLa L Rank.r} (hg : g ∈ prodGL J) (w : Pl L) :
    unitaryLocalComponent w (𝒢.sA g).1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => sA_ent J hJ hg w _ _, fun a b => ?_⟩
  have e : (unitaryLocalComponent w (𝒢.sA g).1)⁻¹ = unitaryLocalComponent w (𝒢.sA g⁻¹).1 := by rw [map_inv 𝒢.sA, Subgroup.coe_inv, map_inv]
  rw [e]; exact sA_ent J hJ (inv_mem hg) w _ _

theorem unitaryLevelFamily_lev (hL : Classicality.IsLoc Lc pv κ) (S : Finset (Pl L)) (J : LvJ L Rank.r) (N : Pl L → ℕ) (hG : IsHyperspecialOutsideLevel l J S) :
    IsLev (unitaryLevelFamily 𝒢 S J N) := by
  refine ⟨fun w => ?_, ?_⟩
  · unfold unitaryLevelFamily
    split_ifs
    · exact ⟨Subgroup.isOpen_mono (principalCongruenceSubgroupGL_one_le_Iw w _) (SymplecticTransfer.principalCongruenceSubgroupGL_open 1), iwahori_le_integral₃ _ _⟩
    · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_refl _⟩
    · refine ⟨Subgroup.isOpen_mono (fun k hk => Subgroup.subset_closure (Or.inl hk)) (SymplecticTransfer.principalCongruenceSubgroupGL_open (N w)), ?_⟩
      refine (Subgroup.closure_le _).2 ?_
      rintro k (hk | ⟨g, hg, rfl⟩)
      · exact SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ hk
      · exact sA_integralGLSubgroup J hG.lev hg w
    · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_refl _⟩
  · refine S.finite_toSet.subset fun w hw => ?_
    by_contra hS
    exact hw (unitaryLevelFamily_out hL S J N w (fun h => hS (hG.ell w h)) hS)

theorem unitaryLevelFamily_sec (hL : Classicality.IsLoc Lc pv κ) (S : Finset (Pl L)) (J : LvJ L Rank.r) (N : Pl L → ℕ) (hG : IsHyperspecialOutsideLevel l J S)
    (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) (g : GLa L Rank.r) (hg : g ∈ prodGL J) :
    (𝒢.sA g).1 ∈ unitaryProductLevel₂ (unitaryLevelFamily 𝒢 S J N) := by
  rw [mem_unitaryProductLevel]; intro w
  unfold unitaryLevelFamily
  split_ifs with h1 h2 h3
  · obtain ⟨v, rfl⟩ := h1
    have hp : pv v ∈ UnitaryTraceFormula.ovP L l := (hL.mem _).2 ⟨v, Or.inl rfl⟩
    have hc : cP (pv v) ∈ UnitaryTraceFormula.ovP L l := (hL.mem _).2 ⟨v, Or.inr rfl⟩
    have hIw := (mem_iwahori_iff_norm_lt_one _).1 (by rw [← hJ _ hp]; exact (mem_prodGL J g).1 hg (pv v))
    have hIw' := (mem_iwahori_iff_norm_lt_one _).1 (by rw [← hJ _ hc]; exact (mem_prodGL J g⁻¹).1 (inv_mem hg) (cP (pv v)))
    rw [mem_iwahori_iff_norm_lt_one]
    refine ⟨sA_integralGLSubgroup J hG.lev hg _, fun a b hab => ?_⟩
    obtain ⟨p, rfl⟩ := IwahoriModel.VH.ix4.surjective a
    obtain ⟨q, rfl⟩ := IwahoriModel.VH.ix4.surjective b
    rw [cmpUU_val_ix4₂]
    rcases p with i | i <;> rcases q with j | j
    · rw [sA_A]
      exact hIw.2 i j (by rw [Fin.lt_def, siegelIndex_inl_val, siegelIndex_inl_val] at hab; exact Fin.lt_def.2 hab)
    · have : UnitaryLift.mat (𝒢.sA g).1 (Sum.inl i) (Sum.inr j) = 0 := congrFun (congrFun (𝒢.hsA g).2 i) j
      rw [this, map_zero, norm_zero]; exact zero_lt_one
    · have : UnitaryLift.mat (𝒢.sA g).1 (Sum.inr i) (Sum.inl j) = 0 := congrFun (congrFun (𝒢.sA g).2 i) j
      rw [this, map_zero, norm_zero]; exact zero_lt_one
    · rw [sA_D, ev_star, UnitaryLift.norm_cL]
      refine hIw'.2 j i (Fin.lt_def.2 ?_)
      rw [Fin.lt_def, siegelIndex_inr_val, siegelIndex_inr_val] at hab
      have := i.isLt; have := j.isLt
      omega
  · exact sA_integralGLSubgroup J hG.lev hg w
  · exact Subgroup.subset_closure (Or.inr ⟨g, hg, rfl⟩)
  · exact sA_integralGLSubgroup J hG.lev hg w

theorem exists_of_mem_leviCongruenceLevel (J : LvJ L Rank.r) (hJ : IsLev J) (N : ℕ) (w : Pl L) {x : GL (Fin (2 * Rank.r)) (Fv L w)}
    (hx : x ∈ leviCongruenceLevel 𝒢 J N w) : ∃ g ∈ prodGL J, x * (unitaryLocalComponent w (𝒢.sA g).1)⁻¹ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (2 * Rank.r)) N := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨g, hg, rfl⟩
    · exact ⟨1, one_mem _, by simpa using hx⟩
    · exact ⟨g, hg, by rw [mul_inv_cancel]; exact one_mem _⟩
  | one => exact ⟨1, one_mem _, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨g, hg, hk⟩ := hx
    obtain ⟨h, hh, hk'⟩ := hy
    refine ⟨g * h, mul_mem hg hh, ?_⟩
    have e : x * y * (unitaryLocalComponent w (𝒢.sA (g * h)).1)⁻¹ = (x * (unitaryLocalComponent w (𝒢.sA g).1)⁻¹) *
        (unitaryLocalComponent w (𝒢.sA g).1 * (y * (unitaryLocalComponent w (𝒢.sA h).1)⁻¹) * (unitaryLocalComponent w (𝒢.sA g).1)⁻¹) := by
      rw [map_mul 𝒢.sA, Subgroup.coe_mul, map_mul]; group
    rw [e]
    exact mul_mem hk (SymplecticTransfer.principalCongruenceSubgroupGL_conj (sA_integralGLSubgroup J hJ hg w) hk')
  | inv x _ hx =>
    obtain ⟨g, hg, hk⟩ := hx
    refine ⟨g⁻¹, inv_mem hg, ?_⟩
    have e : x⁻¹ * (unitaryLocalComponent w (𝒢.sA g⁻¹).1)⁻¹ = (unitaryLocalComponent w (𝒢.sA g).1)⁻¹ * (x * (unitaryLocalComponent w (𝒢.sA g).1)⁻¹)⁻¹ *
        ((unitaryLocalComponent w (𝒢.sA g).1)⁻¹)⁻¹ := by
      rw [map_inv 𝒢.sA, Subgroup.coe_inv, map_inv]; group
    rw [e]
    exact SymplecticTransfer.principalCongruenceSubgroupGL_conj (inv_mem (sA_integralGLSubgroup J hJ hg w)) (inv_mem hk)

theorem prA_mem_prodGL_of_mem_unitaryLevelFamily (hL : Classicality.IsLoc Lc pv κ) (S : Finset (Pl L)) (J : LvJ L Rank.r) (N : Pl L → ℕ) (hG : IsHyperspecialOutsideLevel l J S)
    (hJ : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) (hN : ∀ w, SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin Rank.r) (N w) ≤ J w) (x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L))
    (hx : x.1 ∈ unitaryProductLevel₂ (unitaryLevelFamily 𝒢 S J N)) : 𝒢.prA x ∈ prodGL J := by
  rw [mem_prodGL]; intro w
  have hxw := (mem_unitaryProductLevel _ _).1 hx
  have tl : ∀ (y : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) u i j,
      (localComponentGL u (𝒢.prA y)).val i j = (unitaryLocalComponent u y.1).val (IwahoriModel.VH.ix4 (Sum.inl i)) (IwahoriModel.VH.ix4 (Sum.inl j)) := by
    intro y u i j; rw [cmpUU_val_ix4₂]; show AutomorphicRepresentationsGL.ev u ((𝒢.prA y).val i j) = _; rw [𝒢.isSiegelProjectionA]
  have cinv : ∀ (y : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) u, unitaryLocalComponent u (y⁻¹).1 = (unitaryLocalComponent u y.1)⁻¹ := fun y u => by
    rw [Subgroup.coe_inv, map_inv]
  have tlK : ∀ (y : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) u, unitaryLocalComponent u y.1 ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r)) →
      localComponentGL u (𝒢.prA y) ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin Rank.r) := fun y u hy => by
    refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => by rw [tl]; exact (SymplecticTransfer.mem_integralGLSubgroup.1 hy).1 _ _, fun i j => ?_⟩
    rw [← map_inv, ← map_inv, tl, cinv]; exact (SymplecticTransfer.mem_integralGLSubgroup.1 hy).2 _ _
  by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
  · obtain ⟨v, e | e⟩ := (hL.mem _).1 hw
    · subst e
      have h0 := (mem_iwahori_iff_norm_lt_one _).1 (by simpa [unitaryLevelFamily_pv hL] using hxw (pv v))
      rw [hJ _ hw, mem_iwahori_iff_norm_lt_one]
      refine ⟨tlK x _ h0.1, fun a b hab => ?_⟩
      rw [tl]; exact h0.2 _ _ (by rw [Fin.lt_def, siegelIndex_inl_val, siegelIndex_inl_val]; exact hab)
    · subst e
      have h0 := (mem_iwahori_iff_norm_lt_one _).1 (by simpa [unitaryLevelFamily_pv hL] using hxw (pv v))
      have hK : unitaryLocalComponent (cP (pv v)) x.1 ∈ SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)) := by simpa [unitaryLevelFamily_cP_pv hL] using hxw (cP (pv v))
      have hA : ∀ i j, UnitaryLift.mat x.1 (Sum.inl i) (Sum.inl j) = (𝒢.prA x).val i j := fun i j => (𝒢.isSiegelProjectionA x i j).symm
      have dblk : ∀ i j, (conjAntitransposeInv (UnitaryLift.conjPlace_conjPlace₆ (pv v)) (localComponentGL (cP (pv v)) (𝒢.prA x))).val i j =
          (unitaryLocalComponent (pv v) x.1).val (IwahoriModel.VH.ix4 (Sum.inr i.rev)) (IwahoriModel.VH.ix4 (Sum.inr j.rev)) := fun i j => by
        rw [cmpUU_val_ix4₂, blk_D x.1 x.2 (𝒢.prA x) hA, ev_star, psi_val, ← map_inv]; rfl
      rw [hJ _ hw, ← conjAntitransposeInv_mem_iwahori_iff (UnitaryLift.conjPlace_conjPlace₆ (pv v)), mem_iwahori_iff_norm_lt_one]
      refine ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩, fun a b hab => ?_⟩
      · rw [dblk]; exact (SymplecticTransfer.mem_integralGLSubgroup.1 h0.1).1 _ _
      · rw [psi_inv_val]; simp only [conjAntitranspose, UnitaryLift.norm_cL]; rw [tl]; exact (SymplecticTransfer.mem_integralGLSubgroup.1 hK).1 _ _
      · rw [dblk]
        refine h0.2 _ _ ?_
        rw [Fin.lt_def, siegelIndex_inr_val, siegelIndex_inr_val]
        have := a.isLt; have := b.isLt; simp only [Fin.val_rev]
        rw [Fin.lt_def] at hab
        omega
  · by_cases hS : w ∈ S
    · have h0 : unitaryLocalComponent w x.1 ∈ leviCongruenceLevel 𝒢 J (N w) w := by simpa [unitaryLevelFamily_off hL S J N w hw hS] using hxw w
      obtain ⟨g, hg, hk⟩ := exists_of_mem_leviCongruenceLevel J hG.lev (N w) w h0
      set y : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := x * (𝒢.sA g)⁻¹
      have hy : unitaryLocalComponent w y.1 = unitaryLocalComponent w x.1 * (unitaryLocalComponent w (𝒢.sA g).1)⁻¹ := by
        simp only [y, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      have hpr : 𝒢.prA x = 𝒢.prA y * g := by
        simp only [y, map_mul, map_inv, (𝒢.hsA g).1, inv_mul_cancel_right]
      have one_ix : ∀ i j, (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv L w)) (IwahoriModel.VH.ix4 (Sum.inl i))
          (IwahoriModel.VH.ix4 (Sum.inl j)) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) (Fv L w)) i j := fun i j => by
        simp [Matrix.one_apply, IwahoriModel.VH.ix4.injective.eq_iff]
      have hc : localComponentGL w (𝒢.prA y) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin Rank.r) (N w) := by
        rw [← hy] at hk
        refine SymplecticTransfer.mem_principalCongruenceSubgroupGL.2 ⟨fun i j => ?_, fun i j => ?_⟩
        · have := (SymplecticTransfer.mem_principalCongruenceSubgroupGL.1 hk).1 (IwahoriModel.VH.ix4 (Sum.inl i)) (IwahoriModel.VH.ix4 (Sum.inl j))
          rw [Matrix.sub_apply, ← tl, one_ix] at this
          exact this
        · have := (SymplecticTransfer.mem_principalCongruenceSubgroupGL.1 hk).2 (IwahoriModel.VH.ix4 (Sum.inl i)) (IwahoriModel.VH.ix4 (Sum.inl j))
          rw [Matrix.sub_apply, ← cinv, ← tl, one_ix, map_inv] at this
          rwa [← map_inv]
      rw [hpr, map_mul]
      exact mul_mem (hN w hc) ((mem_prodGL J g).1 hg w)
    · rw [hG.off w hS]
      exact tlK x w (by simpa [unitaryLevelFamily_out hL S J N w hw hS] using hxw w)

theorem neat_of_deep_component (S : Finset (Pl L)) (J : LvJ L Rank.r) (N : Pl L → ℕ) (hG : IsHyperspecialOutsideLevel l J S) (Jt' : AutomorphicCohomology.LocalLevelFamily L)
    (w₀ : Pl L) (hJt : Jt' w₀ = leviCongruenceLevel 𝒢 J (N w₀) w₀) (p₀ : ℕ) (hp : p₀.Prime) (hpw : (p₀ : 𝓞 L) ∈ w₀.asIdeal)
    (hbox : ∀ w ∈ ({w₀, cP w₀} : Set (Pl L)), ∀ g ∈ J w, ∀ i j,
      Valued.v (g.val i j - (1 : Matrix _ _ (Fv L w)) i j) ≤ Valued.v ((p₀ : Fv L w) ^ 2))
    (hN : ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin (2 * Rank.r)) (N w₀), ∀ i j,
      Valued.v (k.val i j - (1 : Matrix _ _ (Fv L w₀)) i j) ≤ Valued.v ((p₀ : Fv L w₀) ^ 2)) :
    ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ Jt') := by
  intro g γ hγ hfin
  have h0 : unitaryLocalComponent w₀ (g⁻¹ * rationalToAdelicUnitary₂ L γ * g) ∈ leviCongruenceLevel 𝒢 J (N w₀) w₀ := by
    simpa [hJt] using (mem_unitaryProductLevel _ _).1 hγ w₀
  obtain ⟨g', hg', hk⟩ := exists_of_mem_leviCongruenceLevel J hG.lev (N w₀) w₀ h0
  set z := unitaryLocalComponent w₀ (g⁻¹ * rationalToAdelicUnitary₂ L γ * g) with hz
  set m := unitaryLocalComponent w₀ (𝒢.sA g').1 with hm
  set c := Valued.v ((p₀ : Fv L w₀) ^ 2) with hcdef
  have hc1 : c ≤ 1 := by
    rw [hcdef, ← Valued.toNormedField.norm_le_one_iff, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  have bk := hN _ hk
  have bm : ∀ a b, Valued.v (m.val a b - (1 : Matrix _ _ (Fv L w₀)) a b) ≤ c := by
    intro a b
    obtain ⟨p, rfl⟩ := IwahoriModel.VH.ix4.surjective a
    obtain ⟨q, rfl⟩ := IwahoriModel.VH.ix4.surjective b
    have one_ix : (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv L w₀)) (IwahoriModel.VH.ix4 p) (IwahoriModel.VH.ix4 q) =
        if p = q then 1 else 0 := by simp [Matrix.one_apply, IwahoriModel.VH.ix4.injective.eq_iff]
    rw [hm, cmpUU_val_ix4₂, one_ix]
    rcases p with i | i <;> rcases q with j | j
    · rw [sA_A]
      have := hbox w₀ (by simp) _ ((mem_prodGL J g').1 hg' w₀) i j
      simp only [Matrix.one_apply] at this
      rw [hcdef]; simp only [Sum.inl.injEq]; exact this
    · have : UnitaryLift.mat (𝒢.sA g').1 (Sum.inl i) (Sum.inr j) = 0 := congrFun (congrFun (𝒢.hsA g').2 i) j
      simp [this]
    · have : UnitaryLift.mat (𝒢.sA g').1 (Sum.inr i) (Sum.inl j) = 0 := congrFun (congrFun (𝒢.sA g').2 i) j
      simp [this]
    · rw [sA_D, ev_star]
      have := hbox (cP w₀) (by simp) _ ((mem_prodGL J g'⁻¹).1 (inv_mem hg') (cP w₀)) j i
      have e : (if (Sum.inr i : UnitaryLift.EvenUnitaryIndex Rank.r) = Sum.inr j then (1 : Fv L w₀) else 0) =
          UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ w₀) ((1 : Matrix (Fin Rank.r) (Fin Rank.r) (Fv L (cP w₀))) j i) := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Matrix.one_apply, Ne.symm hij]
      rw [e, ← map_sub]
      refine le_of_eq_of_le (DefiniteUnitaryGroup.valuation_localConj _ _ _) (this.trans (le_of_eq ?_))
      rw [hcdef]
      have h2 : UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ w₀) ((p₀ : Fv L (cP w₀)) ^ 2) = (p₀ : Fv L w₀) ^ 2 := by simp
      rw [← h2]; exact (DefiniteUnitaryGroup.valuation_localConj _ _ _).symm
  have box_mul : ∀ {P Q : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv L w₀)},
      (∀ a b, Valued.v (P a b - (1 : Matrix _ _ (Fv L w₀)) a b) ≤ c) →
      (∀ a b, Valued.v (Q a b - (1 : Matrix _ _ (Fv L w₀)) a b) ≤ c) →
      ∀ a b, Valued.v ((P * Q) a b - (1 : Matrix _ _ (Fv L w₀)) a b) ≤ c := by
    intro P Q hP hQ a b
    have E : P * Q - 1 = (P - 1) * (Q - 1) + (P - 1) + (Q - 1) := by noncomm_ring
    have := congrFun (congrFun E a) b
    simp only [Matrix.sub_apply, Matrix.add_apply] at this
    rw [this]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ (hP a b)) (hQ a b)
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun k _ => ?_
    simp only [Matrix.sub_apply, map_mul]
    calc _ ≤ c * c := mul_le_mul' (hP a k) (hQ k b)
      _ ≤ c * 1 := by gcongr
      _ = c := mul_one c
  have bz : ∀ a b, Valued.v (z.val a b - (1 : Matrix _ _ (Fv L w₀)) a b) ≤ c := by
    have e : z = (z * m⁻¹) * m := by group
    rw [e]
    exact box_mul bk bm
  have hfz : IsOfFinOrder z := by
    have := ((unitaryLocalComponent w₀).comp ((MulAut.conj g⁻¹).toMonoidHom.comp (rationalToAdelicUnitary₂ L))).isOfFinOrder hfin
    simpa [hz, MulAut.conj_apply] using this
  have hz1 : z = 1 := UnitaryCusps.UnitarySymmetricSpace₂.congruenceTorsionFree_holds₃ L (Fin (2 * Rank.r)) w₀ p₀ z hp hpw bz hfz
  have hr : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ L γ) = 1 := by
    have e : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ L γ) = unitaryLocalComponent w₀ g * z * (unitaryLocalComponent w₀ g)⁻¹ := by
      rw [hz, map_mul, map_mul, map_inv]; group
    rw [e, hz1]; group
  refine Subtype.ext (Units.ext (Matrix.ext fun p q => ?_))
  have := congrArg (fun u : GL (Fin (2 * Rank.r)) (Fv L w₀) => u.val (IwahoriModel.VH.ix4 p) (IwahoriModel.VH.ix4 q)) hr
  simp only [Units.val_one] at this
  rw [cmpUU_val_ix4₂] at this
  have e1 : AutomorphicRepresentationsGL.ev w₀ (UnitaryLift.mat (rationalToAdelicUnitary₂ L γ) p q) = algebraMap L (Fv L w₀) (UnitaryLift.mat γ p q) := rfl
  rw [e1] at this
  refine (algebraMap L (Fv L w₀)).injective ?_
  rw [this]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [Matrix.one_apply, hpq, IwahoriModel.VH.ix4.injective.eq_iff]

omit [IsCMField L] in
theorem exists_N (J : LvJ L Rank.r) (hJ : IsLev J) (w₀ : Pl L) (p₀ : ℕ) (hp : p₀.Prime) : ∃ N : Pl L → ℕ,
    (∀ w, SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin Rank.r) (N w) ≤ J w) ∧ ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin (2 * Rank.r)) (N w₀), ∀ i j,
      Valued.v (k.val i j - (1 : Matrix _ _ (Fv L w₀)) i j) ≤ Valued.v ((p₀ : Fv L w₀) ^ 2) := by
  have h1 : ∀ w, ∃ n, SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin Rank.r) n ≤ J w := fun w => by
    obtain ⟨n, hn⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL ((hJ.1 w).1.mem_nhds (one_mem (J w)))
    exact ⟨n, fun k hk => hn k hk⟩
  have hp0 : (p₀ : Fv L w₀) ≠ 0 := by
    rw [← map_natCast (algebraMap L (Fv L w₀))]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (pow_ne_zero 2 hp0))
    (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w₀))
  refine ⟨fun w => max (h1 w).choose (if w = w₀ then n₀ else 0),
    fun w => (SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_left _ _)).trans (h1 w).choose_spec, fun k hk i j => ?_⟩
  have hk' : k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin (2 * Rank.r)) n₀ := SymplecticTransfer.principalCongruenceSubgroupGL_anti (by simp) hk
  have := (SymplecticTransfer.mem_principalCongruenceSubgroupGL.1 hk').1 i j
  rw [← Valued.toNormedField.norm_le_iff]
  have h2 : ‖k.val i j - (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv L w₀)) i j‖ ≤ (SymplecticTransfer.qv w₀)⁻¹ ^ n₀ := by
    simpa [Matrix.sub_apply] using this
  exact h2.trans hn₀.le
end lev

theorem levEx_holds : Classicality.T.LevEx := by
  intro _ L _ _ l _ O E _ _ _ _ Lc pv κ 𝒢 S J hL hU hS hG hJ hw₀
  obtain ⟨w₀, h₀, hw₀', p₀, hp, hpw, hbox⟩ := hw₀
  obtain ⟨N, hN1, hN2⟩ := exists_N J hG.lev w₀ p₀ hp
  have hsub : UnitaryTraceFormula.ovP L l ⊆ S := fun w hw => hG.ell w hw
  have hfin : (UnitaryTraceFormula.ovP L l).Finite := S.finite_toSet.subset hsub
  refine ⟨gl_part 𝒢 hL J hJ, unitaryLevelFamily 𝒢 S J N, ⟨hG, ⟨hfin.toFinset, Set.Finite.coe_toFinset hfin, ?_⟩, prA_mem_prodGL_of_mem_unitaryLevelFamily hL S J N hG hJ hN1,
    unitaryLevelFamily_sec hL S J N hG hJ⟩, mem_prodUU_unitaryLevelFamily_iff hL S J N, fun v => ⟨unitaryLevelFamily_pv hL S J N v, unitaryLevelFamily_cP_pv hL S J N v⟩⟩
  refine ⟨unitaryLevelFamily_lev hL S J N hG, fun w hw => ?_, hS, by simpa using hsub, fun w => ?_, by simp,
    neat_of_deep_component S J N hG _ w₀ (unitaryLevelFamily_off hL S J N w₀ hw₀' h₀) p₀ hp hpw hbox hN2⟩
  · exact unitaryLevelFamily_out hL S J N w (fun h => hw (hsub h)) hw
  · simp only [Set.Finite.mem_toFinset]
    constructor
    · intro h
      obtain ⟨v, e | e⟩ := (hL.mem _).1 h
      · exact (hL.mem _).2 ⟨v, Or.inr (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])⟩
      · exact (hL.mem _).2 ⟨v, Or.inl (by rw [← UnitaryLift.conjPlace_conjPlace₆ w, e, UnitaryLift.conjPlace_conjPlace₆])⟩
    · intro h
      obtain ⟨v, e | e⟩ := (hL.mem _).1 h
      · exact (hL.mem _).2 ⟨v, Or.inr (by rw [e])⟩
      · exact (hL.mem _).2 ⟨v, Or.inl (by rw [e, UnitaryLift.conjPlace_conjPlace₆])⟩
end IwahoriCompletionComparison

theorem levEx : Classicality.T.LevEx := IwahoriCompletionComparison.levEx_holds
end UnitaryCusps
end
end

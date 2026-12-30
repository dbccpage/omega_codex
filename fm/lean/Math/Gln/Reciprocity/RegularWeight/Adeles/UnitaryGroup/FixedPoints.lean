import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Defs
import Gln.Functoriality.SmallRank.Lattices.LatticeTypes.ReductionOfSubspaces
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.VC
namespace UnitaryInvolutionComparison
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
abbrev I2 := UnitaryLift.EvenUnitaryIndex Rank.r
abbrev FiniteAdelicGL₃ (E : Type) [Field E] [NumberField E] := GL I2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
theorem cmp_val {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl E) (A : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    (ArithmeticGroupCohomology.localComponentGL w A).val = A.val.map (AutomorphicRepresentationsGL.ev w) := rfl
theorem cmp_loc {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl E) (x : GL ι (Fv E w)) :
    ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {ι : Type} [Fintype ι] [DecidableEq ι] {w w' : Pl E} (h : w' ≠ w) (x : GL ι (Fv E w)) :
    ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem gl_ext {g g' : FiniteAdelicGL₃ E} (h : ∀ w, ArithmeticGroupCohomology.localComponentGL w g = ArithmeticGroupCohomology.localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL I2 (Fv E w) => x.val a b) (h w))
section T
variable {A : Type} [CommRing A] [StarRing A]
def tw (X : GL I2 A) : GL I2 A where
  val := (UnitaryLift.EvenFormMatrix Rank.r A) * (X⁻¹).valᴴ * (UnitaryLift.EvenFormMatrix Rank.r A)
  inv := (UnitaryLift.EvenFormMatrix Rank.r A) * X.valᴴ * (UnitaryLift.EvenFormMatrix Rank.r A)
  val_inv := by
    have e : (X⁻¹).valᴴ * X.valᴴ = 1 := by rw [← conjTranspose_mul]; simp
    calc _ = (UnitaryLift.EvenFormMatrix Rank.r A) * ((X⁻¹).valᴴ * ((UnitaryLift.EvenFormMatrix Rank.r A) * (UnitaryLift.EvenFormMatrix Rank.r A)) * X.valᴴ) * (UnitaryLift.EvenFormMatrix Rank.r A) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one, e, Matrix.mul_one, UnitaryLift.evenFormMatrix_mul_self]
  inv_val := by
    have e : X.valᴴ * (X⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul]; simp
    calc _ = (UnitaryLift.EvenFormMatrix Rank.r A) * (X.valᴴ * ((UnitaryLift.EvenFormMatrix Rank.r A) * (UnitaryLift.EvenFormMatrix Rank.r A)) * (X⁻¹).valᴴ) * (UnitaryLift.EvenFormMatrix Rank.r A) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one, e, Matrix.mul_one, UnitaryLift.evenFormMatrix_mul_self]
theorem tw_val (X : GL I2 A) : (tw X).val = (UnitaryLift.EvenFormMatrix Rank.r A) * (X⁻¹).valᴴ * (UnitaryLift.EvenFormMatrix Rank.r A) := rfl
theorem tw_mul (X Y : GL I2 A) : tw (X * Y) = tw X * tw Y := by
  refine Units.ext ?_
  rw [Units.val_mul, tw_val, tw_val, tw_val, _root_.mul_inv_rev, Units.val_mul, conjTranspose_mul]
  calc _ = (UnitaryLift.EvenFormMatrix Rank.r A) * (X⁻¹).valᴴ * 1 * (Y⁻¹).valᴴ * (UnitaryLift.EvenFormMatrix Rank.r A) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [← UnitaryLift.evenFormMatrix_mul_self (n := Rank.r) (A := A)]; simp only [Matrix.mul_assoc]
theorem tw_tw (X : GL I2 A) : tw (tw X) = X := by
  refine Units.ext ?_
  have e : ((tw X)⁻¹).val = UnitaryLift.EvenFormMatrix Rank.r A * X.valᴴ * UnitaryLift.EvenFormMatrix Rank.r A := rfl
  rw [tw_val, e]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, UnitaryLift.evenFormMatrix_conjTranspose]
  calc _ = (UnitaryLift.EvenFormMatrix Rank.r A * UnitaryLift.EvenFormMatrix Rank.r A) * X.val * (UnitaryLift.EvenFormMatrix Rank.r A * UnitaryLift.EvenFormMatrix Rank.r A) := by simp only [Matrix.mul_assoc]
    _ = X.val := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]
theorem mem_iff (X : GL I2 A) : X ∈ UnitaryLift.UG (UnitaryLift.EvenFormMatrix Rank.r A) ↔ tw X = X := by
  have hi : X.val * (X⁻¹).val = 1 := by simp
  have hj : (X⁻¹).valᴴ * X.valᴴ = 1 := by rw [← conjTranspose_mul, hi, conjTranspose_one]
  have hk : X.valᴴ * (X⁻¹).valᴴ = 1 := mul_eq_one_comm.1 hj
  constructor
  · intro (h : X.val * (UnitaryLift.EvenFormMatrix Rank.r A) * X.valᴴ = (UnitaryLift.EvenFormMatrix Rank.r A))
    refine Units.ext ?_
    rw [tw_val]
    calc _ = (X.val * (UnitaryLift.EvenFormMatrix Rank.r A) * X.valᴴ) * (X⁻¹).valᴴ * (UnitaryLift.EvenFormMatrix Rank.r A) := by rw [h]
      _ = X.val * (UnitaryLift.EvenFormMatrix Rank.r A) * (X.valᴴ * (X⁻¹).valᴴ) * (UnitaryLift.EvenFormMatrix Rank.r A) := by simp only [Matrix.mul_assoc]
      _ = X.val := by rw [hk, Matrix.mul_one, Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one]
  · intro h
    have h' : (UnitaryLift.EvenFormMatrix Rank.r A) * (X⁻¹).valᴴ * (UnitaryLift.EvenFormMatrix Rank.r A) = X.val := congrArg Units.val h
    show X.val * (UnitaryLift.EvenFormMatrix Rank.r A) * X.valᴴ = (UnitaryLift.EvenFormMatrix Rank.r A)
    calc _ = ((UnitaryLift.EvenFormMatrix Rank.r A) * (X⁻¹).valᴴ * (UnitaryLift.EvenFormMatrix Rank.r A)) * (UnitaryLift.EvenFormMatrix Rank.r A) * X.valᴴ := by rw [h']
      _ = (UnitaryLift.EvenFormMatrix Rank.r A) * ((X⁻¹).valᴴ * ((UnitaryLift.EvenFormMatrix Rank.r A) * (UnitaryLift.EvenFormMatrix Rank.r A)) * X.valᴴ) := by simp only [Matrix.mul_assoc]
      _ = (UnitaryLift.EvenFormMatrix Rank.r A) := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one, hj, Matrix.mul_one]
end T
theorem cmp_tw (p : Pl E) (X : FiniteAdelicGL₃ E) : (ArithmeticGroupCohomology.localComponentGL p (tw X)).val =
    UnitaryLift.EvenFormMatrix Rank.r (Fv E p) * (((ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X)⁻¹).val.map (UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl p)))ᵀ * UnitaryLift.EvenFormMatrix Rank.r (Fv E p) := by
  have e : ((X⁻¹).valᴴ).map (AutomorphicRepresentationsGL.ev p) = (((ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X)⁻¹).val.map (UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl p)))ᵀ := by
    rw [← map_inv]
    refine Matrix.ext fun i j => ?_
    exact DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) (AutomorphyLiftingStatement.cPl_cPl p) ((X⁻¹).val j i)
  have hS : (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).map (AutomorphicRepresentationsGL.ev p) = UnitaryLift.EvenFormMatrix Rank.r (Fv E p) := by
    simp [UnitaryLift.EvenFormMatrix, Matrix.fromBlocks_map, Matrix.map_one]
  rw [cmp_val, tw_val, Matrix.map_mul, Matrix.map_mul, hS, e]
theorem cmp_tw_congr (p : Pl E) {X Y : FiniteAdelicGL₃ E} (h : ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X = ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) Y) :
    ArithmeticGroupCohomology.localComponentGL p (tw X) = ArithmeticGroupCohomology.localComponentGL p (tw Y) :=
  Units.ext (by rw [cmp_tw, cmp_tw, h])
theorem cmp_tw_one (p : Pl E) {X : FiniteAdelicGL₃ E} (h : ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X = 1) : ArithmeticGroupCohomology.localComponentGL p (tw X) = 1 := by
  refine Units.ext ?_
  rw [cmp_tw, h]
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_multiply]
theorem comm_loc (w : Pl E) (hw : UnitaryLift.cP w ≠ w) (a b : GL I2 (Fv E w)) :
    ArithmeticGroupCohomology.localToAdelicGL w a * tw (ArithmeticGroupCohomology.localToAdelicGL w b) = tw (ArithmeticGroupCohomology.localToAdelicGL w b) * ArithmeticGroupCohomology.localToAdelicGL w a := gl_ext fun p => by
  rw [map_mul, map_mul]
  by_cases h : p = w
  · subst h
    rw [cmp_tw_one p (cmp_loc_ne hw b)]
    simp
  · rw [cmp_loc_ne h a]
    simp
def emb (w : Pl E) (x : GL I2 (Fv E w)) : FiniteAdelicGL₃ E := ArithmeticGroupCohomology.localToAdelicGL w x * tw (ArithmeticGroupCohomology.localToAdelicGL w x)
theorem emb_fix (w : Pl E) (hw : UnitaryLift.cP w ≠ w) (x : GL I2 (Fv E w)) : tw (emb w x) = emb w x := by
  rw [emb, tw_mul, tw_tw, comm_loc w hw x x]
theorem emb_mul (w : Pl E) (hw : UnitaryLift.cP w ≠ w) (x y : GL I2 (Fv E w)) : emb w (x * y) = emb w x * emb w y := by
  simp only [emb, map_mul, tw_mul]
  calc _ = ArithmeticGroupCohomology.localToAdelicGL w x * (ArithmeticGroupCohomology.localToAdelicGL w y * tw (ArithmeticGroupCohomology.localToAdelicGL w x)) * tw (ArithmeticGroupCohomology.localToAdelicGL w y) := by simp only [mul_assoc]
    _ = _ := by rw [comm_loc w hw y x]; simp only [mul_assoc]
theorem cmp_emb_self (w : Pl E) (hw : UnitaryLift.cP w ≠ w) (x : GL I2 (Fv E w)) : ArithmeticGroupCohomology.localComponentGL w (emb w x) = x := by
  rw [emb, map_mul, cmp_loc, cmp_tw_one w (cmp_loc_ne hw x), mul_one]
theorem cmp_emb_ne (w u : Pl E) (h1 : u ≠ w) (h2 : u ≠ UnitaryLift.cP w) (x : GL I2 (Fv E w)) :
    ArithmeticGroupCohomology.localComponentGL u (emb w x) = 1 := by
  have h3 : UnitaryLift.cP u ≠ w := fun e => h2 (by rw [← e]; exact (AutomorphyLiftingStatement.cPl_cPl u).symm)
  rw [emb, map_mul, cmp_loc_ne h1, cmp_tw_one u (cmp_loc_ne h3 x), mul_one]
def jU (w : Pl E) (hw : UnitaryLift.cP w ≠ w) : GL (Fin (2 * Rank.r)) (Fv E w) →* IwahoriModel.VH.UUa E :=
  MonoidHom.mk' (fun g => ⟨emb w (IwahoriModel.VH.reindexGL₃.symm g), (mem_iff _).2 (emb_fix w hw _)⟩) fun a b =>
    Subtype.ext (by
      show emb w (IwahoriModel.VH.reindexGL₃.symm (a * b)) = emb w (IwahoriModel.VH.reindexGL₃.symm a) * emb w (IwahoriModel.VH.reindexGL₃.symm b)
      rw [map_mul, emb_mul w hw])
theorem isLocalUnitaryEmbedding_splitPlace (w : Pl E) (hw : UnitaryLift.cP w ≠ w) : IwahoriModel.VH.IsLocalUnitaryEmbedding w (jU w hw) where
  self g := by
    show IwahoriModel.VH.reindexGL₃ (ArithmeticGroupCohomology.localComponentGL w (emb w (IwahoriModel.VH.reindexGL₃.symm g))) = g
    rw [cmp_emb_self w hw, MulEquiv.apply_symm_apply]
  other g u h1 h2 := by
    show IwahoriModel.VH.reindexGL₃ (ArithmeticGroupCohomology.localComponentGL u (emb w (IwahoriModel.VH.reindexGL₃.symm g))) = 1
    rw [cmp_emb_ne w u h1 h2, map_one]
theorem eq_of (w : Pl E) (x y : IwahoriModel.VH.UUa E) (h : IwahoriModel.VH.unitaryLocalComponent w x = IwahoriModel.VH.unitaryLocalComponent w y)
    (ho : ∀ u, u ≠ w → u ≠ UnitaryLift.cP w → IwahoriModel.VH.unitaryLocalComponent u x = IwahoriModel.VH.unitaryLocalComponent u y) : x = y := by
  have hc : ∀ q, q = w → ArithmeticGroupCohomology.localComponentGL q x.1 = ArithmeticGroupCohomology.localComponentGL q y.1 := by
    rintro _ rfl
    exact IwahoriModel.VH.reindexGL₃.injective h
  have ex : tw x.1 = x.1 := (mem_iff x.1).1 x.2
  have ey : tw y.1 = y.1 := (mem_iff y.1).1 y.2
  refine Subtype.ext (gl_ext fun p => ?_)
  by_cases h1 : p = w
  · exact hc p h1
  by_cases h2 : p = UnitaryLift.cP w
  · calc ArithmeticGroupCohomology.localComponentGL p x.1 = ArithmeticGroupCohomology.localComponentGL p (tw x.1) := by rw [ex]
      _ = ArithmeticGroupCohomology.localComponentGL p (tw y.1) := cmp_tw_congr p (hc _ (by rw [h2]; exact AutomorphyLiftingStatement.cPl_cPl w))
      _ = ArithmeticGroupCohomology.localComponentGL p y.1 := by rw [ey]
  · exact IwahoriModel.VH.reindexGL₃.injective (ho p h1 h2)
end UnitaryInvolutionComparison
theorem localUnitaryEmbedding_exists : IwahoriModel.VH.LocalUnitaryEmbeddingUnique := by
  intro E _ _ _ w hw
  refine ⟨UnitaryInvolutionComparison.jU w hw, UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace w hw, fun j hj => MonoidHom.ext fun g => ?_⟩
  have hl := UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace w hw
  exact UnitaryInvolutionComparison.eq_of w _ _ ((hj.self g).trans (hl.self g).symm) fun u h1 h2 =>
    (hj.other g u h1 h2).trans (hl.other g u h1 h2).symm
end IwahoriModel.VC

end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
noncomputable section
namespace IwahoriModel
variable [Rank]
def LandherrSplitUnitary : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (β : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F),
  UnitaryLift.Unr F → βᴴ = β →
  (∀ φ : F →+* ℂ, ∃ P N : Submodule ℂ (UnitaryLift.EvenUnitaryIndex Rank.r → ℂ), Module.finrank ℂ P = Rank.r ∧ Module.finrank ℂ N = Rank.r ∧
    (∀ v ∈ P, v ≠ 0 → 0 < (star v ⬝ᵥ (β.map φ *ᵥ v)).re) ∧ (∀ v ∈ N, v ≠ 0 → (star v ⬝ᵥ (β.map φ *ᵥ v)).re < 0)) →
  (∃ (x : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F), x.valᴴ * β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * x.val = ν • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) →
  ∃ γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F, γ.valᴴ * β * γ.val = UnitaryLift.EvenFormMatrix Rank.r F
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.CC
noncomputable section
namespace IwahoriModel.AdelicLattices
namespace LatticeReductionBounds
open _root_.ModularityOverCMFields.LatticeReductionBounds (ReducedSubspace₂ exists_eq_uniformizer_smul_of_reduce_eq_zero integralVector_add integralVector_smul integralVector_sub₂ integralVector_zero₂ mem_reducedSubspace reduceVector_add₂ reduceVector_smul reduceVector_smul_eq_zero_of_val_lt_one reduceVector_sub₂ toOv_apply_of_intV valuation_uniformizer_lt_one₄)
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem prim {x : Fin n → Ew E w} (hx : x ≠ 0) :
    ∃ c : Ew E w, c ≠ 0 ∧ IsIntegralLocalVector₂ (c • x) ∧ residueVector₂ (c • x) ≠ 0 := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hx
  have : Nonempty (Fin n) := ⟨i0⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => Valued.v (x i))
  have hne : x i ≠ 0 := fun e => hi0 (by
    have := hi i0
    rw [e, map_zero, le_zero_iff, map_eq_zero] at this
    exact this)
  have hv : Valued.v (x i) ≠ 0 := (Valuation.ne_zero_iff _).2 hne
  have hint : IsIntegralLocalVector₂ ((x i)⁻¹ • x) := fun j => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 hv), mul_one]
    exact hi j
  refine ⟨(x i)⁻¹, inv_ne_zero hne, hint, fun h => ?_⟩
  have := (residueVector_apply_eq_zero_iff hint i).1 (congrFun h i)
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne, map_one] at this
  exact lt_irrefl _ this

theorem finrank_reduction_le (U : Submodule (Ew E w) (Fin n → Ew E w)) :
    Module.finrank (kw w) (ReducedSubspace₂ U) ≤ Module.finrank (Ew E w) U := by
  let b := Module.finBasis (kw w) (ReducedSubspace₂ U)
  choose x hxU hxI hxr using fun i => mem_reducedSubspace.1 (b i).2
  have hli : LinearIndependent (Ew E w) (fun i => (⟨x i, hxU i⟩ : U)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i0
    by_contra hne
    have : Nonempty (Fin (Module.finrank (kw w) (ReducedSubspace₂ U))) := ⟨i0⟩
    obtain ⟨m, hm⟩ := Finite.exists_max (fun i => Valued.v (g i))
    have hgm : g m ≠ 0 := fun e => hne (by
      have := hm i0
      rw [e, map_zero, le_zero_iff, map_eq_zero] at this
      exact this)
    have hv : Valued.v (g m) ≠ 0 := (Valuation.ne_zero_iff _).2 hgm
    have hh : ∀ i, Valued.v ((g m)⁻¹ * g i) ≤ 1 := fun i => by
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 hv), mul_one]
      exact hm i
    let hO : _ → LocalIntegerRing w := fun i => ⟨(g m)⁻¹ * g i, mem_adicCompletionIntegers_iff_valuation_le_one.2 (hh i)⟩
    have e : ∑ i, g i • x i = 0 := by
      have := congrArg U.subtype hg
      simpa using this
    have rel : ∀ j, ∑ i, hO i * integralLiftVector (x i) j = 0 := fun j => by
      apply Subtype.ext
      have e2 := congrFun e j
      rw [Finset.sum_apply] at e2
      have e3 : ∑ i, (g m)⁻¹ * g i * x i j = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e2
        simp only [mul_assoc, ← Finset.mul_sum, e2, mul_zero]
      simpa [hO, toOv_apply_of_intV (hxI _)] using e3
    have rel2 : ∑ i, IsLocalRing.residue _ (hO i) • b i = 0 := by
      ext j
      have := congrArg (IsLocalRing.residue (LocalIntegerRing w)) (rel j)
      rw [map_sum, map_zero] at this
      simpa [Submodule.coe_sum, Finset.sum_apply, ← hxr, residueVector₂] using this
    have h0 := Fintype.linearIndependent_iff.1 b.linearIndependent _ rel2 m
    have h1 : hO m = 1 := Subtype.ext (inv_mul_cancel₀ hgm)
    rw [h1, map_one] at h0
    exact one_ne_zero h0
  have := hli.fintype_card_le_finrank
  simpa using this

theorem ge_aux (d : ℕ) : ∀ U : Submodule (Ew E w) (Fin n → Ew E w),
    d ≤ Module.finrank (Ew E w) U → d ≤ Module.finrank (kw w) (ReducedSubspace₂ U) := by
  induction d with
  | zero => intro U _; exact Nat.zero_le _
  | succ d ih =>
    intro U hU
    have hb : U ≠ ⊥ := fun e => by
      rw [e, finrank_bot] at hU
      omega
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    obtain ⟨c, -, ix, rx⟩ := prim hx0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 rx
    let f : U →ₗ[Ew E w] Ew E w := (LinearMap.proj i : (Fin n → Ew E w) →ₗ[Ew E w] Ew E w).comp U.subtype
    let U' : Submodule (Ew E w) (Fin n → Ew E w) := (LinearMap.ker f).map U.subtype
    have hU' : d ≤ Module.finrank (Ew E w) U' := by
      have h1 := LinearMap.finrank_range_add_finrank_ker f
      have h2 : Module.finrank (Ew E w) (LinearMap.range f) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range f)
      have h3 : Module.finrank (Ew E w) U' = Module.finrank (Ew E w) (LinearMap.ker f) :=
        Submodule.finrank_map_subtype_eq U _
      omega
    have hle : ReducedSubspace₂ U' ≤ ReducedSubspace₂ U := fun z hz => by
      obtain ⟨y, hyU, iy, rfl⟩ := mem_reducedSubspace.1 hz
      obtain ⟨y', -, rfl⟩ := hyU
      exact mem_reducedSubspace.2 ⟨y', y'.2, iy, rfl⟩
    have hnot : residueVector₂ (c • x) ∉ ReducedSubspace₂ U' := fun hz => by
      obtain ⟨y, hyU, iy, e⟩ := mem_reducedSubspace.1 hz
      obtain ⟨y', hy', rfl⟩ := hyU
      have hyi : (y' : Fin n → Ew E w) i = 0 := hy'
      apply hi
      rw [← e]
      exact (residueVector_apply_eq_zero_iff iy i).2 (by simp [hyi])
    have hlt : ReducedSubspace₂ U' < ReducedSubspace₂ U :=
      lt_of_le_of_ne hle fun e => hnot (e ▸ mem_reducedSubspace.2 ⟨_, U.smul_mem c hxU, ix, rfl⟩)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := ih U' hU'
    omega

theorem rank_le_finrank_reduction {U : Submodule (Ew E w) (Fin n → Ew E w)} (hU : Module.finrank (Ew E w) U = Rank.r) :
    Rank.r ≤ Module.finrank (kw w) (ReducedSubspace₂ U) :=
  ge_aux _ U hU.ge

theorem finrank_reduction_eq {U : Submodule (Ew E w) (Fin n → Ew E w)} (hU : Module.finrank (Ew E w) U = Rank.r) :
    Module.finrank (kw w) (ReducedSubspace₂ U) = Rank.r :=
  le_antisymm (hU ▸ finrank_reduction_le U) (rank_le_finrank_reduction hU)

theorem mem_preimageLattice_reduction_iff {U : Submodule (Ew E w) (Fin n → Ew E w)} {y : Fin n → Ew E w} :
    y ∈ Lam (ReducedSubspace₂ U) ↔ ∃ a ∈ {y | IsIntegralLocalVector₂ y} ∩ (U : Set (Fin n → Ew E w)), ∃ b ∈ {y | IsIntegralLocalVector₂ y},
      ∃ c : Ew E w, Valued.v c < 1 ∧ y = a + c • b := by
  constructor
  · rintro ⟨iy, x, hxU, ix, hr⟩
    obtain ⟨b, ib, e⟩ := exists_eq_uniformizer_smul_of_reduce_eq_zero (integralVector_sub₂ iy ix) (by rw [reduceVector_sub₂ iy ix, hr, sub_self])
    exact ⟨x, ⟨ix, hxU⟩, b, ib, _, valuation_uniformizer_lt_one₄, by rw [← e, add_sub_cancel]⟩
  · rintro ⟨a, ⟨ia, haU⟩, b, ib, c, hc, rfl⟩
    have i2 := integralVector_smul hc.le ib
    refine ⟨integralVector_add ia i2, a, haU, ia, ?_⟩
    rw [reduceVector_add₂ ia i2, reduceVector_smul_eq_zero_of_val_lt_one hc ib, add_zero]

theorem smul_mem_preimageLattice {P : Submodule (kw w) (Fin n → kw w)} {c : Ew E w} {x : Fin n → Ew E w}
    (hc : Valued.v c ≤ 1) (hx : x ∈ Lam P) : c • x ∈ Lam P := by
  refine ⟨integralVector_smul hc hx.1, ?_⟩
  have := reduceVector_smul (⟨c, mem_adicCompletionIntegers_iff_valuation_le_one.2 hc⟩ : LocalIntegerRing w) hx.1
  rw [show co w ⟨c, mem_adicCompletionIntegers_iff_valuation_le_one.2 hc⟩ = c from rfl] at this
  rw [this]
  exact P.smul_mem _ hx.2

theorem key {U : Submodule (Ew E w) (Fin (2 * Rank.r) → Ew E w)} {P : Submodule (kw w) (Fin (2 * Rank.r) → kw w)}
    {M : Set (Fin (2 * Rank.r) → Ew E w)} (hM : ∀ y, y ∈ M ↔ (pw w).val • y ∈ Lam P)
    (hR : Module.finrank (kw w) (ReducedSubspace₂ U) = Rank.r) (hP : Module.finrank (kw w) P = Rank.r) :
    (∀ y, IsIntegralLocalVector₂ y ↔ ∃ a ∈ M ∩ (U : Set (Fin (2 * Rank.r) → Ew E w)), ∃ b ∈ M, ∃ c : Ew E w,
      Valued.v c < 1 ∧ y = a + c • b) ↔ IsCompl (ReducedSubspace₂ U) P := by
  have hp0 := (pw w).ne_zero
  have hcb : ∀ {b : Fin (2 * Rank.r) → Ew E w} {c : Ew E w}, b ∈ M → Valued.v c < 1 → c • b ∈ Lam P := fun {b c} hb hc => by
    have h1 : Valued.v ((pw w).val⁻¹ * c) ≤ 1 := by
      rw [map_mul, map_inv₀, valuation_uniformizer₃, inv_mul_le_iff₀ (zero_lt_iff.2 WithZero.exp_ne_zero), mul_one]
      exact le_exp_neg_one hc
    have := smul_mem_preimageLattice h1 ((hM b).1 hb)
    rwa [smul_smul, mul_assoc, mul_comm c, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul] at this
  have hint : ∀ {y : Fin (2 * Rank.r) → Ew E w}, IsIntegralLocalVector₂ y → y ∈ M := fun {y} hy => (hM y).2
    ⟨integralVector_smul valuation_uniformizer_lt_one₄.le hy, by rw [reduceVector_smul_eq_zero_of_val_lt_one valuation_uniformizer_lt_one₄ hy]; exact P.zero_mem⟩
  constructor
  · intro H
    have hsup : ReducedSubspace₂ U ⊔ P = ⊤ := by
      refine eq_top_iff.2 fun z _ => ?_
      obtain ⟨y, iy, rfl⟩ := exists_integral_residueVector_eq z
      obtain ⟨a, ⟨ha, haU⟩, b, hb, c, hc, rfl⟩ := (H y).1 iy
      have ia : IsIntegralLocalVector₂ a := (H a).2 ⟨a, ⟨ha, haU⟩, 0, hint integralVector_zero₂, 0, by simp, by simp⟩
      have h2 := hcb hb hc
      rw [reduceVector_add₂ ia h2.1]
      exact Submodule.add_mem_sup ⟨a, haU, ia, rfl⟩ h2.2
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (ReducedSubspace₂ U) P
    rw [hsup, finrank_top, hR, hP, Module.finrank_fin_fun] at hd
    have hinf : ReducedSubspace₂ U ⊓ P = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    exact ⟨disjoint_iff.2 hinf, codisjoint_iff.2 hsup⟩
  · intro hC y
    constructor
    · intro iy
      have : residueVector₂ y ∈ ReducedSubspace₂ U ⊔ P := by
        rw [hC.sup_eq_top]
        trivial
      obtain ⟨r, ⟨x, hxU, ix, rfl⟩, p, hp, e⟩ := Submodule.mem_sup.1 this
      have h3 : y - x ∈ Lam P := ⟨integralVector_sub₂ iy ix, by
        rw [reduceVector_sub₂ iy ix, ← e, add_sub_cancel_left]; exact hp⟩
      refine ⟨x, ⟨hint ix, hxU⟩, (pw w).val⁻¹ • (y - x), (hM _).2 ?_, _, valuation_uniformizer_lt_one₄, ?_⟩
      · rwa [smul_smul, mul_inv_cancel₀ hp0, one_smul]
      · rw [smul_smul, mul_inv_cancel₀ hp0, one_smul, add_sub_cancel]
    · rintro ⟨a, ⟨ha, haU⟩, b, hb, c, hc, rfl⟩
      have h1 := (hM a).1 ha
      have h2 : residueVector₂ ((pw w).val • a) = 0 :=
        (Submodule.disjoint_def.1 hC.disjoint) _ ⟨_, U.smul_mem _ haU, h1.1, rfl⟩ h1.2
      obtain ⟨a', ia', e⟩ := exists_eq_uniformizer_smul_of_reduce_eq_zero h1.1 h2
      rw [smul_right_injective _ hp0 e]
      exact integralVector_add ia' (hcb hb hc).1

end LatticeReductionBounds
end IwahoriModel.AdelicLattices
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open Matrix
noncomputable section
namespace IwahoriModel.LandherrSplitUnitary
def signatureSigns : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ := Sum.elim (fun _ => 1) fun _ => -1
def SignatureMatrix : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ := diagonal signatureSigns
theorem signatureMatrix_mul_self : SignatureMatrix * SignatureMatrix = 1 := by
  rw [SignatureMatrix, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext k; rcases k with k | k <;> simp [signatureSigns]
theorem signatureMatrix_conjTranspose : SignatureMatrixᴴ = SignatureMatrix := by
  rw [SignatureMatrix, diagonal_conjTranspose]; congr 1; funext k; rcases k with k | k <;> simp [signatureSigns]
variable {n : Type} [Fintype n] [DecidableEq n]
theorem le_card (M : Matrix n n ℂ) (p : n → Prop) [DecidablePred p] (P : Submodule ℂ (n → ℂ))
    (hP : ∀ v ∈ P, v ≠ 0 → ∃ k, p k ∧ (M *ᵥ v) k ≠ 0) : Module.finrank ℂ P ≤ Fintype.card {k // p k} := by
  by_contra hlt
  rw [not_le] at hlt
  let L : P →ₗ[ℂ] ({k // p k} → ℂ) :=
    LinearMap.pi fun k => (LinearMap.proj (R := ℂ) (φ := fun _ : n => ℂ) k.1).comp (M.mulVecLin.comp P.subtype)
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by rwa [Module.finrank_fintype_fun_eq_card])
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨k, hk, hne⟩ := hP w.1 w.2 (fun e => hw0 (Subtype.ext e))
  exact hne (congrFun (LinearMap.mem_ker.1 hw) ⟨k, hk⟩)
section gen
variable {H : Matrix n n ℂ} (hH : H.IsHermitian)
include hH
abbrev eigenvectorMatrix : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
theorem spec : H = eigenvectorMatrix hH * diagonal (fun k => (hH.eigenvalues k : ℂ)) * star (eigenvectorMatrix hH) := by
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl
theorem form_re (v : n → ℂ) : (star v ⬝ᵥ (H *ᵥ v)).re =
    ∑ k, hH.eigenvalues k * Complex.normSq ((star (eigenvectorMatrix hH) *ᵥ v) k) := by
  have e : star v ⬝ᵥ (H *ᵥ v) = star (star (eigenvectorMatrix hH) *ᵥ v) ⬝ᵥ
      (diagonal (fun k => (hH.eigenvalues k : ℂ)) *ᵥ (star (eigenvectorMatrix hH) *ᵥ v)) := by
    conv_lhs => rw [spec hH]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose,
      conjTranspose_conjTranspose]
  rw [e, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, ← mul_assoc, mul_comm (star _), mul_assoc]
  rw [show ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) from fun z => Complex.normSq_eq_conj_mul_self.symm,
    ← Complex.ofReal_mul, Complex.ofReal_re]
theorem card_pos (P : Submodule ℂ (n → ℂ)) (hP : ∀ v ∈ P, v ≠ 0 → 0 < (star v ⬝ᵥ (H *ᵥ v)).re) :
    Module.finrank ℂ P ≤ Fintype.card {k // 0 < hH.eigenvalues k} := by
  refine le_card (star (eigenvectorMatrix hH)) _ P fun v hv h0 => ?_
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  have h := hP v hv h0
  rw [form_re hH] at h
  refine h.not_ge (Finset.sum_nonpos fun k _ => ?_)
  by_cases hk : 0 < hH.eigenvalues k
  · rw [hc k hk, map_zero, mul_zero]
  · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hk) (Complex.normSq_nonneg _)
theorem card_neg (N : Submodule ℂ (n → ℂ)) (hN : ∀ v ∈ N, v ≠ 0 → (star v ⬝ᵥ (H *ᵥ v)).re < 0) :
    Module.finrank ℂ N ≤ Fintype.card {k // hH.eigenvalues k < 0} := by
  refine le_card (star (eigenvectorMatrix hH)) _ N fun v hv h0 => ?_
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  have h := hN v hv h0
  rw [form_re hH] at h
  refine h.not_ge (Finset.sum_nonneg fun k _ => ?_)
  by_cases hk : hH.eigenvalues k < 0
  · rw [hc k hk, map_zero, mul_zero]
  · exact mul_nonneg (not_lt.1 hk) (Complex.normSq_nonneg _)
end gen
theorem sylvester_exists_eq_conjTranspose_mul_of_signature {H : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ} (hH : H.IsHermitian) (P N : Submodule ℂ (UnitaryLift.EvenUnitaryIndex Rank.r → ℂ))
    (hp : Module.finrank ℂ P = Rank.r) (hn : Module.finrank ℂ N = Rank.r)
    (hP : ∀ v ∈ P, v ≠ 0 → 0 < (star v ⬝ᵥ (H *ᵥ v)).re) (hN : ∀ v ∈ N, v ≠ 0 → (star v ⬝ᵥ (H *ᵥ v)).re < 0) :
    ∃ z : GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ, H = z.valᴴ * SignatureMatrix * z.val := by
  have c1 := card_pos hH P hP
  have c2 := card_neg hH N hN
  rw [hp, Fintype.card_subtype] at c1
  rw [hn, Fintype.card_subtype] at c2
  set l := hH.eigenvalues
  have dj : Disjoint (Finset.univ.filter fun k => 0 < l k) (Finset.univ.filter fun k => l k < 0) :=
    Finset.disjoint_filter.2 fun k _ h1 h2 => lt_asymm h1 h2
  have cu := Finset.card_union_of_disjoint dj
  have c4 : (Finset.univ.filter fun k => 0 < l k ∨ l k < 0).card = 2 * Rank.r := by
    by_contra h
    have := Finset.card_le_univ (Finset.univ.filter fun k => 0 < l k ∨ l k < 0)
    rw [Finset.filter_or] at h this
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have sgn_of : ∀ k, ¬ 0 < l k → l k < 0 := by
    intro k hk
    by_contra hk'
    have := Finset.card_lt_univ_of_notMem (s := Finset.univ.filter fun k => 0 < l k ∨ l k < 0) (x := k)
      (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]; exact ⟨hk, hk'⟩)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  rw [Finset.filter_or] at c4
  have h1 : Fintype.card {k // 0 < l k} = Rank.r := by rw [Fintype.card_subtype]; omega
  have h2 : Fintype.card {k // ¬ 0 < l k} = Rank.r := by
    rw [Fintype.card_subtype_compl, h1]; simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let e : UnitaryLift.EvenUnitaryIndex Rank.r ≃ UnitaryLift.EvenUnitaryIndex Rank.r := (Equiv.sumCongr (Fintype.equivFinOfCardEq h1).symm
    (Fintype.equivFinOfCardEq h2).symm).trans (Equiv.sumCompl fun k => 0 < l k)
  have he : ∀ k, signatureSigns k * ((|l (e k)| : ℝ) : ℂ) = l (e k) := by
    rintro (a | a)
    · have := ((Fintype.equivFinOfCardEq h1).symm a).2
      simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, signatureSigns,
        Sum.elim_inl, one_mul, abs_of_pos this]
    · have := sgn_of _ ((Fintype.equivFinOfCardEq h2).symm a).2
      simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, signatureSigns,
        Sum.elim_inr, abs_of_neg this]
      push_cast; ring
  let s : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ := fun m => ((Real.sqrt |l m| : ℝ) : ℂ)
  let A : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ := diagonal s * star (eigenvectorMatrix hH)
  have hd : diagonal (star s) * diagonal (signatureSigns ∘ e.symm) * diagonal s = diagonal fun k => (l k : ℂ) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext m
    have h3 := he (e.symm m)
    rw [Equiv.apply_symm_apply] at h3
    rw [← h3]
    simp only [s, Pi.star_apply, Function.comp_apply, Complex.star_def, Complex.conj_ofReal]
    rw [mul_comm _ (signatureSigns _), mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _)]
  have key : H = (A.submatrix e id)ᴴ * SignatureMatrix * A.submatrix e id := by
    have hS : SignatureMatrix = (diagonal (signatureSigns ∘ e.symm)).submatrix e e := by
      rw [SignatureMatrix, submatrix_diagonal_equiv]; congr 1; funext k
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hS, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
    conv_lhs => rw [spec hH, ← hd]
    simp only [A, conjTranspose_mul, diagonal_conjTranspose, star_eq_conjTranspose, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hdet : (A.submatrix e id).det ≠ 0 := by
    intro h0
    have h4 : H.det = 0 := by rw [key, det_mul, det_mul, h0, mul_zero]
    rw [hH.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff] at h4
    obtain ⟨k, -, hk⟩ := h4
    have hk' : l k = 0 := Complex.ofReal_eq_zero.1 hk
    by_cases h : 0 < l k
    · exact h.ne' hk'
    · exact (sgn_of k h).ne hk'
  exact ⟨GeneralLinearGroup.mkOfDetNeZero _ hdet, key⟩
end LandherrSplitUnitary
end IwahoriModel
end
end

import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Defs
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Mathlib.GroupTheory.Coset.Basic
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
section
open IwahoriModel (Rank)
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace UnitaryGroupFixedPoints
variable [Rank]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
abbrev I2 := UnitaryLift.EvenUnitaryIndex Rank.r
abbrev FiniteAdelicGL₂ (E : Type) [Field E] [NumberField E] := GL I2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
theorem cmp_val {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl E) (A : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    (ArithmeticGroupCohomology.localComponentGL w A).val = A.val.map (AutomorphicRepresentationsGL.ev w) := rfl
theorem cmp_loc {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl E) (x : GL ι (Fv E w)) :
    ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {ι : Type} [Fintype ι] [DecidableEq ι] {w w' : Pl E} (h : w' ≠ w) (x : GL ι (Fv E w)) :
    ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem gl_ext {g g' : FiniteAdelicGL₂ E} (h : ∀ w, ArithmeticGroupCohomology.localComponentGL w g = ArithmeticGroupCohomology.localComponentGL w g') : g = g' :=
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
theorem cmp_tw (p : Pl E) (X : FiniteAdelicGL₂ E) : (ArithmeticGroupCohomology.localComponentGL p (tw X)).val =
    UnitaryLift.EvenFormMatrix Rank.r (Fv E p) * (((ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X)⁻¹).val.map (UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl p)))ᵀ * UnitaryLift.EvenFormMatrix Rank.r (Fv E p) := by
  have e : ((X⁻¹).valᴴ).map (AutomorphicRepresentationsGL.ev p) = (((ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X)⁻¹).val.map (UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl p)))ᵀ := by
    rw [← map_inv]
    refine Matrix.ext fun i j => ?_
    exact DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) (AutomorphyLiftingStatement.cPl_cPl p) ((X⁻¹).val j i)
  have hS : (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).map (AutomorphicRepresentationsGL.ev p) = UnitaryLift.EvenFormMatrix Rank.r (Fv E p) := by
    simp [UnitaryLift.EvenFormMatrix, Matrix.fromBlocks_map, Matrix.map_one]
  rw [cmp_val, tw_val, Matrix.map_mul, Matrix.map_mul, hS, e]
theorem cmp_tw_congr (p : Pl E) {X Y : FiniteAdelicGL₂ E} (h : ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X = ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) Y) :
    ArithmeticGroupCohomology.localComponentGL p (tw X) = ArithmeticGroupCohomology.localComponentGL p (tw Y) :=
  Units.ext (by rw [cmp_tw, cmp_tw, h])
theorem cmp_tw_one (p : Pl E) {X : FiniteAdelicGL₂ E} (h : ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X = 1) : ArithmeticGroupCohomology.localComponentGL p (tw X) = 1 := by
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
def emb (w : Pl E) (x : GL I2 (Fv E w)) : FiniteAdelicGL₂ E := ArithmeticGroupCohomology.localToAdelicGL w x * tw (ArithmeticGroupCohomology.localToAdelicGL w x)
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
theorem isLocalEmbedding_splitPlaceEmbedding (w : Pl E) (hw : UnitaryLift.cP w ≠ w) : IwahoriModel.VH.IsLocalUnitaryEmbedding w (jU w hw) where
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
end UnitaryGroupFixedPoints
theorem localEmbeddings_exist [Rank] : IwahoriModel.VH.LocalUnitaryEmbeddingUnique := by
  intro E _ _ _ w hw
  refine ⟨UnitaryGroupFixedPoints.jU w hw, UnitaryGroupFixedPoints.isLocalEmbedding_splitPlaceEmbedding w hw, fun j hj => MonoidHom.ext fun g => ?_⟩
  have hl := UnitaryGroupFixedPoints.isLocalEmbedding_splitPlaceEmbedding w hw
  exact UnitaryGroupFixedPoints.eq_of w _ _ ((hj.self g).trans (hl.self g).symm) fun u h1 h2 =>
    (hj.other g u h1 h2).trans (hl.other g u h1 h2).symm
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace CosetSumOperators
open MonoidAlgebra
section coset
variable {Q 𝒢 : Type} [CommRing Q] [Group 𝒢] (K : Subgroup 𝒢)
def cosum (x : MonoidAlgebra Q 𝒢) : (𝒢 ⧸ K) →₀ Q := Finsupp.mapDomain QuotientGroup.mk x.coeff
theorem cosum_add (x y : MonoidAlgebra Q 𝒢) : cosum K (x + y) = cosum K x + cosum K y := by
  simp only [cosum, coeff_add, Finsupp.mapDomain_add]
theorem single_mul_eq (u : 𝒢) (r : Q) (x : MonoidAlgebra Q 𝒢) :
    (single u r * x).coeff = r • Finsupp.mapDomain (u * ·) x.coeff := by
  ext h
  rw [coeff_single_mul_apply, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  conv_rhs => rw [show h = u * (u⁻¹ * h) by group]
  rw [Finsupp.mapDomain_apply_of_injective (mul_right_injective u)]
theorem cosum_single_mul (u : 𝒢) (r : Q) (x : MonoidAlgebra Q 𝒢) (hx : cosum K x = 0) :
    cosum K (single u r * x) = 0 := by
  unfold cosum at *
  rw [single_mul_eq, Finsupp.mapDomain_smul, ← Finsupp.mapDomain_comp]
  have : (QuotientGroup.mk ∘ (u * ·) : 𝒢 → 𝒢 ⧸ K) = (u • ·) ∘ QuotientGroup.mk := by
    funext h; rfl
  rw [this, Finsupp.mapDomain_comp, hx, Finsupp.mapDomain_zero, smul_zero]
theorem cosum_ideal {x : MonoidAlgebra Q 𝒢} (hx : x ∈ (ArithmeticGroupCohomology.Level.triv Q K).ideal) : cosum K x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have : (QuotientGroup.mk (k : 𝒢) : 𝒢 ⧸ K) = QuotientGroup.mk 1 := QuotientGroup.eq.2 (by simpa using K.inv_mem k.2)
    simp [cosum, ArithmeticGroupCohomology.Level.triv, coeff_sub, coeff_single, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, this]
    exact sub_self _
  | zero => simp [cosum]
  | add x y _ _ hx hy => rw [cosum_add, hx, hy, add_zero]
  | smul a x _ hx =>
    rw [smul_eq_mul]
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp [cosum]
    | add a b ha hb => rw [add_mul, cosum_add, ha, hb, add_zero]
    | single u r => exact cosum_single_mul K u r x hx
theorem cosum_apply (x : MonoidAlgebra Q 𝒢) (S : Finset 𝒢) (hS : x.coeff.support ⊆ S) (c : 𝒢 ⧸ K) :
    ∑ h ∈ S with (QuotientGroup.mk h : 𝒢 ⧸ K) = c, x.coeff h = cosum K x c := by
  rw [cosum, Finsupp.mapDomain, Finsupp.sum_apply, Finset.sum_filter, Finsupp.sum, Finset.sum_subset hS]
  · exact Finset.sum_congr rfl fun h _ => by rw [Finsupp.single_apply]
  · intro h _ hh; rw [Finsupp.notMem_support_iff.1 hh]; simp
end coset
section ker
variable {Λ Q 𝒢 N : Type} [CommRing Λ] [CommRing Q] [Group 𝒢] [AddCommGroup N] [Module Λ N] {d : ℕ}
def mE (A : Matrix (Fin d) (Fin d) Λ) (y : Fin d → N) : Fin d → N := fun i => ∑ j, A i j • y j
theorem mE_zero_matrix (y : Fin d → N) : mE (0 : Matrix (Fin d) (Fin d) Λ) y = 0 := by
  funext i; simp [mE]
theorem mE_add_matrix (A B : Matrix (Fin d) (Fin d) Λ) (y : Fin d → N) : mE (A + B) y = mE A y + mE B y := by
  funext i; simp [mE, add_smul, Finset.sum_add_distrib]
theorem mE_map_add (A : Matrix (Fin d) (Fin d) Λ) (y y' : Fin d → N) : mE A (y + y') = mE A y + mE A y' := by
  funext i; simp [mE, smul_add, Finset.sum_add_distrib]
theorem mE_map_zero (A : Matrix (Fin d) (Fin d) Λ) : mE A (0 : Fin d → N) = 0 := by
  funext i; simp [mE]
theorem matrixAction_mul (A B : Matrix (Fin d) (Fin d) Λ) (y : Fin d → N) : mE (A * B) y = mE A (mE B y) := by
  funext i
  simp only [mE, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
theorem matrixAction_one₂ (y : Fin d → N) : mE (1 : Matrix (Fin d) (Fin d) Λ) y = y := by
  funext i; simp [mE, Matrix.one_apply]
theorem mE_sum_matrix {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin d) (Fin d) Λ) (y : Fin d → N) :
    mE (∑ a ∈ s, A a) y = ∑ a ∈ s, mE (A a) y := by
  induction s using Finset.induction_on with
  | empty => simp [mE_zero_matrix]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mE_add_matrix, ih]
def opM (x : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) 𝒢) (F : 𝒢 → Fin d → N) (g : 𝒢) : Fin d → N :=
  x.coeff.sum fun h A => mE A (F (g * h))
theorem kernelOperator_add₂ (x y : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) 𝒢) (F : 𝒢 → Fin d → N) :
    opM (x + y) F = opM x F + opM y F := by
  funext g
  simp only [opM, coeff_add, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun _ => mE_zero_matrix _) (fun _ _ _ => mE_add_matrix _ _ _)
theorem kernelOperator_zero (F : 𝒢 → Fin d → N) : opM (0 : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) 𝒢) F = 0 := by
  funext g; simp [opM]
theorem kernelOperator_single (h : 𝒢) (A : Matrix (Fin d) (Fin d) Λ) (F : 𝒢 → Fin d → N) (g : 𝒢) :
    opM (single h A) F g = mE A (F (g * h)) := by
  simp only [opM, coeff_single]
  exact Finsupp.sum_single_index (mE_zero_matrix _)
theorem kernelOperator_add_right (x : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) 𝒢) (F F' : 𝒢 → Fin d → N) :
    opM x (F + F') = opM x F + opM x F' := by
  funext g
  simp only [opM, Pi.add_apply, mE_map_add, Finsupp.sum_add]
theorem kernelOperator_mul (x y : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) 𝒢) (F : 𝒢 → Fin d → N) :
    opM (x * y) F = opM x (opM y F) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [kernelOperator_zero]
  | add a b ha hb => rw [add_mul, kernelOperator_add₂, kernelOperator_add₂, ha, hb]
  | single h A =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => funext g; simp [kernelOperator_zero, kernelOperator_single, mE_map_zero]
    | add a b ha hb => rw [mul_add, kernelOperator_add₂, ha, hb, kernelOperator_add₂, kernelOperator_add_right]
    | single h' B =>
      funext g
      rw [single_mul_single, kernelOperator_single, kernelOperator_single, kernelOperator_single, matrixAction_mul, mul_assoc]
end ker
end CosetSumOperators
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace CosetSumAnnihilation
open MonoidAlgebra CosetSumOperators
variable {Λ Q 𝒢 N : Type} [CommRing Λ] [CommRing Q] [Group 𝒢] [AddCommGroup N] [Module Λ N] {d : ℕ}
theorem kill (f : Λ →+* Q) (hf : Function.Injective f) (K : Subgroup 𝒢) (e : 𝒢 →* 𝒢) (W : 𝒢 →* Matrix (Fin d) (Fin d) Q)
    (W₀ : K →* Matrix (Fin d) (Fin d) Λ) (hW : ∀ k : K, (W₀ k).map f = W k.1) (B : Matrix (Fin d) (Fin d) Q)
    (x : MonoidAlgebra Q 𝒢) (hx : x ∈ (ArithmeticGroupCohomology.Level.triv Q K).ideal) (hx0 : ∀ h ∈ x.coeff.support, e h = 1)
    (Z : MonoidAlgebra (Matrix (Fin d) (Fin d) Λ) 𝒢) (hZ : ∀ h, (Z.coeff h).map f = B * (x.coeff h • W h))
    (F : 𝒢 → Fin d → N) (hF : ∀ (k : K) g, e k = 1 → F (g * k) = mE (W₀ k⁻¹) (F g)) : opM Z F = 0 := by
  have hsupp : ∀ h ∈ Z.coeff.support, e h = 1 := by
    intro h hh
    apply hx0 h
    rw [Finsupp.mem_support_iff] at hh ⊢
    intro h0; apply hh; apply Matrix.map_injective hf
    beta_reduce
    rw [hZ h, h0, zero_smul, Matrix.mul_zero, Matrix.map_zero _ (map_zero f)]
  funext g
  rw [Pi.zero_apply, opM, Finsupp.sum,
    ← Finset.sum_fiberwise_of_maps_to (g := (QuotientGroup.mk : 𝒢 → 𝒢 ⧸ K)) (t := Z.coeff.support.image QuotientGroup.mk)
      (fun h hh => Finset.mem_image_of_mem _ hh)]
  apply Finset.sum_eq_zero
  intro c hc
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hc
  have hK : ∀ h : 𝒢, (QuotientGroup.mk h : 𝒢 ⧸ K) = QuotientGroup.mk r → h⁻¹ * r ∈ K := fun h hh => QuotientGroup.eq.1 hh
  let M : 𝒢 → Matrix (Fin d) (Fin d) Λ := fun h => if hk : h⁻¹ * r ∈ K then Z.coeff h * W₀ ⟨h⁻¹ * r, hk⟩ else 0
  have hM : ∀ h, (QuotientGroup.mk h : 𝒢 ⧸ K) = QuotientGroup.mk r → (M h).map f = x.coeff h • (B * W r) := by
    intro h hh
    have hw := hW ⟨h⁻¹ * r, hK h hh⟩
    simp only [M, dif_pos (hK h hh)]
    rw [Matrix.map_mul, hZ h, hw, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← map_mul W, mul_inv_cancel_left]
  have hterm : ∀ h ∈ Z.coeff.support.filter (fun h => (QuotientGroup.mk h : 𝒢 ⧸ K) = QuotientGroup.mk r),
      mE (Z.coeff h) (F (g * h)) = mE (M h) (F (g * r)) := by
    intro h hh
    have hh' := (Finset.mem_filter.1 hh).2
    have hk := hK h hh'
    have he : e (h⁻¹ * r) = 1 := by
      rw [map_mul, map_inv, hsupp h (Finset.mem_filter.1 hh).1, hsupp r hr, inv_one, one_mul]
    have h1 : F (g * h * (h⁻¹ * r)) = mE (W₀ ⟨h⁻¹ * r, hk⟩⁻¹) (F (g * h)) := hF ⟨h⁻¹ * r, hk⟩ (g * h) he
    simp only [M, dif_pos hk, matrixAction_mul]
    congr 1
    rw [show g * r = g * h * (h⁻¹ * r) by group, h1, ← matrixAction_mul, ← map_mul, mul_inv_cancel, map_one, matrixAction_one₂]
  rw [Finset.sum_congr rfl hterm, ← mE_sum_matrix]
  convert mE_zero_matrix (F (g * r)) using 2
  apply Matrix.map_injective hf
  beta_reduce
  rw [Matrix.map_zero _ (map_zero f)]
  have hs : ∀ s : Finset 𝒢, (∑ h ∈ s, M h).map f = ∑ h ∈ s, (M h).map f := fun s => map_sum f.mapMatrix M s
  rw [hs, Finset.sum_congr rfl (fun h hh => hM h (Finset.mem_filter.1 hh).2)]
  have hsub : ∑ h ∈ Z.coeff.support with (QuotientGroup.mk h : 𝒢 ⧸ K) = QuotientGroup.mk r, x.coeff h • (B * W r) =
      ∑ h ∈ Z.coeff.support ∪ x.coeff.support with (QuotientGroup.mk h : 𝒢 ⧸ K) = QuotientGroup.mk r,
        x.coeff h • (B * W r) := by
    apply Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_left)
    intro h hh hn
    have hh' := Finset.mem_filter.1 hh
    have h0 : Z.coeff h = 0 := by
      by_contra hne; exact hn (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, hh'.2⟩)
    rw [← hM h hh'.2]
    simp [M, h0]
  rw [hsub, ← Finset.sum_smul, cosum_apply K x _ Finset.subset_union_right, cosum_ideal K hx, Finsupp.zero_apply, zero_smul]
end CosetSumAnnihilation
end AutomorphicCohomology
end
end
section
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeRingTransport
variable {S 𝒢 : Type} [CommRing S] [Group 𝒢] (L : Level S 𝒢)
theorem ideal_le_hecke {x : MonoidAlgebra S 𝒢} (hx : x ∈ L.ideal) : x ∈ L.hecke :=
  fun y _ => L.ideal.mul_mem_left y hx
theorem hecke_of {s u : MonoidAlgebra S 𝒢} (hs : s ∈ L.hecke) (h : s - u ∈ L.ideal) : u ∈ L.hecke := by
  have := L.hecke.sub_mem hs (ideal_le_hecke L h)
  rwa [sub_sub_cancel] at this
theorem comm_sub {s t a b : MonoidAlgebra S 𝒢} (hs : s ∈ L.hecke) (ht : t ∈ L.hecke) (ha : a ∈ L.ideal) (hb : b ∈ L.ideal)
    (hst : s * t - t * s ∈ L.ideal) : (s - a) * (t - b) - (t - b) * (s - a) ∈ L.ideal := by
  have e : (s - a) * (t - b) - (t - b) * (s - a) =
      (s * t - t * s) - s * b - a * t + a * b + t * a + b * s - b * a := by noncomm_ring
  rw [e]
  have h1 := L.ideal.mul_mem_left s hb
  have h2 := ht a ha
  have h3 := L.ideal.mul_mem_left a hb
  have h4 := L.ideal.mul_mem_left t ha
  have h5 := hs b hb
  have h6 := L.ideal.mul_mem_left b ha
  exact L.ideal.sub_mem (L.ideal.add_mem (L.ideal.add_mem (L.ideal.add_mem
    (L.ideal.sub_mem (L.ideal.sub_mem hst h1) h2) h3) h4) h5) h6
theorem comm_of {s t u v : MonoidAlgebra S 𝒢} (hs : s ∈ L.hecke) (ht : t ∈ L.hecke) (hu : s - u ∈ L.ideal)
    (hv : t - v ∈ L.ideal) (hst : s * t - t * s ∈ L.ideal) : u * v - v * u ∈ L.ideal := by
  have := comm_sub L hs ht hu hv hst
  rwa [sub_sub_cancel, sub_sub_cancel] at this
theorem act_comm {T : Type} [CommRing T] [Algebra S T] (a : L.Act T) (s t : T) :
    a.op s * a.op t - a.op t * a.op s ∈ L.ideal := by
  have h := L.ideal.sub_mem (a.mul t s) (a.mul s t)
  rw [mul_comm t s] at h
  have e : a.op (s * t) - a.op t * a.op s - (a.op (s * t) - a.op s * a.op t) = a.op s * a.op t - a.op t * a.op s := by abel
  rwa [e] at h
theorem act_one {T : Type} [CommRing T] [Algebra S T] (a : L.Act T) : a.op 1 - 1 ∈ L.ideal := by
  have := a.alg 1
  rwa [map_one, map_one] at this
theorem neg_comm {u v : MonoidAlgebra S 𝒢} (h : u * v - v * u ∈ L.ideal) : v * u - u * v ∈ L.ideal := by
  have := L.ideal.neg_mem h
  rwa [neg_sub] at this
theorem map_comm {H H' : Type} [Group H] [Group H'] (j : H →* 𝒢) (j' : H' →* 𝒢) (hc : ∀ g h, Commute (j g) (j' h))
    (z : MonoidAlgebra S H) (z' : MonoidAlgebra S H') :
    MonoidAlgebra.mapDomain j z * MonoidAlgebra.mapDomain j' z' = MonoidAlgebra.mapDomain j' z' * MonoidAlgebra.mapDomain j z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, add_mul, mul_add, hx, hy]
  | single g c =>
    induction z' using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, add_mul, mul_add, hx, hy]
    | single h d =>
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, (hc g h).eq, mul_comm c d]
theorem map_ring {S' H : Type} [CommRing S'] [Group H] (f : S →+* S') (j : H →* 𝒢) (z : MonoidAlgebra S H) :
    MonoidAlgebra.mapDomain j (MonoidAlgebra.mapRingHom H f z) = MonoidAlgebra.mapRingHom 𝒢 f (MonoidAlgebra.mapDomain j z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add x y hx hy => rw [map_add, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, hx, hy, map_add]
  | single g c => rw [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.mapRingHom_single]
end HeckeRingTransport
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DoubleCosetCoefficients
open Function
variable {𝒢 : Type} [Group 𝒢]
theorem transl_apply {S N : Type} [CommRing S] [AddCommGroup N] [Module S N] (t : MonoidAlgebra S 𝒢) (F : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N t F g = t.coeff.sum fun h c => c • F (g * h) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, ha, hb, MonoidAlgebra.coeff_add]
    exact (Finsupp.sum_add_index' (h := fun h c => c • F (g * h)) (fun _ => zero_smul S _) (fun _ c₁ c₂ => add_smul c₁ c₂ _)).symm
  | single h c =>
    rw [ArithmeticGroupCohomology.transl_single, MonoidAlgebra.coeff_single]
    exact (Finsupp.sum_single_index (h := fun h c => c • F (g * h)) (zero_smul S _)).symm
theorem finsumMem_inj {A B α : Type} [AddCommMonoid A] [AddCommMonoid B] (φ : A →+ B) (hφ : Injective φ) (s : Set α) (u : α → A) :
    φ (∑ᶠ h ∈ s, u h) = ∑ᶠ h ∈ s, φ (u h) := by
  rw [φ.map_finsum_of_injective hφ]
  exact finsum_congr fun h => φ.map_finsum_of_injective hφ _
def castHom (Q : Type) [CommRing Q] : MonoidAlgebra ℤ 𝒢 →+ MonoidAlgebra Q 𝒢 where
  toFun x := .ofCoeff (Finsupp.mapRange (Int.cast : ℤ → Q) Int.cast_zero x.coeff)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
theorem castHom_coeff (Q : Type) [CommRing Q] (x : MonoidAlgebra ℤ 𝒢) (g : 𝒢) : (castHom Q x).coeff g = (x.coeff g : Q) := rfl
theorem castHom_inj (Q : Type) [CommRing Q] [CharZero Q] : Injective (castHom (𝒢 := 𝒢) Q) := by
  intro x y h
  apply MonoidAlgebra.coeff_injective
  ext g
  have := congrArg (fun z => z.coeff g) h
  simp only [castHom_coeff] at this
  exact_mod_cast this
def mapDomHom (Q : Type) [CommRing Q] {H : Type} (j : H → 𝒢) : MonoidAlgebra Q H →+ MonoidAlgebra Q 𝒢 where
  toFun := MonoidAlgebra.mapDomain j
  map_zero' := MonoidAlgebra.mapDomain_zero _
  map_add' := MonoidAlgebra.mapDomain_add _
theorem dbl_coeff (Q : Type) [CommRing Q] [CharZero Q] {H : Type} [Group H] (j : H →* 𝒢) (hj : Injective j) (Kw : Subgroup H) (δ : H) (g : 𝒢) :
    (MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl Q (MonoidHom.id _) Kw δ)).coeff g = ((ArithmeticGroupCohomology.dbl ℤ j Kw δ).coeff g : Q) := by
  rw [← castHom_coeff Q]
  refine congrArg (fun x => MonoidAlgebra.coeff x g) ?_
  have h1 : MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl Q (MonoidHom.id _) Kw δ) = mapDomHom Q j (ArithmeticGroupCohomology.dbl Q (MonoidHom.id _) Kw δ) := rfl
  rw [h1, ArithmeticGroupCohomology.dbl, ArithmeticGroupCohomology.dbl, finsumMem_inj (mapDomHom Q j) (MonoidAlgebra.mapDomain_injective hj), finsumMem_inj (castHom Q) (castHom_inj Q)]
  refine finsum_congr fun h => ?_
  refine finsum_congr fun _ => ?_
  simp only [mapDomHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, MonoidAlgebra.mapDomain_single, MonoidHom.id_apply]
  apply MonoidAlgebra.coeff_injective
  ext a
  simp only [castHom_coeff, MonoidAlgebra.coeff_single]
  rcases eq_or_ne (j (Quotient.out h)) a with hx | hx
  · subst hx; simp
  · simp [hx]
end DoubleCosetCoefficients
end AutomorphicCohomology
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace AutomorphicCohomology
namespace BaerCriterionValuationRing
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem dvd_tot (a b : OE E) : a ∣ b ∨ b ∣ a := by
  rcases le_total ‖(b : Ql p)‖ ‖(a : Ql p)‖ with h | h
  · by_cases ha : (a : Ql p) = 0
    · right; have : a = 0 := Subtype.ext ha
      rw [this]; exact dvd_zero b
    · exact Or.inl (dvd_of_norm ha h)
  · by_cases hb : (b : Ql p) = 0
    · left; have : b = 0 := Subtype.ext hb
      rw [this]; exact dvd_zero a
    · exact Or.inr (dvd_of_norm hb h)

theorem integers_valuationRing : ValuationRing (OE E) :=
  (ValuationRing.iff_dvd_total).2 ⟨dvd_tot⟩

theorem isPrincipalIdealRing_integers₃ (fd : FiniteDimensional ℚ_[p] E) : IsPrincipalIdealRing (OE E) := by
  haveI := integers_valuationRing (E := E); haveI := noethO fd; infer_instance

theorem coe_prime_pow_ne_zero (k : ℕ) : (((p : OE E) ^ k : OE E) : Ql p) ≠ 0 := by
  simp [(Fact.out : p.Prime).ne_zero]

theorem baer (fd : FiniteDimensional ℚ_[p] E) (k : ℕ) :
    Module.Baer (OE E ⧸ Ideal.span {(p : OE E) ^ k}) (OE E ⧸ Ideal.span {(p : OE E) ^ k}) := by
  intro I g
  haveI := isPrincipalIdealRing_integers₃ fd
  set mk := Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ k}) with hmk
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (I.comap mk)).principal
  have ha' : I.comap mk = Ideal.span {a} := ha
  have hI : I = Ideal.span {mk a} := by
    rw [← Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective I, ha', Ideal.map_span,
      Set.image_singleton]
  have hma : mk a ∈ I := by rw [hI]; exact Ideal.mem_span_singleton_self _
  by_cases hle : ‖(a : Ql p)‖ ≤ ‖(((p : OE E) ^ k : OE E) : Ql p)‖
  · have h0 : mk a = 0 := by
      rw [hmk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_of_norm (coe_prime_pow_ne_zero k) hle
    refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by
      rw [hI, h0, Ideal.mem_span_singleton] at hx
      exact zero_dvd_iff.1 hx
    have : (⟨x, hx⟩ : I) = 0 := Subtype.ext hx0
    rw [this, map_zero, LinearMap.zero_apply]
  · push_neg at hle
    have han : (a : Ql p) ≠ 0 := fun h => by
      rw [h, norm_zero] at hle; exact absurd hle (not_lt.2 (norm_nonneg _))
    obtain ⟨t, ht⟩ := dvd_of_norm han hle.le
    obtain ⟨b0, hb0⟩ := Ideal.Quotient.mk_surjective (g ⟨mk a, hma⟩)
    have htg : mk t * g ⟨mk a, hma⟩ = 0 := by
      have h1 : mk t • (⟨mk a, hma⟩ : I) = 0 := by
        apply Subtype.ext
        change mk t * mk a = 0
        rw [← map_mul, mul_comm, ← ht, hmk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      rw [← smul_eq_mul, ← map_smul, h1, map_zero]
    rw [← hb0, ← map_mul, hmk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at htg
    have hn := norm_of_dvd htg
    rw [ht] at hn
    push_cast at hn
    rw [norm_mul, norm_mul] at hn
    have htn : (t : Ql p) ≠ 0 := fun h => coe_prime_pow_ne_zero (E := E) k (by rw [ht]; push_cast; rw [h, mul_zero])
    have hb : ‖(b0 : Ql p)‖ ≤ ‖(a : Ql p)‖ := by
      rw [mul_comm ‖(t : Ql p)‖] at hn
      exact le_of_mul_le_mul_right (by linarith) (norm_pos_iff.2 htn)
    obtain ⟨c, hc⟩ := dvd_of_norm han hb
    refine ⟨LinearMap.toSpanSingleton _ _ (mk c), fun x hx => ?_⟩
    have hx' := hx
    rw [hI, Ideal.mem_span_singleton'] at hx'
    obtain ⟨y, rfl⟩ := hx'
    have h2 : (⟨y * mk a, hx⟩ : I) = y • ⟨mk a, hma⟩ := rfl
    rw [h2, map_smul, ← hb0, hc, LinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul, map_mul]
    ring
end BaerCriterionValuationRing
end AutomorphicCohomology
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace AutomorphicCohomology
namespace SpanSaturation
variable {p : ℕ} [Fact p.Prime] {E : Cf p} [Algebra (OE E) (Ol p)]

def Cpt (E : Cf p) [Algebra (OE E) (Ol p)] : Prop :=
  ∀ o : OE E, ((algebraMap (OE E) (Ol p) o : Ol p) : Ql p) = o

theorem smul_coe (h : Cpt E) (o : OE E) (x : Ol p) : ((o • x : Ol p) : Ql p) = (o : Ql p) * x := by
  rw [Algebra.smul_def]; exact (congrArg (· * (x : Ql p)) (h o))

theorem coe_sum_padicIntegers {ι : Type} (s : Finset ι) (f : ι → Ol p) :
    ((∑ i ∈ s, f i : Ol p) : Ql p) = ∑ i ∈ s, (f i : Ql p) := map_sum (Ol p).subtype f s

theorem integers_isTorsionFree (h : Cpt E) : Module.IsTorsionFree (OE E) (Ol p) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  intro a b hab; apply Subtype.ext; rw [← h a, ← h b, hab]

theorem nOl (x : Ol p) : ‖(x : Ql p)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2

def M0 (E : Cf p) [Algebra (OE E) (Ol p)] (C : Finset (Ol p)) : Submodule (OE E) (Ol p) :=
  Submodule.span (OE E) (C : Set (Ol p))

def Sat (E : Cf p) [Algebra (OE E) (Ol p)] (C : Finset (Ol p)) : Submodule (OE E) (Ol p) where
  carrier := {x | ∃ s : ℕ, ((p : OE E) ^ s) • x ∈ M0 E C}
  add_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s + t, ?_⟩
    rw [smul_add, pow_add]
    exact add_mem (by rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ hs)
      (by rw [mul_smul]; exact Submodule.smul_mem _ _ ht)
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c x ⟨s, hs⟩
    exact ⟨s, by rw [smul_comm]; exact Submodule.smul_mem _ _ hs⟩

theorem pure (C : Finset (Ol p)) {k : ℕ} {y : Ol p} (hy : ((p : OE E) ^ k) • y ∈ Sat E C) :
    y ∈ Sat E C := by
  obtain ⟨s, hs⟩ := hy
  exact ⟨s + k, by rw [pow_add, mul_smul]; exact hs⟩

theorem mem_sat (C : Finset (Ol p)) {c : Ol p} (hc : c ∈ C) : c ∈ Sat E C :=
  ⟨0, by rw [pow_zero, one_smul]; exact Submodule.subset_span hc⟩

theorem sat_le (C : Finset (Ol p)) : M0 E C ≤ Sat E C := fun x hx => ⟨0, by simpa using hx⟩

theorem lin {C : Finset (Ol p)} (h : Cpt E) {d : ℕ} (w : Module.Basis (Fin d) (OE E) (M0 E C)) (t : Fin d → OE E)
    (h0 : ∑ i, (t i : Ql p) * (((w i : M0 E C) : Ol p) : Ql p) = 0) : t = 0 := by
  have h1 : ∑ i, t i • w i = 0 := by
    apply Subtype.ext; apply Subtype.ext
    rw [Submodule.coe_sum, coe_sum_padicIntegers]
    simpa [smul_coe h] using h0
  funext i
  exact Fintype.linearIndependent_iff.1 w.linearIndependent t h1 i
end SpanSaturation
end AutomorphicCohomology
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace AutomorphicCohomology
namespace SaturationBound
open SpanSaturation
variable {p : ℕ} [Fact p.Prime] {E : Cf p} [Algebra (OE E) (Ol p)]

theorem delta (fd : FiniteDimensional ℚ_[p] E) {d : ℕ} (wv : Fin d → Ql p)
    (hl : ∀ t : Fin d → OE E, ∑ i, (t i : Ql p) * wv i = 0 → t = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Fin d → OE E, (∃ i, (u i : Ql p) = 1) →
      δ ≤ ‖∑ i, (u i : Ql p) * wv i‖ := by
  let S : Set (Fin d → Ql p) := (Set.univ.pi fun _ => (OE E : Set (Ql p))) ∩ ⋃ i, {u | u i = 1}
  have hS : IsCompact S := (isCompact_univ_pi fun _ => isCompact_coefficientRing fd).inter_right
    (isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const)
  let F : (Fin d → Ql p) → ℝ := fun u => ‖∑ i, u i * wv i‖
  have hF : Continuous F := continuous_norm.comp
    (continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const)
  have hpos : ∀ u ∈ S, 0 < F u := by
    rintro u ⟨hu1, hu2⟩
    obtain ⟨i0, hi0⟩ := Set.mem_iUnion.1 hu2
    refine norm_pos_iff.2 fun h0 => ?_
    have h1 := hl (fun i => ⟨u i, hu1 i (Set.mem_univ _)⟩) h0
    have h2 := congrArg Subtype.val (congrFun h1 i0)
    have hi0' : u i0 = 1 := hi0
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero] at h2
    rw [hi0'] at h2
    exact one_ne_zero h2
  by_cases hne : S.Nonempty
  · obtain ⟨u0, hu0, hmin⟩ := hS.exists_isMinOn hne hF.continuousOn
    refine ⟨F u0, hpos u0 hu0, fun u hu => ?_⟩
    obtain ⟨i, hi⟩ := hu
    exact isMinOn_iff.1 hmin (fun i => (u i : Ql p))
      ⟨fun i _ => (u i).2, Set.mem_iUnion.2 ⟨i, hi⟩⟩
  · refine ⟨1, one_pos, fun u hu => ?_⟩
    obtain ⟨i, hi⟩ := hu
    exact absurd ⟨fun i => (u i : Ql p), fun i _ => (u i).2, Set.mem_iUnion.2 ⟨i, hi⟩⟩ hne

theorem bound (h : Cpt E) (fd : FiniteDimensional ℚ_[p] E) (C : Finset (Ol p)) :
    ∃ N : ℕ, ∀ x ∈ Sat E C, ((p : OE E) ^ N) • x ∈ M0 E C := by
  classical
  haveI := BaerCriterionValuationRing.isPrincipalIdealRing_integers₃ fd
  haveI := integers_isTorsionFree h
  haveI : Module.IsTorsionFree (OE E) (M0 E C) :=
    Function.Injective.moduleIsTorsionFree Subtype.val Subtype.val_injective (fun _ _ => rfl)
  have : Module.Finite (OE E) (M0 E C) :=
    inferInstanceAs (Module.Finite (OE E) (Submodule.span (OE E) (C : Set (Ol p))))
  obtain ⟨d, w⟩ := Module.basisOfFiniteTypeTorsionFree' (R := OE E) (M := M0 E C)
  obtain ⟨δ, hδ, hδu⟩ := delta fd (fun i => (((w i : M0 E C) : Ol p) : Ql p)) (lin h w)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (norm_l (l := p))
  refine ⟨N, fun x ⟨s, hs⟩ => ?_⟩
  set t := w.repr ⟨_, hs⟩ with ht
  have hx : ((p : Ql p) ^ s) * (x : Ql p) = ∑ i, (t i : Ql p) * (((w i : M0 E C) : Ol p) : Ql p) := by
    have e1 := congrArg (fun m : M0 E C => ((m : Ol p) : Ql p)) (w.sum_repr ⟨_, hs⟩)
    simp only [Submodule.coe_sum, coe_sum_padicIntegers, Submodule.coe_smul, smul_coe h] at e1
    rw [show (p : Ql p) ^ s = (((p : OE E) ^ s : OE E) : Ql p) by simp]; exact e1.symm
  by_cases hz : ∀ i, t i = 0
  · have h0 : (p : Ql p) ^ s * x = 0 := by rw [hx]; simp [hz]
    have hx0 : x = 0 := Subtype.ext ((mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ l_ne))
    rw [hx0, smul_zero]; exact zero_mem _
  push_neg at hz
  obtain ⟨i1, hi1⟩ := hz
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖(t i : Ql p)‖)
    ⟨i1, Finset.mem_univ _⟩
  have hi1' : (t i1 : Ql p) ≠ 0 := fun e => hi1 (Subtype.ext e)
  have ht0 : (t i0 : Ql p) ≠ 0 :=
    norm_pos_iff.1 ((norm_pos_iff.2 hi1').trans_le (hi0 i1 (Finset.mem_univ _)))
  have hu : ∀ i, (t i : Ql p) / t i0 ∈ OE E := fun i => mem_coefficientRing_iff.2
    ⟨div_mem (mem_coefficientRing_iff.1 (t i).2).1 (mem_coefficientRing_iff.1 (t i0).2).1, by
      rw [norm_div]; exact div_le_one_of_le₀ (hi0 i (Finset.mem_univ _)) (norm_nonneg _)⟩
  let u : Fin d → OE E := fun i => ⟨_, hu i⟩
  have hsum : ∑ i, (t i : Ql p) * (((w i : M0 E C) : Ol p) : Ql p) =
      t i0 * ∑ i, (u i : Ql p) * (((w i : M0 E C) : Ol p) : Ql p) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u]; field_simp
  have hδ' : ‖(t i0 : Ql p)‖ * δ ≤ ‖(p : Ql p)‖ ^ s := by
    have h3 := hδu u ⟨i0, by simp only [u]; exact div_self ht0⟩
    calc ‖(t i0 : Ql p)‖ * δ
        ≤ ‖(t i0 : Ql p)‖ * ‖∑ i, (u i : Ql p) * (((w i : M0 E C) : Ol p) : Ql p)‖ :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = ‖(p : Ql p) ^ s * x‖ := by rw [hx, hsum, norm_mul]
      _ ≤ ‖(p : Ql p)‖ ^ s := by
          rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (nOl x)
  have hdv : ∀ i, (p : OE E) ^ s ∣ (p : OE E) ^ N * t i := fun i => by
    apply dvd_of_norm (BaerCriterionValuationRing.coe_prime_pow_ne_zero s)
    push_cast; rw [norm_mul, norm_pow, norm_pow]
    calc ‖(p : Ql p)‖ ^ N * ‖(t i : Ql p)‖ ≤ δ * ‖(t i0 : Ql p)‖ :=
          mul_le_mul hN.le (hi0 i (Finset.mem_univ _)) (norm_nonneg _) hδ.le
      _ ≤ _ := by rw [mul_comm]; exact hδ'
  choose t' ht' using hdv
  suffices e : ((p : OE E) ^ N) • x = ((∑ i, t' i • w i : M0 E C) : Ol p) by
    rw [e]; exact Submodule.coe_mem _
  apply Subtype.ext
  rw [Submodule.coe_sum, coe_sum_padicIntegers]
  apply mul_left_cancel₀ (pow_ne_zero s (l_ne (l := p)))
  simp only [Submodule.coe_smul, smul_coe h]
  rw [Finset.mul_sum]
  have e2 : (p : Ql p) ^ s * (((p : OE E) ^ N : OE E) * x) =
      ∑ i, (((p : OE E) ^ N : OE E) : Ql p) * ((t i : Ql p) * (((w i : M0 E C) : Ol p) : Ql p)) := by
    rw [← Finset.mul_sum, ← hx]; ring
  rw [e2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e3 := congrArg (fun o : OE E => (o : Ql p)) (ht' i)
  simp only [MulMemClass.coe_mul] at e3
  rw [← mul_assoc, e3, mul_assoc]
  push_cast; ring
end SaturationBound
end AutomorphicCohomology
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace AutomorphicCohomology
namespace SaturationFiniteTorsionFree
open SpanSaturation
variable {p : ℕ} [Fact p.Prime] {E : Cf p} [Algebra (OE E) (Ol p)]

theorem satFin (h : Cpt E) (fd : FiniteDimensional ℚ_[p] E) (C : Finset (Ol p)) :
    Module.Finite (OE E) (Sat E C) := by
  haveI := noethO fd
  obtain ⟨N, hN⟩ := SaturationBound.bound h fd C
  have : Module.Finite (OE E) (M0 E C) :=
    inferInstanceAs (Module.Finite (OE E) (Submodule.span (OE E) (C : Set (Ol p))))
  let φ : Sat E C →ₗ[OE E] M0 E C :=
    { toFun := fun x => ⟨((p : OE E) ^ N) • (x : Ol p), hN x x.2⟩
      map_add' := fun x y => by ext; simp [smul_add]
      map_smul' := fun o x => Subtype.ext (by
        show ((p : OE E) ^ N) • (o • (x : Ol p)) = o • (((p : OE E) ^ N) • (x : Ol p))
        exact smul_comm _ _ _) }
  have hφ : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext; apply Subtype.ext
    have e := congrArg (fun y : M0 E C => ((y : Ol p) : Ql p)) hab
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, smul_coe h] at e
    exact mul_left_cancel₀ (BaerCriterionValuationRing.coe_prime_pow_ne_zero N) e
  haveI := isNoetherian_of_injective φ hφ
  infer_instance

theorem saturation_isTorsionFree (h : Cpt E) (C : Finset (Ol p)) : Module.IsTorsionFree (OE E) (Sat E C) := by
  haveI := integers_isTorsionFree h
  exact Function.Injective.moduleIsTorsionFree Subtype.val Subtype.val_injective (fun _ _ => rfl)

theorem indep (h : Cpt E) (C : Finset (Ol p)) {n : ℕ} (B : Module.Basis (Fin n) (OE E) (Sat E C))
    (k : ℕ) (a : Fin n → OE E) (z : Ol p)
    (hz : ∑ j, a j • ((B j : Sat E C) : Ol p) = ((p : OE E) ^ k) • z) :
    ∀ j, (p : OE E) ^ k ∣ a j := by
  have hzs : z ∈ Sat E C := pure C (k := k) (by
    rw [← hz]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (B j).2)
  have e1 : ∑ j, a j • B j = ∑ j, ((p : OE E) ^ k * B.repr ⟨z, hzs⟩ j) • B j := by
    apply Subtype.ext
    have e2 := congrArg (fun y : Sat E C => ((p : OE E) ^ k) • (y : Ol p)) (B.sum_repr ⟨z, hzs⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.smul_sum, smul_smul] at e2
    rw [Submodule.coe_sum, Submodule.coe_sum]
    show ∑ j, a j • ((B j : Sat E C) : Ol p) =
      ∑ j, ((p : OE E) ^ k * B.repr ⟨z, hzs⟩ j) • ((B j : Sat E C) : Ol p)
    rw [hz]; exact e2.symm
  intro j
  exact ⟨B.repr ⟨z, hzs⟩ j, Fintype.linearIndependent_iffₛ.1 B.linearIndependent _ _ e1 j⟩
end SaturationFiniteTorsionFree
end AutomorphicCohomology
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Pointwise
noncomputable section
namespace AutomorphicCohomology
namespace SaturationRetraction
variable {p : ℕ} [Fact p.Prime] {E : Cf p} [Algebra (OE E) (Ol p)]

theorem retr (fd : FiniteDimensional ℚ_[p] E) (k n : ℕ) (β : Fin n → Ol p)
    (hind : ∀ (a : Fin n → OE E) (z : Ol p), ∑ j, a j • β j = ((p : OE E) ^ k) • z →
      ∀ j, (p : OE E) ^ k ∣ a j) :
    ∃ ρ : Fin n → Ol p →ₗ[OE E] (OE E ⧸ Ideal.span {(p : OE E) ^ k}),
      ∀ i j, ρ i (β j) = if j = i then 1 else 0 := by
  classical
  let f : (Fin n → OE E ⧸ Ideal.span {(p : OE E) ^ k}) →ₗ[OE E ⧸ Ideal.span {(p : OE E) ^ k}]
      (Ol p ⧸ (Ideal.span {(p : OE E) ^ k} • ⊤ : Submodule (OE E) (Ol p))) :=
    Fintype.linearCombination _ (fun j => Submodule.Quotient.mk (β j))
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    choose a' ha' using fun j => Ideal.Quotient.mk_surjective (a j)
    have e1 : f a = Submodule.Quotient.mk (∑ j, a' j • β j) := by
      simp only [f, Fintype.linearCombination_apply]
      rw [← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.mkQ_apply, ← ha' j, Module.Quotient.mk_smul_mk]
    rw [e1, Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at ha
    obtain ⟨z, -, hz⟩ := ha
    funext j
    rw [Pi.zero_apply, ← ha' j, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hind a' z hz.symm j
  choose g hg using fun i => (BaerCriterionValuationRing.baer fd k).extension_property f hf (LinearMap.proj i)
  refine ⟨fun i => ⟨⟨fun x => g i (Submodule.Quotient.mk x), fun x y => by
    rw [Submodule.Quotient.mk_add, map_add]⟩, fun o x => by
    show g i (Submodule.Quotient.mk (o • x)) = o • g i (Submodule.Quotient.mk x)
    rw [← Module.Quotient.mk_smul_mk, map_smul, smul_eq_mul]
    exact (Algebra.smul_def o _).symm⟩, ?_⟩
  intro i j
  have e2 : Submodule.Quotient.mk
      (p := (Ideal.span {(p : OE E) ^ k} • ⊤ : Submodule (OE E) (Ol p))) (β j) =
      f (Pi.single j 1) := by
    simp only [f, Fintype.linearCombination_apply_single, one_smul]
  show g i _ = _
  rw [e2, ← LinearMap.comp_apply, hg i, LinearMap.proj_apply, Pi.single_apply]
  exact if_congr eq_comm rfl rfl
end SaturationRetraction
end AutomorphicCohomology
end
end
section

open CategoryTheory
noncomputable section
namespace AutomorphicCohomology
namespace CochainAnnihilationTransfer
open IntegralDuality Classicality ChangeOfWeight
set_option linter.unusedVariables false
variable {Γ Y T T' : Type} [Group Γ] [MulAction Γ Y] [CommRing T] [CommRing T'] {M : Rep.{0} T Γ} {M' : Rep.{0} T' Γ}
def coU (𝒮 𝒯 : InvariantDownwardFamily Γ Y) (u : M.V →+ M'.V) (hu : ∀ γ v, u (M.ρ γ v) = M'.ρ γ (u v)) (n : ℕ) (f : coch 𝒮 𝒯 M n) :
    coch 𝒮 𝒯 M' n :=
  ⟨fun y => u (f.1 y), fun γ y => by simp only [f.2.1 γ y, hu], fun y h => by simp only [f.2.2 y h, map_zero]⟩
theorem cochainPushforward_val (𝒮 𝒯 : InvariantDownwardFamily Γ Y) (u : M.V →+ M'.V) (hu : ∀ γ v, u (M.ρ γ v) = M'.ρ γ (u v)) (n : ℕ) (f : coch 𝒮 𝒯 M n) (y : Fin (n + 1) → Y) :
    (coU 𝒮 𝒯 u hu n f).1 y = u (f.1 y) := rfl
theorem cochainPushforward_zero (𝒮 𝒯 : InvariantDownwardFamily Γ Y) (u : M.V →+ M'.V) (hu : ∀ γ v, u (M.ρ γ v) = M'.ρ γ (u v)) (n : ℕ) :
    coU 𝒮 𝒯 u hu n 0 = 0 := Subtype.ext (funext fun y => map_zero u)
theorem cochainPushforward_differential (𝒮 𝒯 : InvariantDownwardFamily Γ Y) (u : M.V →+ M'.V) (hu : ∀ γ v, u (M.ρ γ v) = M'.ρ γ (u v)) (n : ℕ) (f : coch 𝒮 𝒯 M n) :
    coU 𝒮 𝒯 u hu (n + 1) (dCo 𝒮 𝒯 M n f) = dCo 𝒮 𝒯 M' n (coU 𝒮 𝒯 u hu n f) := by
  apply Subtype.ext; funext y
  rw [cochainPushforward_val, dCo_val, dCo_val]
  split_ifs
  · simp only [alternatingFaceSum, map_sum, map_zsmul]; rfl
  · exact map_zero u
theorem hcTr (𝒜 ℬ : InvariantDownwardFamily Γ Y) (u : M.V →+ M'.V) (hu : ∀ γ v, u (M.ρ γ v) = M'.ρ γ (u v))
    (ν : M'.V →+ M.V) (hν : ∀ γ v, ν (M'.ρ γ v) = M.ρ γ (ν v)) (r : T) (r' : T') (h : ∀ v, ν (r' • u v) = r • v) (j : ℕ)
    (hE : ∀ x' : ComplexCohomology (cyC 𝒜 ℬ M') j, r' • x' = 0) (x : ComplexCohomology (cyC 𝒜 ℬ M) j) : r • x = 0 := by
  change (cyC 𝒜 ℬ M).H j at x
  obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨f₁, rfl⟩ : ∃ f₁ : coch 𝒜.fr ℬ.fr M j, f₁ = f := ⟨f, rfl⟩
  have hf0 : dCo 𝒜.fr ℬ.fr M j f₁ = 0 := hf
  have hf' : dCo 𝒜.fr ℬ.fr M' j (coU 𝒜.fr ℬ.fr u hu j f₁) = 0 := by rw [← cochainPushforward_differential, hf0, cochainPushforward_zero]
  have h0 := hE (Submodule.Quotient.mk (⟨coU 𝒜.fr ℬ.fr u hu j f₁, hf'⟩ : LinearMap.ker ((cyC 𝒜 ℬ M').d j)))
  change Submodule.Quotient.mk (r' • (⟨coU 𝒜.fr ℬ.fr u hu j f₁, hf'⟩ : LinearMap.ker ((cyC 𝒜 ℬ M').d j))) = 0 at h0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap] at h0
  change Submodule.Quotient.mk (r • (⟨f₁, hf⟩ : LinearMap.ker ((cyC 𝒜 ℬ M).d j))) = 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap]
  have key : coU 𝒜.fr ℬ.fr ν hν j (r' • coU 𝒜.fr ℬ.fr u hu j f₁) = r • f₁ :=
    Subtype.ext (funext fun y => h (f₁.1 y))
  change r' • coU 𝒜.fr ℬ.fr u hu j f₁ ∈ (cyC 𝒜 ℬ M').B j at h0
  change r • f₁ ∈ (cyC 𝒜 ℬ M).B j
  rw [← key]
  cases j with
  | zero =>
    have hz : r' • coU 𝒜.fr ℬ.fr u hu 0 f₁ = 0 := h0
    have h1 : coU 𝒜.fr ℬ.fr ν hν 0 (r' • coU 𝒜.fr ℬ.fr u hu 0 f₁) = 0 := by rw [hz, cochainPushforward_zero]
    exact h1
  | succ j =>
    obtain ⟨g, hg⟩ := h0
    obtain ⟨g₁, rfl⟩ : ∃ g₁ : coch 𝒜.fr ℬ.fr M' j, g₁ = g := ⟨g, rfl⟩
    have hg' : dCo 𝒜.fr ℬ.fr M' j g₁ = r' • coU 𝒜.fr ℬ.fr u hu (j + 1) f₁ := hg
    have h2 : dCo 𝒜.fr ℬ.fr M j (coU 𝒜.fr ℬ.fr ν hν j g₁) =
        coU 𝒜.fr ℬ.fr ν hν (j + 1) (r' • coU 𝒜.fr ℬ.fr u hu (j + 1) f₁) := by
      rw [← cochainPushforward_differential, hg']
    exact ⟨coU 𝒜.fr ℬ.fr ν hν j g₁, h2⟩
end CochainAnnihilationTransfer
end AutomorphicCohomology
end
end
section
noncomputable section
namespace AutomorphicCohomology
namespace CosetRepresentativeLift
variable {𝒢 : Type} [Group 𝒢] (K : Subgroup 𝒢)
def cosRep (g : 𝒢) : 𝒢 := Quotient.out (QuotientGroup.mk g : 𝒢 ⧸ K)
theorem cosRep_mem (g : 𝒢) : g⁻¹ * cosRep K g ∈ K :=
  QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk g : 𝒢 ⧸ K)).symm
def cosetRepFactor (g : 𝒢) : K := ⟨g⁻¹ * cosRep K g, cosRep_mem K g⟩
theorem cosRep_mul (k : K) (g : 𝒢) : cosRep K (g * k) = cosRep K g := by
  unfold cosRep
  congr 1
  exact QuotientGroup.eq.2 (by simp [mul_inv_rev, mul_assoc])
theorem cosetRepFactor_mul (k : K) (g : 𝒢) : cosetRepFactor K (g * k) = k⁻¹ * cosetRepFactor K g := by
  apply Subtype.ext
  show (g * k)⁻¹ * cosRep K (g * k) = (k : 𝒢)⁻¹ * (g⁻¹ * cosRep K g)
  rw [cosRep_mul, mul_inv_rev, mul_assoc]
theorem cosRep_eq (g : 𝒢) : cosRep K g = g * (cosetRepFactor K g : 𝒢) := by
  show cosRep K g = g * (g⁻¹ * cosRep K g)
  rw [mul_inv_cancel_left]
theorem liftInd {A B : Type} (ρ : K → A → A) (σ : K → B → B) (Ψ : A → B)
    (hρ : ∀ a b x, ρ (a * b) x = ρ a (ρ b x)) (hσ : ∀ a b x, σ (a * b) x = σ a (σ b x)) (hσ1 : ∀ x, σ 1 x = x)
    (hΨ : ∀ k x, Ψ (ρ k x) = σ k (Ψ x)) (hs : Function.Surjective Ψ) (f : 𝒢 → B)
    (hf : ∀ (k : K) g, f (g * k) = σ k⁻¹ (f g)) :
    ∃ F : 𝒢 → A, (∀ (k : K) g, F (g * k) = ρ k⁻¹ (F g)) ∧ ∀ g, Ψ (F g) = f g := by
  refine ⟨fun g => ρ (cosetRepFactor K g) (Classical.choose (hs (f (cosRep K g)))), fun k g => ?_, fun g => ?_⟩
  · show ρ (cosetRepFactor K (g * k)) (Classical.choose (hs (f (cosRep K (g * k))))) =
      ρ k⁻¹ (ρ (cosetRepFactor K g) (Classical.choose (hs (f (cosRep K g)))))
    rw [cosetRepFactor_mul, cosRep_mul, hρ]
  · show Ψ (ρ (cosetRepFactor K g) (Classical.choose (hs (f (cosRep K g))))) = f g
    rw [hΨ, Classical.choose_spec (hs (f (cosRep K g))), cosRep_eq K g, hf, ← hσ, mul_inv_cancel, hσ1]
end CosetRepresentativeLift
end AutomorphicCohomology
end
end
section
open CategoryTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace QuotientRepresentationTranslation
variable {𝒢 Γ T : Type} [Group 𝒢] [Group Γ] [CommRing T] {K : Subgroup 𝒢} (a : (ArithmeticGroupCohomology.Level.triv ℤ K).Act T)
  {N N' N'' : Type} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup N'']

theorem chi_one (k : (ArithmeticGroupCohomology.Level.triv ℤ K).K) (x : N) : ((ArithmeticGroupCohomology.Level.triv ℤ K).χ k).val • x = x := by
  rw [show (ArithmeticGroupCohomology.Level.triv ℤ K).χ k = 1 from rfl, Units.val_one, one_smul]

theorem transl_post (ψ : N →+ N') (t : MonoidAlgebra ℤ 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' t (fun y => ψ (f y)) g = ψ (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single, map_zsmul]

def postcompFunction (ψ : N →+ N') : ArithmeticGroupCohomology.Fn a N →+ ArithmeticGroupCohomology.Fn a N' where
  toFun f := ⟨fun g => ψ (f.val g), fun k g => by
    show ψ (f.val (g * k)) = _ • ψ (f.val g)
    rw [chi_one, show f.val (g * k) = _ from f.2 k g, chi_one]; rfl⟩
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => map_zero ψ
  map_add' f f' := ArithmeticGroupCohomology.Fn.ext fun g => map_add ψ _ _

theorem postcompFunction_val (ψ : N →+ N') (f : ArithmeticGroupCohomology.Fn a N) (g : 𝒢) : (postcompFunction a ψ f).val g = ψ (f.val g) := rfl

theorem postcompFunction_smul (ψ : N →+ N') (t : T) (f : ArithmeticGroupCohomology.Fn a N) : postcompFunction a ψ (t • f) = t • postcompFunction a ψ f :=
  ArithmeticGroupCohomology.Fn.ext fun g => by
    show ψ ((t • f).val g) = (t • postcompFunction a ψ f).val g
    rw [ArithmeticGroupCohomology.Fn.smul_val, ArithmeticGroupCohomology.Fn.smul_val]
    exact (transl_post ψ _ _ g).symm

theorem postcompFunction_equivariant (ρ : Representation ℤ Γ N) (ρ' : Representation ℤ Γ N') (ι : Γ →* 𝒢) (ψ : N →+ N')
    (h : ∀ γ x, ψ (ρ γ x) = ρ' γ (ψ x)) (γ : Γ) (f : ArithmeticGroupCohomology.Fn a N) :
    postcompFunction a ψ (coefficientRepresentation a ρ ι γ f) = coefficientRepresentation a ρ' ι γ (postcompFunction a ψ f) :=
  ArithmeticGroupCohomology.Fn.ext fun g => h γ _

theorem postcompFunction_surjective (ψ : N →+ N') (hψ : Function.Surjective ψ) : Function.Surjective (postcompFunction a ψ) := by
  intro f
  choose s hs using hψ
  have hr : ∀ g : 𝒢, ∃ k : K, (QuotientGroup.mk g : 𝒢 ⧸ K).out = g * k := fun g => QuotientGroup.mk_out_eq_mul K g
  have hr' : ∀ (g : 𝒢) (k : K), (QuotientGroup.mk (g * k) : 𝒢 ⧸ K).out = (QuotientGroup.mk g : 𝒢 ⧸ K).out :=
    fun g k => by rw [QuotientGroup.mk_mul_of_mem g k.2]
  refine ⟨⟨fun g => s (f.val (QuotientGroup.mk g : 𝒢 ⧸ K).out), fun k g => ?_⟩, ?_⟩
  · rw [chi_one]
    exact congrArg (fun x => s (f.val x)) (hr' g k)
  · refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
    show ψ (s (f.val (QuotientGroup.mk g : 𝒢 ⧸ K).out)) = f.val g
    rw [hs]
    obtain ⟨k, hk⟩ := hr g
    rw [hk]
    exact (show f.val (g * k) = _ from f.2 k g).trans (chi_one k _)

theorem postcompFunction_exact (φ : N →+ N') (ψ : N' →+ N'') (hφ : Function.Injective φ)
    (hex : ∀ y, ψ y = 0 ↔ y ∈ Set.range φ) (f : ArithmeticGroupCohomology.Fn a N') : postcompFunction a ψ f = 0 ↔ f ∈ Set.range (postcompFunction a φ) := by
  constructor
  · intro h
    have h1 : ∀ g, ∃ x, φ x = f.val g := fun g => (hex _).1 (congrArg (fun F : ArithmeticGroupCohomology.Fn a N'' => F.val g) h)
    choose x hx using h1
    refine ⟨⟨x, fun k g => hφ ?_⟩, ArithmeticGroupCohomology.Fn.ext fun g => hx g⟩
    show φ (x (g * k)) = φ (_ • x g)
    rw [hx, chi_one, hx]
    exact (show f.val (g * k) = _ from f.2 k g).trans (chi_one k _)
  · rintro ⟨x, rfl⟩
    exact ArithmeticGroupCohomology.Fn.ext fun g => (hex _).2 ⟨_, rfl⟩

theorem postcompFunction_injective (φ : N →+ N') (hφ : Function.Injective φ) : Function.Injective (postcompFunction a φ) :=
  fun f f' h => ArithmeticGroupCohomology.Fn.ext fun g => hφ (congrArg (fun F : ArithmeticGroupCohomology.Fn a N' => F.val g) h)

def quotientByAddSubgroupRep (ρ : Representation ℤ Γ N) (R : AddSubgroup N) (hR : ∀ γ, ∀ x ∈ R, ρ γ x ∈ R) : Representation ℤ Γ (N ⧸ R) where
  toFun γ := (QuotientAddGroup.map R R (ρ γ).toAddMonoidHom fun x hx => hR γ x hx).toIntLinearMap
  map_one' := LinearMap.ext fun x => QuotientAddGroup.induction_on x fun y => by simp [QuotientAddGroup.map_mk]
  map_mul' g h := LinearMap.ext fun x => QuotientAddGroup.induction_on x fun y => by
    show ((ρ (g * h) y : N) : N ⧸ R) = ((ρ g (ρ h y) : N) : N ⧸ R)
    rw [map_mul]; rfl

theorem quotientByAddSubgroupRep_mk (ρ : Representation ℤ Γ N) (R : AddSubgroup N) (hR : ∀ γ, ∀ x ∈ R, ρ γ x ∈ R) (γ : Γ) (y : N) :
    quotientByAddSubgroupRep ρ R hR γ (y : N ⧸ R) = ((ρ γ y : N) : N ⧸ R) := rfl
end QuotientRepresentationTranslation
end AutomorphicCohomology
end
end

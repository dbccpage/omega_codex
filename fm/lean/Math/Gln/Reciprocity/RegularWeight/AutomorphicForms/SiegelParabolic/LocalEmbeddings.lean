import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Defs
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.Defs
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace WeightedShifting
namespace LocalUnitaryEmbedding
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
abbrev I2 := UnitaryLift.EvenUnitaryIndex Rank.r
abbrev FiniteAdelicGL₄ (E : Type) [Field E] [NumberField E] := GL I2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
theorem cmp_val {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl E) (A : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    (ArithmeticGroupCohomology.localComponentGL w A).val = A.val.map (AutomorphicRepresentationsGL.ev w) := rfl
theorem cmp_loc {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl E) (x : GL ι (Fv E w)) :
    ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {ι : Type} [Fintype ι] [DecidableEq ι] {w w' : Pl E} (h : w' ≠ w) (x : GL ι (Fv E w)) :
    ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem gl_ext {g g' : FiniteAdelicGL₄ E} (h : ∀ w, ArithmeticGroupCohomology.localComponentGL w g = ArithmeticGroupCohomology.localComponentGL w g') : g = g' :=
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
theorem cmp_tw (p : Pl E) (X : FiniteAdelicGL₄ E) : (ArithmeticGroupCohomology.localComponentGL p (tw X)).val =
    UnitaryLift.EvenFormMatrix Rank.r (Fv E p) * (((ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X)⁻¹).val.map (UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl p)))ᵀ * UnitaryLift.EvenFormMatrix Rank.r (Fv E p) := by
  have e : ((X⁻¹).valᴴ).map (AutomorphicRepresentationsGL.ev p) = (((ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X)⁻¹).val.map (UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl p)))ᵀ := by
    rw [← map_inv]
    refine Matrix.ext fun i j => ?_
    exact DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) (AutomorphyLiftingStatement.cPl_cPl p) ((X⁻¹).val j i)
  have hS : (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).map (AutomorphicRepresentationsGL.ev p) = UnitaryLift.EvenFormMatrix Rank.r (Fv E p) := by
    simp [UnitaryLift.EvenFormMatrix, Matrix.fromBlocks_map, Matrix.map_one]
  rw [cmp_val, tw_val, Matrix.map_mul, Matrix.map_mul, hS, e]
theorem cmp_tw_congr (p : Pl E) {X Y : FiniteAdelicGL₄ E} (h : ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X = ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) Y) :
    ArithmeticGroupCohomology.localComponentGL p (tw X) = ArithmeticGroupCohomology.localComponentGL p (tw Y) :=
  Units.ext (by rw [cmp_tw, cmp_tw, h])
theorem cmp_tw_one (p : Pl E) {X : FiniteAdelicGL₄ E} (h : ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X = 1) : ArithmeticGroupCohomology.localComponentGL p (tw X) = 1 := by
  refine Units.ext ?_
  rw [cmp_tw, h]
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_multiply]

theorem cc (w : Pl E) : UnitaryLift.cP (UnitaryLift.cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
theorem sh_conj {A : Type} [CommRing A] (M : Matrix I2 I2 A) (a b : I2) :
    (UnitaryLift.EvenFormMatrix Rank.r A * M * UnitaryLift.EvenFormMatrix Rank.r A) a b = M a.swap b.swap := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [UnitaryLift.EvenFormMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
def tau (a : Fin (2 * Rank.r)) : Fin (2 * Rank.r) := IwahoriModel.VH.ix4 (IwahoriModel.VH.ix4.symm a).swap
theorem tau_inj : Function.Injective (tau : Fin (2 * Rank.r) → Fin (2 * Rank.r)) := fun a b h => by
  have h1 := IwahoriModel.VH.ix4.injective h
  have h2 : (IwahoriModel.VH.ix4.symm a).swap.swap = (IwahoriModel.VH.ix4.symm b).swap.swap := by rw [h1]
  simpa using h2
theorem ent (u : Pl E) (j : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP u)) →* IwahoriModel.VH.UUa E) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding (UnitaryLift.cP u) j)
    (g : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP u))) (a b : Fin (2 * Rank.r)) :
    (IwahoriModel.VH.unitaryLocalComponent u (j g)).val a b = UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl u) ((g⁻¹).val (tau b) (tau a)) := by
  have hX : tw (j g).1 = (j g).1 := (mem_iff _).1 (j g).2
  have hc : ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP u) (j g).1 = IwahoriModel.VH.reindexGL₃.symm g := by
    rw [MulEquiv.eq_symm_apply]; exact hj.self g
  show (ArithmeticGroupCohomology.localComponentGL u (j g).1).val (IwahoriModel.VH.ix4.symm a) (IwahoriModel.VH.ix4.symm b) = _
  rw [← hX, cmp_tw, sh_conj, hc]
  rfl
theorem int_aux (u : Pl E) (j : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP u)) →* IwahoriModel.VH.UUa E) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding (UnitaryLift.cP u) j) :
    ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP u) (Fin (2 * Rank.r)), IwahoriModel.VH.unitaryLocalComponent u (j k) ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r)) := by
  have key : ∀ g : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP u)), SymplecticTransfer.IsIntegralMatrix₃ (UnitaryLift.cP u) g.val → SymplecticTransfer.IsIntegralMatrix₃ (UnitaryLift.cP u) (g⁻¹).val →
      IwahoriModel.VH.unitaryLocalComponent u (j g) ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r)) := fun g h1 h2 =>
    Subgroup.subset_closure ⟨fun a b => by rw [ent u j hj, UnitaryLift.norm_cL]; exact h2 _ _, fun a b => by
      rw [← map_inv, ← map_inv, ent u j hj, inv_inv, UnitaryLift.norm_cL]; exact h1 _ _⟩
  have : SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP u) (Fin (2 * Rank.r)) ≤ (SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r))).comap ((IwahoriModel.VH.unitaryLocalComponent u).comp j) :=
    (Subgroup.closure_le _).2 fun g hg => key g hg.1 hg.2
  exact fun k hk => this hk
theorem int_gen (w u : Pl E) (h : UnitaryLift.cP u = w) (j : GL (Fin (2 * Rank.r)) (Fv E w) →* IwahoriModel.VH.UUa E) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding w j) :
    ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), IwahoriModel.VH.unitaryLocalComponent u (j k) ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r)) := by
  subst h
  exact int_aux u j hj
theorem diag_ent (u : Pl E) (j : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP u)) →* IwahoriModel.VH.UUa E) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding (UnitaryLift.cP u) j)
    (g : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP u))) (hg : ∀ a b, a ≠ b → (g⁻¹).val a b = 0) :
    ∀ a b, a ≠ b → (IwahoriModel.VH.unitaryLocalComponent u (j g)).val a b = 0 := fun a b hab => by
  rw [ent u j hj, hg (tau b) (tau a) (fun e => hab (tau_inj e).symm), map_zero]
theorem unitaryAdelic_ext {x y : IwahoriModel.VH.UUa E} (h : ∀ u, IwahoriModel.VH.unitaryLocalComponent u x = IwahoriModel.VH.unitaryLocalComponent u y) : x = y :=
  Subtype.ext (gl_ext fun p => IwahoriModel.VH.reindexGL₃.injective (h p))
theorem one_c (w : Pl E) (y : IwahoriModel.VH.UUa E) (h : IwahoriModel.VH.unitaryLocalComponent w y = 1) : IwahoriModel.VH.unitaryLocalComponent (UnitaryLift.cP w) y = 1 := by
  have h1 : ArithmeticGroupCohomology.localComponentGL w y.1 = 1 := IwahoriModel.VH.reindexGL₃.injective (h.trans (map_one _).symm)
  have e : tw y.1 = y.1 := (mem_iff _).1 y.2
  have h2 : ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP (UnitaryLift.cP w)) y.1 = 1 := by rw [LocalUnitaryEmbedding.cc]; exact h1
  show IwahoriModel.VH.reindexGL₃ (ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP w) y.1) = 1
  rw [← e, cmp_tw_one (UnitaryLift.cP w) h2, map_one]
end LocalUnitaryEmbedding
end WeightedShifting

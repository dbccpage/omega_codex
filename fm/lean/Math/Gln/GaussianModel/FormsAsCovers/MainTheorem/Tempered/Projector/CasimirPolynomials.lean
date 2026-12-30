import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.HighestWeight

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset Asymptotics
open Capelli hiding Mat word Q
open Polynomial (aeval)

variable {n k N i j : ℕ} {ι κ : Type} {H : ℝ}

def rightDerivWord (L : List (Bool × Fin n × Fin n)) : FormOperator n := (L.map fun q => rightD q.1 q.2.1 q.2.2).prod

theorem rightDerivWord_comm {B : FormOperator n} (h : ∀ e a b, Commute (rightD e a b) B) (L X) : rightDerivWord L (B X) = B (rightDerivWord L X) :=
  LinearMap.congr_fun (Commute.list_prod_left _ _ (List.forall_mem_map.2 fun _ _ => h ..)).eq X

def smooth (M : Submodule ℂ (ι → Forms n)) (N : ℕ) : Submodule ℂ (ι → Forms n) where
  carrier := {X | ∀ L : List _, L.length ≤ N → (fun a => rightDerivWord L (X a)) ∈ M}
  zero_mem' _ _ := by convert M.zero_mem; simp
  add_mem' x y L l := by simpa using! add_mem (x L l) (y L l)
  smul_mem' c _ x L l := by simpa using! M.smul_mem c (x L l)

def Loses (M : Submodule ℂ (ι → Forms n)) (j : ℕ) (A : ι → FormOperator n) : Prop := ∀ N, ∀ X ∈ smooth M (N + j), (fun a => A a (X a)) ∈ smooth M N

section

variable {M : Submodule ℂ (ι → Forms n)} {A B : ι → FormOperator n} {X : ι → Forms n}

theorem smooth_mono (h : X ∈ smooth M N) (l : j ≤ N := by omega) : X ∈ smooth M j := fun L k => h L (k.trans l)

theorem smooth_le (h : X ∈ smooth M N) : X ∈ M := h [] N.zero_le

theorem loses_of (c : ∀ a e i j, Commute (rightD e i j) (A a)) (h : ∀ X ∈ M, (fun a => A a (X a)) ∈ M) : Loses M j A := fun _ _ x L _ => by
  simpa only [rightDerivWord_comm (c _)] using h _ (x L (by omega))

theorem loses_const (c : ℂ) : Loses M j fun _ => algebraMap ℂ _ c := fun _ _ x => Submodule.smul_mem _ c (smooth_mono x)

theorem loses_right (e a b) : Loses M 1 fun _ => rightD e a b := fun _ _ x L l => by simpa [rightDerivWord] using x (L ++ [(e, a, b)]) (by simpa)

theorem loses_sum {s : Finset κ} {A : κ → ι → FormOperator n} (h : ∀ i ∈ s, Loses M j (A i)) : Loses M j fun a => ∑ i ∈ s, A i a := fun N X x => by
  convert sum_mem fun i m => h i m N X x; simp

namespace Loses

variable (h : Loses M j A)
include h

theorem mono (l : j ≤ i := by omega) : Loses M i A := fun N X x => h N X (smooth_mono x)
theorem add (b : Loses M j B) : Loses M j fun a => A a + B a := fun N X x => add_mem (h N X x) (b N X x)
theorem sub (b : Loses M j B) : Loses M j fun a => A a - B a := fun N X x => sub_mem (h N X x) (b N X x)
theorem smul (c : ℂ) : Loses M j fun a => c • A a := fun N X x => Submodule.smul_mem _ c (h N X x)
theorem mul (b : Loses M i B) : Loses M (j + i) fun a => A a * B a := fun N X x => h N _ (b _ X (smooth_mono x))

theorem pow (i : ℕ) : Loses M (j * i) (A · ^ i) := i.rec (fun _ _ => id) fun _ p => p.mul h

theorem poly {q : Polynomial ℂ} (l : q.natDegree ≤ i) : Loses M (j * i) fun a => aeval (A a) q := by
  simp only [Polynomial.aeval_eq_sum_range]
  exact loses_sum fun i m => ((h.pow i).mono (Nat.mul_le_mul_left _ ((mem_range_succ_iff.1 m).trans l))).smul _

end Loses

end

theorem loses_block {M : Submodule ℂ (ι → Forms n)} {r : ι → Matrix (Fin (k + 2)) _ _} {t} (h : ∀ i j, Loses M 1 (r · i j)) (e : Loses M 1 t) :
    Loses M 2 fun a => block (r a) (t a) :=
  (((h 0 0).sub e).mul (((h 1 1).sub (B := 1) fun _ _ x => smooth_mono x).sub e)).sub ((h 0 1).mul (h 1 0))

def Solid (M : Submodule ℂ (κ × Datum k H → Forms (k + 2))) : Prop :=
  ∀ X ∈ M, ∀ f : Datum k H → ℂ, (f =O[⊤] fun _ => (1 : ℝ)) → (fun a => f a.2 • X a) ∈ M

theorem Solid.form {M} (s : Solid (κ := κ) M) {L : Matrix _ _ (FormOperator (k + 2))} {u w : Datum k H → Mat (k + 2)} (h : ∀ a b, Loses M j fun _ => L a b)
    (p : ∀ i, Datum.Bd (u · i)) (q : ∀ i, Datum.Bd (w · i)) (c d) : Loses M j fun a => between (u a.2) (w a.2) L c d := by
  simp only [between, Matrix.of_apply]
  exact loses_sum fun a _ => loses_sum fun b _ N X x L l => by simpa using s _ (h a b N X x L l) _ (((p c a).mul (q b d)).congr_right (by simp))

theorem Solid.rgt {M : Submodule ℂ (κ × Datum k H → _)} (s : Solid M) (a b) : Loses M 1 (rgt ·.2 a b) := s.form (loses_right false) bd_lat bd_lat' a b

theorem commute_between {A : FormOperator n} {L : Matrix (Fin j) _ _} (h : ∀ a b, Commute A (L a b)) (u v a b) : Commute A (between u v L a b) := by
  rw [between, Matrix.of_apply]; exact .sum_right _ _ _ fun i _ => .sum_right _ _ _ fun j _ => (h i j).smul_right _

theorem commute_rgt_of_commute_rightD (a : Datum k H) {A : FormOperator (k + 2)} (h : ∀ i j, Commute (rightD false i j) A) (i j) : Commute (rgt a i j) A :=
  (commute_between (fun i j => (h i j).symm) (lat a) (lat' a) i j).symm

theorem commute_casimir_of_commute_entries {A : Type*} [Ring A] {x : A} {L : Matrix (Fin j) (Fin j) A} (h : ∀ a b, Commute (L a b) x) : Commute (cas L) x :=
  .sum_left _ _ _ fun a _ => .sum_left _ _ _ fun b _ => (h a b).mul_left (h b a)

theorem block_comm {A : Type*} [Ring A] {x t : A} {r : Matrix (Fin (k + 2)) _ A} (h : ∀ a b, Commute x (r a b)) (c : Commute x t) : Commute x (block r t) :=
  (((h 0 0).sub_right c).mul_right (((h 1 1).sub_right (.one_right x)).sub_right c)).sub_right ((h 0 1).mul_right (h 1 0))

theorem leafy_of {A : FormOperator n} (p : Commute radial A) (q : Commute dilation A) {X} (h : X ∈ leafy n) : A X ∈ leafy n :=
  ⟨(LinearMap.congr_fun p.eq X).trans ((congrArg A h.1).trans A.map_zero), (LinearMap.congr_fun q.eq X).trans ((congrArg A h.2).trans A.map_zero)⟩

theorem leafy_left (a b) {X} : X ∈ leafy n → leftFormDerivation false a b X ∈ leafy n :=
  leafy_of (commute_traceless (fun a b => .symm (by simp [← commutator_eq_zero_iff_commute, radial, down, period, bracket_sub, commutator_sum_right, bracket_mul₃, sum_add_distrib])) ..)
    (commute_traceless (fun a b => .sub_left ((weyl false).trace_L a b) (.sum_left _ _ _ fun _ _ => commutator_eq_zero_iff_commute.1 ((weyl false).mem_invariants.1 ((weyl false).within.L a b) ..))) ..)

theorem leafy_right (e a b) {X} : X ∈ leafy n → rightD e a b X ∈ leafy n := by
  suffices ∀ a b, Commute ((weyl (n := n) e).R a b) radial ∧ Commute ((weyl (n := n) e).R a b) dilation from
    leafy_of (commute_traceless (fun _ _ => (this ..).1.symm) ..) (commute_traceless (fun _ _ => (this ..).2.symm) ..)
  intro a b
  simp only [← commutator_eq_zero_iff_commute, radial, dilation_eq, down, turn, Weyl.bos, Weyl.fer, bracket_sub, bracket_add₄, commutator_sum_right, bracket_mul₃]
  cases e
  · simp [period, sum_add_distrib]
  · obtain ⟨z, d, ψ, ι⟩ := central_R (e := false) (e' := true) (by simp) a b; simp [z, d, ψ, ι]

variable {σ : κ × Datum k H → ℝ} {X : κ × Datum k H → Forms (k + 2)}

variable (σ) in
def tails : Submodule ℂ (κ × Datum k H → Forms (k + 2)) := rough 0 σ ⊓ .pi .univ fun _ => leafy _

theorem solid_tails : Solid (tails σ) := fun _ x _ b => ⟨rough_mul x.1 b, fun a m => Submodule.smul_mem _ _ (x.2 a m)⟩

theorem deg_L (a b : Fin n) : Deg 0 ((weyl false).L a b) := by
  have s : SmoothAwayFromZero fun p : Fin n → ℂ => Tail.mk (.single a b 1) (Matrix.mulVec (.single a b 1 : Mat n) p) 0 := fun _ _ => by unfold Tail.mk Matrix.mulVec dotProduct; fun_prop
  convert s.deg_zero (.single a b 1) false fun _ _ => ⟨0, 0, by simp⟩
  refine FormOperator.ext fun X x m => (L_apply _ _ _ _ m).trans (congrArg₂ (· + ·) (.trans (congrArg _ ?_) (wd_apply m ..).symm) 
    (by rw [rot, ← Fintype.sum_prod_type', Fintype.sum_eq_single (a, b) fun q h => by ext; simp [Matrix.single_apply, ← Prod.ext_iff (x := (a, b)), h.symm]]; simp; rfl))
  rw [s.vect_apply_eq_frameAt]; ext <;> simp [leftVectorField, leftField, frameAt, Tail.mk, Matrix.mulVec, dotProduct, Matrix.single_apply, ite_and, eq_comm (a := a)]

theorem loses_left (a b) : Loses (tails σ) j fun _ => leftFormDerivation false a b := loses_of (fun _ _ _ _ => left_right ..) fun _ x =>
  ⟨rough_op (d := 0) x.1 ((deg_L a b).sub (by split; exacts [(Deg.sum fun _ => deg_L ..).smul _, .zero])), fun i m => leafy_left _ _ (x.2 i m)⟩

theorem loses_tails_lft (a b) : Loses (tails σ) j (lft ·.2 a b) := solid_tails.form loses_left (w := fun a => (rows a).transpose) bd_cols (fun i j => bd_rows j i) a b

theorem casimir_traceless {X} (h : X ∈ leafy (k + 2)) : casimir X = ((2⁻¹ : ℂ) • (cas (leftFormDerivation false) - cas (rightD false)) : FormOperator (k + 2)) X := by
  have a : (∑ i, (weyl false).L i i) X = (∑ i, (weyl false).R i i) X := sub_eq_zero.1 h.2
  have b : Commute (∑ i, (weyl (n := k + 2) false).R i i) (∑ i, (weyl false).L i i) :=
    .sum_left _ _ _ fun _ _ => .sum_right _ _ _ fun _ _ => commutator_eq_zero_iff_commute.1 ((weyl false).mem_invariants.1 ((weyl false).within.L _ _) _ _)
  replace b := LinearMap.congr_fun b.eq X
  have c := casimir_eq h
  rw [leftFormDerivation, rightD, casimir_traceless_eq, casimir_traceless_eq]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, a] at b c ⊢
  rw [b]; linear_combination (norm := module) -(2⁻¹ : ℂ) • c

def model (a : Datum k H) : FormOperator (k + 2) := block (rgt a) (lft a 0 0 + algebraMap ℂ _ k)

theorem worded_model (h : X ∈ smooth (tails σ) 2) : HasWordCoefficientBounds (fun a => σ a / a.2.l) fun a => casimir (X a) a.2.x - model a.2 (X a) a.2.x := by
  let Z : Submodule ℂ (κ × Datum k H → FormOperator (k + 2)) := ⟨⟨⟨{A | HasWordCoefficientBounds (fun a => σ a / a.2.l) fun a => A a (X a) a.2.x}, fun a b => HasWordCoefficientBounds.add a b⟩, HasWordCoefficientBounds.zero⟩,
    fun c _ a => HasWordCoefficientBounds.smul a (isBigO_const_const c (one_ne_zero (α := ℝ)) _) (by simp)⟩
  have gl {L : κ × Datum k H → Matrix (Fin (k + 2)) _ (FormOperator (k + 2))} (h : ∀ a, HasGLCommutators (L a)) : HasGLCommutators (.of fun i j a => L a i j) := fun _ _ _ _ => funext fun a => by
    simpa [ite_apply] using h a _ _ _ _
  have key {A X} (rel : Relation (leftOperatorMatrix k κ H) (rightOperatorMatrix k κ H) A) (x : X ∈ smooth (tails σ) 1) : HasWordCoefficientBounds (fun a => σ a / a.2.l) fun a => A a (X a) a.2.x :=
    rel.worded (smooth_le x).1 ((smooth_le x).2 · trivial) fun i j => (smooth_le (solid_tails.rgt i j 0 X x)).1
  have := map_casimir_sub_casimir (l := leftOperatorMatrix k κ H) (r := rightOperatorMatrix k κ H) (gl fun a => isGL_between (weyl false).hasGLCommutators_traceless (cols_rows a.2)) (gl fun a => isGL_between (isGL_rightD _) (lat_mul a.2))
    (fun _ _ _ _ => funext fun a => (commute_rgt_of_commute_rightD a.2 (fun _ _ => commute_between (left_right _ _ _) (cols a.2) (rows a.2).transpose _ _) _ _).eq)
    (funext fun a => (Finset.sum_apply ..).trans ((trace_between (cols_rows a.2)).trans (trace_traceless _)))
    (funext fun a => (Finset.sum_apply ..).trans ((trace_between (lat_mul a.2)).trans (trace_traceless _))) Z.mkQ fun A rel => by
      simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨key rel (smooth_mono h), fun a b => ⟨(key rel (loses_tails_lft (j := 1) a b 1 X h) :), (key rel (solid_tails.rgt a b 1 X h) :)⟩⟩
  rw [← inv_smul_eq_iff₀ two_ne_zero, ← map_smul] at this
  refine HasWordCoefficientBounds.congr ((Submodule.Quotient.eq Z).1 this) fun a => ?_
  rw [casimir_traceless ((smooth_le h).2 a trivial), ← casimir_between_of_mul_eq_one (L := leftFormDerivation false) (cols_rows a.2), ← casimir_between_of_mul_eq_one (L := rightD false) (lat_mul a.2)]
  simp only [cas, model, block, leftOperatorMatrix, rightOperatorMatrix, lft, rgt, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.algebraMap_apply,
    LinearMap.sub_apply, Forms.sub_apply]

theorem worded_poly {q : Polynomial ℂ} (h : X ∈ smooth (tails σ) (2 * q.natDegree)) :
    HasWordCoefficientBounds (fun a => σ a / a.2.l) fun a => aeval (casimir : FormOperator (k + 2)) q (X a) a.2.x - aeval (model a.2) q (X a) a.2.x := by
  have lose : Loses (tails σ) 2 (model ·.2) := loses_block solid_tails.rgt ((loses_tails_lft 0 0).add (loses_const _))
  have c {L : Matrix (Fin (k + 2)) _ _} (h : ∀ a b, Loses (tails σ) 1 fun _ => L a b) : Loses (tails σ) 2 fun _ => cas L :=
    loses_sum fun a _ => loses_sum fun b _ => (h a b).mul (h b a)
  have comm (a : Datum k H) : Commute (cas (leftFormDerivation false) - cas (rightD false)) (model a) := block_comm
    (commute_between (fun i j => (commute_casimir_of_commute_entries fun _ _ => (left_right _ i j _ _).symm).sub_left (commute_casimir_of_isGL (isGL_rightD _) i j).symm) (lat a) (lat' a)) <| .add_right
    (commute_between (L := leftFormDerivation false) (fun i j => (commute_casimir_of_isGL (L := leftFormDerivation false) (weyl false).hasGLCommutators_traceless i j).symm.sub_left (commute_casimir_of_commute_entries fun _ _ => left_right _ _ _ i j))
      (cols a) (rows a).transpose 0 0) (Algebra.commute_algebraMap_right ..)
  have pow (j : ℕ) : ∀ X ∈ smooth (tails σ) (2 * j), HasWordCoefficientBounds (fun a => σ a / a.2.l) fun a => (casimir ^ j : FormOperator _) (X a) a.2.x - (model a.2 ^ j) (X a) a.2.x := by
    induction j with
    | zero => exact fun _ _ => HasWordCoefficientBounds.zero.congr (by simp)
    | succ j p =>
      intro X x
      have y := lose.pow j 2 X (smooth_mono x)
      refine ((p _ (((c loses_left).sub (c (loses_right false))).smul 2⁻¹ _ X x)).add (worded_model y)).congr fun a => ?_
      have := LinearMap.congr_fun (((comm a.2).smul_left (2⁻¹ : ℂ)).pow_right j).eq (X a)
      simp only [pow_succ, Module.End.mul_apply, casimir_traceless ((smooth_le x).2 a trivial), casimir_traceless ((smooth_le y).2 a trivial)] at this ⊢
      rw [this, ← Module.End.mul_apply (model _), ← pow_succ', pow_succ, Module.End.mul_apply]; abel
  exact fun L => (IsBigO.fun_sum fun j (m : j ∈ range (q.natDegree + 1)) =>
    (pow j X (smooth_mono h (by have := mem_range.1 m; omega)) L).const_mul_left (q.coeff j)).congr_left (by simp [Polynomial.aeval_eq_sum_range, mul_sub])

end FormsAsCovers.Summit.Tempered.Leaf

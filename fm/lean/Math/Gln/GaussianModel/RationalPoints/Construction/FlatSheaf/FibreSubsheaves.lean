import Gln.GaussianModel.RationalPoints.Construction.Restriction.Quadratic
import Gln.GaussianModel.RationalPoints.Construction.Instability.SideDirections
import Gln.GaussianModel.RationalPoints.Construction.Instability.Sublinearity
import Gln.GaussianModel.Foundations.Flag.Subquotient

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open MeasureTheory Lin.Sub SlopeInstability
open GaussianFoundations.Flag (Between Integrates)

theorem instability_mix_le {α D E : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [AddCommGroup E] [Module ℝ E] {X : Directions D E} {V : DegreeData α X}
    {c : Chain V.Fin} (f : V.FiniteMeanSquareSlope c) (P : Mixture D) : V.instability c (X.mix P) ≤ P.eval (fun _ => 1) * P.eval fun x => V.instability c (X.ev x) := by
  have : √(V.instability c (X.mix P)) ≤ P.eval fun x => √(V.instability c (X.ev x)) := by
    induction P using Mixture.induction with
    | zero => simp
    | add P Q p q => rw [X.mix_add, Mixture.eval_add]; exact (DegreeData.sqrt_instability_add (f.mix P) (f.mix Q)).trans (add_le_add p q)
    | single x t => rw [X.mix_smul, V.instability_smul c _ t.coe_nonneg]; simp
  refine (Real.sqrt_le_iff.1 this).2.trans ?_
  simp only [Mixture.eval_eq]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (by simp) (fun x _ => mul_nonneg (by simp) (DegreeData.instability_nonneg (f x))) fun x _ => by
    rw [mul_pow, Real.sq_sqrt (DegreeData.instability_nonneg (f x))]; linarith

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {V : Vars c} {p : ShiftEquivariantMap U (Axis c → c.spectrum.N)} {Y Y' : L.Sub ι}
  (s : ∀ x, V.IsFiniteDegreeSubquotient (p x) Y Y')

def degreeData : DegreeData (Between Y Y') (firstSideDirections U) :=
  have e {X : Between Y Y'} (h : ∀ x, V.Fin (p x) X.1) x := Vars.form_apply h (X.le.trans (s 0).le_ambient_pow) x
  have b : (⊥ : Between Y Y').1 = Y := inf_eq_left.2 (s 0).le
  { Fin X := ∀ x, V.Fin (p x) X.1
    deg X := V.form p X.1 - V.form p Y
    isDegree x :=
      { isLat := ⟨fun x => b.symm ▸ (s x).left, fun x => (s x).right, fun h k x => Class.inf _ (h x) (k x), fun h k x => Class.sup _ (h x) (k x)⟩
        bot := by rw [b]; simp
        super {A B} h k := by
          simp only [probeDirections_eval, Form.sub_apply]
          rw [e h, e k, e (X := A ⊔ B) fun x => Class.sup _ (h x) (k x), e (X := A ⊓ B) fun x => Class.inf _ (h x) (k x), Between.val_inf, Between.val_sup]
          linarith [Vars.deg_super (h x) (k x)]
        bdd := ⟨0 - V.form p Y x, fun A h => sub_le_sub_right ((e h x).trans_le (Vars.deg_nonpos (h x) (A.le.trans (s 0).le_ambient_pow))) _⟩ }
    closed f := by
      convert (isClosed_iInter fun x => V.isClosed_deg (p x) (f x + V.form p Y x)).preimage (Between.isometry (A := Y) (B := Y')).continuous
      ext X
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, forall_and, probeDirections_eval, Form.sub_apply, le_sub_iff_add_le]
      exact and_congr_right fun h => by simp only [e h] }

variable {s} {A B : Between Y Y'}

theorem degreeData_along (h : (degreeData s).Fin A) (x) : (degreeData s).along ((firstSideDirections U).ev x) A = V.deg (p x) A.1 - V.deg (p x) Y :=
  congrArg₂ (· - ·) (Vars.form_apply h (A.le.trans (s 0).le_ambient_pow) x) (Vars.form_apply (fun x => (s x).left) ((s 0).le.trans (s 0).le_ambient_pow) x)

theorem pieceMeanSquareSlope_le_integral (a : (degreeData s).Fin A) (b : (degreeData s).Fin B) (l : A ≤ B) {x} (m : MemLp (fun σ => σ) 2 (V.slopes (p x) A.1 B.1)) (g : ℝ) :
    pieceMeanSquareSlope (degreeData s).Fin (tilt ((degreeData s).along ((firstSideDirections U).ev x)) g) A B ≤ .ofReal (∫ σ, (σ - g) ^ 2 ∂V.slopes (p x) A.1 B.1) := by
  have : IsFiniteMeasure (V.slopes (p x) A.1 B.1) := inferInstanceAs (IsFiniteMeasure (Measure.map ..))
  have q : V.IsFiniteDegreeSubquotient (p x) A.1 B.1 := ⟨a x, b x, l, B.le.trans (s 0).le_ambient_pow⟩
  have r := (V.lifts _).isFiniteDegreeSubquotient_eval q
  let k (σ u : ℝ) := if u ≤ 0 then max (g + u - σ) 0 else max (σ - g - u) 0
  have I := Flag.integrates_swap (P := V.slopes (p x) A.1 B.1) (f := fun _ => 1) (k := k) (X := fun σ => (σ - g) ^ 2 / 2)
    (.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)) measurable_const (fun _ _ => by simp only [k]; split_ifs <;> simp)
    (fun σ => (integrates_affine (σ - g) (σ - g) 1).congr (fun u => by simp only [k]; grind) (by ring))
    (((m.sub (memLp_const g)).integrable_sq.div_const 2).const_mul 1)
  simp only [one_mul, integral_div] at I
  have J := I.lintegral fun _ => integral_nonneg fun _ => by simp only [k]; split_ifs <;> simp
  rw [pieceMeanSquareSlope_eq, ← mul_div_cancel₀ (∫ σ, (σ - g) ^ 2 ∂_) two_ne_zero, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← J]
  gcongr with u
  refine gain_le fun X f i j => ENNReal.ofReal_le_ofReal ?_
  have h := Vars.le_h0 q (f x) i j (-g - u)
  by_cases n : u ≤ 0 <;> simp only [k, n, if_true, if_false, tilt, degreeData_along f, degreeData_along a, degreeData_along b, Between.rk_def]
  · refine le_of_le_of_eq (b := V.h1 (p x) A.1 B.1 (-g - u)) (by linarith [Vars.h0_sub_h1 (x := p x) (a x).1 (b x).1 (-g - u)]) ?_
    rw [Vars.h1, h1_eq_integral r, Vars.slopes, integral_map (by fun_prop) (by fun_prop)]; congr! 3; ring
  · refine le_of_le_of_eq (b := V.h0 (p x) A.1 B.1 (-g - u)) (by linarith) ?_
    rw [Vars.h0, h0_eq_integral r, Vars.slopes, integral_map (by fun_prop) (by fun_prop)]; congr! 3; ring

end GaussianFoundations.Points.Construction.Flat

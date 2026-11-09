import WitnessedDifference.ClassicalCorner

/-!
# ClassicalPackage: Stochastic kernels as convex mixtures of deterministic functions and classical instruments
Constructive Lean 4.33.0 core formalization (zero Mathlib, zero Classical.choice).
-/

namespace WitnessedDifference.ClassicalPackage

open WitnessedDifference.ClassicalCorner

set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

def IsKernel (T : Mat2Q) : Prop := IsStochastic T

theorem isKernel_iff_isStochastic (T : Mat2Q) : IsKernel T ↔ IsStochastic T := Iff.rfl

theorem isKernel_one : IsKernel idMat2Q := by
  dsimp [IsKernel, IsStochastic, idMat2Q]
  decide

theorem isKernel_mul {S T : Mat2Q} (hS : IsKernel S) (hT : IsKernel T) :
    IsKernel (mulMat S T) := by
  rcases hS with ⟨hSa, hSb, hSc, hSd, hS1, hS2⟩
  rcases hT with ⟨hTa, hTb, hTc, hTd, hT1, hT2⟩
  dsimp [IsKernel, IsStochastic, mulMat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := Int.mul_nonneg hSa hTa; have h2 := Int.mul_nonneg hSb hTc; omega
  · have h1 := Int.mul_nonneg hSa hTb; have h2 := Int.mul_nonneg hSb hTd; omega
  · have h1 := Int.mul_nonneg hSc hTa; have h2 := Int.mul_nonneg hSd hTc; omega
  · have h1 := Int.mul_nonneg hSc hTb; have h2 := Int.mul_nonneg hSd hTd; omega
  · calc (S.a * T.a + S.b * T.c) + (S.c * T.a + S.d * T.c)
      _ = (S.a + S.c) * T.a + (S.b + S.d) * T.c := by int_ring
      _ = 1 * T.a + 1 * T.c := by rw [hS1, hS2]
      _ = 1 := by omega
  · calc (S.a * T.b + S.b * T.d) + (S.c * T.b + S.d * T.d)
      _ = (S.a + S.c) * T.b + (S.b + S.d) * T.d := by int_ring
      _ = 1 * T.b + 1 * T.d := by rw [hS1, hS2]
      _ = 1 := by omega

def funMatrix (f0 f1 : Bool) : Mat2Q :=
  ⟨if f0 then 0 else 1, if f1 then 0 else 1,
   if f0 then 1 else 0, if f1 then 1 else 0⟩

theorem funMatrix_isKernel (f0 f1 : Bool) : IsKernel (funMatrix f0 f1) := by
  cases f0 <;> cases f1 <;> (dsimp [IsKernel, IsStochastic, funMatrix]; decide)

theorem funMatrix_mul (g0 g1 f0 f1 : Bool) :
    mulMat (funMatrix g0 g1) (funMatrix f0 f1) =
      funMatrix (if f0 then g1 else g0) (if f1 then g1 else g0) := by
  cases g0 <;> cases g1 <;> cases f0 <;> cases f1 <;> rfl

theorem funMatrix_id : funMatrix false true = idMat2Q := by
  rfl

theorem funMatrix_mulVec (f0 f1 : Bool) (p : Vec2Q) :
    (mulVec (funMatrix f0 f1) p).x + (mulVec (funMatrix f0 f1) p).y = p.x + p.y := by
  cases f0 <;> cases f1 <;> (dsimp [funMatrix, mulVec] <;> omega)

theorem funMatrix_preserves_mass (f0 f1 : Bool) (p : Vec2Q) :
    IsState (p.x + p.y) p → IsState (p.x + p.y) (mulVec (funMatrix f0 f1) p) :=
  fun hp => preservesStates_of_stochastic (funMatrix_isKernel f0 f1) hp

theorem deterministic_iff (f0 f1 : Bool) :
    IsKernel (funMatrix f0 f1) ∧
    ((funMatrix f0 f1).a = 0 ∨ (funMatrix f0 f1).a = 1) ∧
    ((funMatrix f0 f1).b = 0 ∨ (funMatrix f0 f1).b = 1) := by
  refine ⟨funMatrix_isKernel f0 f1, ?_, ?_⟩
  · cases f0 <;> simp [funMatrix]
  · cases f1 <;> simp [funMatrix]

def funWeight (T : Mat2Q) (f0 f1 : Bool) : Int :=
  (if f0 then T.c else T.a) * (if f1 then T.d else T.b)

theorem funWeight_nonneg {T : Mat2Q} (hT : IsKernel T) (f0 f1 : Bool) :
    0 ≤ funWeight T f0 f1 := by
  rcases hT with ⟨ha, hb, hc, hd, _, _⟩
  cases f0 <;> cases f1 <;> dsimp [funWeight]
  · exact Int.mul_nonneg ha hb
  · exact Int.mul_nonneg ha hd
  · exact Int.mul_nonneg hc hb
  · exact Int.mul_nonneg hc hd

theorem sum_funWeight {T : Mat2Q} (hT : IsKernel T) :
    funWeight T false false + funWeight T false true +
    funWeight T true false + funWeight T true true = 1 := by
  rcases hT with ⟨_, _, _, _, hcol1, hcol2⟩
  dsimp [funWeight]
  calc T.a * T.b + T.a * T.d + T.c * T.b + T.c * T.d
    _ = (T.a + T.c) * (T.b + T.d) := by int_ring
    _ = 1 * 1 := by rw [hcol1, hcol2]
    _ = 1 := rfl

def scaleMat (w : Int) (M : Mat2Q) : Mat2Q :=
  ⟨w * M.a, w * M.b, w * M.c, w * M.d⟩

def addMat (M N : Mat2Q) : Mat2Q :=
  ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩

theorem mixture_of_functions {T : Mat2Q} (hT : IsKernel T) :
    addMat (addMat (scaleMat (funWeight T false false) (funMatrix false false))
                   (scaleMat (funWeight T false true) (funMatrix false true)))
           (addMat (scaleMat (funWeight T true false) (funMatrix true false))
                   (scaleMat (funWeight T true true) (funMatrix true true))) = T := by
  rcases hT with ⟨_, _, _, _, hcol1, hcol2⟩
  ext <;> dsimp [addMat, scaleMat, funWeight, funMatrix]
  · calc (T.a * T.b * 1 + T.a * T.d * 1) + (T.c * T.b * 0 + T.c * T.d * 0)
      _ = T.a * (T.b + T.d) := by int_ring
      _ = T.a * 1 := by rw [hcol2]
      _ = T.a := by omega
  · calc (T.a * T.b * 1 + T.a * T.d * 0) + (T.c * T.b * 1 + T.c * T.d * 0)
      _ = (T.a + T.c) * T.b := by int_ring
      _ = 1 * T.b := by rw [hcol1]
      _ = T.b := by omega
  · calc (T.a * T.b * 0 + T.a * T.d * 0) + (T.c * T.b * 1 + T.c * T.d * 1)
      _ = T.c * (T.b + T.d) := by int_ring
      _ = T.c * 1 := by rw [hcol2]
      _ = T.c := by omega
  · calc (T.a * T.b * 0 + T.a * T.d * 1) + (T.c * T.b * 0 + T.c * T.d * 1)
      _ = (T.a + T.c) * T.d := by int_ring
      _ = 1 * T.d := by rw [hcol1]
      _ = T.d := by omega

theorem stochastic_updates_are_mixtures_of_functions {T : Mat2Q} (hT : IsKernel T) :
    (∀ f0 f1, 0 ≤ funWeight T f0 f1) ∧
    (funWeight T false false + funWeight T false true +
     funWeight T true false + funWeight T true true = 1) :=
  ⟨funWeight_nonneg hT, sum_funWeight hT⟩

def IsNonnegMat (M : Mat2Q) : Prop :=
  0 ≤ M.a ∧ 0 ≤ M.b ∧ 0 ≤ M.c ∧ 0 ≤ M.d

structure Instrument where
  stepFalse : Mat2Q
  stepTrue : Mat2Q
  nonnegFalse : IsNonnegMat stepFalse
  nonnegTrue : IsNonnegMat stepTrue
  total_kernel : IsKernel (addMat stepFalse stepTrue)

def Instrument.step (I : Instrument) (o : Bool) : Mat2Q :=
  if o then I.stepTrue else I.stepFalse

def Instrument.run (I : Instrument) : List Bool → Vec2Q → Vec2Q
  | [], p => p
  | o :: l, p => Instrument.run I l (mulVec (I.step o) p)

def Instrument.law (I : Instrument) (l : List Bool) (p : Vec2Q) : Int :=
  let q := Instrument.run I l p
  q.x + q.y

theorem Instrument_step_nonneg (I : Instrument) (o : Bool) :
    IsNonnegMat (I.step o) := by
  cases o
  · exact I.nonnegFalse
  · exact I.nonnegTrue

theorem mulVec_nonneg {M : Mat2Q} (hM : IsNonnegMat M) {p : Vec2Q}
    (hp : 0 ≤ p.x ∧ 0 ≤ p.y) :
    0 ≤ (mulVec M p).x ∧ 0 ≤ (mulVec M p).y := by
  rcases hM with ⟨ha, hb, hc, hd⟩
  rcases hp with ⟨hx, hy⟩
  dsimp [mulVec]
  constructor
  · have h1 := Int.mul_nonneg ha hx; have h2 := Int.mul_nonneg hb hy; omega
  · have h1 := Int.mul_nonneg hc hx; have h2 := Int.mul_nonneg hd hy; omega

theorem Instrument_run_nonneg (I : Instrument) (l : List Bool) (p : Vec2Q)
    (hp : 0 ≤ p.x ∧ 0 ≤ p.y) :
    0 ≤ (I.run l p).x ∧ 0 ≤ (I.run l p).y := by
  induction l generalizing p with
  | nil => exact hp
  | cons o l ih =>
    exact ih (mulVec (I.step o) p) (mulVec_nonneg (Instrument_step_nonneg I o) hp)

theorem Instrument_law_nonneg (I : Instrument) (l : List Bool) (p : Vec2Q)
    (hp : 0 ≤ p.x ∧ 0 ≤ p.y) :
    0 ≤ I.law l p := by
  rcases Instrument_run_nonneg I l p hp with ⟨hx, hy⟩
  dsimp [Instrument.law]
  omega

theorem Instrument_sum_step (I : Instrument) (p : Vec2Q) :
    I.law [false] p + I.law [true] p = p.x + p.y := by
  rcases I.total_kernel with ⟨_, _, _, _, hcol1, hcol2⟩
  dsimp [addMat] at hcol1 hcol2
  dsimp [Instrument.law, Instrument.run, Instrument.step, mulVec]
  calc (I.stepFalse.a * p.x + I.stepFalse.b * p.y + (I.stepFalse.c * p.x + I.stepFalse.d * p.y)) +
       (I.stepTrue.a * p.x + I.stepTrue.b * p.y + (I.stepTrue.c * p.x + I.stepTrue.d * p.y))
    _ = ((I.stepFalse.a + I.stepTrue.a) + (I.stepFalse.c + I.stepTrue.c)) * p.x +
        ((I.stepFalse.b + I.stepTrue.b) + (I.stepFalse.d + I.stepTrue.d)) * p.y := by int_ring
    _ = 1 * p.x + 1 * p.y := by rw [hcol1, hcol2]
    _ = p.x + p.y := by omega

theorem Instrument_run_append (I : Instrument) (l1 l2 : List Bool) (p : Vec2Q) :
    Instrument.run I (l1 ++ l2) p = Instrument.run I l2 (Instrument.run I l1 p) := by
  induction l1 generalizing p with
  | nil => rfl
  | cons o l1 ih => exact ih (mulVec (I.step o) p)

theorem signed_cancellation_fixture_rejected :
    IsKernel (addMat (scaleMat 2 idMat2Q) (scaleMat (-1) idMat2Q)) ∧
    ¬ IsNonnegMat (scaleMat (-1) idMat2Q) := by
  constructor
  · dsimp [IsKernel, IsStochastic, addMat, scaleMat, idMat2Q]; decide
  · dsimp [IsNonnegMat, scaleMat, idMat2Q]; decide

theorem classical_package_and_sharpness :
    IsKernel idMat2Q ∧
    funMatrix false true = idMat2Q ∧
    (∀ (I : Instrument) (l : List Bool) (p : Vec2Q),
      0 ≤ p.x ∧ 0 ≤ p.y → 0 ≤ I.law l p) ∧
    (∀ (I : Instrument) (p : Vec2Q),
      I.law [false] p + I.law [true] p = p.x + p.y) ∧
    ¬ IsNonnegMat (scaleMat (-1) idMat2Q) :=
  ⟨isKernel_one, funMatrix_id, Instrument_law_nonneg, Instrument_sum_step,
   signed_cancellation_fixture_rejected.2⟩

end WitnessedDifference.ClassicalPackage

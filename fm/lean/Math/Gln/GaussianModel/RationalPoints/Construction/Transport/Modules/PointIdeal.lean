import Gln.GaussianModel.RationalPoints.Construction.Transport.Modules.Sections

noncomputable section
namespace GaussianFoundations.Points.Construction
open Modules Filter LineBundle
variable {k : Type} [Field k] [Ground k]

namespace Modules

variable (k) in
abbrev two : LineBundle (M k) := ofMap fun p => p

theorem pencil_mem_two_sec (a) : (pen · a) ∈ (two k).sec := pencil_comp_mem _ a

theorem coord_mem_two (a) : (coord · a) ∈ (two k ^ 2).sec := by simpa using (IsForm.coord (X := M k) () a).mem_sec

theorem pencil_neg_eq : ∀ p : M k, pen (-p) = pen p | .zero | .some .. => rfl

theorem coord_neg' : ∀ p : M k, coord (-p) 3 = -coord p 3
  | .zero => neg_zero.symm
  | .some x y _ => show (curve k).negY x y = -y by simp [curve]

theorem pencil_zero_eq_one : ∀ {p : M k}, p ≠ 0 → pen p 0 = 1 | .zero, h => (h rfl).elim | .some .., _ => rfl

theorem pencil_zero_eq_one_of_coord_ne_zero {p : M k} (h : coord p 3 ≠ 0) : pen p 0 = 1 := pencil_zero_eq_one fun e => h (by subst e; rfl)

def half (i : Fin 4) : M k := ![0, .mk 0 0 (by simp), .mk 1 0 (by simp), .mk (-1) 0 (by ring)] i

theorem two_smul_half (i) : 2 • half (k := k) i = 0 := by
  classical
  rw [two_smul]; fin_cases i
  · exact add_zero 0
  all_goals exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by simp [curve])

def halves (i : Fin 4) : Tors k := ⟨half i, isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, two_pos, two_smul_half i⟩⟩

theorem pencil_halves (i) : pen (halves (k := k) i).1 = ![![0, 1, 1, 1] i, ![1, 0, 1, -1] i] := by fin_cases i <;> rfl
theorem coord_halves (i) : coord (halves (k := k) i).1 3 = 0 := by fin_cases i <;> rfl

variable [CharZero k]

theorem halves_injective : Function.Injective (halves (k := k)) := fun i j h => by
  have := congrArg (pen ·.1) h
  simp only [pencil_halves] at this
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at this

theorem exists_three {a b : k} (n : a ≠ 0 ∨ b ≠ 0) : ∃ T : Finset (Tors k), T.card = 3 ∧ ∀ z ∈ T, coord z.1 3 = 0 ∧ a * pen z.1 0 + b * pen z.1 1 ≠ 0 := by
  obtain ⟨j, h⟩ : ∃ j, ∀ i ≠ j, a * pen (halves (k := k) i).1 0 + b * pen (halves (k := k) i).1 1 ≠ 0 := by
    simp [pencil_halves, Fin.exists_fin_succ, Fin.forall_fin_succ]; grind
  exact ⟨(Finset.univ.erase j).map ⟨_, halves_injective⟩, by simp, Finset.forall_mem_map.2 fun i m => ⟨coord_halves i, h i (by simpa using m)⟩⟩

omit [CharZero k] in
theorem eventually_coord : ∀ᶠ z : Tors k in cofinite, coord z.1 3 ≠ 0 :=
  Subtype.val_injective.tendsto_cofinite.eventually <| (IsForm.coord (X := M k) () 3).eventually_ne_zero
    (p := .mk Ground.i (1 - Ground.i) (by linear_combination (1 - Ground.i) * Ground.i_sq (k := k))) fun (h : 1 - Ground.i = (0 : k)) =>
      Ground.two_ne (k := k) (by linear_combination Ground.i_sq (k := k) + (1 + Ground.i) * h)

omit [CharZero k] in
theorem eventually_pencil_sub_ne_zero (c : k) : ∀ᶠ z : Tors k in cofinite, pen z.1 1 - c * pen z.1 0 ≠ 0 :=
  Subtype.val_injective.tendsto_cofinite.eventually <|
    ((IsForm.pen (X := M k) () 1).sub ((IsForm.pen (X := M k) () 0).const_mul c)).eventually_ne_zero (p := 0) (show 1 - c * 0 ≠ 0 by simp)

section
open Polynomial
variable {A : Type} [Ring A] [Algebra k A]

def atScalar (c : k) : A[X] →+* A := eval₂RingHom' (.id A) (algebraMap k A c) fun a => (Algebra.commutes c a).symm

omit [Ground k] [CharZero k] in
@[simp] theorem atScalar_C (c : k) (a : A) : atScalar c (C a) = a := eval₂_C ..
omit [Ground k] [CharZero k] in
@[simp] theorem atScalar_X (c : k) : atScalar c (X : A[X]) = c • 1 := (eval₂_X ..).trans (Algebra.algebraMap_eq_smul_one c)

theorem eq_of_atScalar {P Q : A[X]} (h : ∀ z : Tors k, coord z.1 3 ≠ 0 → atScalar (pen z.1 1) P = atScalar (pen z.1 1) Q) : P = Q := by
  rw [← sub_eq_zero]; ext n
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun g => ?_
  let f : A[X] →ₗ[k] k[X] := lsum fun n => monomial n ∘ₗ g
  have c R : (f R).coeff n = g (R.coeff n) := by
    induction R using Polynomial.induction_on' with
    | add _ _ a b => simp [a, b]
    | monomial => simp [f, coeff_monomial, apply_ite g]
  have e x R : (f R).eval x = g (atScalar x R) := by
    induction R using Polynomial.induction_on' with
    | add _ _ a b => simp [a, b]
    | monomial m a => simp only [f, lsum_apply]; rw [sum_monomial_index _ _ (by simp)]; rw [← C_mul_X_pow_eq_monomial (a := a)]; simp [_root_.smul_pow, mul_comm]
  suffices f (P - Q) = 0 by rw [← c, this]; rfl
  by_contra ne
  obtain ⟨z, y, r⟩ := (eventually_coord.and ((finite_setOfPred_isRoot ne).eventually_all.2 fun c _ => eventually_pencil_sub_ne_zero c)).exists
  exact r (pen z.1 1) (show eval _ _ = 0 by rw [e, map_sub, h z y]; simp) (by simp [pencil_zero_eq_one_of_coord_ne_zero y])

end
end Modules

namespace Values
variable {L : Lin} [Ranked L] [Module k L.M] [Linear k L] {K : Class L} [K.HasScalars k] {ξ η ζ : LineBundle (M k)} {S : Values k L}
  {u v : Tors k → Module.End k L.M} {a : Module.End k L.M}

namespace OpSec

theorem add (h : S.OpSec K ξ u) (h' : S.OpSec K ξ v) : S.OpSec K ξ fun z => u z + v z :=
  ⟨fun z => add_mem (h.op z) (h'.op z), fun x => add_mem (h.mem x) (h'.mem x)⟩

theorem sub (h : S.OpSec K ξ u) (h' : S.OpSec K ξ v) : S.OpSec K ξ fun z => u z - v z :=
  ⟨fun z => sub_mem (h.op z) (h'.op z), fun x => sub_mem (h.mem x) (h'.mem x)⟩

theorem mul (h : S.OpSec K ξ u) (m : a ∈ ops k K) : S.OpSec K ξ fun z => u z * a := ⟨fun z => MulMemClass.mul_mem (h.op z) m, fun _ => h.mem _⟩

theorem smul {f} (h : S.OpSec K ξ u) (m : f ∈ η.sec) (e : ξ * η = ζ := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]) :
    S.OpSec K ζ fun z => f z • u z := ⟨fun z => Subalgebra.smul_mem _ (h.op z) _, fun x => e ▸ mul_mem (h.mem x) m⟩

theorem eq {T : Finset (Tors k)} (h : S.OpSec K ξ u) (h' : S.OpSec K ξ v) (p : 0 < ξ.deg) (l : ξ.deg ≤ T.card) (e : ∀ z ∈ T, u z = v z) (z) : u z = v z :=
  LinearMap.ext fun x => sub_eq_zero.1 (eq_zero ((h.sub h').mem x) p l (fun z m => by simp [e z m]) z)

end OpSec

variable [CharZero k] (h : S.ValuesInClass K) (d : ξ.deg = 1) {o : Tors k}

private theorem card_three [DecidableEq (Tors k)] (y : coord o.1 3 ≠ 0) : ({0, o, -o} : Finset (Tors k)).card = 3 := by
  have n : o ≠ 0 := by rintro rfl; exact y rfl
  refine Finset.card_eq_three.2 ⟨_, _, _, n.symm, by simpa using n, fun e => y ?_, rfl⟩
  exact CharZero.eq_neg_self_iff.1 ((congrArg (coord ·.1 3) e).trans (coord_neg' _))

include h d

private theorem decompose {n : ℕ} (m : S.OpSec K (ξ * two k ^ (n + 2)) u) : ∃ v w, S.OpSec K (ξ * two k ^ (n + 1)) v ∧
    S.OpSec K (ξ * two k ^ (n + 1)) w ∧ ∀ z : Tors k, u z = pen z.1 0 • v z + pen z.1 1 • w z := by
  classical
  obtain ⟨o, y⟩ := (eventually_coord (k := k)).exists
  have two' : ({o, -o} : Finset (Tors k)).card = 2 := by have := card_three y; grind
  obtain ⟨v, a, b⟩ := h.interpolate (ξ := ξ * two k ^ (n + 1)) (U := {o, -o}) (by simp [d]; omega) (by simp [d, two']; omega) m.op
  obtain ⟨T, s, c⟩ := (frequently_cofinite_iff_infinite.1 (eventually_pencil_sub_ne_zero (pen o.1 1)).frequently).exists_subset_card_eq (2 * n + 3)
  have r := m.sub (a.smul (pencil_mem_two_sec 0))
  obtain ⟨w, e, f⟩ := h.interpolate (ξ := ξ * two k ^ (n + 1)) (U := T) (by simp [d]; omega) (by simp [d]; omega)
    fun z => Subalgebra.smul_mem _ (r.op z) (pen z.1 1 - pen o.1 1 * pen z.1 0)⁻¹
  have a' := a.sub (e.smul (const_mem (pen o.1 1)) (mul_one _))
  have p z (i : z ∈ ({o, -o} : Finset (Tors k))) : pen z.1 0 = 1 ∧ pen z.1 1 = pen o.1 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at i; obtain rfl | rfl := i <;> simp [pencil_neg_eq, pencil_zero_eq_one_of_coord_ne_zero y]
  have j : Disjoint T {o, -o} := Finset.disjoint_left.2 fun z t i => s t (by simp [p z i])
  refine ⟨_, w, a', e, m.eq (T := T.disjUnion _ j) ((a'.smul (pencil_mem_two_sec 0)).add (e.smul (pencil_mem_two_sec 1))) (by simp [d]; omega)
    (by rw [Finset.card_disjUnion, c, two']; simp [d]; omega) fun z i => ?_⟩
  obtain i | i := Finset.mem_disjUnion.1 i
  · linear_combination (norm := module) -(eq_inv_smul_iff₀ (s i)).1 (f z i)
  · simp [p z i, b z i]

variable (one : S.OpSec K ξ fun _ => 1)
include one

omit h in
private theorem span_three (y : coord o.1 3 ≠ 0) (g : S.OpSec K (ξ * two k ^ 1) v) (i : a ∈ ops k K) (e : (v o - v (-o)) * a = 1)
    (m : S.OpSec K (ξ * two k ^ 1) u) : ∃ p ∈ ops k K, ∃ q ∈ ops k K, ∃ r ∈ ops k K, ∀ z : Tors k, u z = pen z.1 0 • p + pen z.1 1 • q + v z * r := by
  classical
  have r := MulMemClass.mul_mem i (sub_mem (m.op o) (m.op (-o)))
  replace e : (v o - v (-o)) * (a * (u o - u (-o))) = u o - u (-o) := by rw [← mul_assoc, e, one_mul]
  generalize a * (u o - u (-o)) = b at r e
  have w := m.sub (g.mul r)
  have p := sub_mem (w.op o) (Subalgebra.smul_mem _ (w.op 0) (pen o.1 1))
  refine ⟨_, p, _, w.op 0, b, r, m.eq (T := {0, o, -o}) ((((one.mul p).smul (pencil_mem_two_sec 0)).add ((one.mul (w.op 0)).smul (pencil_mem_two_sec 1))).add (g.mul r))
    (by simp [d]) (by simp [d, card_three y]) ?_⟩
  simp only [one_mul, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, NegMemClass.coe_neg, pencil_neg_eq, pencil_zero_eq_one_of_coord_ne_zero y]
  refine ⟨by simp [show pen (0 : M k) = ![0, 1] from rfl], by simp, ?_⟩
  rw [sub_mul] at e; linear_combination (norm := module) e

private theorem exists_slope : ∃ v, ∃ X ∈ ops k K, ∃ Y ∈ ops k K, S.OpSec K (ξ * two k ^ 1) v ∧
    (∀ z : Tors k, v z * (pen z.1 1 • 1 - pen z.1 0 • X) = coord z.1 3 • 1 - pen z.1 0 ^ 2 • Y) := by
  obtain ⟨u, v, a, b, e⟩ := decompose (n := 0) h d (one.smul (coord_mem_two 3) rfl)
  obtain ⟨o, y⟩ := (eventually_coord (k := k)).exists
  obtain ⟨i, m, j, -⟩ := exists_inverse (sub_mem (b.op o) (b.op (-o))) fun x q => by
    classical
    have f z := congr($(e z) x)
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, LinearMap.sub_apply, sub_eq_zero] at f q
    have v0 : v 0 x = 0 := by simpa [show pen (0 : M k) = ![0, 1] from rfl, show coord (0 : M k) 3 = 0 from rfl] using (f 0).symm
    have s := eq_zero (T := {0, o, -o}) (sub_mem (b.mem x) ((one.smul (pencil_mem_two_sec 0)).mem (v o x))) (by simp [d]) (by simp [d, card_three y])
      (by simp [v0, pencil_neg_eq, pencil_zero_eq_one_of_coord_ne_zero y, q, show pen (0 : M k) = ![0, 1] from rfl])
    simp only [Pi.sub_apply, sub_eq_zero, LinearMap.smul_apply, Module.End.one_apply] at s
    generalize v o x = w at s
    replace f (z : Tors k) : coord z.1 3 • x = pen z.1 0 • (u z x + pen z.1 1 • w) := by rw [f, s]; module
    obtain ⟨T, c, t⟩ := exists_three (a := (1 : k)) (b := 0) (by simp)
    have r : u o x + pen o.1 1 • w = 0 := eq_zero (T := T) (add_mem (a.mem x) ((one.smul (pencil_mem_two_sec 1)).mem w)) (by simp [d]) (by simp [d, c])
      (fun z i => (smul_eq_zero.1 ((f z).symm.trans (by simp [t z i]))).resolve_left (by simpa using (t z i).2)) o
    simpa [r, y] using f o
  obtain ⟨p, mp, q, mq, r, mr, s⟩ := span_three d one y b m j a
  refine ⟨_, -r, neg_mem mr, p - q * r, sub_mem mp (MulMemClass.mul_mem mq mr), b.add ((one.mul mq).smul (pencil_mem_two_sec 0)), fun z => ?_⟩
  rw [e, s]; simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, mul_neg]; module

open Polynomial in
private theorem equation {A B : Module.End k L.M} (m : A ∈ ops k K) (g : S.OpSec K (ξ * two k ^ 1) v)
    (e : ∀ z : Tors k, v z * (pen z.1 1 • 1 - pen z.1 0 • A) = coord z.1 3 • 1 - pen z.1 0 ^ 2 • B) : Commute A B ∧ B ^ 2 = A ^ 3 - A := by
  have inv (z : Tors k) (y : coord z.1 3 ≠ 0) : ∃ I, (pen z.1 1 • 1 - A) * I = 1 ∧ I * (pen z.1 1 • 1 - A) = 1 ∧
      v z = coord z.1 3 • I - B * I ∧ v (-z) = -coord z.1 3 • I - B * I := by
    have a := e z; have b := e (-z)
    simp only [NegMemClass.coe_neg, pencil_neg_eq, coord_neg', pencil_zero_eq_one_of_coord_ne_zero y, one_pow, one_smul] at a b
    obtain ⟨I, -, l, r⟩ := exists_inverse (sub_mem (Subalgebra.smul_mem _ (one_mem _) (pen z.1 1)) m) fun x q => by
      have a := congr($a x); have b := congr($b x)
      rw [Module.End.mul_apply, q] at a b
      simp only [map_zero, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at a b
      exact (smul_eq_zero.1 (show (2 * coord z.1 3) • x = 0 by linear_combination (norm := module) b - a)).resolve_left (by simpa)
    exact ⟨I, l, r, by simpa only [mul_assoc, l, mul_one, sub_mul _ B, smul_mul_assoc, one_mul] using congr($a * I),
      by simpa only [mul_assoc, l, mul_one, sub_mul _ B, smul_mul_assoc, one_mul] using congr($b * I)⟩
  have poly n : ∀ u, S.OpSec K (ξ * two k ^ (n + 1)) u → ∃ P Q, ∀ z : Tors k, coord z.1 3 ≠ 0 → u z = atScalar (pen z.1 1) P + v z * atScalar (pen z.1 1) Q := by
    induction n with intro u a
    | zero =>
      obtain ⟨o, y⟩ := (eventually_coord (k := k)).exists
      obtain ⟨I, -, r, b, c⟩ := inv o y
      obtain ⟨p, -, q, -, r, -, s⟩ := span_three d one y g (Subalgebra.smul_mem _ (sub_mem (Subalgebra.smul_mem _ (one_mem _) (pen o.1 1)) m) (2 * coord o.1 3)⁻¹)
        (by rw [show v o - v (-o) = (2 * coord o.1 3) • I by rw [b, c]; module, smul_mul_smul_comm, r, mul_inv_cancel₀ (by simpa), one_smul]) a
      exact ⟨C p + X * C q, C r, fun z y => by simp [s, pencil_zero_eq_one_of_coord_ne_zero y]⟩
    | succ n ih =>
      obtain ⟨u₁, u₂, a, b, s⟩ := decompose h d a
      obtain ⟨P, Q, a⟩ := ih _ a
      obtain ⟨P', Q', b⟩ := ih _ b
      exact ⟨P + X * P', Q + X * Q', fun z y => by simp [s, a z y, b z y, pencil_zero_eq_one_of_coord_ne_zero y, mul_add]; abel⟩
  obtain ⟨P, Q, s⟩ := poly 2 _ (g.smul (coord_mem_two 3))
  have parts (z : Tors k) (y : coord z.1 3 ≠ 0) : atScalar (pen z.1 1) (Q * (X - C A)) = atScalar (pen z.1 1) (C (A * B) - C B * X) ∧
      atScalar (pen z.1 1) (P * (X - C A)) = atScalar (pen z.1 1) (X ^ 3 - X - C (B ^ 2)) := by
    obtain ⟨I, l, r, b, c⟩ := inv z y
    have s₁ := s z y; have s₂ := s (-z) (by simpa [coord_neg'])
    simp only [NegMemClass.coe_neg, pencil_neg_eq, coord_neg', b, c, sub_mul, smul_mul_assoc, mul_assoc] at s₁ s₂
    have odd : I * atScalar (pen z.1 1) Q = -(B * I) := smul_right_injective _ (show 2 * coord z.1 3 ≠ 0 by simpa) (by linear_combination (norm := module) s₂ - s₁)
    have even : atScalar (pen z.1 1) P = (coord z.1 3 ^ 2 • 1 - B ^ 2) * I := by
      simp only [odd, mul_neg, sub_mul, smul_mul_assoc, one_mul, sq, mul_assoc] at s₁ ⊢; linear_combination (norm := module) -s₁
    replace odd := congr((pen z.1 1 • 1 - A) * $odd)
    rw [← mul_assoc, l, one_mul] at odd
    simp only [map_mul, map_sub, map_pow, atScalar_X, atScalar_C, odd, even, mul_assoc, neg_mul, r, coord_three_sq, pencil_zero_eq_one_of_coord_ne_zero y]
    simp [sub_mul, _root_.smul_pow, sub_smul]
  have c := congrArg (eval A) (eq_of_atScalar fun z y => (parts z y).1)
  have q := congrArg (eval A) (eq_of_atScalar fun z y => (parts z y).2)
  simp only [eval_mul_X_sub_C, eval_sub, eval_C, eval_mul_X, eval_X, eval_X_pow] at c q
  exact ⟨sub_eq_zero.1 c.symm, (sub_eq_zero.1 q.symm).symm⟩

omit h one in
private theorem avoids {A B : Module.End k L.M} (g : S.OpSec K (ξ * two k ^ 1) v) (c : Commute A B) (q : B ^ 2 = A ^ 3 - A)
    (e : ∀ z : Tors k, v z * (pen z.1 1 • 1 - pen z.1 0 • A) = coord z.1 3 • 1 - pen z.1 0 ^ 2 • B) (o : Tors k) (x)
    (n : (pen o.1 1 • 1 - pen o.1 0 • A : Module.End k L.M) x = 0) : x = 0 := by
  obtain r | r := eq_or_ne o.1 0
  · simpa [r, show pen (0 : M k) = ![0, 1] from rfl] using n
  replace n : A x = pen o.1 1 • x := .symm (by simpa [pencil_zero_eq_one r, sub_eq_zero] using n)
  have f {x} (n : A x = pen o.1 1 • x) (z : Tors k) : (-pen o.1 1 * pen z.1 0 + 1 * pen z.1 1) • v z x = coord z.1 3 • x - pen z.1 0 ^ 2 • B x :=
    Eq.trans (by simp [n]; module) congr($(e z) x)
  by_cases y : coord o.1 3 = 0
  · have key {x} (n : A x = pen o.1 1 • x) (b : B x = 0) : x = 0 := by
      obtain ⟨T, c, t⟩ := exists_three (a := -pen o.1 1) (b := 1) (by simp)
      obtain ⟨z, y⟩ := (eventually_coord (k := k)).exists
      have := eq_zero (T := T) (g.mem x) (by simp [d]) (by simp [d, c])
        (fun z i => (smul_eq_zero.1 ((f n z).trans (by simp [t z i, b]))).resolve_left (t z i).2) z
      simpa [this, b, y] using (f n z).symm
    have s := coord_three_sq o.1
    rw [y, pencil_zero_eq_one r] at s
    exact key n (key (congr($c.eq x).trans (by simp [n])) (congr($q x).trans (by simp [pow_succ, n]; linear_combination (norm := module) -s • x)))
  · have a := f n o; have b := f n (-o)
    simp only [NegMemClass.coe_neg, pencil_neg_eq, coord_neg', pencil_zero_eq_one r] at a b
    exact (smul_eq_zero.1 (show (2 * coord o.1 3) • x = 0 by linear_combination (norm := module) b - a)).resolve_left (by simpa)

omit one

variable (S K) in
structure Ideal (ζ : LineBundle (M k)) (c : Gauge k L) (X Y : Module.End k L.M) : Prop where
  op (z) : c z ∈ ops k K
  zero : c 0 = 1
  x : X ∈ ops k K
  y : Y ∈ ops k K
  commute : Commute X Y
  equation : Y ^ 2 = X ^ 3 - X
  mem (a : Fin 4 → L.M) : a 0 + X (a 1) + X (X (a 2)) + Y (a 3) = 0 → (fun z : Tors k => ∑ i, coord z.1 i • a i) ∈ (S.gauge c).sec ζ

theorem ValuesInClass.exists_ideal : ∃ c X Y, S.Ideal K (ξ * two k) c X Y := by
  classical
  obtain ⟨σ, m, z⟩ := h.interpolate (ξ := ξ) (U := {0}) (by simp [d]) (by simp [d]) fun _ => one_mem _
  replace z := z 0 (by simp)
  let s : Gauge k L := ⟨σ, fun z => ops_top (m.op z), fun o => (injective_iff_map_eq_zero _).2 fun x e => by
    simpa [z] using eq_zero (T := {o}) (m.mem x) (by simp [d]) (by simp [d]) (by simpa) 0⟩
  have one : (S.gauge s).OpSec K ξ fun _ => 1 := ⟨fun _ => one_mem _, fun x => mem_sec_gauge.2 (m.mem x)⟩
  replace h : (S.gauge s).ValuesInClass K := h.gauge m.op
  obtain ⟨v, X, x, Y, y, g, e⟩ := exists_slope h d one
  obtain ⟨c, q⟩ := equation h d one x g e
  choose I i l r using fun o : Tors k => exists_inverse (sub_mem (Subalgebra.smul_mem _ (one_mem _) _) (Subalgebra.smul_mem _ x _)) (avoids d g c q e o)
  refine ⟨s.mul ⟨I, fun z => ops_top (i z), fun z => LinearMap.injective_of_comp_eq_id _ _ (l z)⟩, X, Y,
    fun z => MulMemClass.mul_mem (m.op z) (i z), by simpa [s, z, show pen (0 : M k) = ![0, 1] from rfl] using r 0, x, y, c, q, fun a n => mem_sec_gauge.2 ?_⟩
  have t := mem_sec_gauge.1 (add_mem (g.mem (a 3)) (add_mem ((one.smul (pencil_mem_two_sec 0)).mem (a 1 + X (a 2))) ((one.smul (pencil_mem_two_sec 1)).mem (a 2))))
  rw [pow_one] at t; convert t using 2 with z
  have k₁ : Commute (pen z.1 1 • 1 - pen z.1 0 • X) (coord z.1 3 • 1 - pen z.1 0 ^ 2 • Y) :=
    .sub_left (.smul_left (.one_left _) _) (.smul_left (.sub_right (.smul_right (.one_right _) _) (c.smul_right _)) _)
  have k₂ : (pen z.1 1 • 1 - pen z.1 0 • X) * v z = coord z.1 3 • 1 - pen z.1 0 ^ 2 • Y := by
    rw [← mul_one (v z)]; nth_rw 2 [← l z]; rw [← mul_assoc (v z), e, ← mul_assoc, k₁.eq, mul_assoc, l, mul_one]
  refine congrArg (σ z) ((congrArg (I z) ?_).trans (LinearMap.congr_fun (r z) _))
  change _ = (_ : Module.End k L.M) (v z _ + _)
  rw [map_add, ← Module.End.mul_apply, k₂]
  simp [Fin.sum_univ_four, coord_eq_pencil_mul]
  linear_combination (norm := module) pen z.1 0 ^ 2 • n

end Values
end GaussianFoundations.Points.Construction

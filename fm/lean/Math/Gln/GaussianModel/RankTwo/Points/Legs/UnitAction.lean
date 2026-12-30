import Gln.GaussianModel.RankTwo.Points.Legs.Defs
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.Main

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Generic

@[simps] def Member.ofTurns (t : Fin 2 → LegTurn) : Member := ⟨1, fun j => .exp (0, t j)⟩

@[fun_prop] theorem Member.continuous_ofTurns : Continuous ofTurns := continuous_induced_rng.2 (by unfold ofTurns Function.comp; fun_prop)

namespace Members.Realises
variable {Ω : Lin} [Tensor Ω] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {S : Members Ω} {Y : Coordinate W} (R : S.Realises Y) {ι : Type} [Finite ι]
include R

theorem letter_eq_of_near {x y : Letter} (h : ∀ P, Near 0 (x.problem P) (y.problem P)) : S.letter x = S.letter y :=
  (R.atProblems (tendsto_id.mono_left (Ultrafilter.of_le (genericLimit 1)))).isometry.injective (by simp only [atProblems_letter, Rules.letter, Y.val_eq (h _)])

omit R in
theorem near_unit {u : Member} {k : Fin 2 → (Fin datum.d → ℤ) × Cls} (o : u.g = 1) (h : ∀ j, u.leg j = .unit (k j) ^ 2) (m : Member) (P) :
    Near 0 (Letter.problem P (none, m * u)) (Letter.problem P (none, m)) := by
  simp only [Letter.problem, Option.elim]
  refine Member.near_of_legs (by simp [o]) ?_ (k 0 + k 1) ?_ P
  · rw [Member.mul_scale, ← u.coe_leg, h, Leg.coe_pow, Leg.coe_unit, one_pow, mul_one]
  simp only [Member.mul_leg, h, Leg.unit_add, mul_pow]; rw [mul_mul_mul_comm, mul_comm]

omit R in
theorem near_unit_fixed {u : Member} {k : Fin 2 → (Fin datum.d → ℤ) × Cls} (o : u.g = 1) (h : ∀ j, u.leg j = .unit (k j) ^ 2) (g : Anchor) (m : Member) (P) :
    Near 0 (Letter.problem P (some ⟨u.g⁻¹ * g.g * (dil (u.leg 0 / u.leg 1))⁻¹, g.sheet - (u.leg 0 / u.leg 1).cls⟩, m * u)) (Letter.problem P (some g, m)) := by
  have e j (s w : Leg) : posn (s * (u.leg j * w)).log = posn (s * w).log := by
    simp only [h, Leg.log_mul, Leg.log_pow, map_add, map_nsmul, Leg.position_unit_log, nsmul_zero, zero_add]
  simp only [Letter.problem, Option.elim, problem_mul]
  simp only [problem_ofPoint, o, inv_one, one_mul, inv_mul_cancel_right, sub_add_cancel]
  exact Near.near_ofPoint_of_position_eq (e ..) (e ..)

theorem act_unit_letter {u : Member} {k : Fin 2 → (Fin datum.d → ℤ) × Cls} (o : u.g = 1) (h : ∀ j, u.leg j = .unit (k j) ^ 2) : ∀ x, S.act u (S.letter x) = S.letter x
  | (none, m) => .trans (by simp [letter]) (R.letter_eq_of_near (near_unit o h m))
  | (some g, m) => .trans (by simp only [letter, Option.elim, S.act_value]) (R.letter_eq_of_near (near_unit_fixed o h g m))

theorem act_unit (k : Fin 2 → (Fin datum.d → ℤ) × Cls) (X : Ω.Sub ι) : S.act ⟨1, fun j => .unit (k j) ^ 2⟩ X = X := by
  conv_rhs => rw [← S.act.one_apply X]
  refine R.ext_letter _ _ (fun _ h => by rw [R.act_base _ h, R.act_base _ h]) (fun x => ?_) X
  rw [S.act.one_apply, R.act_unit_letter (k := k) rfl fun _ => rfl]

theorem exists_ofTurns (t) : ∃ t' ∈ Set.univ.pi fun _ => Member.lowTurns, ∀ X : Ω.Sub ι, S.act (.ofTurns t) X = S.act (.ofTurns t') X := by
  choose t' l k e using fun j => Member.exists_lowTurn (t j)
  refine ⟨t', fun j _ => l j, fun X => ?_⟩
  conv_rhs => rw [← R.act_unit k X, ← S.act.mul_apply]
  exact congrArg (S.act · X) (Member.ext (by simp) (funext e))

end Members.Realises
end RankTwoForms

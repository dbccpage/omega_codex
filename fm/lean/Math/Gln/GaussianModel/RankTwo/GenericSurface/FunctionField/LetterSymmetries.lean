import Gln.GaussianModel.RankTwo.GenericSurface.CoordinateHypotheses
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.LegSymmetries

noncomputable section
namespace RankTwoForms.Generic
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Y : Rules W} {P : Problem} {f f' : Letter → Letter} {s w : Leg}

instance neBot_far : farLegs.NeBot := (GenericLegs.far_iff (f := atTop) (l := fun r : ℝ => (.exp (r, 0), 1))).2 (Real.tendsto_exp_atTop.atTop_div_const (Leg.pos 1)) |>.neBot

instance neBot_limit (B) : (genericLimit B).NeBot := ⟨fun e => by simpa only [genericLimit, eventually_bind, eventually_map, eventually_const] using eventually_false_iff_eq_bot.2 e⟩

def principalLimit (B : G) : Filter Problem := genericLimit B ⊓ 𝓟 {P | P.s.cls = P.w.cls}

theorem principalLimit_le {B} : principalLimit B ≤ genericLimit B := inf_le_left

theorem principalLimit_spec (B) : ∀ᶠ P in principalLimit B, P.α = 0 ∧ P.sheet = 0 ∧ P.s.cls = P.w.cls :=
  eventually_inf_principal.2 (((GenericLegs.limit_pos B).and (GenericLegs.limit_sheet B)).mono fun _ h e => ⟨h.1, h.2, e⟩)

instance (B) : (principalLimit B).NeBot := frequently_iff_neBot.1 fun h =>
  (((GenericLegs.far_iff (f := atTop) (l := fun r : ℝ => (.exp (r, 0), 1))).2 (Real.tendsto_exp_atTop.atTop_div_const (Leg.pos 1))).eventually
    (eventually_bind.1 h)).exists.elim fun _ h => (eventually_map.1 h).exists.elim fun _ h => h rfl

theorem least_le (o : P.α = 0) (x) : Y.least x ≤ Y.ex (x.problem P) :=
  ciInf_le (f := fun P : {P : Problem // P.α = 0} => Y.ex (x.problem P.1)) ⟨0, by simp [lowerBounds]; grind [Y.ex_nonneg]⟩ ⟨P, o⟩

theorem least_nonneg (x) : 0 ≤ Y.least x := Real.iInf_nonneg fun _ => Y.ex_nonneg _

def actOn (u : Member) (x : Letter) : Letter := (x.1.map fun a => ⟨u.g⁻¹ * a.g * (dil (u.leg 0 / u.leg 1))⁻¹, a.sheet - (u.leg 0 / u.leg 1).cls⟩, x.2 * u)

def mirrorOf (x : Letter) : Letter := (x.1.map .mirror, x.2.mirror)

theorem problem_actOn (u x) : (actOn u x).problem P = x.problem (u.problem P) := by
  obtain ⟨_ | g, m⟩ := x <;> simp [actOn, Letter.problem, problem_mul, problem_ofPoint u, mul_assoc]

theorem near_mirrorOf (o : P.α = 0) (x) : Near 0 ((mirrorOf x).problem (flip P)) (x.problem P) := by
  obtain ⟨_ | g, m⟩ := x
  · exact near_flip m o
  · have := near_flip m (P := .ofPoint g.g P.s P.w g.sheet) rfl
    rwa [flip_ofPoint] at this

@[simp] theorem problem_one : (1 : Member).problem P = P := by ext : 1 <;> simp

def Covers (f f' : Letter → Letter) : Prop :=
  ∀ P : Problem, P.α = 0 → ∃ Q : Problem, Q.α = 0 ∧ ∀ x, Near 0 ((f x).problem Q) ((f' x).problem P)

def IsSymmetry (f : Letter → Letter) : Prop := Covers id f ∧ Covers f id

theorem isSymmetry_act (u) : IsSymmetry (actOn u) :=
  ⟨fun P o => ⟨u.problem P, o, fun x => problem_actOn u x ▸ .refl⟩, fun P o => ⟨u⁻¹.problem P, o, fun x => by simpa [problem_actOn, ← problem_mul] using Near.refl⟩⟩

theorem exists_flip (o : P.α = 0) : ∃ Q : Problem, Q.α = 0 ∧ flip Q = P :=
  ⟨.on (-P.sheet) (P.B * fricke⁻¹) P.w P.s 0, rfl, by ext : 1 <;> simp [o]⟩

theorem isSymmetry_mirror : IsSymmetry mirrorOf :=
  ⟨fun _ o => (exists_flip o).imp fun _ ⟨o, e⟩ => ⟨o, fun x => e ▸ (near_mirrorOf o x).symm⟩, fun P o => ⟨flip P, rfl, near_mirrorOf o⟩⟩

theorem Covers.least_le (c : Covers f f') (x) : Y.least (f x) ≤ Y.least (f' x) :=
  have : Nonempty {P : Problem // P.α = 0} := ⟨⟨1, 1, 1, 0⟩, rfl⟩
  le_ciInf fun P => let ⟨_, o, n⟩ := c _ P.2; (Generic.least_le o _).trans_eq (Y.ex_eq (n x))

theorem IsSymmetry.least_eq (h : IsSymmetry f) (x) : Y.least (f x) = Y.least x := (h.2.least_le x).antisymm (h.1.least_le x)

theorem tendsto_far {T : Type*} {F : Filter T} {φ : Leg × Leg → T} (h : Tendsto (fun P : Problem => φ (P.s, P.w)) (genericLimit 1) F) : Tendsto φ farLegs F :=
  tendsto_iff_eventually.2 fun _ e => by simpa [genericLimit, -eventually_atTop] using h.eventually e

theorem near_swapOn (g) (m : Member) (e) : Near 0 (m.mirror.problem (.ofPoint (g * fricke) s w (-e))) (m.problem (.ofPoint g w s e)) :=
  near_mirrorOf (P := ⟨1, w, s, 0⟩) rfl (some ⟨g, e⟩, m)

theorem near_swap (g) (m : Member) : Near 0 (m.mirror.problem (.ofPoint (g * fricke) s w)) (m.problem (.ofPoint g w s)) := near_swapOn g m 0

theorem tendsto_ex (h : Y.HasLimits) (g) (m : Member) (e : Cls := 0) :
    Tendsto (fun l => Y.ex (m.problem (.ofPoint g l.1 l.2 e))) genericLegs (𝓝 (Y.least (some ⟨g, e⟩, m))) := by
  have (g : G) (m : Member) e : Tendsto (fun l => Y.ex (m.problem (.ofPoint g l.1 l.2 e))) farLegs _ := tendsto_far (h.ex 1 (some ⟨g, e⟩, m))
  refine (this g m e).sup (tendsto_map'_iff.2 ?_)
  rw [← isSymmetry_mirror.least_eq]
  exact (this _ _ _).congr' (.of_forall fun l => Y.ex_eq (near_swapOn g m e))

theorem near_letter (o : Option Anchor) (m u : Member) : Near (m * u⁻¹).move (Letter.problem P (o, m)) (Letter.problem P (o, u)) := by
  obtain ⟨v, rfl⟩ := mul_right_surjective u m
  have a := move_nonneg v.g
  have b (i) := norm_nonneg' (v.leg i)
  simp only [mul_inv_cancel_right, Letter.problem, problem_mul, Member.move]
  exact (Near.close (v := v.g) (P := Letter.problem P (o, u)) (a := v.leg 0) (b := v.leg 1) (by linarith [b 1]) (by linarith [b 0]) (by linarith [b 0, b 1])).symm

end RankTwoForms.Generic

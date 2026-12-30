import Gln.GaussianModel.RankTwo.GenericSurface.GenericValues
import Gln.GaussianModel.RankTwo.Planes.Basic
import Gln.GaussianModel.MaassForms.RichFields.Ultraproduct

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter

variable {s w : Leg} {g : G} {e : Cls}

namespace GenericLegs

theorem far_pos : ∀ᶠ l in farLegs, (0 : ℝ) < l.1 ∧ (0 : ℝ) < l.2 := .of_forall fun l => ⟨l.1.pos, l.2.pos⟩

theorem far_iff {T : Type*} {f : Filter T} {l : T → Leg × Leg} : Tendsto l f farLegs ↔ Tendsto (fun i => ((l i).1 : ℝ) / (l i).2) f atTop := tendsto_comap_iff

theorem far_scale (a b : Leg) : Tendsto (fun l => (a * l.1, b * l.2)) farLegs farLegs :=
  far_iff.2 (by simpa only [Leg.coe_mul, div_mul_div_comm, id] using (far_iff.1 tendsto_id).const_mul_atTop (div_pos a.pos b.pos))

theorem pos : ∀ᶠ l in genericLegs, (0 : ℝ) < l.1 ∧ (0 : ℝ) < l.2 := .of_forall fun l => ⟨l.1.pos, l.2.pos⟩

theorem swap : Tendsto Prod.swap genericLegs genericLegs := by
  simp [Tendsto, genericLegs, sup_comm]

theorem scale (a b : Leg) : Tendsto (fun l => (a * l.1, b * l.2)) genericLegs genericLegs :=
  (far_scale a b).sup_sup (tendsto_map'_iff.2 (tendsto_map.comp (far_scale b a)))

theorem eq_comap : genericLegs = comap (fun l => l.1.log.1 - l.2.log.1) (atTop ⊔ atBot) := by
  have : farLegs = comap (fun l => l.1.log.1 - l.2.log.1) atTop := by
    conv_rhs => rw [← Real.comap_exp_atTop, comap_comap]
    simp only [farLegs, Function.comp_def, Real.exp_sub]
  rw [genericLegs, comap_sup, map_swap_eq_comap_swap, this, ← comap_neg_atTop, comap_comap, comap_comap]
  simp [Function.comp_def]

theorem far_limit (B) : Tendsto (fun P : Problem => (P.s, P.w)) (genericLimit B) farLegs :=
  tendsto_iff_eventually.2 fun _ h => eventually_bind.2 (h.mono fun _ m => eventually_map.2 (.of_forall fun _ => m))

theorem limit_pos (B) : ∀ᶠ P in genericLimit B, P.α = 0 := eventually_bind.2 (.of_forall fun _ => .of_forall (f := atTop) fun _ => rfl)

theorem limit_sheet (B) : ∀ᶠ P in genericLimit B, P.sheet = 0 := eventually_bind.2 (.of_forall fun _ => .of_forall (f := atTop) fun _ => rfl)

end GenericLegs

namespace Generic
variable (m u : Member) {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W) {I : Type} {P : Problem}

theorem problem_mul (P) : (m * u).problem P = m.problem (u.problem P) := by simp [Member.problem, mul_assoc]

theorem problem_ofPoint : m.problem (.ofPoint g s w e) = .ofPoint (m.g * g * dil (m.leg 0 / m.leg 1)) (m.leg 0 * s) (m.leg 1 * w) (e + (m.leg 0 / m.leg 1).cls) := by
  rw [← Problem.scale_ofPoint, ← Problem.translate_ofPoint]; rfl

@[simps B s w α] def flip (P : Problem) : Problem := .on (-P.sheet) (P.B * fricke) P.w P.s 0

@[simp] theorem flip_sheet : (flip P).sheet = -P.sheet := rfl

theorem near_flip (o : P.α = 0) : Near 0 (m.mirror.problem (flip P)) (m.problem P) := by
  simpa [Member.problem, o, mul_assoc] using Near.mirrorOn (B := m.g * P.B) P.sheet

theorem flip_ofPoint : flip (.ofPoint g s w e) = .ofPoint (g * fricke) w s (-e) := by
  simp [flip, Problem.ofPoint, mul_assoc, dil_mul_fricke, ← dil_inv, add_comm]

instance hasLim_val (P : I → Problem) : HasLim fun i => Y.val (P i) := .of_on Y.countable fun _ => Y.on _
instance hasLim_member (P : I → Problem) (m : I → Member) : HasLim fun i => Y.member (P i) (m i) := hasLim_val Y _
instance hasLim_letter (P : I → Problem) (x : I → Letter) : HasLim fun i => Y.letter (P i) (x i) := hasLim_val Y _

end Generic
end RankTwoForms

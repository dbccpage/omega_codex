import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.Defs
import Gln.GaussianModel.RankTwo.Planes.Basic
import Gln.GaussianModel.RankTwo.Lattices.Adele

noncomputable section
namespace RankTwoForms.Rows
open GaussianFoundations Maass Lattices Planes Filter Topology Real
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι α : Type} {c : Rows ι} {a b u : Leg} {h : ℝ}

@[simp] theorem problem_inl (g : Anchor) (m) : c.problem (.inl g, m) = .on (g.sheet + (c.w / c.s).cls) (m.g * (g.g * dil (c.w / c.s))) (m.leg 0 * c.s) (m.leg 1 * c.w) 0 := rfl
@[simp] theorem problem_inr (i m) : c.problem (.inr i, m) = ⟨m.g * c.B i, m.leg 0 * c.s, m.leg 1 * c.w, 0⟩ := rfl
@[simp] theorem problem_α (x) : (c.problem x).α = 0 := by obtain ⟨_ | _, _⟩ := x <;> rfl

def array (c : Rows ι) (x : α → Entry ι) (a : α) : Problem := c.problem (x a)

theorem problem_scale (x) : problem ⟨c.B, u * c.s, u * c.w⟩ x = (c.problem x).scale u u := by
  obtain ⟨_ | _, _⟩ := x <;> simp [mul_left_comm u]

@[simps] def stretch (c : Rows ι) (a b : Leg) : Rows ι := ⟨fun i => c.B i * dil (b / a), a * c.s, b * c.w⟩

def on (c : Rows ι) (e : ι → Cls) (x : Entry ι) : Problem := x.2.problem (x.1.elim (fun a => .ofPoint a.g c.s c.w a.sheet) fun i => .on (e i) (c.B i) c.s c.w 0)

@[simp] theorem on_zero : c.on (fun _ => 0) = c.problem := rfl
@[simp] theorem on_α (e x) : (c.on e x).α = 0 := by obtain ⟨_ | _, _⟩ := x <;> rfl
@[simp] theorem on_s (e x) : (c.on e x).s = x.2.leg 0 * c.s := by obtain ⟨_ | _, _⟩ := x <;> rfl
@[simp] theorem on_w (e x) : (c.on e x).w = x.2.leg 1 * c.w := by obtain ⟨_ | _, _⟩ := x <;> rfl

theorem stretch_on (e x) : (c.on e x).stretch a b = (c.stretch a b).on (e · + (b / a).cls) x := by
  have (m : Member) (P : Problem) : (m.problem P).stretch a b = m.problem (P.stretch a b) := by ext : 1 <;> simp [mul_assoc, mul_left_comm]
  obtain ⟨_ | _, _⟩ := x
  exacts [(this ..).trans (congrArg _ Problem.stretch_ofPoint), this ..]

theorem frobenius_on (c : Rows ι) {V} (q : RayPrime) (i j : ℕ) (x : Entry ι) (k : 0 ≤ h) (first : i ≠ 0 → V ≤ power W q (h * (x.2.scale 0 * c.s)))
    (second : j ≠ 0 → V ≤ power W q (h * (x.2.scale 1 * c.w))) (e) : Congruent W V h (c.on e x) ((c.on e x).stretch (q.leg ^ i) (q.leg ^ j)) :=
  .stretch (on_α ..) q i j k (by rwa [on_s, Leg.coe_mul]) (by rwa [on_w, Leg.coe_mul])

theorem frobenius (c : Rows ι) {V} (q : RayPrime) [q.Principal] (i j : ℕ) (x : Entry ι) (k : 0 ≤ h) (first : i ≠ 0 → V ≤ power W q (h * (x.2.scale 0 * c.s)))
    (second : j ≠ 0 → V ≤ power W q (h * (x.2.scale 1 * c.w))) : Congruent W V h (c.problem x) ((c.stretch (q.leg ^ i) (q.leg ^ j)).problem x) := by
  simpa [↓stretch_on] using! c.frobenius_on q i j x k first second 0

theorem near_of_move (c : Rows ι) {B : ι → G} (k : 0 ≤ h) (n : ∀ i, move (B i * (c.B i)⁻¹) ≤ h) (x : Entry ι) :
    Near (size x.2.g ^ 2 * h) (c.problem x) (Rows.problem ⟨B, c.s, c.w⟩ x) := by
  obtain ⟨_ | i, m⟩ := x
  · exact Near.refl.mono (by positivity)
  · simpa [mul_assoc] using ((Near.of_move (P := ⟨c.B i, m.leg 0 * c.s, m.leg 1 * c.w, 0⟩) _).mono (n i)).translate m.g

theorem near_unit (c : Rows ι) (k) (x : Entry ι) : Near 0 (problem ⟨c.B, .unit k ^ 2 * c.s, c.w⟩ x) (c.problem x) := by
  obtain ⟨g | i, m⟩ := x
  · change Near 0 (((Problem.ofPoint g.g _ _ g.sheet).scale _ _).translate _) (((Problem.ofPoint g.g _ _ g.sheet).scale _ _).translate _)
    simp only [Problem.scale_ofPoint, Problem.translate_ofPoint]
    exact .near_ofPoint_of_position_eq (by simp [-posn_apply, sq]) rfl
  · simpa [mul_left_comm (m.leg 0)] using Near.unit_sq k

theorem near_leg (k : 0 < h) (x : Entry ι) : ∀ᶠ t in 𝓝 1, ∀ c : Rows ι, Near h (c.problem x) (problem ⟨c.B, t * c.s, c.w⟩ x) := by
  have small : ∀ᶠ t : Leg in 𝓝 1, ‖t‖ ≤ h := tendsto_norm_one.eventually_le_const k
  obtain ⟨g | i, m⟩ := x
  · filter_upwards [Leg.continuous_log.snd.snd.tendsto 1 ((isOpen_discrete {0}).mem_nhds rfl), small,
      (Continuous.tendsto' (f := fun t => move (m.g * g.g * dil t⁻¹ * (m.g * g.g)⁻¹)) 
      (continuous_move.comp (((continuous_dil.comp continuous_inv).const_mul _).mul_const _)) 1 0 (by simp [-mul_inv_rev])).eventually_le_const k]
      with t (z : t.cls = 0) a b c
    have := Near.close (P := c.problem (.inl g, m)) (b := 1) a (by simpa using k.le) b
    simpa [mul_assoc, mul_left_comm t, ← dil_mul, inv_mul_eq_div, div_mul_eq_div_div_swap, z] using this
  · filter_upwards [small] with t a c
    simpa [mul_left_comm t] using Near.of_scale (P := c.problem (.inr i, m)) (b := 1) a (by simpa using k.le)

end RankTwoForms.Rows

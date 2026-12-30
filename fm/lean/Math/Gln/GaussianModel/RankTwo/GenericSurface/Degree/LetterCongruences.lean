import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.FarLines
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.LegSymmetries

namespace RankTwoForms.Degree
open GaussianFoundations Maass Planes Lattices Filter Topology Real Finset
open scoped MatrixGroups Nat
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) (x : Letter) {B : G} {s w t : Leg} {δ : ℝ}

def entry : Entry Unit := (x.1.elim (.inr ()) .inl, x.2)

theorem problem_eq : x.problem ⟨B, s, w, 0⟩ = Rows.problem ⟨fun _ => B, s, w⟩ (entry x) := by obtain ⟨_ | _, _⟩ := x <;> rfl

theorem problem_scale : x.problem ⟨B, t * s, t * w, 0⟩ = (x.problem ⟨B, s, w, 0⟩).scale t t := by simp only [problem_eq, ← Rows.problem_scale]

theorem exists_size (B s) : ∃ l : ℝ, ∀ t : Leg, (x.problem ⟨B, s * t, t, 0⟩).Size (l * t) :=
  ((x.problem ⟨B, s, 1, 0⟩).exists_size (by simp [problem_eq])).imp fun l h t => by simpa [← problem_scale, mul_comm] using h.scale t

def Joins (V : L.Div) (R : ℕ) (γ γ' : IntMat) : Prop := 0 ≤ V ∧ ∀ (B) (s w : Leg), ∀ h ≥ (0 : ℝ), (w : ℝ) ≤ s → ⌊(s : ℝ) / w⌋₊ ≤ R →
  Exact W ((h * w) • V) h ⟨B * ofInt γ, s, w, 0⟩ ⟨B * ofInt γ', s, w, 0⟩

theorem joins_depths {D : Depths} {R} {γ γ' : IntMat} (d : D.Divides R (γ 1 1 * γ' 0 1 - γ 0 1 * γ' 1 1))
    (ev : γ ∈ IntMat.even ∨ γ' ∈ IntMat.even := by simp) : Joins W (depthDiv W D) R γ γ' :=
  ⟨depthDiv_nonneg d.nonneg, fun _ _ _ _ k l le => d.exact l le k ev⟩

theorem eventually_small {f : ℝ → ℝ} {c : ℝ} (l : f 0 < c := by simp [*]) (h : ContinuousAt f 0 := by fun_prop) : ∀ᶠ h in 𝓝[>] 0, f h ≤ c :=
  nhdsWithin_le_nhds (h.eventually_le_const l)

variable (o : 0 < δ)
include o

theorem near_basis : ∀ᶠ h in 𝓝[>] 0, ∀ B u s w, move u ≤ h → Near δ (x.problem ⟨B, s, w, 0⟩) (x.problem ⟨u * B, s, w, 0⟩) := by
  filter_upwards [show ∀ᶠ h in 𝓝[>] 0, size x.2.g ^ 2 * h ≤ δ from eventually_small] with h l B u s w m
  simp only [problem_eq]
  exact (Rows.near_of_move ⟨fun _ => B, s, w⟩ ((move_nonneg u).trans m) (by simpa) _).mono l

theorem near_leg : ∀ᶠ h in 𝓝[>] 0, ∀ (B) (s w t : Leg) (k), ‖t‖ ≤ h → Near δ (x.problem ⟨B, s, w, 0⟩) (x.problem ⟨B, .unit k ^ 2 * (t * s), w, 0⟩) := by
  filter_upwards [nhdsWithin_le_nhds (eventually_closedBall_subset (Rows.near_leg o (entry x)))] with h l B s w t k m
  simp only [problem_eq]
  exact add_zero δ ▸ (l (mem_closedBall_one_iff.2 m) ⟨fun _ => B, s, w⟩).trans (Rows.near_unit _ k _).symm

theorem congruent_legs : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (B) (s w : Leg) (p : RayPrime), (w : ℝ) ≤ s →
    Congruent W (power W p (h * w)) δ (x.problem ⟨B, s, w, 0⟩) (x.problem ⟨B, p.leg * s, p.leg * w, 0⟩) := by
  filter_upwards [eventually_all.2 fun i => Ioc_mem_nhdsGT (mul_pos o (x.2.pos i))] with h k B s w p l
  have le i : power W p (h * w) ≤ power W p (δ * (x.2.scale i * w)) := by grw [(k i).2, mul_assoc]
  simpa [problem_eq, Rows.stretch, ↓Rows.stretch_on] using! Rows.frobenius_on ⟨fun _ => B, s, w⟩ p 1 1 (entry x) o.le
    (fun _ => (le 0).trans (power_mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (x.2.pos 0).le) o.le))) (fun _ => le 1) 0

theorem congruent_scale : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (B) (r w w' : Leg) (p : RayPrime), (1 : ℝ) ≤ r → dist p.frob (posn (w' / w).log) ≤ h →
    Congruent W (power W p (h * w)) δ (x.problem ⟨B, r * w, w, 0⟩) (x.problem ⟨B, r * w', w', 0⟩) := by
  filter_upwards [congruent_legs W x (half_pos o), Ioc_mem_nhdsGT (half_pos o), Ioo_mem_nhdsGT (inv_pos.2 four_pos)] with h H k one B r w w' p l near
  rw [← add_halves δ]
  refine (H B (r * w) w p (Leg.le_mul_left l)).trans (.near ?_)
  simpa [← problem_scale, mul_left_comm _ r] using (Near.scale_of_dist (P := x.problem ⟨B, r * w, w, 0⟩) near one.2).mono k.2

theorem congruent_node : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ r in atTop.comap Leg.toReal, ∀ᶠ p : RayPrime in cofinite, ∀ ⦃A A' j⦄, (∀ (B) (s w : Leg), ∀ h ≥ (0 : ℝ), (w : ℝ) ≤ s →
    ⌊(s : ℝ) / w⌋₊ < p → Congruent W (power W p (h * w)) (h + h) ⟨B * A, s, w, 0⟩ ⟨B * A', .unit j * p.leg * s, w, 0⟩) →
    ∀ (B) (w : Leg), Congruent W (power W p (h * w)) δ (x.problem ⟨B * A, r * w, w, 0⟩) (x.problem ⟨B * A', .unit j * p.leg * (r * w), w, 0⟩) := by
  filter_upwards [Ioc_mem_nhdsGT (mul_pos (half_pos o) (x.2.pos 1))] with h k
  filter_upwards [(tendsto_comap.const_mul_atTop (x.2.pos 0)).eventually_ge_atTop (x.2.scale 1)] with r far
  filter_upwards [RayPrime.tendsto_val.eventually_gt_atTop ⌊x.2.scale 0 * r / x.2.scale 1⌋₊] with p big A A' j H B w
  have l : ((x.2.leg 1 * w : Leg) : ℝ) ≤ (x.2.leg 0 * (r * w) : Leg) := by simpa only [Leg.coe_mul, mul_assoc] using! mul_le_mul_of_nonneg_right far w.pos.le
  refine .of_le (V := power W p (δ / 2 * (x.2.leg 1 * w : Leg))) ?_ (power_mono (by grw [k.2, Leg.coe_mul, mul_assoc, Member.coe_leg]))
  obtain ⟨_ | g, m⟩ := x
  · simpa only [add_halves, mul_assoc m.g, mul_left_comm _ (m.leg 0)] using! H (m.g * B) _ _ _ (half_pos o).le l
      (by simpa only [Leg.coe_mul, ← mul_assoc, mul_div_mul_right _ _ w.pos.ne'] using! big)
  simp only [Letter.problem, Option.elim, Generic.problem_ofPoint]
  exact (((Congruent.first W _ p (half_pos o).le _).congr .refl (.near_ofPoint_of_position_eq (by simp [-posn_apply, add_left_comm]) rfl)).mono (half_le_self o.le)).of_le
    (power_mono (mul_le_mul_of_nonneg_left l (half_pos o).le))

theorem congruent_directions : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ r in atTop.comap Leg.toReal, ∀ᶠ R : ℕ in atTop, ∀ (B) (w : Leg) (θ : ℝ) (γ γ' V), θ ≤ h * w → Joins W V R γ γ' →
    Congruent W (θ • V) δ (x.problem ⟨B * ofInt γ, r * w, w, 0⟩) (x.problem ⟨B * ofInt γ', r * w, w, 0⟩) := by
  filter_upwards [Ioc_mem_nhdsGT (mul_pos o (x.2.pos 1))] with h k
  filter_upwards [(tendsto_comap.const_mul_atTop (x.2.pos 0)).eventually_ge_atTop (x.2.scale 1)] with r far
  filter_upwards [eventually_ge_atTop ⌊x.2.scale 0 * r / x.2.scale 1⌋₊] with R big B w θ γ γ' V l H
  obtain ⟨_ | g, m⟩ := x; swap
  · exact Planes.Congruent.refl.mono o.le
  simp only [Letter.problem, Member.problem, Option.elim, ← mul_assoc]
  refine (H.2 _ _ _ δ o.le ?_ ?_).congruent.of_le (smul_le_smul_of_nonneg_right ?_ H.1) <;> simp only [Leg.coe_mul]
  exacts [mul_le_mul_of_nonneg_right far w.pos.le, by rwa [mul_div_mul_right _ _ w.pos.ne'], by grw [l, ← mul_assoc, k.2, m.coe_leg]]

end RankTwoForms.Degree

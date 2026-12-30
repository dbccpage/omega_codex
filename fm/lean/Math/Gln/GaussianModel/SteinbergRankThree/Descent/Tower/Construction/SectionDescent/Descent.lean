import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Jets
import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Parameters
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.Main
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Main
import Gln.GaussianModel.RankTwo.Multipliers.Jets.FatPointExistence
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Generic.Main
import Gln.GaussianModel.RankTwo.TameSystems.Norm.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.FatPointExistence
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.JetTails.Main

noncomputable section
namespace RankTwoForms.Label
open GaussianFoundations GaussianFoundations.Galois Maass Surf Filter Topology Varieties

variable {K : Ground} {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ}

variable (O) in
def HasJets₃ (E : Multiset Member) : Prop := ∃ C : ℕ, ∀ᶠ z : ℕ in atTop, ∀ (p : 0 < (z : ℝ)⁻¹) {N : Ground} (f : K.Hom N) {u} (t : ℕ),
  Tendsto u (hyperfilter ℕ) atTop → z ^ C ≤ t → ∃ F, (N.scaled u).Box F (fun _ => t) ∧ ∀ᶠ X : (N.scaled u).Pad in (N.scaled u).late .univ,
    ∃ T : MovingFatPoint (O.map f) ⟨E, _, p⟩ u, (∀ m, T.Line ((O.map f).power E u ^ m * (X.sys * F))) ∧ ∀ i, (N.scaled u).deg (T.jets (X.sys * F)) i ≤ 3 * t

variable (O) in
theorem eventually_hasJets₃ : ∀ᶠ E in atTop, HasJets₃ O E := by
  obtain ⟨B, small⟩ := O.eventually_small.exists
  filter_upwards [O.eventually_hasTails one_pos, eventually_ge_atTop B.members] with E ⟨C, h⟩ le
  have lim := (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  use C * 2
  filter_upwards [lim.eventually h, lim.eventually (Ioc_mem_nhdsGT B.pos)] with z h r p N e u t top large
  choose f box using fun k => exists_box (N.scaled u) (a := Pi.single k 1) fun _ => by rw [Pi.single_apply]; positivity
  have b : (N.scaled u).Box (f 0 ^ t * f 1 ^ t) fun _ => t := by
    convert (Stable.box_pow (box 0) t).mul (Stable.box_pow (box 1) t) with i
    fin_cases i <;> simp
  refine ⟨_, b, (eventually_width_le_of_mem _ one_half_pos).mono fun X w => ?_⟩
  obtain ⟨s, c, lines, tails⟩ := h p e u f _ _ box X.box fun k => by linarith [w k (by simp)]
  have := c.to_subtype
  obtain ⟨T, serves⟩ := ((small.mono (B' := ⟨E, _, p⟩) ⟨le, r.2⟩).map e).exists_movingFatPoint_line_serves (P := fun _ => 1)
    (X := Sum.elim (fun x : s => x.1) fun m : ℕ => (O.map e).power E u ^ m * (X.sys * (f 0 ^ t * f 1 ^ t))) top
    (Sum.forall.2 ⟨fun x => lines _ x.2, fun m => (((O.map e).line_power top E).pow m).mul (X.box.mul b).line⟩) (fun _ => .one) fun _ => ⟨1, by simp⟩
  have line : T.Line (X.sys * (f 0 ^ t * f 1 ^ t)) := by simpa using (serves (.inr 0)).1
  refine ⟨T, fun m => (serves (.inr m)).1, fun i => ?_⟩
  have k := tails T (fun x m => (serves (.inl ⟨x, m⟩)).1) (fun _ => t) t i (mod_cast (Nat.one_le_pow _ _ (by simpa using p)).trans large) fun _ => le_rfl
  dsimp only [Function.comp_apply] at k
  grw [inv_inv, Real.le_sqrt_of_sq_le (x := z ^ C) (y := t) (by rw [← pow_mul]; exact_mod_cast large), Real.mul_self_sqrt t.cast_nonneg] at k
  linarith [line.rational_jets.deg_le_upper (u := t + 1 * t) i (by positivity)]

end RankTwoForms.Label

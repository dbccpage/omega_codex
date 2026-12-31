import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.CoordinateCount
import Gln.GaussianModel.RankTwo.BaseField.Codes

noncomputable section
namespace RankTwoForms.Planes.AtPoint
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Maass Lattices Filter Topology Real MeasureTheory
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Coordinate W) {Θ : Integers.Theta L}

theorem smul_div_eq (p : RayPrime) (θ : ℝ) : (θ * log p) • W.primes.div p = power W p (classDeg * θ) := by
  rw [power_eq, mul_assoc, mul_div_cancel_left₀ _ (mod_cast classDeg_pos.ne')]

theorem exists_prob {P : Problem} (o : P.α = 0) : ∃ g s t, Near 0 P (prob g s t) :=
  ⟨_, _, _, (Problem.ofPoint_self o).subst (motive := (Near 0 · _)) (near_ofPoint ⟨_, _⟩ rfl (add_sub_cancel ..).symm)⟩

variable [HasCopies L] [Sheaves L] [Places L] (O : Θ.Over) (same : ∀ p, Θ.primes.div p = W.primes.div p)
include O same

theorem mem_prob (g s t) : Θ.field (Y.val (prob g s t)) ∧ ∀ u, Θ.tr u (Y.val (prob g s t)) = Y.val (prob g (s + u) t) := by
  refine O.mem_of_code (A := fun s => Y.val (prob g s t)) (H := Y.C * 2 * (1 + exp t.1) * log (size g.flat)) (uniformContinuous_val Y fun h k => ⟨min h 4⁻¹, by positivity, fun s s' l => ?_⟩)
    (fun s => ⟨Y.bdl _, (Y.ht_le (size_prob g s t)).trans_eq (by ring)⟩) (fun ε e => ?_) s
  · obtain ⟨u, e, n⟩ := exists_leg (s' - s)
    rw [dist_eq_norm', lt_min_iff] at l
    replace n := (n l.2).trans_lt l.1
    simpa only [e, sub_add_cancel, add_zero] using (Near.of_scale n.le n.le).trans (scale_prob g u s t)
  obtain ⟨h, k, l⟩ := exists_pos_mul_lt (pow_pos e 2) (4 * Y.C)
  have o : 0 < h * min 1 (exp t.1) := by positivity
  have deg : (0 : ℝ) < classDeg := mod_cast classDeg_pos
  refine ⟨_, div_pos o deg, (eventually_defect' Y g o (mul_pos Y.C_pos k) t).mono fun p d s => abs_le_of_sq_le_sq' ?_ e.le |>.2⟩
  have m := modulus_power (W := W) (p := p) (mul_pos (exp_pos s.1) o)
  have c : Congruent W (power W p (exp s.1 * (h * min 1 (exp t.1)))) h (prob g s t) (prob g (s + p.frob) t) := by
    rw [add_comm]
    refine ((Congruent.both_on W _ p k.le _).congr .refl (scale_prob g p.leg s t).symm).of_le ?_
    simp [prob, mul_left_comm _ h, mul_min_of_nonneg _ _ (exp_nonneg s.1), exp_add]
  rw [same, smul_div_eq, ← mul_assoc, mul_div_cancel₀ _ deg.ne', mul_comm _ (exp s.1)]
  linarith [Y.dist_congruent m c, Y.local_le m c, ex_prob Y g s t, ex_prob Y g (s + p.frob) t, d s]

theorem mem_val {P : Problem} (o : P.α = 0) : Θ.field (Y.val P) ∧ ∀ u : Leg, Θ.tr (posn u.log) (Y.val P) = Y.val (P.scale u u) := by
  obtain ⟨g, s, t, n⟩ := exists_prob o
  refine Y.val_eq n ▸ (mem_prob Y O same g s t).imp_right fun h u => ?_
  rw [h, Y.val_eq (n.scale u), Y.val_eq (scale_prob ..), add_comm]

end RankTwoForms.Planes.AtPoint

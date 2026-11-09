/-! Finite/integer model of recovery, locality error and conditioning.
    Analytic Lieb-Robinson hypotheses and physical trace-norm estimates are
    written proofs/imports, not conclusions of this core-only module.
    Zero Classical.choice. -/
namespace WitnessedDifference.LocalObservationCompletion

theorem decoder_iff {E R : Type} (obs : E → R) (equiv : E → E → Prop)
    (sec : R → E) (hsec : ∀ e, obs (sec (obs e)) = obs e)
    (symmetric : ∀ e f, equiv e f → equiv f e)
    (transitive : ∀ e f g, equiv e f → equiv f g → equiv e g) :
    (∃ decode : R → E, ∀ e, equiv e (decode (obs e))) ↔
      ∀ e f, obs e = obs f → equiv e f := by
  constructor
  · rintro ⟨decode, h⟩ e f he
    have h1 : equiv e (decode (obs e)) := h e
    have h2 : equiv (decode (obs f)) f := symmetric f (decode (obs f)) (h f)
    rw [he] at h1
    exact transitive e (decode (obs f)) f h1 h2
  · intro h
    refine ⟨sec, ?_⟩
    intro e
    exact h e (sec (obs e)) (hsec e).symm

def repairClass (x y : Bool × Bool × Bool) : Prop :=
  x.2.2 = y.2.2 ∧ Bool.xor x.1 x.2.1 = Bool.xor y.1 y.2.1

def completeObserver (x : Bool × Bool × Bool) : Bool × Bool :=
  (Bool.xor x.1 x.2.1, x.2.2)

def binaryDecoder (r : Bool × Bool) : Bool × Bool × Bool := (false, r.1, r.2)

theorem concrete_binary_decoder (x y z : Bool) :
    repairClass (x, y, z) (binaryDecoder (completeObserver (x, y, z))) := by
  unfold repairClass binaryDecoder completeObserver
  cases x <;> cases y <;> cases z <;> decide

theorem blind_observer_collision :
    ¬ repairClass (false, false, false) (false, false, true) := by
  unfold repairClass
  decide

def iabs (a : Int) : Int := if a < 0 then -a else a

theorem abs_le_iff (a b : Int) : iabs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  unfold iabs
  split
  · constructor
    · intro h
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      omega
  · constructor
    · intro h
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      omega

theorem abs_triangle (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by
  unfold iabs
  split <;> split <;> split <;> omega

theorem local_readout_bound (read near tail normState beta : Int)
    (split : read = near + tail) (equalJointMarginal : near = 0)
    (traceBound : iabs tail ≤ normState * beta)
    (stateBound : normState ≤ 2) (tailBound : 0 ≤ beta) : iabs read ≤ 2 * beta := by
  have h1 : normState * beta ≤ 2 * beta := Int.mul_le_mul_of_nonneg_right stateBound tailBound
  have he : read = tail := by omega
  rw [he]
  omega

theorem conditioning_bound (delta alpha kappa eta beta : Int)
    (decoding : delta ≤ 2 * alpha + kappa * eta) (locality : eta ≤ 2 * beta)
    (hk : 0 ≤ kappa) : delta ≤ 2 * alpha + 2 * kappa * beta := by
  have hm : kappa * eta ≤ kappa * (2 * beta) := Int.mul_le_mul_of_nonneg_left locality hk
  have hcomm : kappa * (2 * beta) = 2 * kappa * beta := by
    rw [← Int.mul_assoc, Int.mul_comm kappa 2, Int.mul_assoc]
  omega

theorem common_report_error (u v report delta : Int)
    (separation : delta ≤ iabs (u - v))
    (hu : 2 * iabs (u - report) < delta)
    (hv : 2 * iabs (v - report) < delta) : False := by
  unfold iabs at separation hu hv
  split at separation <;> split at hu <;> split at hv <;> omega

theorem triangle_circulation_invariant (a b c x y z : Int) :
    (a - (y - x)) + (b - (z - y)) + (c - (x - z)) = a + b + c := by
  omega

theorem corrected_triangle_gradient :
    ((0 : Int) - 1, (1 : Int) - 0, (0 : Int) - 0) = (-1, 1, 0) := rfl

theorem actual_exchange_product : (1 : Int) * (-1) * 1 * 1 * (-1) * (-1) = -1 := by decide

theorem six_negative_hops_do_not_exchange : (-1 : Int) ^ 6 = 1 := by decide

end WitnessedDifference.LocalObservationCompletion

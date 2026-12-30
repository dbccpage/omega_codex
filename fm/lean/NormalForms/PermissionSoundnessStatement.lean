import Init
import RuntimeSecurityAndMotionLaws

/-!
# PermissionSoundnessStatement — a statement for `obl.efnf.permission_soundness_precondition`

The contract `nf.security.efnf` declares the obligation
`efnf.permission_soundness_precondition` with only a note: "Independent
verification that pi_U correctly implements declared authorization policy".
This module supplies the statement, using the fields the contract already
declares: `permission_soundness_witness.protected_fields_redacted`,
`permission_soundness_witness.allowed_fields_retained`, and
`policy_evaluation_rule: evaluated_at_decision_time`.

`PermissionSound policy d pi` says that, under the policy in force at the
authorization decision time `d`, at every data time `t`:

* `Redacts`: two states that agree on every allowed key have the same view,
  so the view carries nothing about a protected key;
* `Retains`: two states with the same view agree on every allowed key, so
  no allowed key is lost.

It is a precondition on one adapter `pi`, not a law of all adapters: the
identity adapter refutes the general form. The atlas row therefore stays
OPEN, and an instance is discharged by checking its own adapter. The masked
view `maskView` of `RuntimeSecurityAndMotionLaws` is one such instance.

`RuntimeSecurityAndMotionLaws.SoundProjection` is a different condition: it
is the commutation square. The last section shows that neither one gives
the other.

AuthorityEffect: None. `certified_implies_authorized: false`.
-/

namespace NormalForms
namespace PermissionSoundnessStatement

open RuntimeSecurityAndMotionLaws

variable {Key Val View : Type}

/-- The view depends only on keys the policy allows at decision time `d`. -/
def Redacts (policy : Nat → Key → Bool) (d : Nat)
    (pi : Nat → (Key → Val) → View) : Prop :=
  ∀ (t : Nat) (s1 s2 : Key → Val),
    (∀ k, policy d k = true → s1 k = s2 k) → pi t s1 = pi t s2

/-- The view determines every key the policy allows at decision time `d`. -/
def Retains (policy : Nat → Key → Bool) (d : Nat)
    (pi : Nat → (Key → Val) → View) : Prop :=
  ∀ (t : Nat) (s1 s2 : Key → Val),
    pi t s1 = pi t s2 → ∀ k, policy d k = true → s1 k = s2 k

/-- The statement of `obl.efnf.permission_soundness_precondition`. -/
def PermissionSound (policy : Nat → Key → Bool) (d : Nat)
    (pi : Nat → (Key → Val) → View) : Prop :=
  Redacts policy d pi ∧ Retains policy d pi

/-! ## An instance: the masked view -/

/-- Masking with the policy in force at decision time is permission-sound. -/
theorem masked_view_permission_sound (policy : Nat → Key → Bool) (d : Nat) :
    PermissionSound policy d
      (fun _ => maskView (Val := Val) (policy d)) := by
  constructor
  · intro _ s1 s2 h
    funext k
    cases hk : policy d k with
    | true => simp [maskView, hk, h k hk]
    | false => simp [maskView, hk]
  · intro _ s1 s2 h k hk
    have hv := congrFun h k
    simpa [maskView, hk] using hv

/-! ## Refused adapters

Two keys: `true` is allowed and `false` is protected. -/

/-- Only the key `true` is allowed, at every decision time. -/
def publicOnly : Nat → Bool → Bool := fun _ k => k

/-- The identity adapter exposes the protected key. -/
theorem identity_view_not_redacting :
    ¬ Redacts publicOnly 0 (fun _ (s : Bool → Bool) => s) := by
  intro h
  have he := h 0 (fun _ => true) (fun k => k) (by intro k hk; exact hk.symm)
  exact absurd (congrFun he false) (by decide)

/-- The constant adapter redacts everything and loses the allowed key, so
redaction does not give retention. -/
theorem constant_view_redacts_not_retains :
    Redacts publicOnly 0 (fun _ (_ : Bool → Bool) => ()) ∧
      ¬ Retains publicOnly 0 (fun _ (_ : Bool → Bool) => ()) := by
  constructor
  · intro _ _ _ _
    rfl
  · intro h
    exact absurd (h 0 (fun _ => true) (fun _ => false) rfl true rfl) (by decide)

/-- The protected key is allowed at time `0` and revoked afterwards. -/
def revoked : Nat → Bool → Bool := fun t k => k || t == 0

/-- Masking with the policy of the data time instead of the decision time
exposes a key that was revoked before the decision. -/
theorem data_time_policy_not_redacting :
    ¬ Redacts revoked 1 (fun t => maskView (Val := Bool) (revoked t)) := by
  intro h
  have he := h 0 (fun _ => true) (fun k => k)
    (by intro k hk; cases k <;> simp_all [revoked])
  exact absurd (congrFun he false) (by decide)

/-! ## Commutation and permission soundness are independent -/

/-- The identity projection with the same step on both sides. -/
def identityProjection (step : (Bool → Bool) → Bool → Bool) :
    TypedProjection (Bool → Bool) (Bool → Bool) where
  pi := fun _ s => s
  step := step
  projStep := step

/-- The commutation square holds for the identity projection, which is not
permission-sound. This is the contract's first non-claim. -/
theorem commutation_without_permission_soundness
    (step : (Bool → Bool) → Bool → Bool) :
    SoundProjection (identityProjection step) ∧
      ¬ PermissionSound publicOnly 0 (identityProjection step).pi :=
  ⟨fun _ _ => rfl, fun h => identity_view_not_redacting h.1⟩

/-- A step that copies the protected key into the allowed key. -/
def leakStep : (Bool → Bool) → Bool → Bool := fun s _ => s false

/-- The masked view is permission-sound, and no projected step makes the
square commute with `leakStep`. -/
theorem permission_soundness_without_commutation :
    PermissionSound publicOnly 0
        (fun _ => maskView (Val := Bool) (publicOnly 0)) ∧
      ∀ projStep : (Bool → Option Bool) → Bool → Option Bool,
        ¬ SoundProjection
          { pi := fun _ => maskView (publicOnly 0), step := leakStep,
            projStep := projStep } := by
  refine ⟨masked_view_permission_sound publicOnly 0, ?_⟩
  intro projStep h
  have h1 := h 0 (fun _ => true)
  have h2 := h 0 (fun k => k)
  have hsame : maskView (publicOnly 0) (fun _ : Bool => true) =
      maskView (publicOnly 0) (fun k : Bool => k) :=
    (masked_view_permission_sound publicOnly 0).1 0 _ _
      (by intro k hk; exact hk.symm)
  have hbad : maskView (publicOnly 0) (leakStep (fun _ => true)) =
      maskView (publicOnly 0) (leakStep (fun k => k)) :=
    h1.trans ((congrArg projStep hsame).trans h2.symm)
  exact absurd (congrFun hbad true) (by decide)

end PermissionSoundnessStatement
end NormalForms

#print axioms NormalForms.PermissionSoundnessStatement.masked_view_permission_sound
#print axioms NormalForms.PermissionSoundnessStatement.identity_view_not_redacting
#print axioms NormalForms.PermissionSoundnessStatement.constant_view_redacts_not_retains
#print axioms NormalForms.PermissionSoundnessStatement.data_time_policy_not_redacting
#print axioms NormalForms.PermissionSoundnessStatement.commutation_without_permission_soundness
#print axioms NormalForms.PermissionSoundnessStatement.permission_soundness_without_commutation

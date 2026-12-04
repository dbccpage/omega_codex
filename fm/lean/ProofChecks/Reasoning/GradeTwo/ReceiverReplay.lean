import NaturalSections.LayerBalance

-- Replay in the original 19L57G1 verification host; see RESULTS.md.
namespace Reasoning.GradeTwo.ReceiverReplay
open NaturalSections.Receiver NaturalSections.Balance

theorem receiver :
    (type_of% @add_assoc) ∧ (type_of% @add_comm) ∧ (type_of% @add_zero) ∧
    (type_of% @add_neg) ∧ (type_of% @receiver_is_union) ∧
    half ≠ zero ∧ add half half = zero :=
  ⟨add_assoc, add_comm, add_zero, add_neg, receiver_is_union, half_ne_zero, half_add_half⟩

theorem classical_balance :
    (type_of% @fresh_rep_exists) ∧ (type_of% @fresh_rep_unique) ∧
    balance 1 = 1 ∧ (type_of% @balance_divisor_sum) ∧ (type_of% @balance_unique) ∧
    (∀ n, freshCount n = ((List.range n).filter fun j => Nat.gcd j n == 1).length) :=
  ⟨fresh_rep_exists, @fresh_rep_unique, balance_one, balance_divisor_sum, balance_unique, fun _ => rfl⟩

#print axioms receiver
#print axioms classical_balance
end Reasoning.GradeTwo.ReceiverReplay

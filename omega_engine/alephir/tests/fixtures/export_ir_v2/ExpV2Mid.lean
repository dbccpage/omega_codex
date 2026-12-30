import ExpV2Base

-- Export-IR v2 fixture: the custom axiom one import further away.

namespace ExpV2Mid
theorem hidden2 (n : Nat) : n = n + 0 := ExpV2Base.hidden1 n
end ExpV2Mid

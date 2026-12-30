import AuditFix.Base
/-! Phase 08 adversarial audit fixture, user module. AuthorityEffect: None. -/

-- quad_eq' gets @[simp] here, after its declaring module.
attribute [simp] quad_eq'

-- uses double_eq only through the simp set.
theorem use_double (n : Nat) : double n = 2 * n := by simp

-- (a) five hops from ndTop to the native_decide axiom, across two modules.
theorem nd1 : 123 * 7 = 861 := nd0
theorem nd2 : 123 * 7 = 861 := nd1
theorem nd3 : 123 * 7 = 861 := nd2
theorem nd4 : 123 * 7 = 861 := nd3
theorem ndTop : 123 * 7 = 861 := nd4

theorem s1 : 2 + 2 = 4 := s0

axiom myAx : 1 = 2
theorem usesMyAx : 1 = 2 := myAx

-- add_zero_eq'' is used only by a private declaration, which the default
-- export leaves out.
theorem add_zero_eq'' (n : Nat) : n + 0 = n := Nat.add_zero n
private theorem privUse (n : Nat) : n + 0 = n := add_zero_eq'' n

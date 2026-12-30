import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.Basic
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.VanishingAtCentre
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.Defs

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Filter Finset SubsystemClass

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {E X : Sys Ω} {m : ℕ} {H : ℕ → Ω.Sub Unit} {N A : Ω.Sub Unit} {k F : SubField Ω}

variable {K : Ground} (O : Origin₃ K) {X : Sys (Fun K.k)} {H : ℕ → (Fun K.k).Sub Unit} {C N A : (Fun K.k).Sub Unit} {B : Ball} {s : Multiset Member}

theorem Taylor.over_prod₃ (s) : (O.prod s).Over K.S.V.const K.S.V.field := (O.fixed_prod s).over.exists.choose_spec

theorem Taylor.exists_kernel₃ (s) : ∃ Y, sys ⊤ Y = O.prod s := by
  have := O.size_prod s
  exact ⟨(O.prod s).kernel, by rw [← rk_eq_card (X := (O.prod s).source).1 (by simpa [Sys.size] using this), Sys.sys_source]⟩

theorem IsTaylor.subsystemClassMk_eq₃ {O : Origin₃ K} (h : IsTaylor (O.prod B.members) X m H N A) : subsystemClassMk (H ⌈B.radius * m⌉₊) N A = O.moving B m * full X := h.hamming _

theorem Origin₃.exists_isTaylor (e : sys N A = O.prod s ^ m * X) : ∃ H, IsTaylor (O.prod s) X m H N A := by
  obtain ⟨Y, y⟩ := Taylor.exists_kernel₃ O s
  obtain ⟨H, N', A', h⟩ := y ▸ RankTwoForms.exists_isTaylor Y X m
  obtain ⟨p, rfl, rfl⟩ := sys_eq_iff.1 (h.sys_eq.trans e.symm)
  exact ⟨_, h.copy p⟩

theorem Origin₃.exists_isTaylor_eq (e : subsystemClassMk C N A = O.moving B m * full X) : ∃ H, IsTaylor (O.prod B.members) X m H N A ∧ H ⌈B.radius * m⌉₊ = C := by
  obtain ⟨Y, y⟩ := Taylor.exists_kernel₃ O B.members
  obtain ⟨H, N', A', h⟩ := y ▸ RankTwoForms.exists_isTaylor Y X m
  obtain ⟨p, rfl, rfl, rfl⟩ := subsystem_eq_iff.1 (h.subsystemClassMk_eq₃.trans e.symm)
  exact ⟨_, h.copy p, rfl⟩

end RankTwoForms

import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Centre

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Filter Finset SubsystemClass

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {E X : Sys Ω} {m : ℕ} {H : ℕ → Ω.Sub Unit} {N A : Ω.Sub Unit} {k F : SubField Ω}

theorem exists_isTaylor (Y : Ω.Sub Unit) (X m) : ∃ H N A, IsTaylor (sys ⊤ Y) X m H N A := by
  obtain ⟨T, t, y⟩ := exists_on Y
  obtain ⟨N, D, S, s, d, n, a, e⟩ := Sys.exists_off X t
  obtain ⟨g, c, -⟩ := exists_copies ℕ s t t d.symm
  exact ⟨_, _, _, g, S, T, Y, D, c, s, t, y, n, a, rfl, e, rfl, rfl⟩

namespace IsTaylor
variable (h : IsTaylor E X m H N A)
include h

theorem hamming (r) : subsystemClassMk (H r) N A = (subsystemClassMk (E.source ⊓ E.kernel) E.source E.kernel).hamming m r * full X := by
  obtain ⟨g, S, T, Y, D, c, -, -, y, n, d, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨p, a, b⟩ := Sys.exists_perm ⊤ Y
  have o (i) (_ : i ∈ range m) := On.compl (On.image y (g i)) (c.shared i)
  rw [a, b, ← Hom.map_inf, subsystemClassMk_perm, top_inf_eq, SubsystemClass.hamming_eq c y (by simp) y, full_sys, mul_comm,
    subsystemClassMk_mul n n d (by simpa using Class.atLeast _ o) (by simp) (Class.finsetSup _ o)]
  simp [inf_comm, sup_comm]

theorem sys_eq : sys N A = E ^ m * X := by simpa using congrArg whole (h.hamming 0)

theorem le (r) : H r ≤ N := by obtain ⟨g, S, T, Y, D, -, -, -, -, -, -, -, -, -, rfl⟩ := h; exact inf_le_right

theorem anti : Antitone H := by obtain ⟨g, S, T, Y, D, -, -, -, -, -, -, -, -, -, rfl⟩ := h; exact fun _ _ l => inf_le_inf_right _ (atLeast_antitone _ _ l)

theorem mem (e : F E.kernel) (n : F N) (r) : F (H r) := by
  obtain ⟨g, S, T, Y, D, -, -, -, -, -, -, rfl, -, -, rfl⟩ := h
  exact F.inf (Class.atLeast _ fun _ _ => by simpa using e) n

theorem map (σ : SitedFieldEmbedding Ω Ω') : IsTaylor (σ.sysMap E) (σ.sysMap X) m (fun r => σ (H r)) (σ N) (σ A) := by
  obtain ⟨g, S, T, Y, D, c, s, t, y, n, d, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨g, S, T, σ Y, σ D, c, s, t, σ.on y, σ.on n, σ.on d, by simp⟩

theorem copy (p) : IsTaylor E X m (fun r => perm p (H r)) (perm p N) (perm p A) := by
  obtain ⟨g, S, T, Y, D, c, s, t, y, n, d, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨fun i => p * g i * p⁻¹, p '' S, p '' T, perm p Y, perm p D, ⟨?_, (Set.disjoint_image_iff p.injective).2 c.disjoint, fun i j n => ?_⟩, s.image _, t.image _,
    On.image y p, On.image n p, On.image d p, by simpa using sys_perm p ⊤ Y, by simp [perm_mul]⟩
  · rintro i _ ⟨s, m, rfl⟩; simp [c.fix i s m]
  · simpa [Set.image_image] using (Set.disjoint_image_iff p.injective).2 (c.pairwise n)

end IsTaylor

variable {K : Ground} (O : Origin K) {X : Sys (Fun K.k)} {H : ℕ → (Fun K.k).Sub Unit} {C N A : (Fun K.k).Sub Unit} {B : Ball} {s : Multiset Member}

theorem Taylor.over_prod (s) : (O.prod s).Over K.S.V.const K.S.V.field := (O.fixed_prod s).over.exists.choose_spec

theorem Taylor.exists_kernel (s) : ∃ Y, sys ⊤ Y = O.prod s := by
  have : (O.G.prod s).size = 1 := by
    unfold Members.prod
    induction s using Multiset.induction <;> simp [Members.sys, *]
  have : (O.prod s).size = 1 := (SitedFieldEmbedding.size_sysMap _).trans this
  exact ⟨(O.prod s).kernel, by rw [← rk_eq_card (X := (O.prod s).source).1 (by simpa [Sys.size] using this), Sys.sys_source]⟩

theorem IsTaylor.subsystem_eq {O : Origin K} (h : IsTaylor (O.prod B.members) X m H N A) : subsystemClassMk (H ⌈B.radius * m⌉₊) N A = O.moving B m * full X := h.hamming _

theorem Origin.exists_isTaylor (e : sys N A = O.prod s ^ m * X) : ∃ H, IsTaylor (O.prod s) X m H N A := by
  obtain ⟨Y, y⟩ := Taylor.exists_kernel O s
  obtain ⟨H, N', A', h⟩ := y ▸ RankTwoForms.exists_isTaylor Y X m
  obtain ⟨p, rfl, rfl⟩ := sys_eq_iff.1 (h.sys_eq.trans e.symm)
  exact ⟨_, h.copy p⟩

theorem Origin.exists_isTaylor_eq (e : subsystemClassMk C N A = O.moving B m * full X) : ∃ H, IsTaylor (O.prod B.members) X m H N A ∧ H ⌈B.radius * m⌉₊ = C := by
  obtain ⟨Y, y⟩ := Taylor.exists_kernel O B.members
  obtain ⟨H, N', A', h⟩ := y ▸ RankTwoForms.exists_isTaylor Y X m
  obtain ⟨p, rfl, rfl, rfl⟩ := subsystem_eq_iff.1 (h.subsystem_eq.trans e.symm)
  exact ⟨_, h.copy p, rfl⟩

namespace Taylor
variable {E : Sys (Fun K.k)} {u : ℕ → ℕ} {X : ℕ → Sys (Fun K.k)} (J : Taylor E u X)

theorem ker_mem (e : E.Over K.S.V.const K.S.V.field) : ∀ᶠ n in hyperfilter ℕ, ∀ β, K.S.V.field (J.ker β n) ∧ J.ker β n ≤ J.source n := by
  filter_upwards [J.isTaylor, J.isMinimiser] with n h m β using ⟨Class.sup _ (h.mem e.kernel (K.S.V.le m.source) _) (K.S.V.le m.mem), sup_le (h.le _) m.le⟩

theorem eventually_exc_source_rel_le_unit : ∀ᶠ n in hyperfilter ℕ, exc (J.source n) (J.rel n) ≤ J.unit n :=
  J.isMinimiser.mono fun _ m => m.corank_le_unnormalisedHull.trans (unnormalisedHull_le_mul m.source m.nonneg)

theorem unit_nonneg : ∀ᶠ n in hyperfilter ℕ, 0 ≤ J.unit n := J.eventually_exc_source_rel_le_unit.mono fun _ => (exc_nonneg ..).trans

end Taylor
end RankTwoForms

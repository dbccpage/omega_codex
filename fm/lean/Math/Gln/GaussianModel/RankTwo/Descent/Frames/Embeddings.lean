import Gln.GaussianModel.RankTwo.Descent.Frames.Defs
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Hulls
open GaussianFoundations.Laurent (Op)
variable {Ω : Lin} [Tensor Ω] {k F F' : SubField Ω} {X Y Z X' : Sys Ω} {N A N' A' Q : Ω.Sub Unit} {Θ : Ω.Sub (Unit ⊕ Unit)} {R : Set Site} {ε δ Λ : ℝ}

theorem SysEmbedding.packing_perm (p : IsPacking Θ) (g) : IsPacking (perm g Θ) := by
  obtain ⟨θ, u, rfl⟩ := Op.exists_unit p
  exact Op.graph_map (perm g).toHom θ ▸ Op.isPacking_graph.2 (u.map (Op.mapHom (perm g).toHom))

theorem SysEmbedding.excess_inf_eq_mul_rk (n : Indep N Q) (a : Indep A Q) : exc (N ⊓ Q) A = exc N A * rk Q := by
  rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, n.rk_inf, (n.inf_left a).rk_inf, excess_eq_rank_sub_rank_inf₂, sub_mul]

open SysEmbedding (packing_perm excess_inf_eq_mul_rk)

namespace Sys

theorem turns_sys_iff : Turns k (sys N A) Y ↔ ∃ Θ, k Θ ∧ IsPacking Θ ∧ sys (turn Θ N) (turn Θ A) = Y := by
  refine ⟨fun ⟨Θ, M, B, t, p, e, f⟩ => ?_, fun ⟨Θ, t, p, e⟩ => ⟨Θ, N, A, t, p, rfl, e⟩⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  exact ⟨_, k.perm_mem g t, packing_perm p g, by rwa [← Galois.map_turn, ← Galois.map_turn, sys_perm]⟩

namespace Turns

theorem refl (X : Sys Ω) : Turns k X X := by
  have e (N : Ω.Sub Unit) : turn (1 : Op Ω).graph N = N := by ext; simp [Op.mem_turn_graph]
  exact ⟨(1 : Op Ω).graph, _, _, Op.graph_one ▸ Class.relOfMat _, by simp, X.sys_source, by simp [e]⟩

theorem trans (h : Turns k X Y) (h' : Turns k Y Z) : Turns k X Z := by
  obtain ⟨_, N, A, t, p, rfl, rfl⟩ := h
  obtain ⟨_, t', p', rfl⟩ := turns_sys_iff.1 h'
  obtain ⟨θ, u, rfl⟩ := Op.exists_unit p
  obtain ⟨φ, v, rfl⟩ := Op.exists_unit p'
  exact ⟨(φ * θ).graph, N, A, Op.graph_mul ▸ Class.relComp _ t' t, Op.isPacking_graph.2 (v.mul u), rfl, by congr 1 <;> ext <;> simp [Op.mem_turn_graph]⟩

theorem mul_right (h : Turns k X Y) (M : Sys Ω) : Turns k (X * M) (Y * M) := by
  obtain ⟨Θ, N, A, t, p, rfl, rfl⟩ := h
  obtain ⟨S, s, o, n, a⟩ := Site.exists_large ((eventually_on Θ).and ((eventually_on N).and (eventually_on A)))
  obtain ⟨P, B, T, -, d, m, b, rfl⟩ := M.exists_off s
  have on {N : Ω.Sub Unit} (n : On S N) : On S (turn Θ N) := Class.pack _ (Class.packAlong _ o) (Class.left _ n)
  rw [sys_mul_of_disjoint d n a m b, sys_mul_of_disjoint d (on n) (on a) m b]
  exact ⟨Θ, _, _, t, p, rfl, by simp only [← turnEmb_apply p, Hom.map_inf, Hom.map_sup, turnEmb_of_indep p (On.indep m o d.symm), turnEmb_of_indep p (On.indep b o d.symm)]⟩

theorem hull_le (h : Turns k X Y) (l : 0 ≤ Λ) : Y.hull k Λ ≤ X.hull k Λ := by
  obtain ⟨Θ, N, A, t, p, rfl, rfl⟩ := h
  have e (N A : Ω.Sub Unit) : exc (turn Θ N) (turn Θ A) = exc N A := by simp only [← turnEmb_apply p, Emb.excess_hom_eq]
  rw [hull_sys, hull_sys, e]
  exact div_le_div_of_nonneg_right (le_rawHull fun K c => by
    simpa only [e] using rawHull_le (N := turn Θ N) (A := turn Θ A) (K := turn Θ K) l (Class.pack _ (Class.packAlong _ t) (Class.left _ c))) (exc_nonneg ..)

theorem incl (h : Turns k X X') (i : Incl k ε X Y) : ∃ Y', Turns k Y Y' ∧ Incl k ε X' Y' := by
  obtain ⟨Q, N, A, N', A', q, z, e, rfl, l⟩ := i
  obtain ⟨Θ, t, p, f⟩ := turns_sys_iff.1 (e ▸ h.mul_right (sys Q ⊥))
  refine ⟨_, ⟨Θ, _, _, t, p, rfl, rfl⟩, Q, _, _, _, _, q, z, f, rfl, ?_⟩
  simp only [← turnEmb_apply p, ← Hom.map_inf, ← Hom.map_sup, rank_sys, Emb.excess_hom_eq, Emb.dist_eq] at l ⊢
  exact ⟨by simpa using l.1, l.2⟩

end Turns

theorem Incl.embeds (h : Incl k ε X Y) : Embeds k ε X Y :=
  ⟨⊤, Y, k.top, fun e => by simpa [rk_bot] using congrArg rk e, by rw [← one_def, mul_one]; exact .refl Y, h⟩

namespace Embeds

theorem mono (h : Embeds k ε X Y) (l : ε ≤ δ) : Embeds k δ X Y := let ⟨Q, Z, q, z, t, i⟩ := h; ⟨Q, Z, q, z, t, i.mono l⟩

theorem mul_right (h : Embeds k ε X Y) (M : Sys Ω) : Embeds k ε (X * M) (Y * M) :=
  let ⟨Q, _, q, z, t, i⟩ := h; ⟨Q, _, q, z, mul_right_comm Y _ M ▸ t.mul_right M, i.mul_right M⟩

theorem trans (h : Embeds k ε X Y) (h' : Embeds k δ Y Z) (p : 0 ≤ ε) : Embeds k (ε * (1 + δ) + 2 * δ) X Z := by
  obtain ⟨Q, _, q, z, t, i⟩ := h
  obtain ⟨Q', _, q', z', t', i'⟩ := h'
  obtain ⟨W, u, j⟩ := t.incl (i'.mul_right _)
  obtain ⟨P, c, n, e⟩ := exists_const_mul q' z' q z
  exact ⟨P, W, c, n, by rw [← e, ← mul_assoc]; exact (t'.mul_right _).trans u, i.trans j p⟩

theorem covers [Complete Ω] (h : Embeds k ε X Y) (r : k.Rich) (x : X.Over k F) (y : Y.Over k F') : Covers k (2 * ε) Y X := fun M m Λ l => by
  obtain ⟨Q, Z, q, z, t, i⟩ := h
  have o : Z.Over k ⊤ := by
    obtain ⟨Θ, N, A, t, p, e, rfl⟩ := t
    obtain ⟨n, -, pos⟩ := over_sys.1 (e ▸ y.mul (over_const q z))
    exact over_sys.2 ⟨Class.pack _ (Class.packAlong _ t) (Class.left _ n), trivial, by simpa only [← turnEmb_apply p, Emb.excess_hom_eq]⟩
  grw [i.covers r x o M m Λ l, (t.mul_right M).hull_le l, mul_right_comm, hull_mul_const r (source_mem_mul y.source m.source) (over_const q z) l]

private theorem split (e : sys N A = X * sys Q ⊥) (q : k Q) (z : Q ≠ ⊥) : ∃ M P, M ⊓ P = N ∧ sys M A = X ∧ k P ∧ 0 < rk P ∧ Indep M P ∧ Indep A P := by
  obtain ⟨M, B, P, _, S, -, m, b, p, o, rfl, f⟩ := exists_pair X (sys Q ⊥)
  obtain ⟨h, rfl, rfl⟩ := sys_eq_iff.1 f.symm
  rw [← f, sys_mul m b p o] at e
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e.symm
  exact ⟨perm g M, perm g (perm h Q), by simp, by simp, by simpa, by simpa using (over_const (F := k) q z).pos, (On.indep_compl m p).perm g,
    by simpa using (On.indep_compl b p).perm g⟩

private theorem exists_data (h : Embeds k ε X Y) : ∃ N A N' A' S, S.Countable ∧ sys N A = X ∧ sys N' A' = Y ∧
    ∀ g : Equiv.Perm Site, Disjoint R (g '' S) → Nonempty (SysEmbedding k ε R (perm g N) (perm g A) (perm g N') (perm g A')) := by
  obtain ⟨_, _, q', z', ⟨Θ, _, A', t, p, e', rfl⟩, i⟩ := h
  obtain ⟨_, _, A, q, z, e, l, d, s⟩ := incl_sys_iff.1 i
  obtain ⟨N, Q, rfl, rfl, q, z, n, a⟩ := split e q z
  obtain ⟨N', Q', rfl, rfl, q', z', n', a'⟩ := split e' q' z'
  have r : exc (turn Θ (N' ⊓ Q')) (turn Θ A') = exc N' A' * rk Q' := by simp only [← turnEmb_apply p, Emb.excess_hom_eq, excess_inf_eq_mul_rk n' a']
  obtain ⟨S, c, o⟩ := Site.exists_large (p := fun S => On S N ∧ On S A ∧ On S Q ∧ On S N' ∧ On S A' ∧ On S Q' ∧ On S Θ) (by simp only [Filter.eventually_and, eventually_on, and_self])
  refine ⟨N, A, N', A', S, c, rfl, rfl, fun g j => ⟨perm g Q, perm g Q', perm g Θ, packing_perm p g, by simp [*], by simp [*], ⟨n.perm g, a.perm g, n'.perm g, a'.perm g⟩, ?_, ?_, ?_, ?_⟩⟩
  · and_intros <;> exact On.compl (On.image (by simp only [o]) g) j
  all_goals simp only [← Galois.map_turn, ← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq, Emb.dist_eq, Emb.rk_eq, ← r, d, s]
  exact (perm g).toHom.mono l

private theorem exists_copy {S : Set Site} (e : sys N A = sys N' A') (s : S.Countable) (c : R.Countable) (n : On Rᶜ N') (a : On Rᶜ A') :
    ∃ g, perm g N = N' ∧ perm g A = A' ∧ Disjoint R (g '' S) := by
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  obtain ⟨T, t, m, b⟩ := exists_sites (perm g N) (perm g A)
  obtain ⟨h, f, d⟩ := exists_perm_disjoint (S := T ∩ Rᶜ) (t.mono Set.inter_subset_left) (s.image g) c (disjoint_compl_right.mono_right Set.inter_subset_right)
  exact ⟨h * g, by rw [perm_mul, On.congr (On.inter m n) (h := 1) f, perm_one], by rw [perm_mul, On.congr (On.inter b a) (h := 1) f, perm_one], by rwa [Set.image_image] at d⟩

theorem exists_left (h : Embeds k ε X (sys N' A')) (c : R.Countable) (n : On Rᶜ N') (a : On Rᶜ A') : ∃ N A, sys N A = X ∧ Nonempty (SysEmbedding k ε R N A N' A') := by
  obtain ⟨_, _, _, _, S, s, rfl, e, f⟩ := h.exists_data (R := R)
  obtain ⟨g, rfl, rfl, d⟩ := exists_copy e s c n a
  exact ⟨_, _, sys_perm .., f g d⟩

theorem exists_right (h : Embeds k ε (sys N A) Y) (c : R.Countable) (n : On Rᶜ N) (a : On Rᶜ A) : ∃ N' A', sys N' A' = Y ∧ Nonempty (SysEmbedding k ε R N A N' A') := by
  obtain ⟨_, _, _, _, S, s, e, rfl, f⟩ := h.exists_data (R := R)
  obtain ⟨g, rfl, rfl, d⟩ := exists_copy e s c n a
  exact ⟨_, _, sys_perm .., f g d⟩

end Embeds
end Sys

theorem SysEmbedding.abs_rank_sub (h : SysEmbedding k ε R N A N' A') : |exc N A * rk h.Q - exc N' A' * rk h.Q'| ≤ 2 * ε * (exc N' A' * rk h.Q') := by
  have g := h.generates
  have d := h.near
  have e : exc (turn h.Θ (N' ⊓ h.Q')) (turn h.Θ A') = exc N' A' * rk h.Q' := by simp only [← turnEmb_apply h.packing, Emb.excess_hom_eq, excess_inf_eq_mul_rk h.indep.2.2.1 h.indep.2.2.2]
  have := (exc_nonneg ..).trans g
  rw [sup_comm, exc_sup_eq_sub_of_le h.le] at g
  rw [dist_inf_eq] at d
  rw [← excess_inf_eq_mul_rk h.indep.1 h.indep.2.1, abs_le]
  constructor <;> linarith [excess_le_add_inf₂ (N ⊓ h.Q) A (turn h.Θ A'), excess_le_add_inf₂ (N ⊓ h.Q) (turn h.Θ A') A, excess_mono₃ h.le (le_refl (turn h.Θ A')),
    exc_nonneg (N ⊓ h.Q ⊓ A) (turn h.Θ A'), exc_nonneg (N ⊓ h.Q ⊓ turn h.Θ A') A]

end Maass

import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Forms

noncomputable section

open NumberField Filter
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.EllipticTwists

open Completion Completion.Descent Character Character.Euler
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {bad bad' : Finset ℕ} {Z Z' : Completion.System F} {Y : Completion.System ℚ} {v : Place F} {m : ℝ}

private theorem induced_traces (Z : Completion.System F) (u : Place ℚ) : traces (inducedAt Z) u = inducedTrace (traces Z) u.residueChar :=
  Eq.trans (by simp [traces]) ((OtherFields.sum_inducedAt Z u 1).trans (fieldSums_one Z _))

private theorem hasInner_rat_iff {x y : Place ℚ → ℂ} {f : ℕ → ℝ} (eq : ∀ u, (x u * conj (y u)).re = f u.residueChar) :
    HasInner x y m ↔ PrimeMean f m := by
  refine ⟨fun h => h.primeMean (.of_forall eq), fun h => h.congr (.of_forall fun p hp => ?_)⟩
  have := Fact.mk hp
  obtain ⟨u, rfl⟩ := exists_residueChar_eq ℚ p
  rw [Finset.sum_filter, primesAbove_rat, Finset.sum_singleton, if_pos (residueDegree_rat u), eq]

theorem hasInner_inducedAt_iff : HasInner (traces (inducedAt Z)) (traces (inducedAt Z')) m ↔
    PrimeMean (fun p => (inducedTrace (traces Z) p * conj (inducedTrace (traces Z') p)).re) m :=
  hasInner_rat_iff fun u => by rw [induced_traces, induced_traces]

theorem hasInner_restriction_iff : HasInner (traces Z) (traces (restriction F Y)) m ↔ HasInner (traces (inducedAt Z)) (traces Y) m := by
  refine (hasInner_rat_iff fun u => ?_).symm
  rw [induced_traces, inducedTrace, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun w hw => ?_)
  rw [Finset.mem_filter, mem_primesAbove_singleton, ← under_eq_iff] at hw
  simp [traces, restriction, hw.1, hw.2]

private theorem eventually_notMem (bad : Finset ℕ) : ∀ᶠ v : Place F in cofinite, v.residueChar ∉ bad :=
  tendsto_residueChar.eventually bad.eventually_cofinite_notMem

private def IsCusp (bad : Finset ℕ) (P : Completion.System F) : Prop := (∀ v : Place F, v.residueChar ∈ bad → P v = 0) ∧
  ∃ f : RamanujanSelberg.Form F, ∀ v : Place F, v.residueChar ∉ bad → RamanujanSelberg.Sat v f.φ (P v) ∧ ∀ z ∈ P v, ‖z‖ = 1

open private Has inner_aux multisetOf_inv from Reciprocity.FontaineMazur.Automorphy.Descent.Orthogonality in
private theorem IsCusp.hasInner (h : IsCusp bad Z) (h' : IsCusp bad Z') : HasInner (traces Z) (traces Z') (if Z = Z' then 1 else 0 : ℕ) := by
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 (eventually_notMem (F := F) bad)).exists_finset
  have key {P : Completion.System F} (k : IsCusp bad P) : ∃ (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) (α : _), Has π α P ∧
      ∀ v : Place F, v.residueChar ∉ bad → ∃ γ, AutomorphicRepresentationsGL.HeckeM (π.dual.loc v) γ ∧ AutomorphicRepresentationsGL.ms γ = (P v).map (·⁻¹) := by
    obtain ⟨-, f, k⟩ := k
    obtain ⟨π, α, unitary, sat⟩ := Bridges.exists_cusp f.pos f.cusp
    replace sat (v) (good) := sat v _ (k v good).1
    obtain ⟨γ, dual, hγ⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual (π := π) (S := S) (α := α) fun v hv => (sat v (not_not.1 (mt (hS v).2 hv))).1
    refine ⟨_, π, α, ⟨f.pos, unitary, (eventually_notMem bad).mono fun v good => ⟨(sat v good).1, (sat v good).2, (k v good).2⟩⟩, fun v good => ?_⟩
    have out : v ∉ S := fun mem => (hS v).1 mem good
    exact ⟨γ v, dual v out, by rw [hγ v out, multisetOf_inv, (sat v good).2]⟩
  obtain ⟨n, π, α, has, dual⟩ := key h
  obtain ⟨n', π', α', has', dual'⟩ := key h'
  split_ifs with same
  · rw [← same, Nat.cast_one]
    exact ((inner_aux has has).1 ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero]⟩).2
  rw [Nat.cast_zero]
  refine (inner_aux has has').2 fun du => same (funext fun v => ?_)
  by_cases mem : v.residueChar ∈ bad
  · rw [h.1 v mem, h'.1 v mem]
  obtain ⟨rfl, e⟩ := du
  rw [show π'.dual = π.dual by simpa [AutomorphicRepresentationsGL.twAbs_zero] using e] at dual'
  obtain ⟨γ, hγ, eq⟩ := dual v mem
  obtain ⟨γ', hγ', eq'⟩ := dual' v mem
  exact Multiset.map_injective inv_injective (eq.symm.trans ((RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM hγ hγ').trans eq'))

private structure Decomposes (bad : Finset ℕ) (Z : Completion.System F) (M : Multiset (Completion.System F)) : Prop where
  pos : 0 < M.card
  cusp : ∀ P ∈ M, IsCusp bad P
  sum : ∀ v : Place F, v.residueChar ∉ bad → Z v = M.sum v

private theorem IsAutomorphic.exists_decomposes (h : IsAutomorphic bad Z) : ∃ M, Decomposes bad Z M := by
  obtain ⟨ι, _, _, f, h⟩ := h
  refine ⟨Finset.univ.val.map fun i v => if v.residueChar ∈ bad then 0 else satake (f i) v, by simpa using Fintype.card_pos,
    Multiset.forall_mem_map_iff.2 fun i mem => ⟨fun v k => if_pos k, f i, fun v good => ?_⟩, fun v good => by simp [good, (h v good).2.1]⟩
  obtain ⟨sat, eq, unit⟩ := h v good
  simp only [if_neg good]
  exact ⟨sat i, fun z hz => unit z (eq ▸ Multiset.mem_sum.2 ⟨i, mem, hz⟩)⟩

variable {M M' : Multiset (Completion.System F)}

private theorem Decomposes.hasInner_right (h : Decomposes bad Z M) {x : Place F → ℂ} {m : Completion.System F → ℕ}
    (inner : ∀ P, IsCusp bad P → HasInner x (traces P) (m P)) : HasInner x (traces Z) (M.map m).sum := by
  rw [← M.map_univ m, ← Finset.sum_eq_multiset_sum, Nat.cast_sum]
  refine (HasInner.sum fun P : M => inner P (h.cusp P Multiset.coe_mem)).congr ((eventually_notMem bad).mono fun v good _ => ?_)
  rw [traces, h.sum v good, M.sum_eq_sum_coe, Finset.sum_apply, Multiset.sum_sum]
  rfl

private theorem Decomposes.hasInner (h : Decomposes bad Z M) (h' : Decomposes bad Z' M') :
    HasInner (traces Z) (traces Z') (M.map (M'.count ·)).sum := by
  refine (h.hasInner_right fun P hP => ?_).symm
  have := (h'.hasInner_right fun _ => hP.hasInner).symm
  rwa [Multiset.sum_map_eq_nsmul_single P fun _ ne _ => if_neg ne.symm, if_pos rfl, smul_eq_mul, mul_one] at this

private theorem Decomposes.card_le (h : Decomposes bad Z M) (inner : HasInner (traces Z) (traces Z) m) : M.card ≤ m := by
  rw [PrimeMean.unique inner (h.hasInner h), Nat.cast_le]
  simpa using Multiset.sum_map_le_sum_map (s := M) (fun _ => 1) (M.count ·) fun _ => Multiset.one_le_count_iff_mem.2

private theorem Decomposes.inner_eq (h : Decomposes bad Z M) (h' : Decomposes bad Z' M') (inner : HasInner (traces Z) (traces Z') m)
    {s : Finset (Completion.System F)} (sub : M.toFinset ⊆ s) : m = ∑ P ∈ s, (M.count P : ℝ) * M'.count P := by
  rw [PrimeMean.unique inner (h.hasInner h'), Finset.sum_multiset_map_count, Finset.sum_subset sub fun P _ out => by simp_all]
  simp

namespace IsAutomorphic

theorem exists_inner (h : IsAutomorphic bad Z) (h' : IsAutomorphic bad' Z') : ∃ m : ℕ, HasInner (traces Z) (traces Z') m := by
  obtain ⟨M, k⟩ := (h.mono (bad' := bad ∪ bad') Finset.subset_union_left).exists_decomposes
  obtain ⟨M', k'⟩ := (h'.mono (bad' := bad ∪ bad') Finset.subset_union_right).exists_decomposes
  exact ⟨_, k.hasInner k'⟩

theorem one_le (h : IsAutomorphic bad Z) (inner : HasInner (traces Z) (traces Z) m) : 1 ≤ m :=
  let ⟨_, k⟩ := h.exists_decomposes
  (Nat.one_le_cast.2 k.pos).trans (k.card_le inner)

theorem apply_eq (h : IsAutomorphic bad Z) (h' : IsAutomorphic bad Z') {a b c : ℝ} (ha : HasInner (traces Z) (traces Z) a)
    (hb : HasInner (traces Z') (traces Z') b) (hc : HasInner (traces Z) (traces Z') c) (le : a + b ≤ 2 * c) (good : v.residueChar ∉ bad) :
    Z v = Z' v := by
  obtain ⟨M, k⟩ := h.exists_decomposes
  obtain ⟨M', k'⟩ := h'.exists_decomposes
  suffices same : M = M' by rw [k.sum v good, k'.sum v good, same]
  ext P
  obtain ⟨s, mem, sub, sub'⟩ : ∃ s, P ∈ s ∧ M.toFinset ⊆ s ∧ M'.toFinset ⊆ s := ⟨insert P (M.toFinset ∪ M'.toFinset), by grind⟩
  have square : ∑ P ∈ s, ((M.count P : ℝ) - M'.count P) ^ 2 = a + b - 2 * c := by
    rw [k.inner_eq k ha sub, k'.inner_eq k' hb sub', k.inner_eq k' hc sub, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simpa [sub_eq_zero] using (Finset.single_le_sum (fun _ _ => sq_nonneg _) mem).trans (square.trans_le (sub_nonpos.2 le))

theorem nsmul_le (h : IsAutomorphic bad Z) (h' : IsAutomorphic bad Z') (one : HasInner (traces Z) (traces Z) 1) {m : ℕ}
    (inner : HasInner (traces Z) (traces Z') m) (good : v.residueChar ∉ bad) : m • Z v ≤ Z' v := by
  obtain ⟨M, k⟩ := h.exists_decomposes
  obtain ⟨M', k'⟩ := h'.exists_decomposes
  obtain ⟨P, rfl⟩ := Multiset.card_eq_one.1 (le_antisymm (Nat.cast_le_one.1 (k.card_le one)) k.pos)
  have count : m = M'.count P := by simpa using PrimeMean.unique inner (k.hasInner k')
  obtain ⟨R, e⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 count.le)
  simp [k.sum v good, k'.sum v good, e]

end IsAutomorphic

end FontaineMazurTheory.Automorphy.EllipticTwists

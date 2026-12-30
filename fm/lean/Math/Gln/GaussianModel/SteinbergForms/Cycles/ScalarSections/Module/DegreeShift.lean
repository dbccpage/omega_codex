import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.RegularSequences

noncomputable section

namespace SteinbergForms.Scalar.Cox

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam Submodule Function Filter MulOpposite
open SteinbergRankThree (Bop)

variable {K : Lin} [Tensor K] [ValuedField K] {M Λ : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup Λ] [PartialOrder Λ]
  (C : Cox K M Λ) (N : Mod K M Λ) (u w : Λ)

structure IsMove (Φ : Λ → ComplexSubmodule K (M × M)) : Prop where
  mem {d x} : x ∈ Φ d → x.1 ∈ N.A (u + d) ∧ x.2 ∈ N.A (w + d)
  acts {v a d x} : C.Deg v a → x ∈ Φ d → (C.act a x.1, C.act a x.2) ∈ Φ (d + v)
  total {d s} : 0 ≤ d → s ∈ N.A (u + d) → ∀ᶠ c in denominators K, ∃ t, (op c • s, t) ∈ Φ d
  iff {d x} : 0 ≤ d → x ∈ Φ d → (x.1 ∈ N.B (u + d) ↔ x.2 ∈ N.B (w + d))

def Moves : Prop := ∃ Φ, C.IsMove N u w Φ

variable {C N u w} {z : Λ}

theorem Moves.trans : C.Moves N u w → C.Moves N w z → C.Moves N u z := fun ⟨Φ, a⟩ ⟨Ψ, b⟩ =>
  ⟨fun d => ⟨⟨⟨{x | ∃ y, (x.1, y) ∈ Φ d ∧ (y, x.2) ∈ Ψ d}, fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (add_mem p r :), (add_mem q s :)⟩⟩, 0, zero_mem _, zero_mem _⟩,
      fun c _ ⟨_, p, q⟩ => ⟨_, (Submodule.smul_mem _ c p :), (Submodule.smul_mem _ c q :)⟩⟩,
    fun ⟨_, p, q⟩ => ⟨(a.mem p).1, (b.mem q).2⟩, fun d ⟨_, p, q⟩ => ⟨_, (a.acts d p :), (b.acts d q :)⟩,
    fun l m => denominators.join ((a.total l m).mono fun _ ⟨_, p⟩ => (b.total l (a.mem p).2).mono fun c ⟨t, q⟩ =>
      ⟨t, _, by simpa [mul_smul] using Submodule.smul_mem _ (op c) p, q⟩), fun l ⟨_, p, q⟩ => (a.iff l p).trans (b.iff l q)⟩

variable [IsOrderedAddMonoid Λ]

theorem Reg.moves {a} (r : C.Reg N z a) (h : C.Good N) (m : u ∈ N.dom) : C.Moves N u (u + z) := by
  refine ⟨fun d => (N.A (u + d)).map (.prod .id (C.act a)), ?_, ?_, fun _ m => .of_forall fun c => ⟨_, _, Submodule.smul_mem _ (op c) m, rfl⟩, ?_⟩
  · rintro d _ ⟨s, p, rfl⟩; exact ⟨p, add_right_comm u d z ▸ h.top r.deg p⟩
  · rintro v b d _ e ⟨s, p, rfl⟩; exact ⟨_, add_assoc u d v ▸ h.top e p, by simp [C.act_comm a]⟩
  · rintro d _ l ⟨s, p, rfl⟩; rw [add_right_comm]; exact ⟨fun k => h.bot r.deg k, r.inj (h.add_mem m l) s p⟩

theorem Moves.exists_coker (k : C.Moves N u w) (h : C.Good N) (a : u ∈ N.dom) (b : w ∈ N.dom) : ∃ B, letI Q : Mod K M Λ := ⟨N.A, B, .Ici w⟩
    N.B ≤ B ∧ C.Good Q ∧ (∀ d ≥ 0, Q.size (w + d) + N.size (u + d) = N.size (w + d)) ∧ ∀ (I : Type) [LinearOrder I] [Fintype I] (ρ : I → ℕ) v x,
      (∀ i c, C.Deg (v i) (x i c)) → ∀ k, C.coh N ρ v x u k ≤ C.coh N ρ v x w k + C.coh Q ρ v x w (k - 1) := by
  obtain ⟨Φ, k⟩ := k
  let Q : Mod K M Λ := ⟨N.A, fun z => fullHull (N.B z ⊔ (Φ (z - w)).map (.snd ..)), .Ici w⟩
  have eQ (d) : Q.B (w + d) = fullHull (N.B (w + d) ⊔ (Φ d).map (.snd ..)) := by simp [Q]
  have q : C.IsMod Q := ⟨h.top, .hull fun v a z s d m => by
    obtain ⟨x, p, q⟩ := mem_sup_map.1 m
    exact mem_sup_map.2 ⟨_, sub_add_eq_add_sub z w v ▸ k.acts d p, by simpa using h.bot d q⟩, fun _ => full_fullHull _, h.finite, h.unit⟩
  have key {I : Type} [LinearOrder I] [Fintype I] (ρ : I → ℕ) {v x} (deg : ∀ i c, C.Deg (v i) (x i c)) {d} (l : 0 ≤ d) (j) :
      C.coh N ρ v x (u + d) j ≤ C.coh N ρ v x (w + d) j + C.coh Q ρ v x (w + d) (j - 1) ∧
        C.coh Q ρ v x (w + d) j ≤ C.coh N ρ v x (w + d) j + C.coh N ρ v x (u + d) (j + 1) := by
    have p (s : Finset I) : 0 ≤ d + ∑ i ∈ s, v i := add_nonneg l (Finset.sum_nonneg fun i _ => C.nonneg (deg i 0))
    let X (i c) := (C.act (x i c)).prodMap (C.act (x i c))
    have s₁ : Stable X fun s => Φ (d + ∑ i ∈ s, v i) := ⟨fun _ _ _ _ _ => LinearMap.ext fun _ => Prod.ext (C.act_comm ..) (C.act_comm ..), fun c n m => by
      rw [Finset.sum_insert n, add_comm (v _), ← add_assoc]; exact k.acts (deg _ c) m⟩
    have s₂ : Stable X fun s => (N.B (u + d + ∑ i ∈ s, v i)).comap (.fst ..) := ⟨s₁.comm, fun c n m => (h.bot.stable deg _).mem c n m⟩
    have e (j) : C.coh N ρ v x (u + d) j = _ := multiCubeCohomologyDim_of_almost (f := fun _ => .fst ..) s₁ s₂ (h.top.stable deg _) (h.bot.stable deg _) (fun s => by
      rw [add_assoc]
      exact ⟨fun _ m => ⟨(k.mem m).1, .rfl⟩, fun _ m => (k.total (p s) m).mono fun _ ⟨_, m⟩ => mem_sup_right ⟨_, m, rfl⟩⟩) (by simp [X]) j
    rw [e, e]
    refine (IsHom.of_injective ρ (f := fun _ => .snd ..) ⟨s₁, s₂, h.top.stable deg _, h.bot.stable deg _, fun m => ?_, fun m => ?_, by simp [X]⟩
      (fun s => .of_le ?_) (q.bot.stable deg _) (fun s => ?_) (fun s => ?_) j).imp_right And.right <;> simp only [add_assoc, eQ]
    exacts [(k.mem m).2, (k.iff (p _) m).1, fun _ m => (k.iff (p _) m.1).2 m.2, le_hull _, almost_iff_le.2 inf_le_right]
  refine ⟨Q.B, fun _ => le_sup_left.trans (le_hull _), ⟨q, isUpperSet_Ici w, fun {n v z q} net m j => ?_⟩, fun d l => ?_,
    fun I _ _ ρ v x d j => by simpa using (key ρ d le_rfl j).1⟩
  · have l := sub_nonneg.2 (Set.mem_Ici.1 m)
    have := (key 1 (x := fun c _ => q c) (fun c _ => C.net net _ (subset_span ⟨c, rfl⟩)) l j).2
    simp only [coh, h.exact net (h.add_mem a l), h.exact net (h.add_mem b l)] at this
    simpa only [add_sub_cancel, add_zero, nonpos_iff_eq_zero] using this
  have e := IsIso.quot_eq (f := .snd ..) (A := Φ d) (B := (N.B (u + d)).comap (.fst ..)) (A' := N.A (w + d) ⊓ (N.B (w + d) ⊔ (Φ d).map (.snd ..)))
    (B' := N.B (w + d)) ⟨fun m => ⟨(k.mem m).2, mem_sup_right (mem_map_of_mem m)⟩, fun m => (k.iff l m).symm, fun _ m => mem_sup_map.1 m.2⟩
  have t : quot ((Φ d).map (.fst ..)) (N.B (u + d)) = quot (N.A (u + d)) (N.B (u + d)) :=
    (quot_mono (by rintro _ ⟨_, m, rfl⟩; exact (k.mem m).1) le_rfl).antisymm
      ((Almost.of_eventually fun _ m => (k.total l m).mono fun _ ⟨_, m⟩ => mem_map_of_mem (f := LinearMap.fst ..) m).map _).dim_le
  refine (ENNReal.toReal_add (dim_map_ne_top (h.finite _) _) (dim_map_ne_top (h.finite _) _)).symm.trans (congrArg _ ?_)
  change quot _ (Q.B _) + quot _ _ = _
  rw [eQ, quot_hull, ← t, quot_map, e]; exact quot_add _ le_sup_left

end SteinbergForms.Scalar.Cox

import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Triangulation

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set Filter MeasureTheory Function

variable [Datum] {P Γ V P' Γ' V' : Type} [Leaf P] [Group Γ] [MulAction Γ P] [MulAction Γ V] [Leaf P'] [Group Γ'] [MulAction Γ' P'] [MulAction Γ' V']

variable (P Γ V) in
structure Picking where
  pick : P → ℝ → V
  (lo hi : V → P → ℝ)
  mem (v z t) : t ∈ Ico (lo v z) (hi v z) ↔ t ∈ Ico 0 1 ∧ pick z t = v
  lo_smul (γ : Γ) (v z) : lo (γ • v) (γ • z) = lo v z
  hi_smul (γ : Γ) (v z) : hi (γ • v) (γ • z) = hi v z
  trop_lo (v) : IsTrop (lo v)
  trop_hi (v) : IsTrop (hi v)
  finite (R) : (image2 pick (region P R) (Ico 0 1)).Finite
  bounded (v) : ∃ R, ∀ z, ∀ t ∈ Ico 0 1, pick z t = v → z ∈ region P R
  exists_pick (v) : ∃ z, pick z 0 = v

namespace Picking

variable (S : Picking P Γ V) {v : V} {z : P}

theorem pos_iff : 0 < (S.hi v z - S.lo v z) ⊔ 0 ↔ ∃ t ∈ Ico 0 1, S.pick z t = v := by
  simp only [← S.mem]; exact Iff.trans (by simp) nonempty_Ico.symm

theorem finsum_eq (a : V → ℝ) (z) : ∑ᶠ v, a v * ((S.hi v z - S.lo v z) ⊔ 0) = ∫ t in Ico 0 1, a (S.pick z t) := by
  classical
  obtain ⟨R, r⟩ := exists_region z
  have m {t} (h : t ∈ Ico 0 1) : S.pick z t ∈ (S.finite R).toFinset := (Finite.mem_toFinset _).2 (mem_image2_of_mem r h)
  rw [finsum_eq_sum_of_support_subset (s := (S.finite R).toFinset) _ fun v n => by
    obtain ⟨t, h, rfl⟩ := S.pos_iff.1 (le_sup_right.lt_of_ne' (right_ne_zero_of_mul n)); exact m h, ← integral_indicator measurableSet_Ico]
  trans ∫ t, ∑ v ∈ (S.finite R).toFinset, (Ico (S.lo v z) (S.hi v z)).indicator (fun _ => a v) t
  · rw [integral_finsetSum _ fun _ _ => (integrable_indicator_iff measurableSet_Ico).2 (by simp)]; simp [mul_comm]
  · congr with t; simp only [indicator_apply, S.mem]
    by_cases h : t ∈ Ico 0 1
    · simp only [h, true_and, Finset.sum_ite_eq, m h]
    · simp only [h]; simp

@[simps -isSimp hat] def mesh : Mesh P Γ V where
  depth := 1
  depth_pos := one_pos
  hat v z := (S.hi v z - S.lo v z) ⊔ 0
  nonneg _ _ := le_sup_right
  hat_smul := by simp [S.lo_smul, S.hi_smul]
  finite R := (S.finite R).subset fun _ ⟨z, m, p⟩ => ⟨z, m, S.pos_iff.1 p⟩
  bounded v := (S.bounded v).imp fun _ h z p => let ⟨t, a, b⟩ := S.pos_iff.1 p; h z t a b
  sum z := by simpa using S.finsum_eq 1 z
  exists_pos v := (S.exists_pick v).imp fun _ h => S.pos_iff.2 ⟨0, by simp, h⟩
  trop v := ((S.trop_hi v).sub (S.trop_lo v)).sup .zero

@[simp] theorem depth_mesh : S.mesh.depth = 1 := rfl

theorem interp_mesh (a z) : S.mesh.interp a z = ∫ t in Ico 0 1, a (S.pick z t) := (S.mesh.interp_eq_finsum a z).trans (S.finsum_eq a z)

theorem covers {S' : Picking P' Γ' V'} {φ : P → P'} {f : V → V'} (k : IsFn ⊥ φ) (e : ∀ z, ∀ t ∈ Ico 0 1, f (S.pick z t) = S'.pick (φ z) t) :
    S.mesh.Covers S'.mesh 1 φ f :=
  ⟨k, one_pos, fun a z => by simpa [interp_mesh] using setIntegral_congr_fun measurableSet_Ico fun t m => congrArg a (e z t m)⟩

variable {ι : Type} [Fintype ι] {P Γ V : ι → Type} [∀ a, Leaf (P a)] [∀ a, Group (Γ a)] [∀ a, MulAction (Γ a) (P a)] [∀ a, MulAction (Γ a) (V a)]

@[simps pick] def pi (S : ∀ a, Picking (P a) (Γ a) (V a)) : Picking (∀ a, P a) (∀ a, Γ a) (∀ a, V a) where
  pick z t a := (S a).pick (z a) t
  lo v z := Finset.univ.sup' Finset.univ_nonempty fun a : Option ι => a.elim 0 fun a => (S a).lo (v a) (z a)
  hi v z := -Finset.univ.sup' Finset.univ_nonempty fun a : Option ι => a.elim (-1) fun a => -(S a).hi (v a) (z a)
  mem v z t := by
    have := fun a => (S a).mem (v a) (z a) t
    simp [lt_neg (a := t), Option.forall, funext_iff] at this ⊢; grind
  lo_smul := by simp [lo_smul]
  hi_smul := by simp [hi_smul]
  trop_lo v := .sup' _ fun a _ => a.rec .zero fun a => ((S a).trop_lo (v a)).comp (isFn_apply a)
  trop_hi v := .neg (.sup' _ fun a _ => a.rec (.neg .one) fun a => (((S a).trop_hi (v a)).comp (isFn_apply a)).neg)
  finite R := (Finite.pi fun a => (S a).finite R).subset (image2_subset_iff.2 fun _ m _ t a _ => mem_image2_of_mem (mem_region_pi.1 m a) t)
  bounded v := by
    choose R h using fun a => (S a).bounded (v a)
    exact ⟨Finset.univ.sup R, fun z t m e => mem_region_pi.2 fun a => region_mono (Finset.le_sup (by simp)) (h a _ t m (congrFun e a))⟩
  exists_pick v := by choose z h using fun a => (S a).exists_pick (v a); exact ⟨z, funext h⟩

end Picking

namespace Mesh

variable (M : Mesh P Γ V) (ord : V → ℕ)

def below (k : ℕ) : P → ℝ := M.interp fun v => if ord v < k then 1 else 0

theorem below_mono (z) : Monotone (M.below ord · z) := fun _ _ _ => M.interp_le fun _ _ => by grind

structure IsTyped : Prop where
  depth : M.depth = 1
  smul (γ : Γ) (v) : ord (γ • v) = ord v
  inj {u v z} : 0 < M.hat u z → 0 < M.hat v z → ord u = ord v → u = v
  exists_top (v) : ∃ z, ∀ u, 0 < M.hat u z → u = v

namespace IsTyped

variable {M ord} (h : M.IsTyped ord) {v : V} {z : P} {t : ℝ}
include h

theorem below_succ (p : 0 < M.hat v z) : M.below ord (ord v + 1) z = M.below ord (ord v) z + M.hat v z := by
  classical
  rw [← M.interp_single, below, below, ← Pi.add_apply, ← map_add]
  exact M.interp_congr fun u q => by have := h.inj q p; simp only [Pi.add_apply]; grind

theorem existsUnique : (∃! v, t ∈ Ico (M.below ord (ord v) z) (M.below ord (ord v) z + M.hat v z)) ↔ t ∈ Ico 0 1 := by
  refine ⟨fun ⟨v, ⟨a, b⟩, _⟩ => ⟨(M.interp_nonneg (fun _ => by positivity) z).trans a, b.trans_le ?_⟩, fun ⟨a, b⟩ => existsUnique_of_exists_of_unique ?_ ?_⟩
  · rw [← h.below_succ (by linarith)]; exact (M.interp_le (b := fun _ => 1) fun _ _ => by grind).trans (by simp [h.depth])
  · obtain ⟨k, a, b⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := (t < M.below ord · z)) (by simpa [below]) ⟨(M.face z).sup ord + 1, by
      rw [below, M.interp_congr fun v p => ite_eq_left (Nat.lt_succ_of_le (Finset.le_sup (M.mem_face.2 p)))]; simpa [h.depth]⟩
    obtain ⟨v, p, rfl⟩ : ∃ v, 0 < M.hat v z ∧ ord v = k := by_contra fun n => a (b.trans_le (M.interp_le fun v p => by grind))
    exact ⟨v, not_lt.1 a, h.below_succ p ▸ b⟩
  · have k {u v} (p : 0 < M.hat u z) (l : ord u < ord v) := (h.below_succ p).ge.trans (M.below_mono ord z l)
    exact fun u v ⟨a, b⟩ ⟨c, d⟩ => h.inj (z := z) (by linarith) (by linarith) (le_antisymm (not_lt.1 fun l => by linarith [k (by linarith) l])
      (not_lt.1 fun l => by linarith [k (by linarith) l]))

theorem subset (m : t ∈ Ico (M.below ord (ord v) z) (M.below ord (ord v) z + M.hat v z)) : t ∈ Ico 0 1 := by
  refine ⟨(M.interp_nonneg (fun _ => by positivity) z).trans m.1, m.2.trans_le ?_⟩
  rw [← h.below_succ (by linarith [m.1, m.2])]; exact (M.interp_le (b := fun _ => 1) fun _ _ => by grind).trans (by simp [h.depth])

variable [Nonempty V]

theorem exists_pick (z t) : ∃ u, ∀ v, t ∈ Ico (M.below ord (ord v) z) (M.below ord (ord v) z + M.hat v z) ↔ t ∈ Ico 0 1 ∧ u = v := by
  by_cases m : t ∈ Ico 0 1
  · exact (h.existsUnique.2 m).imp fun u k v => ⟨fun a => ⟨m, (k.2 v a).symm⟩, fun a => a.2 ▸ k.1⟩
  · exact ⟨Classical.arbitrary V, fun v => iff_of_false (m ∘ h.subset) (m ·.1)⟩

def picking : Picking P Γ V :=
  have e z t := (h.exists_pick z t).choose_spec
  have p z {t} (m : t ∈ Ico 0 1) : 0 < M.hat (h.exists_pick z t).choose z := let ⟨_, _⟩ := (e z t _).2 ⟨m, rfl⟩; by linarith
  { pick z t := (h.exists_pick z t).choose
    lo v := M.below ord (ord v)
    hi v z := M.below ord (ord v) z + M.hat v z
    mem v z t := e z t v
    lo_smul := by simp [below, interp_smul, h.smul]
    hi_smul := by simp [below, interp_smul, h.smul]
    trop_lo v := by simpa [below] using M.isTrop_interp fun u => if ord u < ord v then 1 else 0
    trop_hi v := by simpa [below] using (M.isTrop_interp fun u => if ord u < ord v then 1 else 0).add (M.trop v)
    finite R := (M.finite R).subset (image2_subset_iff.2 fun z r _ m => ⟨z, r, p z m⟩)
    bounded v := (M.bounded v).imp fun _ k z _ m e => k z (e ▸ p z m)
    exists_pick v := (h.exists_top v).imp fun z k => k _ (p z (by simp)) }

@[simp] theorem hat_picking (v z) : h.picking.mesh.hat v z = M.hat v z := by simp [Picking.mesh_hat, picking, M.nonneg]

@[simp] theorem interp_picking (a z) : h.picking.mesh.interp a z = M.interp a z := by simp [interp_eq_finsum]

end IsTyped

end Mesh

end SteinbergRankThree.Bundles

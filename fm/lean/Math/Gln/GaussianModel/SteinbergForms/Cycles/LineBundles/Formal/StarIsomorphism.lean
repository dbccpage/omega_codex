import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.RankOneLattices

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Maass Set Equiv Filter Topology
open GaussianFoundations.Laurent (Op)
open scoped Pointwise Matrix

variable {K : Lin} [Tensor K] {G : DimGroup} {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] {B : Base K G ι} {X Y Z E X' Y' : Gen K}
  {x y : Op K} {u u' : (Op K)ˣ} {v w : ι → Width} {U : Set Site}

set_option linter.unusedSectionVars false

@[simps] def moveUnit (g : Perm Site) (u : (Op K)ˣ) : (Op K)ˣ := ⟨g • u.1, g • u⁻¹.1, by simp [← smul_mul'], by simp [← smul_mul']⟩

namespace Base
variable (B)

def Sends (X Y : Gen K) (x : Op K) : Prop := ∀ s ∈ X.ops, x * s ∈ B.cl Y.ops

def Iso (X Y : Gen K) (u : (Op K)ˣ) : Prop := B.Sends X Y u ∧ B.Sends Y X u⁻¹.1

def Pos (X : Gen K) (w : ι → Width) : Prop := ∃ P u, IsStar B.twigs P w ∧ B.Iso P X u

def IsUnitFractionIso (X Y : Gen K) : Prop := ∃ u u' : (Op K)ˣ, On X.sitesᶜ u.1.graph ∧ On Y.sitesᶜ u'.1.graph ∧ B.Iso X Y (u'⁻¹ * u)

theorem slow_mul_const (a : ℕ → Op K) (x) : ∀ᶠ Λ in B.slow, Λ (a · * x) = Λ a * x := by
  filter_upwards [B.slow_mul a fun _ => x, B.slow_const x] with Λ h k using h.trans (congrArg _ k)

theorem slow_const_mul (x) (a : ℕ → Op K) : ∀ᶠ Λ in B.slow, Λ (x * a ·) = x * Λ a := by
  filter_upwards [B.slow_mul (fun _ => x) a, B.slow_const x] with Λ h k using h.trans (by rw [k])

theorem slow_len_lim {x : α → ℕ → Op K} {c : ℕ → ℝ} {r} (m) (t : Tendsto c atTop (𝓝 r)) (h : ∀ᶠ n in atTop, B.len m (row (x · n)) ≤ c n) :
    ∀ᶠ Λ in B.slow, B.len m (row (Λ ∘ x)) ≤ r := eventually_le_const_iff_forall_gt_eventually_lt_const.2 fun _ l =>
  have ⟨_, a, b⟩ := exists_between l
  (B.slow_len m (EventuallyLE.trans h (t.eventually_le_const a))).mono fun _ h => h.trans_lt b

variable {B}

theorem Sends.comp (k : B.Sends Y Z y) (h : B.Sends X Y x) : B.Sends X Z (y * x) := fun s m => (mul_assoc y x s).symm ▸ mul_mem_cl (h s m) k

theorem Sends.smul (h : B.Sends X Y x) (g : Perm Site) : B.Sends (g • X) (g • Y) (g • x) :=
  forall_mem_image.2 fun s m => smul_mul' g x s ▸ (smul_mem_cl g).2 (h s m)

namespace Iso

theorem refl : B.Iso X X 1 := by simpa [Iso, Sends] using! subset_cl

variable (h : B.Iso X Y u)
include h

theorem symm : B.Iso Y X u⁻¹ := And.symm h

theorem trans (k : B.Iso Y Z u') : B.Iso X Z (u' * u) := ⟨k.1.comp h.1, h.2.comp k.2⟩

theorem smul (g : Perm Site) : B.Iso (g • X) (g • Y) (moveUnit g u) := ⟨h.1.smul g, h.2.smul g⟩

theorem twist (o : On E.sitesᶜ u.1.graph) (d : Disjoint (X.sites ∪ Y.sites) E.sites) : B.Iso (X * E) (Y * E) u :=
  ⟨cl_twist h.1 o (by sites), cl_twist h.2 (op_inv o) (by sites)⟩

theorem mul (k : B.Iso X' Y' u') (o : On X'.sitesᶜ u.1.graph) (d : Disjoint (X.sites ∪ Y.sites) X'.sites) (o' : On Y.sitesᶜ u'.1.graph)
    (d' : Disjoint Y'.sites Y.sites) : B.Iso (X * X') (Y * Y') (u' * u) := (h.twist o d).trans (by simpa only [mul_comm Y] using k.twist o' (by sites))

end Iso

theorem IsUnitFractionIso.exists_off (h : B.IsUnitFractionIso X Y) (c : U.Countable) (d : Disjoint U (X.sites ∪ Y.sites)) :
    ∃ u u' : (Op K)ˣ, On (X.sites ∪ U)ᶜ u.1.graph ∧ On (Y.sites ∪ U)ᶜ u'.1.graph ∧ B.Iso X Y (u'⁻¹ * u) := by
  obtain ⟨u, u', o, o', h⟩ := h
  obtain ⟨g, f, -, q⟩ := exists_move (x := Empty.elim) c (X.countable.union Y.countable) d nofun ![u.1, u'.1]
  have a := Gen.smul_eq fun s m => f s (.inl m); have b := Gen.smul_eq fun s m => f s (.inr m)
  have k {X : Gen K} {x : Op K} (e : g • X = X) (o : On X.sitesᶜ x.graph) (q : On Uᶜ (g • x).graph) : On (X.sites ∪ U)ᶜ (g • x).graph :=
    compl_union .. ▸ On.inter (by rw [← e, Gen.sites_smul, ← g.image_compl]; simpa) q
  exact ⟨moveUnit g u, moveUnit g u', k a o (q 0), k b o' (q 1), by simpa [a, b, Iso] using h.smul g⟩

theorem IsUnitFractionIso.mul (h : B.IsUnitFractionIso X Y) (k : B.IsUnitFractionIso X' Y') (d : Disjoint (X.sites ∪ Y.sites) (X'.sites ∪ Y'.sites)) : B.IsUnitFractionIso (X * X') (Y * Y') := by
  obtain ⟨u, u', o, o', h⟩ := h.exists_off (X'.countable.union Y'.countable) d.symm
  obtain ⟨W, l, c, q⟩ := On.exists_countable_family (S := (X'.sites ∪ Y'.sites)ᶜ) (X := ![u.1.graph, u'.1.graph])
    (Fin.forall_fin_two.2 ⟨On.mono o (by sites), On.mono o' (by sites)⟩)
  obtain ⟨v, v', p, p', k⟩ := k.exists_off ((X.countable.union Y.countable).union c) (by sites)
  refine ⟨v * u, u' * v', by rw [Gen.sites_mul]; exact op_mul (by sites) (by sites), by rw [Gen.sites_mul]; exact op_mul (by sites) (by sites), ?_⟩
  convert h.mul k (op_mul (op_inv (by sites)) (by sites)) (by sites) (op_mul (op_inv (by sites)) (by sites)) (by sites) using 1
  exact Units.ext (by simp [mul_assoc, (commute (y := v.1) (op_inv (u := u') (q 1)) (by sites)).left_comm])

theorem sends_of_len {κ : ℕ → Type} [∀ n, Fintype (κ n)] {y : ∀ n, κ n → Op K} (h : IsStar B.twigs X w) (m : ∀ n q, y n q ∈ X.ops)
    (l : ∀ n, widthVolume G (root n + w) ≤ B.len n (row (y n))) (k : ∀ n, ∃ T ⊆ Y.ops, T.Finite ∧
      (B.len n).size (ones (x • range (y n) ∪ u.1 • T)) ≤ (B.len n).size (ones T)) : B.Sends X Y (u⁻¹.1 * x) := fun s i n => by
  obtain ⟨T, t, f, k⟩ := k n
  have fin {S : Set (Op K)} (f : S.Finite) : (ones S).Finite := f.preimage (Equiv.funUnique Unit _).injective.injOn
  have := ((B.len n).bdd (fin (((finite_range (y n)).smul_set (a := x)).union (f.smul_set (a := u.1))))).image (row fun _ : Unit => u⁻¹.1)
  rw [← ones_smul, smul_set_union, smul_smul, smul_smul, Units.inv_mul, one_smul] at this
  refine Length.cl_subset (S := ones ((u⁻¹.1 * x) • range (y n))) (fun z m => ⟨ones T, fun _ m => t m, fin f,
    (this.1.subset (insert_subset (.inl m) fun _ => .inr)).2.trans (this.2.trans k)⟩) ?_
  rw [ones_smul]; exact Length.image_cl _ (h.subset_cl (m n) (l n)) ⟨fun _ => s, i, by ext1; simp [Matrix.mulVec]⟩

theorem isUnitFractionIso_of_factor {s : α → Stem K ι} {t : β → Stem K ι} {j} (h : Family B.twigs (Sum.elim s t)) (f : ∀ a, (Sum.elim s t a).factor = j)
    (w : ∑ a, (s a).width = ∑ a, (t a).width) : B.IsUnitFractionIso (∏ a, (t a).gen) (∏ a, (s a).gen) := by
  have p : IsStar B.twigs _ _ := ⟨α, inferInstance, s, ⟨(h.mem <| .inl ·), h.disjoint.comp_of_injective Sum.inl_injective⟩, rfl, rfl⟩
  have q : IsStar B.twigs _ (∑ a, (s a).wide) := ⟨β, inferInstance, t, ⟨(h.mem <| .inr ·), h.disjoint.comp_of_injective Sum.inr_injective⟩, rfl,
    by simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr] at f; ext1; simp [Stem.wide, f, Pi.single_apply, w]⟩
  choose a b oa ob na nb le using fun n : ℕ => B.near n h f w (Nat.one_div_pos_of_nat (n := n))
  choose κ _ y my ly using (B.vols_le · q)
  choose μ _ z mz lz using (B.vols_le · p)
  have norm {a : ℕ → Op K} (h : ∀ n : ℕ, 1 - 1 / (n + 1) ≤ ‖a n‖) : ∀ᶠ Λ in B.slow, ‖Λ a‖ = 1 := B.slow_norm (tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)) tendsto_const_nhds h fun n => rk_le_one (a n).range)
  have lim (m) := B.slow_len_lim (x := Sum.elim (fun q n => a n * y m q) fun q n => b n * z m q) m
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (widthVolume G (root m + ∑ a, (s a).wide))) ((eventually_ge_atTop m).mono fun n l => le n m l (by
      rintro (q | q); exacts [.inl ⟨_, my m q, rfl⟩, .inr ⟨_, mz m q, rfl⟩]))
  obtain ⟨Λ, ⟨na, nb⟩, ⟨oa, ob⟩, k⟩ := (((norm na).and (norm nb)).and (((B.slow_on (.of_forall oa)).and (B.slow_on (.of_forall ob))).and
    (eventually_countable_forall.2 fun m => (eventually_all.2 (B.slow_mul_const a <| y m ·)).and <| (eventually_all.2 (B.slow_mul_const b <| z m ·)).and (lim m)))).exists
  replace k (m) : (B.len m).size (ones (Λ a • range (y m) ∪ Λ b • range (z m))) ≤ widthVolume G (root m + ∑ a, (s a).wide) := by
    obtain ⟨e, f, l⟩ := k m
    simpa [← Length.size_cols, cols_row, Sum.comp_elim, Sum.range_eq, Function.comp_def, e, f, smul_set_range] using l
  obtain ⟨⟨u, e⟩, u', e'⟩ := And.intro (isUnit_of_norm na.ge) (isUnit_of_norm nb.ge)
  simp only [← e, ← e'] at k oa ob
  have x := sends_of_len (u := u') (x := u) q my ly fun n => ⟨_, range_subset_iff.2 (mz n), finite_range _, by rw [← cols_row, Length.size_cols]; exact (k n).trans (lz n)⟩
  have y := sends_of_len (u := u) (x := u') p mz lz fun n => ⟨_, range_subset_iff.2 (my n), finite_range _,
    by rw [union_comm, ← cols_row, Length.size_cols]; exact (k n).trans (ly n)⟩
  exact ⟨u, u', oa, ob, by simpa only [Iso, mul_inv_rev, inv_inv, Units.val_mul] using And.intro x y⟩

theorem exch (h : IsStar B.twigs X w) (k : IsStar B.twigs Y w) (d : Disjoint X.sites Y.sites) : B.IsUnitFractionIso X Y := by
  obtain ⟨⟨β, _, t, b, rfl, e⟩, α, _, s, a, rfl, rfl⟩ := And.intro h k
  replace d := (a.sum b d.symm).disjoint
  rw [← Fintype.prod_fiberwise (t · |>.factor), ← Fintype.prod_fiberwise (s · |>.factor)]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact ⟨1, 1, op_one, op_one, by simpa using Iso.refl⟩
  | cons j r n i =>
    rw [Finset.prod_cons, Finset.prod_cons]
    refine (isUnitFractionIso_of_factor (j := j) ⟨Sum.rec (fun _ => a.mem _) fun _ => b.mem _, ?_⟩ (Sum.rec (·.2) (·.2)) ?_).mul i ?_
    · simpa only [Pairwise, Function.onFun, Sum.elim_map] using! d.comp_of_injective (Subtype.val_injective.sumMap Subtype.val_injective)
    · rw [← Finset.sum_subtype {a | (s a).factor = j} (by simp) (s · |>.width), ← Finset.sum_subtype {a | (t a).factor = j} (by simp) (t · |>.width)]
      simpa [Finset.sum_filter, Stem.wide, Pi.single_apply, eq_comm (a := j)] using congrFun e.symm j
    replace d (p q) (a : (Sum.elim s t p).factor = j) (b : (Sum.elim s t q).factor ∈ r) := @d p q (by grind)
    simp only [Gen.sites_prod, disjoint_union_left, disjoint_union_right, disjoint_iUnion_left, disjoint_iUnion_right]
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr] at d; grind

theorem _root_.SteinbergForms.Twigs.IsStar.pos (h : IsStar B.twigs X w) : B.Pos X w := ⟨X, 1, h, .refl⟩

namespace Pos
variable (h : B.Pos X w)
include h

theorem nonneg : 0 ≤ w := have ⟨_, _, h, _⟩ := h; h.nonneg

theorem smul (g : Perm Site) : B.Pos (g • X) w := have ⟨_, _, h, i⟩ := h; ⟨_, _, h.smul g, i.smul g⟩

theorem exists_iso (k : B.Pos Y w) (c : U.Countable) (d : Disjoint U (X.sites ∪ Y.sites)) : ∃ u, B.Iso X Y u ∧ On Uᶜ u.1.graph := by
  obtain ⟨⟨P, _, p, a⟩, Q, _, q, b⟩ := And.intro h k
  obtain ⟨Z, z, e⟩ := B.exists_star p.nonneg (P.countable.union Q.countable)
  obtain ⟨⟨_, _, -, -, i⟩, _, _, -, -, j⟩ := And.intro (exch p z (by sites)) (exch z q (by sites))
  obtain ⟨u, i⟩ : ∃ u, B.Iso X Y u := ⟨_, ((a.symm.trans i).trans j).trans b⟩
  obtain ⟨g, f, -, o⟩ := exists_move (x := Empty.elim) c (X.countable.union Y.countable) d nofun fun _ : Unit => u.1
  exact ⟨moveUnit g u, by simpa only [Gen.smul_eq fun s m => f s (.inl m), Gen.smul_eq fun s m => f s (.inr m)] using i.smul g, o ()⟩

theorem exists_off (c : U.Countable) (d : Disjoint U X.sites) : ∃ P u, IsStar B.twigs P w ∧ B.Iso P X u ∧ Disjoint U P.sites ∧ On Uᶜ u.1.graph :=
  have ⟨P, p, e⟩ := B.exists_star h.nonneg c
  have ⟨u, i, o⟩ := p.pos.exists_iso h c (e.union_right d)
  ⟨P, u, p, i, e, o⟩

theorem mul (k : B.Pos Y v) (d : Disjoint X.sites Y.sites) : B.Pos (X * Y) (w + v) :=
  have ⟨Q, _, q, j, e, o⟩ := k.exists_off X.countable d
  have ⟨_, _, p, i, f, o'⟩ := h.exists_off Q.countable e.symm
  ⟨_, _, p.mul q f.symm, i.mul j o' (f.symm.union_left e) o d.symm⟩

theorem mem_of_star (c : U.Countable) (d : Disjoint U X.sites) (k : ∀ P (u : (Op K)ˣ), IsStar B.twigs P w → Disjoint U P.sites → On Uᶜ u.1.graph →
    (∀ E : Gen K, E.sites ⊆ U → ∀ s ∈ E.ops, s * x ∈ B.cl (E * X).ops → s * (u * x) ∈ B.cl (E * P).ops) → u * x ∈ B.cl P.ops) : x ∈ B.cl X.ops := by
  obtain ⟨P, u, p, i, e, o⟩ := h.exists_off c d
  refine u.mul_inv_cancel_left x ▸ mul_mem_cl (k P u⁻¹ p e (op_inv o) fun E l s m h => ?_) i.1
  rw [(commute (On.mono (E.on m) l) (op_inv o)).left_comm, mul_comm E]
  exact mul_mem_cl (mul_comm E X ▸ h) (i.twist (by sites) (by sites)).2

theorem depth (e : B.Pos E v) (d : Disjoint E.sites X.sites) (o : On E.sitesᶜ x.graph) (m : ∀ s ∈ E.ops, x * s ∈ B.cl (E * X).ops) : x ∈ B.cl X.ops := by
  obtain ⟨W, l, c, o⟩ := On.exists_countable o
  obtain ⟨Q, u, q, i, d', o'⟩ := e.exists_off (X.countable.union c) (by sites)
  refine h.mem_of_star Q.countable (by sites) fun P r p d o k => Base.depth q p d (op_mul o (by sites)) fun s n => k Q le_rfl s n ?_
  simpa [(commute (x := x) (On.inr ‹On W _›) o').left_comm, (commute (y := x) (Q.on n) (by sites)).eq] using
    mul_mem_cl (mul_mem_cl (i.1 s n) m) (i.twist (E := X) (by sites) (by sites)).2

end Pos
end Base
end SteinbergForms.Twigs

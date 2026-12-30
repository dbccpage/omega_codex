import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Jets
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.AlmostIdentityOperators
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.BlockLinearAlgebra
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.IteratedImprovement

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub Stage
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep IsProj Copies)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply onMap_diag hasMap_diag)
variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ α : Type} [Finite ι] [Finite κ] [Finite μ] [Fintype α] {S T : Set Site}

theorem exists_le_rank (X : K.Sub ι) {r : ℝ} (p : 0 ≤ r) (l : r ≤ rk X) : ∃ E ≤ X, rk E = r :=
  let ⟨_, s, o⟩ := exists_on X
  let ⟨E, _, _, _, _, _, _, h⟩ := Hall.exists_larger (G := ⊥) IsRich.out trivial trivial bot_le (by simpa) l s s (Class.bot _) o; ⟨E, h⟩

theorem len_act_ball_le {f : K.Map ι κ} {M} (h : f.act (ball 0) ≤ ball 0) (w : M ≲ ball 0) (t) : len (f.act M) (ball t) ≤ len M (ball t) :=
  have v : M ≲ ball t := by within
  (len_mono_right _ (by simpa using act_le_ball_add h (le_refl (ball t))) (v.act f)).trans (len_act_le f _ _ v)

theorem len_act_ball {f : K.Map ι κ} {g : K.Map κ ι} {M} (h : f.act (ball 0) ≤ ball 0) (k : g.act (ball 0) ≤ ball 0) (e : g.act (f.act M) = M)
    (w : M ≲ ball 0) (t) : len (f.act M) (ball t) = len M (ball t) :=
  (len_act_ball_le h w t).antisymm (by simpa only [e] using len_act_ball_le k ((w.act f).trans (.of_le h)) t)

theorem act_finsetSup {β : Type*} (f : K.Map ι κ) (s : Finset β) (M : β → K.Mod ι) : f.act (s.sup M) = s.sup fun j => f.act (M j) :=
  Finset.apply_sup_eq_sup_comp _ (act_sup f) (act_bot f)

theorem sum_act_le {u : α → K.Map ι κ} {M N} (h : ∀ j, (u j).act M ≤ N) : (∑ j, u j).act M ≤ N :=
  Finset.sum_induction u (·.act M ≤ N) (fun _ _ a b => (act_add_le ..).trans (sup_le a b)) (by simp) fun j _ => h j

theorem on_sum {u : α → K.Map ι κ} (h : ∀ j, On T (u j).graph) : On T (∑ j, u j).graph :=
  Finset.sum_induction u (On T ·.graph) (fun _ _ a b => by sites) (by sites) fun j _ => h j

theorem exists_map_of_rel (R : K.Sub (κ ⊕ μ)) (e : K.Map ι κ) (h : R.comap .inr = ⊥) (l : e.range ≤ R.map .fst) :
    ∃ f : K.Map ι μ, (∀ x, R.Rel (e x) (f x)) ∧ ∀ M, f.act M = (sub R).relImage (e.act M) := by
  have a : (R.relComp e.graph).map .fst = ⊤ := top_unique fun x _ => by
    exact mem_map_fst.2 (by simpa using mem_map_fst.1 (l (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)))
  have b : (R.relComp e.graph).comap .inr = ⊥ := by rw [← relImage_bot] at h ⊢; rw [← h]; ext; simp
  refine ⟨.ofGraph _ a b, fun x => ?_, fun M => ?_⟩
  · simpa using show (R.relComp e.graph).Rel x (Lin.Map.ofGraph _ a b x) from (Lin.Map.graph_ofGraph _ a b).le (Lin.Map.rel_graph.2 rfl)
  · rw [act_eq_relImage, act_eq_relImage, Lin.Map.graph_ofGraph, Hom.map_relComp, relImage_relComp]

structure Retract (e : K.Map ι ι) (f : K.Map κ κ) (u : K.Map ι κ) (d : K.Map κ ι) : Prop where
  up_le : u.act (ball 0) ≤ ball 0
  down_le : d.act (ball 0) ≤ ball 0
  down_up : d.comp u = e
  left_up : f.comp u = u
  up_right : u.comp e = u
  left_down : e.comp d = d
  down_right : d.comp f = d

theorem exists_retract {e : K.Map ι ι} {f : K.Map κ κ} (i : e.comp e = e) (j : f.comp f = f) (a : e.act (ball 0) ≤ ball 0)
    (b : f.act (ball 0) ≤ ball 0) (r : rk e.range ≤ rk f.range) : ∃ u d, Retract e f u d := by
  obtain ⟨E, l, k⟩ := exists_le_rank f.range (rk_nonneg e.range) r
  obtain ⟨β⟩ := nonempty_basis (M := lat E) (E := e.range) (by simp [k])
  obtain ⟨p, -, p₂, p₃⟩ := exists_proj_act (ball 0) E
  have iso : GraphIso β.rel ⊥ e.range ⊥ E := by simpa using β.iso
  obtain ⟨u, u₁, u₂⟩ := exists_map_of_rel β.rel e iso.slack β.source.ge
  obtain ⟨d, d₁, d₂⟩ := exists_map_of_rel β.rel.relSymm p iso.symm.slack (le_trans (by simpa using congr(span $p₃).le) iso.symm.source.ge)
  have m (x) : u x ∈ E := iso.target.le (mem_map_snd.2 ⟨_, u₁ x⟩)
  have F (x) : f (u x) = u x := by obtain ⟨y, -, h⟩ := Lin.Map.mem_image.1 (l (m x)); rw [← h]; exact congr($j y)
  have I (x) : e (e x) = e x := congr($i x)
  have D (x) : d (u x) = e x := sub_eq_zero.1 <| mem_bot.1 <| β.kernel.le <| by
    have := d₁ (u x)
    rw [p₂ _ (m x), rel_relSymm] at this
    rw [← relPreimage_bot]; simpa using this.sub (u₁ x)
  refine ⟨u.comp e, e.comp (d.comp f), ?_, ?_, by ext1; simp [F, D, I], by ext1; simp [F], by ext1; simp [I], by ext1; simp [I], by
    simp only [Lin.Map.comp_assoc, j]⟩
  · grw [act_comp, a, u₂, a, β.image, lat_le_ball]
  · grw [act_comp, act_comp, b, d₂, p₃, inf_comm, Hom.map_relSymm, relImage_relSymm]
    exact (act_mono _ (β.down_self.trans_le (lat_le_ball _))).trans a

theorem Retract.perm {e : K.Map ι ι} {f : K.Map κ κ} {u d} (h : Retract e f u d) (g) :
    Retract ((perm g).onMap e) ((perm g).onMap f) ((perm g).onMap u) ((perm g).onMap d) :=
  ⟨by simpa [move_act] using (move g).mono h.1, by simpa [move_act] using (move g).mono h.2, by simpa using congr((GaussianFoundations.perm g).onMap $(h.3)),
    by simpa using congr((GaussianFoundations.perm g).onMap $(h.4)), by simpa using congr((GaussianFoundations.perm g).onMap $(h.5)),
    by simpa using congr((GaussianFoundations.perm g).onMap $(h.6)), by simpa using congr((GaussianFoundations.perm g).onMap $(h.7))⟩

abbrev rep (ι : Type) [Finite ι] : Bop K →+* K.Map ι ι := (diag ι).comp Bop.val

theorem rep_comp (x y : Bop K) : (rep ι x).comp (rep ι y) = rep ι (x * y) := by rw [map_mul]; rfl
theorem perm_rep (g : Equiv.Perm Site) (x : Bop K) : (perm g).onMap (rep ι x) = rep ι (g • x) := by simp

theorem rep_act (x : Bop K) (M : K.Mod Unit) : (rep ι x).act (M.pow ι) = ((Bop.val x).act M).pow ι := by
  ext y
  simp only [mem_act, mem_pow, RingHom.comp_apply, onMap_diag, diag_apply]
  refine ⟨fun ⟨u, m, e⟩ i => ⟨_, m i, e ▸ rfl⟩, fun h => ?_⟩
  choose u m e using h
  exact ⟨(u · ()), m, funext fun i => congr($(e i) ())⟩

theorem rep_ball (x : Bop K) : (rep ι x).act (ball 0) = x.lattice.pow ι := by rw [← ball_pow, rep_act]; rfl

theorem rk_rep (x : Bop K) : rk (rep ι x).range = Nat.card ι * x.rank := by simpa [Bop.lattice, Bop.rank] using congr(rk (span $(rep_ball (ι := ι) x)))

variable [SteinbergRankThree.Datum]

theorem exists_retract_on {e f : Bop K} (p : IsProj e) (q : IsProj f) (c : S.Countable) (t : (T \ S).Infinite) (l : S ⊆ T) (x : e.On S) (y : f.On S)
    (r : Nat.card ι * e.rank ≤ Nat.card κ * f.rank) : ∃ u d, Retract (rep ι e) (rep κ f) u d ∧ On T u.graph ∧ On T d.graph := by
  obtain ⟨u, d, h⟩ := exists_retract (e := rep ι e) (f := rep κ f) (by rw [rep_comp, p.2])
    (by rw [rep_comp, q.2]) (diag_act_le p.1) (diag_act_le q.1) (by rwa [rk_rep, rk_rep])
  obtain ⟨R, n, a, b⟩ := Site.exists_large ((eventually_on u.graph).and (eventually_on d.graph))
  obtain ⟨g, f, s⟩ := exists_perm_into c n t
  replace s := s.trans (Set.union_subset (Set.inter_subset_right.trans l) le_rfl)
  refine ⟨(perm g).onMap u, (perm g).onMap d, ?_, by simpa using On.mono (On.image a g) s, by simpa using On.mono (On.image b g) s⟩
  simpa only [perm_rep, x.fixed f, y.fixed f] using h.perm g

theorem exists_blocks_fin (t : T.Infinite) {N : ℕ} {m : Fin N → ℝ} (p : ∀ j, 0 ≤ m j) (s : ∑ j, m j = 1) :
    ∃ π : Fin N → Bop K, Blocks T π ∧ ∑ j, π j = 1 ∧ ∀ j, (π j).rank = m j := by
  have h {e : Bop K} (q : IsProj e) (r : e.rank = ∑ j, m j) : ∃ π : Fin N → Bop K, Bop.Orth π ∧ ∑ j, π j = e ∧ ∀ j, (π j).rank = m j := by
    clear s
    induction N generalizing e with
    | zero => exact ⟨![], ⟨nofun, nofun⟩, by simpa using (Bop.rank_eq_zero.1 (by simpa using r)).symm, nofun⟩
    | succ N h =>
      rw [Fin.sum_univ_succ] at r
      have l : m 0 ≤ e.rank := r ▸ le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => p _)
      obtain ⟨S, s, o⟩ := e.exists_on
      obtain ⟨c, o', x, t⟩ := Bop.exists_proj_rank (K := K) s (div_nonneg (p 0) e.rank_nonneg) (div_le_one_of_le₀ l e.rank_nonneg)
      have k := o.commute o' disjoint_compl_right
      have k' := (Commute.one_right _).sub_right k
      have a : e.rank * c.rank = m 0 := t ▸ mul_div_cancel_of_imp' fun z => (z ▸ l).antisymm (p 0)
      obtain ⟨π, O, s, R⟩ := h (fun j => p j.succ) (q.mul x.compl k') <| by
        rw [o.rank_mul (Bop.On.one.sub o') disjoint_compl_right, Bop.rank_one_sub x.idem]; linarith
      have u (j) : e * c * π j = 0 := by
        rw [← show (∑ i, π i) * π j = π j by simpa using O.sum_mul j 1, s, ← mul_assoc, k.symm.mul_mul_mul_comm, mul_one_sub, x.idem]; simp
      have v (j) : π j * (e * c) = 0 := by
        rw [← show π j * ∑ i, π i = π j by simpa using O.mul_sum j 1, s, mul_assoc, k'.symm.mul_mul_mul_comm, one_sub_mul, x.idem]; simp
      exact ⟨Fin.cons (e * c) π, ⟨Fin.cases (q.mul x k) O.proj, by simpa [Pairwise, Fin.forall_fin_succ, u, v] using O.mul⟩,
        by simp [s, ← mul_add], Fin.cases ((o.rank_mul o' disjoint_compl_right).trans a) R⟩
  obtain ⟨π, o, e, r⟩ := h .one (by simp [s])
  choose R c x using fun j => (π j).exists_on
  obtain ⟨g, -, l⟩ := exists_perm_into Set.countable_empty (Set.countable_iUnion c) (T := T) (by simpa)
  exact ⟨_, ⟨o.perm g, fun j => (((x j).mono (Set.subset_iUnion R j)).perm g).mono (by simpa only [Set.inter_empty, Set.empty_union] using l)⟩,
    by simp [← Finset.smul_sum, e], by simpa⟩

theorem exists_blocks (t : T.Infinite) {m : α → ℝ} (p : ∀ j, 0 ≤ m j) (s : ∑ j, m j = 1) :
    ∃ π : α → Bop K, Blocks T π ∧ ∑ j, π j = 1 ∧ ∀ j, (π j).rank = m j :=
  let e := Fintype.equivFin α
  let ⟨π, o, s, r⟩ := exists_blocks_fin (K := K) t (fun j => p (e.symm j)) ((e.symm.sum_comp m).trans s)
  ⟨π ∘ e, ⟨⟨fun _ => o.proj _, o.mul.comp_of_injective e.injective⟩, fun _ => o.on _⟩, (e.sum_comp π).trans s, by simp [r]⟩

theorem exists_blocks_le (t : T.Infinite) {m : α → ℝ} (p : ∀ j, 0 ≤ m j) (s : ∑ j, m j ≤ 1) : ∃ π : α → Bop K, Blocks T π ∧ ∀ j, (π j).rank = m j :=
  let ⟨π, o, _, r⟩ := exists_blocks (K := K) t (m := fun j : Option α => j.elim (1 - ∑ j, m j) m) (Option.rec (sub_nonneg.2 s) p) (by simp)
  ⟨π ∘ some, ⟨⟨fun _ => o.proj _, o.mul.comp_of_injective (Option.some_injective _)⟩, fun _ => o.on _⟩, fun _ => r _⟩

theorem exists_retract_blocks {e π : α → Bop K} (p : Blocks S e) (q : Blocks S π) (c : S.Countable) (t : (T \ S).Infinite) (l : S ⊆ T)
    (r : ∀ j, Nat.card ι * (e j).rank ≤ Nat.card κ * (π j).rank) : ∃ u d, Retract (rep ι (∑ j, e j)) 1 u d ∧ On T u.graph ∧ On T d.graph ∧
      ∀ j, (rep κ (π j)).comp u = u.comp (rep ι (e j)) := by
  classical
  choose u d h x y using fun j => exists_retract_on (p.proj j) (q.proj j) c t l (p.on j) (q.on j) (r j)
  have z {β : Type} [Finite β] {π : α → Bop K} (q : Blocks S π) {i j} (n : i ≠ j) (x) : rep β (π i) (rep β (π j) x) = 0 := by
    rw [← Lin.Map.mul_apply, ← map_mul, q.mul n]; simp
  have a₁ (j x) : rep κ (π j) (u j x) = u j x := congr($((h j).left_up) x)
  have a₂ (j x) : u j (rep ι (e j) x) = u j x := congr($((h j).up_right) x)
  have a₃ (j x) : rep ι (e j) (d j x) = d j x := congr($((h j).left_down) x)
  have a₄ (j x) : d j (rep κ (π j) x) = d j x := congr($((h j).down_right) x)
  have b₁ (i j x) : rep κ (π i) (u j x) = if i = j then u j x else 0 := by split; exacts [‹i = j› ▸ a₁ .., by rw [← a₁ j, z q ‹_›]]
  have b₂ (i j x) : u i (rep ι (e j) x) = if i = j then u j x else 0 := by split; exacts [‹i = j› ▸ a₂ .., by rw [← a₂ i, z p ‹_›, map_zero]]
  have b₃ (i j x) : rep ι (e i) (d j x) = if i = j then d j x else 0 := by split; exacts [‹i = j› ▸ a₃ .., by rw [← a₃ j, z p ‹_›]]
  have b₄ (i j x) : d i (u j x) = if i = j then rep ι (e j) x else 0 := by
    split; exacts [‹i = j› ▸ congr($((h i).down_up) x), by rw [← a₄, b₁, ite_eq_right ‹_›, map_zero]]
  refine ⟨∑ j, u j, ∑ j, d j, ⟨sum_act_le fun j => (h j).1, sum_act_le fun j => (h j).2, ?_, rfl, ?_, ?_, rfl⟩, on_sum x, on_sum y, fun j => ?_⟩ <;>
    ext1 <;> simp [-RingHom.coe_comp, b₁, b₂, b₃, b₄]

theorem exists_pack (ι : Type) [Finite ι] {k : ℕ} (t : T.Infinite) (l : Nat.card ι < k) : ∃ P : K.Map ι (Fin k) →+ K.Map Unit Unit,
    (∀ x t, x.act (ball 0) ≤ ball t → (P x).act (ball 0) ≤ ball t) ∧ (∀ x S, On S x.graph → On (S ∪ T) (P x).graph) ∧
    (∀ x (a : Bop K), a.On Tᶜ → P ((rep _ a).comp x) = (Bop.val a).comp (P x)) ∧
    ∀ {β : Type} (s : Finset β) (x : β → K.Map ι (Fin k)) (t), (∀ j, On Tᶜ (x j).graph) → (∀ j, (x j).act (ball 0) ≲ ball 0) →
      k * len (s.sup fun j => (P (x j)).act (ball 0)) (ball t) = len (s.sup fun j => (x j).act (ball 0)) (ball t) := by
  have pos : (1 : ℝ) ≤ k := mod_cast by omega
  obtain ⟨U, -, u, r⟩ := Bop.exists_proj_rank (K := K) (r := (k : ℝ)⁻¹) Set.countable_empty (by simp) (inv_le_one_of_one_le₀ pos)
  have e : k * U.rank = 1 := by rw [r]; field_simp
  clear r
  wlog o : ∃ S ⊆ T, S.Countable ∧ (T \ S).Infinite ∧ U.On S generalizing U
  · obtain ⟨R, c, o⟩ := U.exists_on
    obtain ⟨S, s, n, a, b⟩ := exists_half t
    obtain ⟨g, -, l⟩ := exists_perm_into (T := S) Set.countable_empty c (by simpa)
    exact this (g • U) (u.perm g) (by simpa) ⟨S, s, n, b, (o.perm g).mono (l.trans (by simp))⟩
  obtain ⟨S, s, c, t, o⟩ := o
  obtain ⟨p, d, h, x, y⟩ := exists_retract_on (ι := Fin k) (κ := Unit) u .one c t s o .one (by simp [e])
  replace o := o.mono s
  obtain ⟨i⟩ : Nonempty (ι ↪ Fin k) := ⟨(Finite.equivFin ι).toEmbedding.trans (Fin.castLEEmb l.le)⟩
  let w := (Lin.Map.ofMat (.pull i)).comp d
  have W : w.act (ball 0) = (rep ι U).act (ball 0) := by
    have : d.act (ball 0) = (rep _ U).act (ball 0) := le_antisymm (by grw [← h.left_down, act_comp, h.down_le]) (by grw [← h.down_up, act_comp, h.up_le])
    rw [act_comp, this, ← act_comp]
    refine congr(Lin.Map.act $(comp_diag (S := ∅) (Class.HasMap.ofMat _) (by sites)) _).trans ?_
    rw [act_comp, act_ofMat, map_ball_of_section (.extend i) (by intros; ext; simp [i.injective])]; rfl
  refine ⟨.mk' (fun x => p.comp (x.comp w)) fun _ _ => by ext1; simp, fun x t l => ?_, fun z S o => ?_, fun z a o => ?_, fun s z t O b => ?_⟩
  · simpa [W] using act_le_ball_add h.up_le ((act_mono x (diag_act_le u.deep)).trans l)
  · exact Class.HasMap.comp (On.inr x) (.comp (On.inl o) (.comp (.ofMat _) (On.inr y)))
  · simpa [Lin.Map.comp_assoc] using congr(Lin.Map.comp $(comp_diag x o) (z.comp w))
  set M := s.sup fun j => (z j).act (ball 0)
  have B : M ≲ ball 0 := finsetSup_within_iff.2 fun j _ => b j
  have L : Lies Tᶜ M := Finset.sup_induction (by sites) (fun _ _ _ _ => by sites) fun j _ => by have := O j; sites
  have C (j) : (z j).act ((rep ι U).act (ball 0)) = (rep _ U).act ((z j).act (ball 0)) := by
    simpa using congr(Lin.Map.act $(comp_diag (x := U) (O j) (by simpa)) (ball 0))
  have A : (rep _ U).act M ≤ M := by
    rw [act_finsetSup]; exact Finset.sup_mono_fun fun j _ => C j ▸ act_mono _ (diag_act_le u.deep)
  have E : (rep _ U).act M = M ⊓ (sub (Bop.val U).range).pow _ := by
    rw [show (sub (Bop.val U).range).pow (Fin k) = (rep _ U).act (Lin.Sub.pow _ (sub ⊤)) by rw [rep_act, act_sub]]
    refine (le_inf A (act_mono _ (by simp))).antisymm fun v m => (mem_act _).2 ⟨v, m.1, ?_⟩
    obtain ⟨v, -, rfl⟩ := (mem_act _).1 m.2
    simpa using congr(sub.onMap (rep (Fin k) $u.idem) v)
  calc _ = k * len (p.act ((rep _ U).act M)) (ball t) := by simp only [M, act_finsetSup, AddMonoidHom.mk'_apply, act_comp _ p, act_comp w, W, C]
    _ = _ := by
      rw [len_act_ball h.up_le h.down_le (by rw [← act_comp, h.down_up, ← act_mul, ← map_mul, u.idem]) ((Within.of_le A).trans B), E,
        Hall.len_inf_pow M (ball t), ← mul_assoc]
      exact (congrArg (· * _) e).trans (one_mul _)

end SteinbergForms.Filling.Limit

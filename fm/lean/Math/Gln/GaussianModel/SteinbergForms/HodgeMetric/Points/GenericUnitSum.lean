import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub Filling
open SteinbergRankThree (Bop)
open Maass.Reduction.ValuationRanks.Valuations (poles)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {T : Set Site}

omit [SteinbergRankThree.Datum] in
theorem lattice_sub_le (a b : Bop K) : (a - b).lattice ≤ a.lattice ⊔ b.lattice := by rw [sub_eq_add_neg, ← b.lattice_neg]; exact Bop.lattice_add_le ..

theorem exists_fixed {S} {A B : Bop K} {g : Equiv.Perm Site} (s : g '' S ⊆ S) (a : A.On S) (b : B.On S) (a1 : ‖A‖ ≤ 1) (b1 : ‖B‖ ≤ 1)
    (o : A.On (g '' S)ᶜ) (r : A.rank ≤ 2⁻¹) : ∃ c : Bop K, c.On S ∧ ‖c‖ ≤ 1 ∧ B + A * g • c = c := by
  let F (c : Bop K) := B + A * g • c
  let Γ (c : Bop K) := (Bop.val c).graph
  have m (k) : (F^[k] 0).On S ∧ ‖F^[k] 0‖ ≤ 1 := Function.Iterate.rec (fun c : Bop K => c.On S ∧ ‖c‖ ≤ 1) ⟨.zero, by simp⟩ (fun c ⟨u, v⟩ =>
    ⟨b.add (a.mul ((u.perm g).mono s)), (IsUltrametricDist.norm_add_le_max ..).trans (max_le b1 (by simpa using norm_mul_le_of_le a1 (show ‖g • c‖ ≤ 1 by simpa)))⟩) k
  have D (c d) : dist (Γ c) (Γ d) = 2 * (c - d).rank := Lin.Map.dist_graph ..
  have l {c d : Bop K} (u : c.On S) (v : d.On S) : dist (Γ (F c)) (Γ (F d)) ≤ dist (Γ c) (Γ d) * 2⁻¹ := by
    grw [D, D, add_sub_add_left_eq_sub, ← mul_sub, ← smul_sub, ← (((u.sub v).perm g).commute o disjoint_compl_right).eq, ((u.sub v).perm g).rank_mul o disjoint_compl_right, Bop.rank_perm, mul_assoc, r]
    exact Bop.rank_nonneg _
  obtain ⟨R, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun k => Γ (F^[k] 0)) 2⁻¹ (dist (Γ 0) (Γ (F 0))) (by norm_num) fun k => by
    induction k with
    | zero => simp
    | succ k i => grw [pow_succ, ← mul_assoc, ← i, ← l (m _).1 (m _).1]; simp only [Function.iterate_succ_apply', le_rfl])
  obtain ⟨c, rfl⟩ : ∃ c : K.Map Unit Unit, c.graph = R := ⟨.ofGraph R
    ((isClosed_eq (f := Lin.Sub.map .fst) (by fun_prop) continuous_const).mem_of_tendsto t (.of_forall fun _ => Lin.Map.graph_total _))
    ((isClosed_eq (f := Lin.Sub.comap .inr) (by fun_prop) continuous_const).mem_of_tendsto t (.of_forall fun _ => Lin.Map.graph_functional _)), by simp⟩
  have i := pol_le_iff.1 <| (isClosed_le (f := fun R : K.Sub (Unit ⊕ Unit) => rk (poles red.toSpec R)) (by unfold poles; fun_prop) continuous_const).mem_of_tendsto t <|
    .of_forall fun k => pol_le_iff.2 (Bop.norm_le_one_iff.1 (m k).2)
  have on : (Bop.mk c ⟨0, i⟩).On S := (On.closed S _).mem_of_tendsto t (.of_forall (m · |>.1))
  refine ⟨_, on, Bop.norm_le_one_iff.2 i, Bop.val_injective (Lin.Map.graph_injective (tendsto_nhds_unique ?_ (t.comp (tendsto_add_atTop_nat 1))))⟩
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => by rw [Function.comp, Function.iterate_succ_apply']; exact l (m k).1 on)
    (zero_mul (2⁻¹ : ℝ) ▸ (tendsto_iff_dist_tendsto_zero.1 t).mul_const 2⁻¹))

theorem exists_odometer (t : T.Countable) : ∃ c : Bop K, ‖c‖ ≤ 1 ∧ ∀ a b : Bop K, a.On T → b.On T → Commute a b → a.lattice ≤ ball 0 → b.lattice ≤ ball 0 →
    a.lattice = ball 0 ∨ b.lattice = ball 0 → ball 0 ≤ (a + b * c).lattice := by
  obtain ⟨A, B, oa, ob, a1, b1, AA, BB, AB⟩ : ∃ A B : Bop K, A.On Tᶜ ∧ B.On Tᶜ ∧ ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ A * A = 0 ∧ B * B = 0 ∧ A * B + B * A = 1 := by
    obtain ⟨P⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := Fin 2) t
    have l (i j) : ‖P.u i * P.w j‖ ≤ 1 := by simpa using norm_mul_le_of_le (P.norm_u i) (P.norm_w j)
    have e (i j k l) : P.u i * P.w j * (P.u k * P.w l) = P.u i * (P.w j * P.u k) * P.w l := by simp only [mul_assoc]
    exact ⟨_, _, (P.on_u 0).mul (P.on_w 1), (P.on_u 1).mul (P.on_w 0), l .., l .., by simpa [e, P.w_u_ne, P.w_u, P.u_q] using P.sum⟩
  obtain ⟨S, s, cS, o⟩ := On.exists_countable_family (X := fun i => (Bop.val (![A, B] i)).graph) (Fin.forall_fin_two.2 ⟨oa, ob⟩)
  replace oa : A.On S := o 0
  replace ob : B.On S := o 1
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ (t.union cS)
  obtain ⟨g, into⟩ : ∃ g : Equiv.Perm Site, g '' (S ∪ Set.range u) ⊆ Set.range u := by
    obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 (cS.union (Set.countable_range u))
    exact (Site.exists_extend (cS.union (Set.countable_range u)) (inj.comp_injOn i)).imp fun g e => Set.image_subset_iff.2 fun s m => ⟨_, (e s m).symm⟩
  have half {A : Bop K} (h : A * A = 0) : A.rank ≤ 2⁻¹ := by
    have : (Bop.val A).range ≤ (Bop.val A).ker := Lin.Map.image_le_iff.1 (by rw [← Lin.Map.image_comp]; exact (congr((Bop.val $h).range).trans (by simp)).le)
    have k := (Bop.val A).rk_ker_add_range
    rw [Nat.card_unique, Nat.cast_one] at k; rw [Bop.rank]; linarith [rk_mono this]
  have d : g '' (S ∪ Set.range u) ⊆ Sᶜ := into.trans (by grind)
  obtain ⟨c, oc, c1, e⟩ := exists_fixed (into.trans Set.subset_union_right) (oa.mono Set.subset_union_left) (ob.mono Set.subset_union_left) a1 b1
    (oa.mono (Set.subset_compl_comm.1 d)) (half AA)
  have og := (oc.perm g).mono d
  have sq : c * c = g • c := by
    conv_lhs => rw [← e]
    simp only [mul_add, add_mul, mul_assoc, ← (ob.commute og disjoint_compl_right).eq, ← (oa.commute og disjoint_compl_right).left_comm]
    simp [← mul_assoc, AA, BB, ← add_mul, AB]
  suffices ∀ (k : ℕ) (a b : Bop K), a.On (S ∪ Set.range u)ᶜ → b.On (S ∪ Set.range u)ᶜ → Commute a b → a.lattice ≤ ball 0 → b.lattice ≤ ball 0 →
      a.lattice = ball 0 ∨ b.lattice = ball 0 → exc ⊤ (fib (a + b * c).lattice) ≤ 2⁻¹ ^ k from ⟨c, c1, fun a b p q m x y h => fib_eq_top.1 <| top_le_iff.1 <|
    excess_eq_zero₂.1 <| (exc_nonneg ..).antisymm' <| ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (by norm_num))
      (this · a b (p.mono (by grind)) (q.mono (by grind)) m x y h)⟩
  intro k
  induction k with intro a b p q m x y h
  | zero => exact (excess_le_rk₂ ..).trans (by simp)
  | succ k ih =>
  have back {a : Bop K} (p : a.On (S ∪ Set.range u)ᶜ) : (g⁻¹ • a).On (S ∪ Set.range u)ᶜ := (p.perm _).mono (by
    rintro _ ⟨s, m, rfl⟩ k; exact m (.inr (into ⟨_, k, by simp⟩)))
  have le {a : Bop K} (h : a.lattice ≤ ball 0) (b : Bop K) : (b * a).lattice ≤ b.lattice := (Bop.lattice_mul ..).trans_le (act_mono _ h)
  have eq {a : Bop K} (h : a.lattice = ball 0) (b : Bop K) : (b * a).lattice = b.lattice := by rw [Bop.lattice_mul, h]; rfl
  specialize ih (g⁻¹ • (a * a)) (g⁻¹ • -(b * b)) (back (p.mul p)) (back (q.mul q).neg)
    (((m.mul_left m).mul_right (m.mul_left m)).neg_right.map (MulSemiringAction.toRingHom _ _ g⁻¹))
    (by rw [Bop.lattice_perm, move_le_ball]; exact (le x _).trans x) (by rw [Bop.lattice_perm, move_le_ball, Bop.lattice_neg]; exact (le y _).trans y)
    (h.imp (fun h => by rw [Bop.lattice_perm, eq h, h, move_ball]) fun h => by rw [Bop.lattice_perm, Bop.lattice_neg, eq h, h, move_ball])
  replace ih : exc ⊤ (fib (a * a + -(b * b) * g • c).lattice) ≤ 2⁻¹ ^ k := by
    rwa [← smul_inv_smul g (_ + _), smul_add, smul_mul' _ _ (g • c), inv_smul_smul, Bop.lattice_perm, fib_move, ← (perm g).map_top, Emb.excess_hom_eq]
  rw [Bop.norm_le_one_iff] at a1 b1 c1
  have inc : (a * a + -(b * b) * g • c).lattice ≤ (a + b * c).lattice := by
    rw [← sq, neg_mul, ← sub_eq_add_neg, (oc.commute q disjoint_compl_right).symm.mul_mul_mul_comm, (m.mul_right (oc.commute p disjoint_compl_right).symm).mul_self_sub_mul_self_eq]
    exact le ((lattice_sub_le ..).trans (sup_le x ((le c1 b).trans y))) _
  obtain ⟨X, ox, rx, all⟩ : ∃ X : Bop K, X.On S ∧ X.rank ≤ 2⁻¹ ∧ X.lattice ≤ ball 0 ∧ ball 0 ≤ X.lattice ⊔ (a + b * c).lattice := by
    have E : (a + b * c) * A = A * a + B * A * b := by
      rw [← e, add_mul, mul_assoc b, add_mul, mul_assoc A, ← (oa.commute og disjoint_compl_right).eq, ← mul_assoc A, AA, zero_mul, add_zero,
        ((oa.mono Set.subset_union_left).commute p disjoint_compl_right).eq, (((ob.mul oa).mono Set.subset_union_left).commute q disjoint_compl_right).eq]
    have one : ball 0 ≤ A.lattice ⊔ (B * A).lattice := by rw [← Bop.lattice_one, ← AB]; exact (Bop.lattice_add_le ..).trans (sup_le_sup_right (le b1 A) _)
    obtain h | h := h
    · refine ⟨B, ob, half BB, b1, one.trans (sup_le ?_ (le_sup_of_le_left (le a1 B)))⟩
      rw [← eq h A, eq_sub_of_add_eq E.symm, sup_comm]; exact (lattice_sub_le ..).trans (sup_le_sup (le a1 _) ((le y _).trans (le a1 B)))
    refine ⟨A, oa, half AA, a1, one.trans (sup_le le_sup_left ?_)⟩
    rw [← eq h (B * A), eq_sub_of_add_eq' E.symm, sup_comm]; exact (lattice_sub_le ..).trans (sup_le_sup (le a1 _) (le x A))
  have i : Indep (fib X.lattice) (fib (a * a + -(b * b) * g • c).lattice) :=
    have l : (S ∪ Set.range u)ᶜ ⊆ Sᶜ := by simp
    ⟨S, Lies.fib ox.lattice, Lies.fib (((p.mul p).mono l).add (((q.mul q).neg.mono l).mul og)).lattice⟩
  grw [← fib_eq_top.2 all.2, fib_sup all.1, excess_sup_le₂, excess_self₃, add_zero, ← inc, excess_eq_rank_sub_rank_inf₂, i.rk_inf, pow_succ', ← ih]
  simp only [excess_eq_rank_sub_rank_inf₂, top_inf_eq, rk_top, Nat.card_unique, Nat.cast_one, ← mul_one_sub]
  exact mul_le_mul_of_nonneg_right ((rk_fib_le _).trans (by rwa [Bop.span_lattice])) (sub_nonneg.2 (rk_le_one _))

variable {n : ℕ} {Y : Forms n K} {D : Divisor n}

theorem exists_sum {α : Type*} (s : Finset α) {a : α → Y.Pt → Bop K} (h : ∀ i, a i ∈ Y.forms D) : ∃ e ∈ Y.forms D, ∀ y,
    (∀ t, (∀ i ∈ s, (a i y).lattice ≤ ball t) → (e y).lattice ≤ ball t) ∧
      ((∀ i ∈ s, (a i y).lattice ≤ ball 0) → ∀ i ∈ s, ball 0 ≤ (a i y).lattice → ball 0 ≤ (e y).lattice) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | cons i s _ ih =>
    obtain ⟨e, m, k⟩ := ih
    obtain ⟨⟨S, r, o⟩, T, t, o'⟩ := And.intro (Y.exists_on (h i)) (Y.exists_on m)
    obtain ⟨g, -, d⟩ := exists_perm_disjoint Set.countable_empty t r (by simp)
    obtain ⟨c, c1, u⟩ := exists_odometer (K := K) (r.union (t.image g))
    refine ⟨a i + g • e * fun _ => c, add_mem (h i) (Y.mul_mem' (Y.perm_mem g m) (Y.const_mem c)), fun y => ?_⟩
    simp only [Finset.forall_mem_cons]
    have l (t) (h : ∀ i ∈ s, (a i y).lattice ≤ ball t) : (g • e y).lattice ≤ ball t := by simpa using (k y).1 t h
    refine ⟨fun t h => (Bop.lattice_add_le ..).trans (sup_le h.1 (((Bop.lattice_mul ..).trans_le (act_mono _ (Bop.norm_le_one_iff.1 c1))).trans (l t h.2))), fun h => ?_⟩
    have := u (a i y) (g • e y) ((o y).mono Set.subset_union_left) (((o' y).perm g).mono Set.subset_union_right)
      ((o y).commute ((o' y).perm g) d) h.1 (l 0 h.2)
    exact ⟨fun p => this (.inl (h.1.antisymm p)), fun j m p => this (.inr ((l 0 h.2).antisymm (by simpa using (k y).2 h.2 j m p)))⟩

end SteinbergForms.Cover.Points

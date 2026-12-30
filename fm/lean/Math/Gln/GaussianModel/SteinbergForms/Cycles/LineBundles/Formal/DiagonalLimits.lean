import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.FiniteGeneration

noncomputable section
namespace SteinbergForms.Twigs.Base
open GaussianFoundations GaussianFoundations.Galois Maass Set Equiv Filter Topology Line
open GaussianFoundations.Laurent (Op)
open scoped Matrix Pointwise

variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {G : DimGroup} {ι a b c : Type} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b] [Fintype c]
  {B : Base K G ι} {U : Set Site} {E E' : B.Line}

theorem slow_mem {Q : ℕ → Gen K} {v : ℕ → ι → Width} {x z : ℕ → Op K} (e : E.ok) (t : Tendsto v atTop (𝓝 0))
    (h : ∀ n, IsStar B.twigs (Q n) (v n) ∧ x n ∈ (Q n).ops ∧ IsUnit (x n) ∧ Disjoint (Q n).sites E.sites ∧ x n * z n ∈ Line.Hom 1 (E * B.line (Q n) (v n))) :
    ∀ᶠ Λ in B.slow, Λ z ∈ Line.Hom 1 E := by
  choose q mx unit d mem using h
  obtain ⟨U, c, oz⟩ := exists_on_family (z · |>.graph)
  have cq := countable_iUnion (Q · |>.countable)
  obtain ⟨C, p, dc⟩ := B.exists_star (negPart_nonneg E.width) ((E.countable.union c).union cq)
  have ok : (E * B.line C _).ok := ⟨e, p.pos, by rw [sites_line]; sites⟩
  obtain ⟨X, u, s, dx, i, ou⟩ := Line.exists_star ok (neg_le_iff_add_nonneg'.1 (neg_le_negPart _)) cq
    (by rw [sites_mul, sites_line]; exact (disjoint_iUnion_left.2 d).union_right (by sites))
  generalize (E * B.line C _).width = w at s i
  choose κ _ y my ly using (B.vols_le · p)
  choose μ _ r mr lr using (B.vols_le · s)
  have le (m n) : B.len m (row (Sum.elim (fun k n => u⁻¹.1 * (z n * y m k)) (fun k _ => r m k) · n)) ≤ widthVolume G (root m + (v n + w)) := by
    have sub := subset_iUnion (Q · |>.sites) n
    have j : Disjoint (Q n).sites X.sites := by sites
    have k := (q n).mul s j
    obtain ⟨b, l⟩ := (k.bdd m).of_cl (ones_subset le_rfl m)
    rw [← Length.size_cols, cols_row, ← Length.size_smul _ (unit n) (by rw [← cols_row]; exact Length.bdd_cols _), ← k.size]
    refine (b.subset (preimage_mono (f := fun v : Unit → Op K => v ()) (smul_set_subset_iff.2 (forall_mem_range.2 ?_)))).2.trans l
    rintro (k' | k)
    swap; exact subset_cl ⟨j, mul_mem_mul (mx n) (mr m k)⟩
    refine (hom_line k.pos).le ?_
    have a := twist_mem (N := B.line C _) (mem n) p.pos (by simp only [sites_one, sites_mul, sites_line]; sites)
      (by rw [sites_line]; exact op_mul (by sites [(Q n).on (mx n)]) (by sites [oz n]))
    rw [one_mul, mul_right_comm E] at a
    have := comp_mem (i.twist (N := B.line (Q n) _) (q n).pos (by simp only [sites_mul, sites_line]; sites [d n]) (by rw [sites_line]; sites)).2
      (comp_mem a ((hom_line p.pos).ge (subset_cl (my m k'))))
    rwa [mul_comm (B.line X w), ← line_mul (q n).pos s.pos j, mul_assoc, ← (commute (On.mono ((Q n).on (mx n)) sub) (op_inv ou)).left_comm] at this
  filter_upwards [B.slow_on (.of_forall oz), eventually_countable_forall.2 fun m => (B.slow_len_lim m
    (((show Continuous fun v : ι → Width => widthVolume G (root m + (v + w)) by unfold widthVolume; fun_prop).tendsto 0).comp t) (.of_forall (le m))).and
    ((eventually_all.2 fun k => (B.slow_const_mul u⁻¹.1 (z · * y m k)).and (B.slow_mul_const z (y m k))).and (eventually_all.2 (B.slow_const <| r m ·)))] with Λ o h
  rw [← twist_iff (by rw [one_mul]; exact p.pos) ok (by rw [sites_line]; sites), one_mul, ← u.mul_inv_cancel_left (Λ z), ← one_mul (u⁻¹.1 * _)]
  refine comp_mem i.1 ((mem_line p.pos s.pos).2 (sends_of_len (u := 1) p my ly fun m => ⟨_, range_subset_iff.2 (mr m), finite_range _, ?_⟩))
  grw [← cols_row, Length.size_cols, ← lr]
  simpa [← Length.size_cols, cols_row, Sum.range_eq, Function.comp_def, (h m).2, smul_set_range, mul_assoc] using (h m).1

theorem exists_limit {z : ℕ → Op K} (w : ℕ → Op K) (V : ℕ → Set Site) (h : ∀ n, z n ∈ E.Hom E') :
    ∃ x ∈ E.Hom E', ∀ k, (∀ᶠ n in atTop, On (V k) (z n - w k).graph) → On (V k) (x - w k).graph := by
  suffices ∀ᶠ Λ in B.slow, Λ z ∈ E.Hom E' from
    have ⟨_, m, h⟩ := (this.and (eventually_countable_forall.2 fun k => (eventually_imp_distrib_left.2 (B.slow_on (x := z + fun _ : ℕ => -w k) (U := V k))).and
      ((B.slow_add z fun _ => -w k).and (B.slow_const (-w k))))).exists
    ⟨_, m, fun k => by simpa only [(h k).2, sub_eq_add_neg] using! (h k).1⟩
  by_cases ok : E.ok ∧ E'.ok
  swap; obtain rfl : z = fun _ => 0 := funext fun n => of_not_not (mt (h n).2 ok); exact (B.slow_const 0).mono (by simp +contextual)
  obtain ⟨U, c, o⟩ := exists_on_family (z · |>.graph)
  obtain ⟨N, n, w, d⟩ := B.exists_line (-E.width) ((E.countable.union E'.countable).union c)
  have a : (E * N).ok := ⟨ok.1, n, by sites⟩
  have b : (E' * N).ok := ⟨ok.2, n, by sites⟩
  obtain ⟨v, i, -⟩ := Line.exists_iso one_ok₂ a (by simp [w]) countable_empty (by simp)
  filter_upwards [B.slow_on (.of_forall o), B.slow_mul_const z v, slow_mem (z := (z · * v.1)) b tendsto_const_nhds fun k => ⟨.one, rfl, isUnit_one, by simp,
    by simpa [line_one] using comp_mem (twist_mem (h k) n (by sites) (by sites [o k])) i.1⟩] with Λ o e m
  exact (twist_iff a b (by sites)).1 (by simpa [e] using comp_mem m i.2)

variable (B) in
theorem exists_column (y : b → Op K) : ∃ c : b → Op K, (∀ q, B.const (c q).graph) ∧ marking₂ (row y) ≤ ‖∑ q, y q * c q‖ := by
  obtain ⟨C, c, i⟩ := B.rich.exists_isCompl (X := (mat (row y)).ker) (B.le_old trivial)
  obtain ⟨f, rfl, m⟩ := exists_mat_range (b := Unit) B.rich countable_empty c (by simp)
    (by linarith [rk_add_of_isCompl i, (mat (row y)).rk_ker_add_range, rk_le_card (mat (row y)).range])
  refine ⟨_, (m · () |>.1), le_of_eq (.trans ?_ (matrixRank_unit_eq_norm (row y * f)))⟩
  rw [marking₂, Lin.Map.range, ← i.sup_eq_top, Lin.Map.image_sup, Lin.Map.image_preimage]; simp [marking₂, mat_mul]

theorem slow_sum (f : b → Op K) (z : b → ℕ → Op K) (s : Finset b) : ∀ᶠ Λ in B.slow, Λ (fun n => ∑ j ∈ s, f j * z j n) = ∑ j ∈ s, f j * Λ (z j) := by
  induction s using Finset.cons_induction with
  | empty => exact B.slow_const 0
  | cons j s n i =>
    filter_upwards [i, B.slow_const_mul (f j) (z j), B.slow_add (f j * z j ·) fun n => ∑ j ∈ s, f j * z j n] with Λ a b c
    simpa only [Finset.sum_cons, a, b] using! c

theorem exists_lift {L : b → B.Line} {g : Matrix a b (Op K)} {f : Matrix a Unit (Op K)} (u : U.Countable) (h : ∀ E : B.Line, E.ok → (∀ j, (E.width j).Pos) →
    Disjoint U E.sites → length (Sum.elim (L · * E) fun _ => E) (g.fromCols f) ≤ length (L · * E) g) : ∃ z ∈ secs L, g *ᵥ z = (f · ()) := by
  obtain ⟨V, cv, o⟩ := exists_on_family fun p : _ × _ => (g.fromCols f p.1 p.2).graph
  choose Q q d using fun n => B.exists_star (fun j => (root_pos n j).le) ((u.union cv).union (countable_iUnion (L · |>.countable)))
  simp only [disjoint_union_left, disjoint_iUnion_left] at d
  choose x mx unit using (q · |>.exists_unit)
  have (n : ℕ) : ∃ z : b ⊕ Unit → Op K, (x n * z ·) ∈ secs (Sum.elim (L · * B.line (Q n) (root n)) fun _ => B.line (Q n) (root n)) ∧ g.fromCols f *ᵥ z = 0 ∧
      1 - 1 / (n + 1) ≤ ‖z (.inr ())‖ := by
    have pos : 0 < vol G (root n : ι → _) := (Finset.prod_pos fun j _ => G.vol_pos (root_pos n j)).trans_eq (vol_eq (q n).nonneg).symm
    replace h := h (B.line (Q n) (root n)) (q n).pos (root_pos n) (by simpa using (d n).1.1)
    obtain ⟨r, E, k, e, m, z, l⟩ := exists_kernel (Sum.elim (L · * B.line (Q n) (root n)) fun _ : Unit => B.line (Q n) (root n)) (g.fromCols f)
      (mul_pos pos (Nat.one_div_pos_of_nat (n := n)))
    have key := length_kernel m (.fromBlocks g 0 0 (1 : Matrix Unit Unit _))
    have one : IsMap (fun _ => B.line (Q n) (root n)) (fun _ => B.line (Q n) (root n)) (1 : Matrix Unit Unit _) := fun _ _ => B.lines.const_mem (q n).pos op_one op_one
    grw [(length_blocks _ _ _ _ 0).1, ← le_length (w := root n) one fun _ => le_rfl,
      show Matrix.fromBlocks g 0 0 (1 : Matrix Unit Unit (Op K)) * k = Matrix.fromRows (-f) (1 : Matrix Unit Unit (Op K)) * row (k (.inr ())) by
        ext1 (i | i) p
        exacts [by simpa [Matrix.mul_apply, add_eq_zero_iff_eq_neg] using congr($z i p), by simp [Matrix.mul_apply]],
      length_left, length_le (f := row (k (.inr ()))) (w := root n) (fun _ => m (.inr ())) fun _ => le_rfl] at key
    obtain ⟨_, mv, v, rfl⟩ := exists_unit one_ok₂ e.1 e.2
    obtain ⟨c, const, big⟩ := B.exists_column (k (.inr ()) · * v)
    classical
    grw [← matrixRank_mul_le_left _ (.diagonal fun _ => v⁻¹.1), show row (k (.inr ()) · * v.1) * Matrix.diagonal (fun _ : Fin r => v⁻¹.1) = row (k (.inr ())) by ext1; simp] at big
    obtain ⟨y, ey⟩ := unit n
    refine ⟨fun j => y⁻¹.1 * (k *ᵥ (v * c ·)) j, ?_, funext fun i => ?_, ?_⟩
    · simp only [← ey, y.mul_inv_cancel_left]
      exact m.image ⟨_, fun p => comp_mem mv ((mem_hom one_ok₂ one_ok₂).2 
        (.const (const p) (show On (Line.sites 1)ᶜ _ by simp))), rfl⟩
    · have e : (g.fromCols f *ᵥ k *ᵥ (v * c ·)) i = 0 := by rw [Matrix.mulVec_mulVec, z]; simp
      refine .trans (Finset.sum_congr rfl fun j _ => (commute (o (i, j)) (op_inv (ey ▸ On.compl ((Q n).on (mx n)) (d n).1.2))).left_comm _) ?_
      rw [← Finset.mul_sum]; exact mul_eq_zero_of_right _ e
    refine le_trans (le_of_mul_le_mul_left (by simp [← Op.rk_range] at key l ⊢; linarith) pos) (big.trans ?_)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_assoc] using matrixRank_mul_le (row fun _ : Unit => y.1) (row fun _ : Unit => y⁻¹.1 * (k *ᵥ (v * c ·)) (.inr ()))
  choose z m eq big using this
  have mem (j) : ∀ᶠ Λ in B.slow, Λ (z · (.inl j)) ∈ Line.Hom 1 (L j) := by
    by_cases ok : (L j).ok
    · exact slow_mem ok tendsto_root fun n => ⟨q n, mx n, unit n, ((d n).2 j).symm, m n (.inl j)⟩
    exact (B.slow_const 0).mono (by simp +contextual [fun n => (unit n).mul_right_eq_zero.1 (eq_zero (m n (.inl j)) (ok ·.1.1))])
  obtain ⟨Λ, mem, last, norm, zero, sum⟩ := ((eventually_all.2 mem).and <| (slow_mem (z := (z · (.inr ()))) one_ok₂ tendsto_root fun n =>
    ⟨q n, mx n, unit n, by simp, by simpa using m n (.inr ())⟩).and <| (B.slow_norm (r := 1) (tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)) tendsto_const_nhds big fun n => rk_le_one (z n _).range)).and <|
    (B.slow_const 0).and (eventually_all.2 fun i => slow_sum (g.fromCols f i) (fun j => (z · j)) .univ)).exists
  obtain ⟨y, my, e⟩ := exists_regular last rfl
  refine ⟨fun j => -(Λ (z · (.inl j)) * y), fun j => neg_mem (comp_mem (mem j) my), funext fun i => ?_⟩
  have := congr($((sum i).symm.trans ((congrArg Λ (funext fun n => congrFun (eq n) i)).trans zero)) * y)
  simpa [Matrix.mulVec, dotProduct, add_mul, Finset.sum_mul, mul_assoc, (isUnit_of_norm norm.ge).mul_eq_right.1 e, neg_eq_iff_add_eq_zero] using this

end SteinbergForms.Twigs.Base

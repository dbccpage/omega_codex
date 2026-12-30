import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.NearlyIsomorphicStars

noncomputable section
namespace SteinbergForms.Twigs.Stage.Star
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open GaussianFoundations.Laurent (Op)
open scoped Pointwise

variable {G : DimGroup} {ι α β γ κ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Finite γ] [Fintype κ]
  {X : Stage G ι} {j : ι} {ε c : ℝ} {v : ℕ} {B : X.Seq Unit} {P : X.Pad} {t : X.Star α} {ν s : X.Star β}

theorem Inside.len_le {R : X.Root} {Q : X.Pad} {y : κ → Op X.Big} (b : Inside B Q ν) (q : t.pad = Q) (h : t.Over j) (k : ν.Over j) (d : Disjoint P.sites Q.sites)
    (e : P.space = ν.core) (n : P.n = ν.pad.n) (u : ν.pad.sites ⊆ P.sites) (s : t.Suits R j v ν 0) (m : ∀ q, y q ∈ forms (P.ev * Q.ev) B)
    (l : (G.vol (R.width j + t.total - ν.total) + (v : ℝ)⁻¹) * ∏ k ∈ {j}ᶜ, G.vol (R.width k) < c) : R.len (row y) ≤ c := by
  subst q
  wlog o : Disjoint R.sites (P.sites ∪ t.pad.sites) generalizing R
  · obtain ⟨g, o⟩ := R.exists_move (P.countable.union t.pad.countable)
    exact (R.len_move g _).ge.trans (this (R := R.move g) ⟨s.1, s.2, s.3⟩ l o)
  have x := t.sees (R := R) (by sites)
  have tie : (P.mul _ d).Tied (t.starSequenceRelations R) R := ⟨by rwa [Pad.sites_mul], x.const, fun i _ p =>
    (x.thin i p).imp fun _ h => ⟨h.1, (excess_mono₃ le_rfl le_sup_right).trans h.2.1, h.2.2⟩⟩
  have z : 0 < ∏ k ∈ {j}ᶜ, G.vol (R.width k) := prod_pos fun k _ => G.vol_pos (R.width_pos k)
  obtain ⟨c', l, l'⟩ := exists_between ((lt_div_iff₀ z).2 l)
  refine le_of_mul_le_mul_right ((tie.len_le (x := row y) (C := c * R.unit) (fun _ => m) (fun i => by rw [Pad.sites_mul]; sites [b.on i])
    (fun i => by rw [Pad.mul_space, e]; exact b.le i) ?_).trans_eq (by simp)) R.unit_pos
  filter_upwards [b.eventually_excess_div_unit_le h k (d.mono_left u) (by sites) s l, (R.tendsto_unit.const_mul _).eventually_le_const
    (mul_lt_mul_of_pos_right ((lt_div_iff₀ z).1 l') R.unit_pos)] with i l e
  have r := (Tuple.subset_sites _ j).trans (R.subset i)
  have := (R.tuple i).unit_pos; have := (R.frame j i).unit_pos
  have f := excess_inf_sup_of_on_compl₂ (S := (R.frame j i).sites ∪ R.sitesᶜ) (N := B i ⊓ (R.frame j i).space) (A := t.tied R j i) (N' := ({j}ᶜ : Finset ι).inf (R.frame · i |>.space))
    (by sites [b.on i, (R.frame j i).on_space]) (by sites [t.on_tied (R := R) (j := j) i]) (Class.finsetInf _ fun k m => On.compl (Frame.on_space _)
      (((R.tuple i).disjoint (Ne.symm (by simpa using m))).union_left (disjoint_compl_left.mono_right ((Tuple.subset_sites ..).trans (R.subset i))))) (Class.bot _)
  rw [inf_assoc, ← inf_insert (f := (R.frame · i |>.space)), insert_compl_self, sup_bot_eq, excess_bot₂, Tuple.rk_finsetInf _ fun _ => Frame.on_space _] at f
  grw [← e, ← l, h.relations_eq_singleFactor, Tuple.space, f, Pad.mul_n, n, Nat.cast_mul, Tuple.unit, Fintype.prod_eq_mul_prod_compl j]
  simp only [Frame.rk_space, prod_mul_distrib, R.width_eq]
  exact le_of_eq (by field_simp)

theorem near [X.Rooted] (R : γ → X.Root) (h : t.Over j) (k : s.Over j) (d : Disjoint t.pad.sites s.pad.sites) (w : s.total = t.total) (p : 0 < ε) :
    ∃ u u' : Op X.Big, (X.field u.graph ∧ X.field u'.graph) ∧ On s.pad.sitesᶜ u.graph ∧ On t.pad.sitesᶜ u'.graph ∧ 1 - ε ≤ ‖u‖ ∧ 1 - ε ≤ ‖u'‖ ∧
      ∀ m, (R m).length.IsBoundedAbove (u • s.gen.ops ∪ u' • t.gen.ops) (widthVolume G ((R m).width + t.width) + ε) := by
  have w0 : 0 ≤ t.total := sum_nonneg fun _ _ => Leaf.width_nonneg _
  obtain ⟨η, z, small⟩ := (eventually_all.2 fun m => ((show Continuous fun η : ℝ => (G.vol ((R m).width j + ((fun _ => η) + t.total)) + η) *
    ∏ k ∈ {j}ᶜ, G.vol ((R m).width k) by fun_prop).tendsto' 0 (widthVolume G ((R m).width + t.width)) (by
      rw [widthVolume, Fintype.prod_eq_mul_prod_compl j, h.width_eq]
      exact congr($(by simp [← Pi.zero_def]) * $(prod_congr rfl (by simp +contextual))))).eventually_lt_const (lt_add_of_pos_right _ p)).exists_gt
  obtain ⟨W, W0, big⟩ := ((eventually_ge_atTop 0).and ((tendsto_ratio (G := G) (fun _ => η) ((fun _ => η) + t.total) η).eventually_const_lt
    (sub_lt_self 1 (half_pos p)))).exists
  have large {x : ℝ} (p : 0 < x) (y : ℝ) : ∀ᶠ v : ℕ in atTop, (v : ℝ)⁻¹ < x ∧ y < v :=
    (tendsto_inv_atTop_nhds_zero_nat.eventually_lt_const p).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop y)
  obtain ⟨v, v₁, v₂⟩ := ((eventually_all.2 fun a => large z (η + (t.total a + (t.total a + W)))).and (eventually_all.2 fun m => eventually_all.2 fun a =>
    large ((R m).width_pos j a) ((R m).width j a + (t.total a + (η + (t.total a + t.total a)))))).exists
  obtain ⟨n, n0, thin⟩ := ((eventually_ne_atTop 0).and (eventually_all.2 fun a =>
    (tendsto_const_div_atTop_nhds_zero_nat (t.total a)).eventually_lt_const (X.narrow_pos v))).exists
  have c₁ := t.pad.countable.union s.pad.countable
  obtain ⟨ν, f, wν, dν⟩ := X.exists_star (fun _ : Fin n => j) (w := fun _ a => t.total a / n) (fun _ a => div_nonneg (w0 a) n.cast_nonneg) c₁
  have tν : ν.total = t.total := by ext; rw [total]; simp [wν, mul_div_cancel₀, n0]
  have c₂ := ν.pad.countable.union c₁
  obtain ⟨M, wM, dM⟩ : ∃ M : X.Root, M.width = (fun _ _ => η) ∧ Disjoint M.sites (ν.pad.sites ∪ (t.pad.sites ∪ s.pad.sites)) :=
    have ⟨M, w⟩ := Rooted.out (X := X) fun _ => Width.pos_const.2 z; have ⟨g, d⟩ := M.exists_move c₂; ⟨M.move g, w, d⟩
  have ratio : 1 - ε / 2 < (G.vol (M.width j + (t.total + fun _ => W) - ν.total) - (v : ℝ)⁻¹) / G.vol (M.width j + (t.total + fun _ => W)) := by
    rw [tν, wM, add_sub_assoc, add_sub_cancel_left, ← add_assoc]
    exact big.trans_le (div_le_div_of_nonneg_right (by grw [(v₁ 0).1]) (G.vol_nonneg (add_nonneg (add_nonneg (fun _ => z.le) w0) fun _ => W0)))
  have suits : t.Suits M j v ν fun _ => W := ⟨by simp [wν, thin], fun a => by rw [tν, wM]; linarith [(v₁ a).1], fun a => by rw [tν, wM]; exact (v₁ a).imp_left le_of_lt⟩
  obtain ⟨Z, z₁, x₁⟩ := exists_cells h f (by sites) (by sites) (fun _ => W0) suits ratio
  obtain ⟨Z', z₂, x₂⟩ := exists_cells (R := M) k f (by sites) (by sites) (fun _ => W0) ⟨suits.1, w ▸ suits.2, w ▸ suits.3⟩ (w ▸ ratio)
  choose ψ fine m₁ m₂ using fun i => ((X.eventually_fine i (M.frame j i).width_pos).and (inter_mem (z₁ i) (z₂ i))).exists
  obtain ⟨q, -, hq⟩ := exists_leaves (fun _ : Unit => j) (w := fun _ => M.width j) (fun _ i => M.mem i j) (fun _ => fine) (by simp [M.width_eq])
    (fun _ i => (Tuple.subset_sites ..).trans (M.subset i)) (fun _ => M.countable) Subsingleton.pairwise c₂ fun _ => dM.symm
  specialize hq (); generalize q () = q at hq
  obtain ⟨dq, fq, wq, hq⟩ := hq
  obtain ⟨B, b, l₁⟩ := x₁ q (by sites) fq fun i => ⟨(hq i).1, (hq i).2 ▸ m₁ i⟩
  obtain ⟨B', b', l₂⟩ := x₂ q (by sites) fq fun i => ⟨(hq i).1, (hq i).2 ▸ m₂ i⟩
  clear x₁ x₂
  obtain ⟨P, e, nP, sP, dP, x⟩ := ν.exists_pad (q.countable.union c₁) (by sites)
  have form {Q Q' : X.Pad} {B} {d : Disjoint q.sites Q.sites} (b : Inside B (q.mul Q d) ν) (o : Q.sites ∪ Q'.sites ⊆ t.pad.sites ∪ s.pad.sites)
      (o' : Disjoint Q.sites Q'.sites) (l : ∀ᶠ i in X.𝒰, 1 - ε / 2 ≤ ν.pad.n i * ((q.mul Q d).n i * exc (B i) ((q.mul Q d).ker i))) :
      ∃ u : Op X.Big, X.field u.graph ∧ On Q'.sitesᶜ u.graph ∧ 1 - ε ≤ ‖u‖ ∧
        ∀ y ∈ forms Q'.ev Q'.space, u * y ∈ forms (P.ev * (q.ev * (Q.ev * Q'.ev))) fun i => B i ⊓ Q'.space i := by
    have j : Disjoint P.sites (q.mul Q d).sites := by rw [Pad.sites_mul]; sites
    have j' : Disjoint Q'.sites (P.mul _ j).sites := by simp only [Pad.sites_mul]; sites
    have on (i) : On (P.mul _ j).sites (B i) := On.mono (b.on i) (by grw [Pad.sites_mul P, sP])
    obtain ⟨u, m, o, r⟩ := Pad.exists_form (P := P.mul _ j) Q'.countable j' (fun i => ⟨b.const i, On.compl (on i) j', by rw [Pad.mul_space, e]; exact b.le i⟩)
      (sub_le_self 1 p.le) (x b (by rw [Pad.sites_mul]; sites) (by linarith) l)
    exact ⟨u, Pad.field_of_mem m, o, r, fun y n => by simpa only [Pad.mul, mul_assoc] using Pad.mul_mem m n j'.symm o on fun i => (Q'.chart i).on.1⟩
  obtain ⟨u, f₁, o₁, r₁, y₁⟩ := form b le_rfl d l₁
  obtain ⟨u', f₂, o₂, r₂, y₂⟩ := form b' (Set.union_comm ..).le d.symm l₂
  refine ⟨u, u', ⟨f₁, f₂⟩, o₁, o₂, r₁, r₂, fun m κ _ y hy => ?_⟩
  have d' : Disjoint q.star.pad.sites (t.sum s d).pad.sites := by rw [q.pad_star, sites_sum]; sites
  replace b : Inside (fun i => B i ⊓ s.pad.space i) (q.star.sum _ d').pad ν := by
    convert b.mul (Q := s.pad) (by rw [Pad.sites_mul]; sites) (by sites)
    simp only [pad_sum, q.pad_star, Pad.mul, mul_assoc, inf_assoc, sup_assoc]
  replace b' : Inside (fun i => B' i ⊓ t.pad.space i) (q.star.sum _ d').pad ν := by
    convert b'.mul (Q := t.pad) (by rw [Pad.sites_mul]; sites) (by sites)
    simp only [pad_sum, q.pad_star, Pad.mul, mul_assoc, inf_assoc, sup_assoc, mul_comm s.pad.ev, mul_comm (s.pad.n _), inf_comm (s.pad.space _), sup_comm (s.pad.ker _)]
  refine (b.sup b').len_le (v := v) rfl (Over.sum (fun _ => fq) (h.sum k d) d') f (by rw [sites_sum, sites_sum, q.pad_star]; sites) e nP sP
    ⟨suits.1, fun a => ?_, fun a => ?_⟩ (fun a => ?_) ((small m).trans_le' ?_)
  · simp only [total_sum, total_star, wq, wM, w, tν, Pi.add_apply]; linarith [(v₁ a).1, (R m).width_pos j a, show 0 ≤ t.total a from w0 a]
  · simpa [wq, wM, w, tν] using (v₂ m a).imp_left le_of_lt
  · simp only [pad_sum, q.pad_star, Pad.mul]
    obtain ⟨z, n, e⟩ | ⟨z, n, e⟩ := hy a <;> rw [← e]
    · exact forms_mono (fun _ => le_sup_left) (y₁ z (s.mem_forms n))
    exact forms_mono (fun _ => le_sup_right) (mul_comm s.pad.ev _ ▸ y₂ z (t.mem_forms n))
  simp only [total_sum, total_star, wq, wM, w, tν, add_sub_assoc, sub_self, add_zero]
  exact mul_le_mul_of_nonneg_right (by grw [(v₁ 0).1]) (prod_nonneg fun k _ => (G.vol_pos (Root.width_pos _ _)).le)

end SteinbergForms.Twigs.Stage.Star

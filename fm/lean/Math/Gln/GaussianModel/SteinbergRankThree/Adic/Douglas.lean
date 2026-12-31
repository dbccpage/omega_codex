import Gln.GaussianModel.SteinbergRankThree.Adic.BoundedOperators

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ α : Type} [Finite ι] [Finite κ] [Finite μ] {S : Set Site}

theorem exists_integral_graph {R : K.Sub (ι ⊕ κ)} (t : (red R).map .fst = ⊤) (r : rk R ≤ Nat.card ι) : ∃ c : K.Map ι κ, c.act (ball 0) ≤ ball 0 ∧ c.graph = R := by
  have p : rk (Reduction.ValuationRanks.Valuations.poles red.toSpec R) ≤ 0 := by simpa [Reduction.ValuationRanks.Valuations.rk_poles, t]
  have s : R.map .fst = ⊤ := red_eq_top.1 (top_unique (t.ge.trans (red.map_le ..)))
  have u : R.comap .inr = ⊥ := red_eq_bot.1 (bot_unique ((red.comap_le ..).trans (rk_eq_zero.1 (p.antisymm (rk_nonneg _))).le))
  exact ⟨.ofGraph R s u, pol_le_iff.1 (by simpa [Reduction.ValuationRanks.Valuations.pol] using p), by simp⟩

theorem exists_integral_section (R : K.Sub (ι ⊕ κ)) (h : ∀ x ∈ (ball 0 : K.Mod ι), ∃ y ∈ (ball 0 : K.Mod κ), (sub R).Rel x y) :
    ∃ c : K.Map ι κ, c.act (ball 0) ≤ ball 0 ∧ ∀ x, R.Rel x (c x) := by
  have t : (red R).map .fst = ⊤ := by
    rw [← fib_lat, ← fib_map _ (lat_le_ball _), fib_eq_top, lat, ← ball_prod]
    exact fun x m => mem_map_fst.2 ((h x m).imp fun y k => rel_inf.2 ⟨k.2, rel_prod.2 ⟨m, k.1⟩⟩)
  obtain ⟨C, e, d⟩ := exists_integral_compl (inf_le_left (a := R) (b := ker .fst))
  have z : (red (R ⊓ ker .fst)).map .fst = ⊥ := bot_unique ((red.map_le ..).trans (red_eq_bot.2 (bot_unique (map_le_iff.2 inf_le_right))).le)
  rw [← e, red_sup_of_disjoint d, Lin.Sub.map_sup, z, bot_sup_eq] at t
  have k : C ⊓ ker .fst = ⊥ := bot_unique (disjoint_of_red d (inf_le_inf_right _ (le_sup_right.trans e.le)) inf_le_left)
  obtain ⟨c, i, rfl⟩ := exists_integral_graph t (by simpa [← rk_exact .fst C, k] using rk_le_card _)
  exact ⟨c, i, fun x => (le_sup_right.trans e.le) (Lin.Map.rel_graph.2 rfl)⟩

theorem exists_comp_of_act_le {a : K.Map ι μ} {b : K.Map κ μ} (h : a.act (ball 0) ≤ b.act (ball 0)) :
    ∃ c : K.Map ι κ, c.act (ball 0) ≤ ball 0 ∧ b.comp c = a := by
  obtain ⟨c, i, r⟩ := exists_integral_section (b.graph.relSymm.relComp a.graph) fun x m => by simpa using (mem_act _).1 (h ((mem_act _).2 ⟨x, m, rfl⟩))
  exact ⟨c, i, Lin.Map.ext (by simpa using r)⟩

theorem exists_comp_of_preact_le {a : K.Map μ ι} {b : K.Map μ κ} (h : b.submodulePreimage (ball 0) ≤ a.submodulePreimage (ball 0)) :
    ∃ c : K.Map κ ι, c.act (ball 0) ≤ ball 0 ∧ c.comp b = a := by
  obtain ⟨e, -, f, i⟩ := exists_proj_act (ball 0) b.range
  obtain ⟨c, i, r⟩ := exists_integral_section (a.graph.relComp (b.graph.relSymm.relComp e.graph)) fun y m => by
    obtain ⟨m, k⟩ := i.le ((mem_act _).2 ⟨y, m, rfl⟩)
    obtain ⟨x, k⟩ : ∃ x, sub.onMap b x = sub.onMap e y := by simpa using k
    exact ⟨_, (mem_preact _).1 (h ((mem_preact _).2 (k ▸ m))), by simpa using ⟨x, k, rfl⟩⟩
  refine ⟨c, i, Lin.Map.ext fun x => ?_⟩
  obtain ⟨y, k, r⟩ : ∃ y, b y = b x ∧ a y = c (b x) := by simpa [f] using r (b x)
  have l : b.ker ≤ a.ker := by simpa using core.mono h
  simpa [sub_eq_zero, r] using @l (y - x) (by simp [k])

namespace Bop

theorem exists_lattice (M : K.Mod Unit) (w : M ≲ ball 0 := by within) : ∃ a : Bop K, a.lattice = M := by
  obtain ⟨⟨a, -, h⟩, e, -, -, k⟩ := And.intro (exists_act_lat (core_eq_bot w) rfl) (exists_proj_act (ball 0) (span M))
  have : (a * e).act (ball 0) = M := by rwa [act_mul, k, inf_comm]
  exact ⟨mk (a * e) (within_ball_iff.1 (this ▸ w)), this⟩

theorem exists_lattice_off (c : S.Countable) {M : K.Mod Unit} (m : Lies Sᶜ M) (w : M ≲ ball 0 := by within) : ∃ a : Bop K, a.On Sᶜ ∧ a.lattice = M := by
  obtain ⟨⟨a, e⟩, T, s, c', m⟩ := And.intro (exists_lattice M) (Lies.exists_countable m)
  obtain ⟨g, V, f, -, -, d, o⟩ := exists_perm_fresh c' c (val a).graph
  exact ⟨g • a, by rw [Bop.On, val_perm, ← Hom.map_graph]; sites, by rw [lattice_perm, e, Lies.fixed m f]⟩

theorem exists_near (f : K.Map Unit Unit) {ε : ℝ} (p : 0 < ε) : ∃ a : Bop K, rk (val a - f).range ≤ ε := by
  obtain ⟨t, l⟩ := ((tendsto_lead_atTop (f.submodulePreimage (ball 0))).eventually_const_lt (u := 1 - ε) (by simpa)).exists
  obtain ⟨A, h, r⟩ := exists_lat_le_lead t (f.submodulePreimage (ball 0))
  obtain ⟨e, -, i, k⟩ := exists_proj_act (ball 0) A
  refine ⟨mk (f * e) ⟨-t, ?_⟩, ?_⟩
  · rw [← act_le_iff, act_twist, twist_le_iff] at h; simpa [Divisible, k, lat, inf_comm] using h
  have : rk A ≤ rk (f * e - f).ker := rk_mono fun x m => by simp [i x m]
  have s := (f * e - f).rk_ker_add_range
  rw [← r, red.rk_eq] at l; rw [Nat.card_unique, Nat.cast_one] at s; rw [val_mk]; linarith

theorem exists_near_off (c : S.Countable) {f : K.Map Unit Unit} (o : On Sᶜ f.graph) {ε : ℝ} (p : 0 < ε) : ∃ a : Bop K, a.On Sᶜ ∧ rk (val a - f).range ≤ ε := by
  obtain ⟨a, l⟩ := exists_near f p
  obtain ⟨g, e, o⟩ := Maass.exists_perm_off c o (val a).graph
  rw [Hom.map_graph] at e o; rw [← (perm g).rk_eq] at l
  exact ⟨g • a, o, by simpa [Lin.Map.graph_injective e] using l⟩

variable [Datum] {a b : Bop K}

theorem exists_proj (X : K.Sub Unit) : ∃ e : Bop K, ‖e‖ ≤ 1 ∧ e * e = e ∧ (val e).range = X := by
  obtain ⟨e, m, f, k⟩ := exists_proj_act (ball 0) X
  have := k.trans_le inf_le_left
  exact ⟨mk e ⟨0, this⟩, norm_le_one_iff.2 this, ext (Lin.Map.ext fun x => f _ (m x)), by simpa using congr(span $k)⟩

theorem exists_proj_off (c : S.Countable) {X : K.Sub Unit} (o : On Sᶜ X) : ∃ e : Bop K, e.On Sᶜ ∧ ‖e‖ ≤ 1 ∧ e * e = e ∧ (val e).range = X := by
  obtain ⟨a, l, i, rfl⟩ := exists_proj X
  obtain ⟨g, e, o⟩ := Maass.exists_perm_off c o (val a).graph
  exact ⟨g • a, by simpa [Bop.On] using o, by simpa, by rw [← smul_mul', i], by simpa using e⟩

theorem lattice_mul_le (a : Bop K) (l : ‖b‖ ≤ 1) : (a * b).lattice ≤ a.lattice := (lattice_mul a b).trans_le (act_mono _ (norm_le_one_iff.1 l))

theorem lattice_le_iff : a.lattice ≤ b.lattice ↔ ∃ c : Bop K, ‖c‖ ≤ 1 ∧ a = b * c := by
  refine ⟨fun h => ?_, fun ⟨_, l, e⟩ => e ▸ lattice_mul_le b l⟩
  obtain ⟨c, i, e⟩ := exists_comp_of_act_le h
  exact ⟨mk c ⟨0, i⟩, norm_le_one_iff.2 i, ext e.symm⟩

theorem lattice_le_sup₂_iff {b' : Bop K} : a.lattice ≤ b.lattice ⊔ b'.lattice ↔ ∃ c c' : Bop K, ‖c‖ ≤ 1 ∧ ‖c'‖ ≤ 1 ∧ a = b * c + b' * c' := by
  refine ⟨fun h => ?_, fun ⟨_, _, l, l', e⟩ => e ▸ (lattice_add_le ..).trans (sup_le_sup (lattice_mul_le b l) (lattice_mul_le b' l'))⟩
  obtain ⟨c, i, e⟩ := exists_comp_of_act_le (a := val a) (b := (val b).copair (val b')) <| h.trans <| sup_le
    (by grw [← map_ball_le .inl, ← act_ofMat, ← act_comp]; exact (congrArg (Lin.Map.act · _) (by ext; simp)).le)
    (by grw [← map_ball_le .inr, ← act_ofMat, ← act_comp]; exact (congrArg (Lin.Map.act · _) (by ext; simp)).le)
  have k (m : Mat (Unit ⊕ Unit) Unit) : Divisible 0 ((Lin.Map.ofMat m).comp c) := by simpa [Divisible] using map_le_ball m i
  exact ⟨mk _ ⟨0, k .fst⟩, mk _ ⟨0, k .snd⟩, norm_le_one_iff.2 (k _), norm_le_one_iff.2 (k _), by ext; simp [← e]⟩

theorem lattice_le_sup_iff {s : Finset α} {b : α → Bop K} :
    (a.lattice ≤ s.sup fun j => (b j).lattice) ↔ ∃ c : α → Bop K, (∀ j, ‖c j‖ ≤ 1) ∧ a = ∑ j ∈ s, b j * c j := by
  classical
  refine ⟨fun h => ?_, fun ⟨_, l, e⟩ => e ▸ (lattice_sum_le ..).trans (Finset.sup_mono_fun fun j _ => lattice_mul_le _ (l j))⟩
  induction s using Finset.cons_induction generalizing a with
  | empty => exact ⟨0, by simpa using norm_le_of_lattice_le (a := a) (b := 0) (by simpa using h)⟩
  | cons j s n k =>
    obtain ⟨m, e⟩ := exists_lattice (s.sup fun j => (b j).lattice) (by simp [lattice_within])
    rw [Finset.sup_cons, ← e] at h
    obtain ⟨⟨x, y, l, l', rfl⟩, c, i, rfl⟩ := And.intro (lattice_le_sup₂_iff.1 h) (k e.le)
    refine ⟨fun k => if k = j then x else c k * y, fun k => ?_, ?_⟩
    · beta_reduce; split_ifs; exacts [l, by simpa using norm_mul_le_of_le (i k) l']
    · simp only [Finset.sum_cons, ite_true, Finset.sum_mul]; congr! 2 with k m; simp [ne_of_mem_of_not_mem m n, mul_assoc]

end Bop
end SteinbergRankThree

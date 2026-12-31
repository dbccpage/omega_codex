import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas

namespace SteinbergRankThree.Bop
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K]

section
variable {α κ μ : Type} [Finite κ] [Finite μ]

private def Solved (f g h : K.Map κ μ) (X Y Z : K.Sub μ) : Prop := 1 ≤ rk (f.preimage X ⊓ g.preimage Y ⊓ h.preimage Z)

private theorem closed (f g h : K.Map κ μ) (i j k : α) : IsClosedTest fun B : α → K.Sub μ => Solved f g h (B i) (B j) (B k) := by
  refine .congr (p := fun B => exc ((f.pair g).pair h).range (((B i).prod (B j)).prod (B k)) ≤ Nat.card κ - 1) (by is_test) fun B => ?_
  rw [le_sub_comm, ← Lin.Map.rk_preimage, Solved]; congr! 2; ext; simp

omit [ValuedField K] in
private theorem solved_iff (p : K.Map Unit κ) {f g h : K.Map (Unit ⊕ κ) μ} {X Y Z} (e : ∀ x y, f (Sum.elim x y) ∈ X ∧ g (Sum.elim x y) ∈ Y ↔ p x = y) :
    Solved f g h X Y Z ↔ ∀ x, h (Sum.elim x (p x)) ∈ Z := by
  have : f.preimage X ⊓ g.preimage Y = p.graph := by
    ext v; rw [← Sum.elim_comp_inl_inr v, Lin.Map.mem_graph, mem_inf, Lin.Map.mem_preimage, Lin.Map.mem_preimage]; exact e ..
  rw [Solved, this]
  refine ⟨fun l x => ?_, fun l => ?_⟩
  · have : p.graph ≤ h.preimage Z := inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (by simpa using l))
    exact Lin.Map.mem_preimage.1 (this (p.rel_graph.2 rfl))
  have : p.graph ≤ h.preimage Z := fun v m => by
    convert Lin.Map.mem_preimage.2 (l fun i => v (.inl i)); rw [Lin.Map.mem_graph.1 m]; ext (_ | _) <;> rfl
  simp [inf_eq_left.2 this]

private def IsSum : (_ _ _ : K.Sub (Unit ⊕ Unit)) → Prop :=
  Solved (κ := Unit ⊕ Unit ⊕ Unit) (.ofMat (.prod 1 .fst)) (.ofMat (.prod 1 .snd)) (.ofMat (.prod 1 (.fst + .snd)))

private def IsProd : (_ _ _ : K.Sub (Unit ⊕ Unit)) → Prop := 
  Solved (κ := Unit ⊕ Unit ⊕ Unit) (.ofMat .snd) (.ofMat (.prod 1 .fst)) (.ofMat (.prod 1 .snd))

private theorem isSum {a b c : Bop K} : IsSum (val a).graph (val b).graph (val c).graph ↔ c = a + b := by
  rw [IsSum, solved_iff ((val a).pair (val b)) (by simp [Lin.Map.mem_graph, funext_iff]), Bop.ext_iff, Lin.Map.ext_iff]; simp [Lin.Map.mem_graph, funext_iff]

private theorem isProd {a b c : Bop K} : IsProd (val a).graph (val b).graph (val c).graph ↔ c = a * b := by
  rw [IsProd, solved_iff ((val b).pair (val a * val b)) fun x y => ?_, Bop.ext_iff, Lin.Map.ext_iff]; · simp [Lin.Map.mem_graph]
  obtain ⟨u, v, rfl⟩ : ∃ u v, Sum.elim u v = y := ⟨_, _, Sum.elim_comp_inl_inr y⟩
  rw [and_comm]; simp +contextual [Lin.Map.mem_graph, Sum.elim_eq_iff]

private def Scaled (u : Bop K) (X Y : K.Sub (Unit ⊕ Unit)) : Prop := Solved 1 1 ((1 : K.Map Unit Unit).prod (val u)) X X Y

private theorem scaled (u a : Bop K) : Scaled u (val a).graph (val (u * a)).graph :=
  (solved_iff (val a) (by simp [Lin.Map.mem_graph])).2 (by simp [Lin.Map.mem_graph])

private theorem eq_of_scaled {u : (Bop K)ˣ} {a X} (h : Scaled u.1 X (val a).graph) (r : rk X ≤ 1) : (val (u⁻¹.1 * a)).graph = X := by
  have : ((1 : K.Map Unit Unit).prod (val u.1)).preimage (val (u.1 * (u⁻¹.1 * a))).graph = (val (u⁻¹.1 * a)).graph := by
    generalize u⁻¹.1 * a = b
    ext; simp [Lin.Map.mem_graph, (Lin.Map.isUnit_iff.1 (u.isUnit.map val)).1.eq_iff]
  rw [u.mul_inv_cancel_left] at this
  rw [Scaled, Solved, this, inf_idem, Lin.Map.preimage_one] at h
  exact (eq_of_le_of_rk_le inf_le_right (le_trans (by simp) h)).symm.trans (eq_of_le_of_rk_le inf_le_left (r.trans h))

theorem _root_.SteinbergRankThree.exists_testFilter [SaturatedField K] [Countable α] {T : Type} (l : Filter T) [l.NeBot] (X : T → α → K.Sub μ) (S : α → Set Site)
    (o : ∀ t a, On (S a) (X t a)) : ∃ F : Filter (α → K.Sub μ), CountableInterFilter F ∧ (∃ᶠ B in F, ∀ a, On (S a) (B a)) ∧
      ∀ ⦃p : (α → K.Sub μ) → Prop⦄, IsClosedTest p → (∀ᶠ t in l, p (X t)) → ∀ᶠ B in F, p B := by
  refine ⟨countableGenerate {s | IsClosedTest (· ∈ s) ∧ ∀ᶠ t in l, X t ∈ s}, inferInstance, fun n => ?_, fun p c e => CountableGenerateSets.basic ⟨c, e⟩⟩
  obtain ⟨C, h, c, n⟩ := mem_countableGenerate_iff.1 n
  have := c.to_subtype
  obtain ⟨B, o, m⟩ := SaturatedField.exists_forall S (fun (c : C) B => B ∈ c.1)
    (fun s => let ⟨t, h⟩ := (s.eventually_all.2 fun c _ => (h c.2).2).exists; ⟨X t, o t, h⟩) fun c => (h c.2).1
  exact n (fun s k => m ⟨s, k⟩) o

end

variable [Datum] [SaturatedField K]

theorem exists_limit {T : Type} (l : Ultrafilter T) (A : Subring (T → Bop K)) [Countable A] (h : ∀ X ∈ A, ∃ C, ∀ᶠ t in l, ‖X t‖ ≤ C)
    (S : A → Set Site) (o : ∀ X : A, ∀ᶠ t in l, (X.1 t).On (S X)) {G : Set (Equiv.Perm Site)} (c : G.Countable) : ∃ φ : A →+* Bop K, ∀ X : A,
      (φ X).On (S X) ∧ (∀ r, (∀ᶠ t in l, ‖X.1 t‖ ≤ r) → ‖φ X‖ ≤ r) ∧ (∀ r, (∀ᶠ t in l, (X.1 t).rank ≤ r) → (φ X).rank ≤ r) ∧
      (∀ a, (∀ᶠ t in l, X.1 t = a) → φ X = a) ∧ ∀ g ∈ G, ∀ Y : A, (∀ᶠ t in l, g • X.1 t = Y.1 t) → g • φ X = φ Y := by
  classical
  obtain ⟨x, o, e⟩ : ∃ x : T → A → Bop K, (∀ t X, (x t X).On (S X)) ∧ ∀ X, ∀ᶠ t in l, X.1 t = x t X :=
    ⟨fun t X => if (X.1 t).On (S X) then X.1 t else 0, fun _ _ => by beta_reduce; split_ifs <;> simp [*], fun X => (o X).mono fun _ o => by simp [o]⟩
  obtain ⟨F, _, s, k⟩ := exists_testFilter (l : Filter T) (fun t (p : A × Option ℚ) => (val (p.2.elim (x t p.1) fun q => (power K (-q)).1 * x t p.1)).graph)
    (fun p => p.2.elim (S p.1) fun _ => .univ) (by rintro t ⟨X, _ | _⟩; exacts [o t X, on_univ _])
  have inj {a b : Bop K} (e : (val a).graph = (val b).graph) : a = b := ext (Lin.Map.graph_injective e)
  have norm (X : A) (q : ℚ) (b : ∀ᶠ t in l, ‖X.1 t‖ ≤ (ℓ : ℝ) ^ (-q : ℝ)) : ∀ᶠ B in F, ∃ a : Bop K, Divisible q (val a) ∧ (val a).graph = B (X, none) := by
    have i := @k (fun B => rk (B (X, none)) ≤ 1 ∧ rk (B (X, some q)) ≤ 1 ∧ 1 ≤ rk ((red (B (X, some q))).map .fst)) (by is_test) <| by
      filter_upwards [b, e X] with t b e
      have := (pol_le_iff (a := val ((power K (-q)).1 * x t X))).2 (by simpa [twist_le_iff, e, Divisible] using norm_le_iff.1 b)
      simpa [Reduction.ValuationRanks.Valuations.pol_eq] using this
    filter_upwards [i, @k (fun B => Scaled (power K (-q)).1 (B (X, none)) (B (X, some q))) (closed ..) (.of_forall fun _ => scaled ..)] with B ⟨r, r', i⟩ s
    obtain ⟨a, d, e⟩ := exists_integral_graph (R := B (X, some q)) (eq_of_le_of_rk_le le_top (by simpa)) (by simpa)
    refine ⟨_, ?_, eq_of_scaled (a := mk a ⟨0, d⟩) (by rwa [val_mk, e]) r⟩
    rw [Divisible, ← twist_le_twist_iff (t := -q), ← act_scalarMap, ← act_mul, ← val_power, ← map_mul, Units.mul_inv_cancel_left]; simpa
  have rank (X : A) (q : ℚ) (b : ∀ᶠ t in l, (X.1 t).rank ≤ q) : ∀ᶠ B in F, dist (B (X, none)) (val (0 : Bop K)).graph ≤ 2 * q :=
    k (by is_test) (by filter_upwards [b, e X] with t b e; rw [dist_graph]; simpa [← e])
  have const (X : A) : ∀ᶠ B in F, ∀ a, (∀ᶠ t in l, X.1 t = a) → B (X, none) = (val a).graph := by
    obtain ⟨a, b⟩ | n := em (∃ a, ∀ᶠ t in l, X.1 t = a); swap; · exact .of_forall fun _ a b => (n ⟨a, b⟩).elim
    refine (@k (· (X, none) = (val a).graph) (by is_test) (by filter_upwards [b, e X] with t b e; simp [← e, b])).mono fun B e a' b' => ?_
    obtain ⟨t, rfl, rfl⟩ := (b.and b').exists; exact e
  have copy (X Y : A) (g : G) (b : ∀ᶠ t in l, g.1 • X.1 t = Y.1 t) : ∀ᶠ B in F, perm g (B (X, none)) = B (Y, none) :=
    k (by is_test) (by filter_upwards [b, e X, e Y] with t b e e'; simp [← e, ← e', ← b])
  have ring (X Y : A) : ∀ᶠ B in F, IsSum (B (X, none)) (B (Y, none)) (B (X + Y, none)) ∧ IsProd (B (X, none)) (B (Y, none)) (B (X * Y, none)) :=
    k (.and (closed ..) (closed ..)) <| by
      filter_upwards [e X, e Y, e (X + Y), e (X * Y)] with t a b c d; simp only [isSum, isProd]; simp [← a, ← b, ← c, ← d]
  have := c.to_subtype
  simp only [← eventually_imp_distrib_left, ← eventually_countable_forall (l := F)] at norm rank const copy ring
  obtain ⟨B, s, norm, rank, const, copy, ring⟩ := (s.and_eventually (norm.and (rank.and (const.and (copy.and ring))))).exists
  have (X : A) : ∃ a : Bop K, B (X, none) = (val a).graph := by
    obtain ⟨C, b⟩ := h X X.2
    obtain ⟨n, p⟩ := pow_unbounded_of_one_lt C one_lt
    exact (norm X (-n) (b.mono fun t b => by simpa using b.trans p.le)).imp fun _ h => h.2.symm
  choose φ e using this
  simp only [e, isSum, isProd, dist_graph] at norm rank const copy ring
  obtain ⟨φ, rfl⟩ : ∃ ψ : A →+* Bop K, ψ = φ := ⟨.mk' ⟨⟨φ, inj (const 1 1 (by simp))⟩, (ring · · |>.2)⟩ (ring · · |>.1), rfl⟩
  refine ⟨φ, fun X => ⟨by simpa [Bop.On, e] using s (X, none), fun r b => ?_, fun r b => ?_,
    fun a b => inj (const X a b), fun g m Y b => inj (by simpa using copy X Y ⟨g, m⟩ b)⟩⟩
  · refine norm_le_of_forall ((norm_nonneg _).trans b.exists.choose_spec) fun t p => .of_forall_lt fun u v => ?_
    obtain ⟨q, v, w⟩ := exists_rat_btwn v
    obtain ⟨a, d, e⟩ := norm X q (b.mono fun _ b => (b.trans p.le).trans (Real.rpow_le_rpow_of_exponent_le one_lt.le (neg_le_neg w.le)))
    obtain rfl := inj e; exact d.mono v.le
  · exact le_of_forall_lt_rat_imp_le fun q p => by simpa using rank X q (b.mono fun _ b => b.trans p.le)

theorem exists_limit_free {T β : Type} [Countable β] (l : Filter T) [l.NeBot] (X : T → β → Bop K) (h : ∀ n, ∃ C, ∀ᶠ t in l, ‖X t n‖ ≤ C) :
    ∃ x : β → Bop K, (∀ n a, (∀ t, X t n = a) → x n = a) ∧ ∀ p r, (∀ᶠ t in l, ‖FreeRing.lift (X t) p‖ ≤ r) → ‖FreeRing.lift x p‖ ≤ r := by
  let ψ := RingHom.pi fun t => FreeRing.lift (X t)
  have := ψ.rangeRestrict_surjective.countable
  have b (p) : ∃ C, ∀ᶠ t in l, ‖ψ p t‖ ≤ C := p.induction_on ⟨1, by simp⟩ (by simpa [ψ])
    (fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, (h.and k).mono fun _ h => by rw [map_add]; exact norm_add_le_of_le h.1 h.2⟩)
    fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, (h.and k).mono fun _ h => by rw [map_mul]; exact norm_mul_le_of_le h.1 h.2⟩
  obtain ⟨φ, k⟩ := exists_limit (.of l) ψ.range (by rintro _ ⟨p, rfl⟩; exact (b p).imp fun _ => (Ultrafilter.of_le l ·)) (fun _ => .univ)
    (fun _ => .of_forall fun _ => on_univ _) Set.countable_empty
  refine ⟨FreeRing.lift.symm (φ.comp ψ.rangeRestrict), fun n a e => (k (ψ.rangeRestrict (.of n))).2.2.2.1 a (by simp [ψ, e]), fun p r b => ?_⟩
  rw [Equiv.apply_symm_apply]; exact (k _).2.1 r (Ultrafilter.of_le l b)

theorem exists_solution {α β : Type} [Countable α] [Countable β] (s : α → Finset β) (a : α → β → Bop K) (b : α → Bop K)
    (h : ∀ F : Finset α, ∃ x : β → Bop K, (∀ n, ‖x n‖ ≤ 1) ∧ ∀ m ∈ F, ‖∑ n ∈ s m, a m n * x n + b m‖ ≤ 1) :
    ∃ x : β → Bop K, (∀ n, ‖x n‖ ≤ 1) ∧ ∀ m, ‖∑ n ∈ s m, a m n * x n + b m‖ ≤ 1 := by
  choose X i h using h
  obtain ⟨y, e, e'⟩ : ∃ y : α × β ⊕ α → Bop K, (∀ m n, y (.inl (m, n)) = a m n) ∧ ∀ m, y (.inr m) = b m := ⟨Sum.elim (fun p => a p.1 p.2) b, by simp⟩
  have d : ∀ n, ∃ C : ℝ, ∀ᶠ F in atTop, ‖Sum.elim (X F) y n‖ ≤ C := by
    rintro (n | n); exacts [⟨1, by simp [i]⟩, ⟨‖y n‖, by simp⟩]
  obtain ⟨x, c, k⟩ := exists_limit_free atTop (fun F => Sum.elim (X F) y) d
  replace c n : x (.inr n) = y n := c _ _ (by simp)
  refine ⟨fun n => x (.inl n), fun n => by simpa using k (.of (.inl n)) 1 (by simp [i]), fun m => ?_⟩
  have := k (∑ n ∈ s m, FreeRing.of (.inr (.inl (m, n))) * FreeRing.of (.inl n) + FreeRing.of (.inr (.inr m))) 1
  simp only [map_add, map_sum, map_mul, FreeRing.lift_of, Sum.elim_inl, Sum.elim_inr, c, e, e'] at this
  exact this ((eventually_ge_atTop {m}).mono fun F l => h F m (by simpa using l))

instance instCompleteSpace : CompleteSpace (Bop K) := Metric.complete_of_cauchySeq_tendsto fun u h => by
  obtain ⟨C, b⟩ := h.norm_bddAbove
  obtain ⟨x, c, k⟩ := exists_limit_free atTop (fun t (n : Option ℕ) => u (n.getD t)) fun n => ⟨C, .of_forall fun _ => b ⟨_, rfl⟩⟩
  refine ⟨x none, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_⟩
  obtain ⟨N, h⟩ := Metric.cauchySeq_iff.1 h ε p
  filter_upwards [eventually_ge_atTop N] with n l
  simpa [dist_eq_norm, c (some n) (u n) fun _ => rfl] using k (.of (some n) - .of none) ε
    ((eventually_ge_atTop N).mono fun m l' => by simpa [dist_eq_norm] using (h n l m l').le)

end SteinbergRankThree.Bop

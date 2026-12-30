import Gln.GaussianModel.SteinbergForms.Descent.Shadows.BaseChange

noncomputable section
namespace SteinbergForms.Descent.Shadow.Nice
open GaussianFoundations GaussianFoundations.Galois Maass Real Finset Weight Kernel Filter

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {I : Type} [DecidableEq I] [Fintype I] {w w' : Weight I} {G G' : Cx Ω (Finset I)} {J : Finset I}
  {C : CoinSiteAssignment Ω I} {Z : Set Site} {θ M R δ : ℝ}

variable (Ω) in
include Ω in
theorem exists_turn {T : Table I} (h : w.IsStable) (t : Fits (w.mul w' J) univ θ T.p) (b : ∀ S, |(w' S).1| ≤ M) {u : I → ℝ} (r : ‖u‖ ≤ R) :
    ∃ r ∈ Set.Icc 0 (M * (2 * R + 1) ^ Fintype.card I), ∃ ψ, ∀ S ⊆ J, ∀ n : ℤ,
      T.h (n + #(J \ S)) (J.piecewise (vertex S) u) = r * (w S).1 * bump ((w S).2 - ψ - n * π) := by
  obtain ⟨c, l, e⟩ : ∃ c : ℂ, ‖c‖ ≤ M * (2 * R + 1) ^ Fintype.card I ∧
      ∀ S ⊆ J, T.p (J.piecewise (vertex S) u) = (-1) ^ #(J \ S) * (w S).1 * (c.re * sin ((w S).2 - θ) + c.im * cos ((w S).2 - θ)) := by
    revert u
    refine @norm_le _ _ _ _ _ _ _ _ _ ((abs_nonneg _).trans (b ∅))
      (fun R => ⟨((-1) ^ #(J ∪ R)ᶜ * (w' (R \ J)).1) • .exp ((w' (R \ J)).2 * .I), by simp [b], fun S m => ?_⟩) fun u l a b x y S m => ?_
    · rw [show J.piecewise (vertex S) (vertex R) = vertex (S ∪ R \ J) by ext; simp [Finset.piecewise, vertex]; grind, t _ (subset_univ _), Weight.mul,
        show (S ∪ R \ J) ∩ J = S by grind, show (S ∪ R \ J) \ J = R \ J by grind, show univ \ (S ∪ R \ J) = J \ S ∪ (J ∪ R)ᶜ by ext; simp; grind,
        card_union_of_disjoint (by simp +contextual [Finset.disjoint_left])]
      simp only [add_sub_right_comm, sin_add, Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
    · have := (T.restrict Jᶜ (vertex S)).affine.interpolate u l (a := -1) (b := 0) (by simp)
      simp only [Table.restrict_p, piecewise_compl] at this
      rw [this, x S m, y S m]; simp; ring
  have f : Fits (w.turn ‖c‖ 0) J (θ - c.arg) (T.restrict J u).p := fun S m => by
    rw [Table.restrict_p, e S m, ← c.norm_mul_cos_arg, ← c.norm_mul_sin_arg]; simp only [Weight.turn, add_zero, ← sub_add, sin_add]; ring
  obtain ⟨m, d⟩ := (h.turn _ (norm_nonneg c)).exists_shift Ω f
  simp only [Fits, Table.restrict_p, Table.restrict_deg, Weight.turn, add_zero] at f d
  refine ⟨_, ⟨norm_nonneg c, l⟩, θ - c.arg - m * (2 * π), fun S s => h_add_eq_mul_bump (mul_nonneg (norm_nonneg c) (weight_nonneg h S)) ?_⟩
  rw [← sub_add, sin_add_int_mul_two_pi, add_div, show m * (2 * π) / π = (2 * m : ℤ) by push_cast; field, Int.floor_add_intCast]
  exact ⟨f S s, fun n => by rw [d S s n]; ring⟩

theorem cone_comap (K : Kernel Ω I I) {f : (I → ℤ) →+ I → ℤ} (m : Monotone f) (s : Form Ω I) (C) (h : f s.width = s.width ∧ ∀ c, f (s.exp c) = s.exp c) :
    Nonempty (((K.comap f m 0).cone s C).Iso ((K.cone s C).comap f m 0)) := by
  refine ⟨.refl (K.κ × s.α ⊕ K.κ), 1, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h]

theorem test_comap (K : Kernel Ω I I) {f : (I → ℤ) →+ I → ℤ} (m : Monotone f) (s : I → Form Ω I) :
    ∀ l : List I, (∀ k ∈ l, f (s k).width = (s k).width ∧ ∀ c, f ((s k).exp c) = (s k).exp c) → Nonempty (((K.comap f m 0).test s l).Iso ((K.test s l).comap f m 0))
  | [], _ => ⟨.refl _⟩
  | k :: l, h => ⟨((test_comap K m s l fun k m => h k (.tail _ m)).some.cone _ _).trans (cone_comap _ m _ _ (h k (.head _))).some⟩

variable (C G G' J) in
structure _root_.SteinbergForms.Descent.CoinSiteAssignment.Factors : Prop where
  left : G.In C.cls
  right : G'.In C.cls
  inter (n S) : G.sub n S = G.sub n (S ∩ J)
  sdiff (n S) : G'.sub n S = G'.sub n (S \ J)
  apart : ∃ Z, (G.In fun _ => On Z) ∧ G'.In fun _ => On Zᶜ

abbrev absorb (D : Datum Ω I I) (J : Finset I) (G : Cx Ω (Finset I)) (Z : Set Site) : Datum Ω I I :=
  { D with K := ((D.test J).eval G ∅).comap _ (subst_mono fun l => if l ∈ J then none else some l) 0, Z }

theorem h_absorb {D : Datum Ω I I} (s : D.Sound C id univ) (f : C.Factors G G' J) (n) : (absorb D J G Z).h Jᶜ 0 ∅ n G' = D.h univ 0 ∅ n (G'.mul G) := by
  have a := (test_comap ((D.test J).eval G ∅) (subst_mono fun l => if l ∈ J then none else some l) D.s Jᶜ.toList fun k m => by
    obtain ⟨g, e⟩ := s.form k (mem_univ k)
    rw [mem_toList, mem_compl] at m
    have h (x : ℤ) : subst (fun l => if l ∈ J then none else some l) (Pi.single k x) = Pi.single k x := by ext; rw [subst_apply]; clear * - m; grind
    rw [e]; exact ⟨h _, fun _ => h _⟩).some.act G'
  have b := (D.K.test_perm D.s (l := Jᶜ.toList ++ J.toList) (l' := univ.toList) (List.perm_of_nodup_nodup_toFinset_eq
    (by simp [List.nodup_append, nodup_toList]) (nodup_toList _) (by ext; simp [em']))).some.act (G'.mul G)
  rw [test_append] at b
  refine (congrFun₂ (a.h_eq 0) n ∅).trans (.trans ?_ ((h_test_eval (K := D.test J) D.s Jᶜ.nodup_toList (by simp [Datum.test, s.coins])
    (fun n S T e => by rw [f.inter, f.inter n T]; congr 1; simp at e; clear * - e; grind)
    (fun n S T e => by rw [f.sdiff, f.sdiff n T]; congr 1; simp [Datum.test, s.coins] at e; clear * - e; grind) 0 n).trans (congrFun₂ (b.h_eq 0) n ∅)))
  exact congrArg (fun j => (((((D.test J).eval G ∅).test D.s Jᶜ.toList).act G').twist j).h n ∅) ((zero_add _).trans (map_zero _))

theorem sound_absorb {D : Datum Ω I I} (s : D.Sound C id univ) (f : C.Factors G G' J) (o : G.In fun _ => On D.Zᶜ) (o' : G'.In fun _ => On D.Zᶜ) :
    ∃ Z, (absorb D J G Z).Sound C id Jᶜ ∧ G'.In fun _ => On Zᶜ := by
  obtain ⟨Z, a, b⟩ := f.apart
  have off (k) (m : k ∉ J) (n S) : On (C.sites k ∪ C.spare k)ᶜ (G.sub n S) := f.inter n S ▸ CoinSiteAssignment.off_of_cls (f.left _ _) (by simp [m])
  have on {U} (x : On U D.K.sub) (y : ∀ k ∈ J, C.sites k ∪ D.Q k ⊆ U) (z : ∀ n S, On U (G.sub n S)) : On U (absorb D J G ∅).K.sub :=
    eval_mem (test_mem x _ fun k m => On.mono (s.generic k (mem_univ k)).on_sites (y k (mem_toList.1 m))) fun _ _ _ => z _ _
  have x := on (U := D.Z ∪ (Z ∪ ⋃ k : J, C.sites k)) (On.inl s.on_kernel)
    (fun k m => Set.union_subset (fun _ h => .inr (.inr (Set.mem_iUnion.2 ⟨⟨k, m⟩, h⟩))) ((s.subset k (mem_univ k)).trans Set.subset_union_left)) fun n S => On.inr (On.inl (a n S))
  have y (k : {k // k ∉ J}) := on (U := (C.sites k ∪ C.spare k)ᶜ) (On.compl s.on_kernel (s.apart k (mem_univ _)).symm)
    (fun l m => Set.subset_compl_iff_disjoint_right.2 (.union_left ((C.pairwise (ne_of_mem_of_not_mem m k.2)).mono_left Set.subset_union_left)
      ((s.apart k (mem_univ _)).mono_left (s.subset l (mem_univ l))))) (off k k.2)
  obtain ⟨U, u, c, e⟩ := On.exists_countable (On.inter x (On.iInter y))
  rw [Set.subset_inter_iff, Set.subset_iInter_iff] at u
  refine ⟨D.Z ∪ U, ⟨rfl, s.countable.union c, On.inr e, fun k _ => s.form k (mem_univ k), fun k _ => s.rk_eq k (mem_univ k), fun k _ => s.generic k (mem_univ k),
    fun k m => (s.apart k (mem_univ k)).union_left (Set.subset_compl_iff_disjoint_right.1 (u.2 ⟨k, mem_compl.1 m⟩)),
    fun k _ => (s.subset k (mem_univ k)).trans Set.subset_union_left, fun k m => ?_, s.pairwise.subset (by simp)⟩, fun n S => ?_⟩
  · have q := s.subset k (mem_univ k)
    exact on (s.off k (mem_univ k)) (fun l n => Set.subset_compl_iff_disjoint_left.2 (.union_right ((s.apart l (mem_univ l)).mono q Set.subset_union_left)
      (s.pairwise (mem_univ k) (mem_univ l) (ne_of_mem_of_not_mem n (mem_compl.1 m)).symm))) fun n S => On.mono (o n S) (Set.compl_subset_compl.2 q)
  · refine On.mono (On.inter (o' n S) (On.inter (b n S) (On.iInter fun k : J => f.sdiff n S ▸ CoinSiteAssignment.off_of_cls (k := k.1) (f.right n (S \ J)) (by simp)))) fun t h m => ?_
    have := @u.1 t; simp at h m this; clear * - h m this; grind

theorem exists_absorb (s : w.IsStable) (s' : w'.IsStable) (z : ∀ S, ¬S ⊆ J → (w S).1 = 0) (z' : ∀ S, ¬Disjoint S J → (w' S).1 = 0) (b : ∀ S, (w' S).1 ≤ M)
    (f : C.Factors G G' J) (θ : ℝ) {N : ℕ} (one : 1 ≤ N) (e : 0 < δ) :
    ∃ (E : Datum Ω I I) (v : ℕ), E.Sound C id Jᶜ ∧ (G'.In fun _ => On E.Zᶜ) ∧ N < v ∧ E.v = (fun _ => v) ∧
      |E.ε| ≤ 1 / (N + 1) ∧ (∀ j, ∀ R ∈ Set.Icc (0 : ℝ) N, E.Window j R → (∀ l, E.K.Exact j l) ∧
        ∃ r ∈ Set.Icc 0 (M / C.unit Jᶜ * (2 * R + 1) ^ Fintype.card I), ∃ ψ, ∀ F : Finset ℤ, ∑ n ∈ F, |E.K.h n j - r * C.rank w (ψ + n * π) G| ≤ δ) ∧
      (∀ S (F : Finset ℤ), ∑ n ∈ F, |E.table Jᶜ 0 ∅ S n - (w' S).1 / C.unit S * C.rank w (θ - (w' S).2 + n * π) G| ≤ δ) ∧
      ∀ F : Finset ℤ, ∑ n ∈ F, |E.h Jᶜ 0 ∅ n G' - C.rank (w.mul w' J) (θ + n * π) (G'.mul G)| ≤ δ := by
  have u := C.unit_pos
  have uu : C.unit univ = C.unit J * C.unit Jᶜ := (prod_mul_prod_compl ..).symm
  have := u J; have := u Jᶜ; have := u univ; have := (weight_nonneg s' ∅).trans (b ∅)
  have s₁ := s'.turn 0 (inv_pos.2 (u univ)).le
  obtain ⟨T, t, o, p⟩ := (s.mul J s₁).exists_table Ω univ θ
  have q (S) := h_add_eq_mul_bump (weight_nonneg (s.mul J s₁) S) (p S S.subset_univ)
  obtain ⟨U, c, g⟩ := exists_sites G; obtain ⟨U', c', g'⟩ := exists_sites G'
  obtain ⟨A, a⟩ := Finite.exists_le fun S => max (M / C.unit Jᶜ * (2 * N + 1) ^ Fintype.card I * (w S).1) |T.p (vertex S)|
  obtain ⟨η, x, x'⟩ := exists_pos_mul_lt e (C.size G); obtain ⟨η', y, y'⟩ := exists_pos_mul_lt e (C.size (G'.mul G))
  obtain ⟨m, l, H, H'⟩ := ((eventually_ge_atTop N).and ((near_uniform C.μ (disjoint_empty_left J) A N x).and (uniform C.μ (s.mul J s') (disjoint_empty_left univ) y))).exists
  obtain ⟨v, D, so, on, ne, d⟩ := (eventually_near C t o id univ m).exists.imp fun _ h => h _ (c.union c')
  replace g (n S) : On D.Zᶜ (G.sub n S) := On.compl (On.inl (g n S)) d
  replace g' (n S) : On D.Zᶜ (G'.sub n S) := On.compl (On.inr (g' n S)) d
  obtain ⟨Z, so', oZ⟩ := sound_absorb so f g g'
  have sJ : D.Sound C id J := ⟨so.coins, so.countable, so.on_kernel, fun k _ => so.form k (mem_univ k), fun k _ => so.rk_eq k (mem_univ k),
    fun k _ => so.generic k (mem_univ k), fun k _ => so.apart k (mem_univ k), fun k _ => so.subset k (mem_univ k), fun k _ => so.off k (mem_univ k), so.pairwise.subset (by simp)⟩
  let φ (j : I → ℤ) := 0 + subst (fun l => if l ∈ J then none else some l) j
  have φ_le (j) : ‖pos v (φ j)‖ ≤ ‖pos v j‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => le_trans (by by_cases m : l ∈ J <;> simp [φ, m, pos]; positivity) (norm_le_pi_norm _ l)
  have key (j r ψ) (j' : ‖pos v j‖ ≤ N) (r' : r ∈ Set.Icc 0 (M / C.unit Jᶜ * (2 * N + 1) ^ Fintype.card I))
      (h : ∀ S ⊆ J, ∀ n : ℤ, C.unit J * T.h (n + #(J \ S)) (J.piecewise (vertex S) (pos v j)) = r * (w S).1 * bump ((w S).2 - ψ - n * π)) (F : Finset ℤ) :
      ∑ n ∈ F, |(absorb D J G Z).K.h n j - r * C.rank w (ψ + n * π) G| ≤ δ := by
    refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) ((H Ω C (w.turn r 0) ψ D T v (φ j) rfl (s.turn 0 r'.1)
      (fun S => (mul_le_mul_of_nonneg_right r'.2 (weight_nonneg s S)).trans (le_of_max_le_left (a S))) sJ ne (le_of_max_le_right <| a ·)
      ((φ_le j).trans j') (fun S n => ?_) G (fun n S => ⟨f.left n S, g n S⟩) F).trans (by linarith))
    · rw [rank_turn s f.left r'.1, sub_zero]; congr 2; exact (D.test J).h_eval G ∅ n (φ j)
    simp only [sdiff_eq_empty_iff_subset]; split_ifs with m
    · rw [show pos v (φ j) - ∑ k ∈ J \ S, Pi.single k 1 = J.piecewise (vertex S) (pos v j) by ext l; by_cases m : l ∈ J <;> by_cases n : l ∈ S <;> simp [φ, pos, vertex, m, n]]
      have := u S
      simp only [CoinSiteAssignment.table, Weight.turn, add_zero, ← sub_sub, ← h S m, show C.unit J = C.unit (J \ S) * C.unit S from (prod_sdiff m).symm]; field
    · simp [CoinSiteAssignment.table, Weight.turn, z S m]
  refine ⟨_, v, so', oZ, l.trans_lt ne.lt, ne.vol, ne.small.trans (by gcongr), fun j R r k => ?_, fun S F => ?_, fun F => ?_⟩
  · replace k := (ne.window r.1).1 k
    refine ⟨exact_subst (by clear * -; grind) fun i => (exact_test _ _ fun L h => ne.near.exact ?_ i).eval G ∅, ?_⟩
    · rw [← List.sum_toFinset _ (h.nodup J.nodup_toList), ne.pos_sub so (subset_univ _)]
      refine (norm_sub_le ..).trans (add_le_add ((φ_le j).trans (by grw [k, r.2, l])) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp; split <;> simp))
    obtain ⟨ρ, i, ψ, h⟩ := exists_turn Ω (M := (C.unit univ)⁻¹ * M) s (p · · |>.1) (fun S => by rw [abs_of_nonneg (weight_nonneg s₁ S)]; grw [← b S]; rfl) k
    have i : C.unit J * ρ ∈ Set.Icc 0 (M / C.unit Jᶜ * (2 * R + 1) ^ Fintype.card I) := ⟨mul_nonneg (u J).le i.1, by grw [i.2, uu]; apply le_of_eq; field⟩
    exact ⟨_, i, ψ, key j _ ψ (k.trans r.2) ⟨i.1, i.2.trans (by obtain ⟨_, _⟩ := r; gcongr)⟩ fun S m n => by rw [h S m]; ring⟩
  · by_cases m : Disjoint S J
    swap; · simpa [Datum.table, z' S m, ← disjoint_iff_inter_eq_empty, m] using e.le
    have j : pos v (0 - ∑ k ∈ Jᶜ \ S, (D.s k).width) = vertex (J ∪ S) := by
      rw [ne.pos_sub so (subset_univ _)]; ext l; by_cases m : l ∈ J <;> by_cases n : l ∈ S <;> simp [pos, vertex, m, n]
    refine le_trans ?_ (key (0 - ∑ k ∈ Jᶜ \ S, (D.s k).width) ((w' S).1 / C.unit Jᶜ) (θ - (w' S).2 - #(Jᶜ \ S) * π) (by rw [j]; exact (pi_norm_le_iff_of_nonneg N.cast_nonneg).2 fun _ => by unfold vertex; split <;> simp [one])
      ⟨div_nonneg (weight_nonneg s' S) (u _).le, by grw [b S]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))⟩ (fun R r n => ?_) (F.map (addRightEmbedding #(Jᶜ \ S))))
    · rw [sum_map]; refine sum_le_sum fun n _ => le_trans (le_of_eq ?_) (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀ (s := Jᶜ \ S) (fun k _ => (C.μ_pos k).le) fun k _ => C.μ_le k))
      have := u (Jᶜ \ S)
      rw [Datum.table, ite_eq_left (by simpa [disjoint_iff_inter_eq_empty] using m), prod_congr rfl fun k _ => so.rk_eq k (mem_univ k), ← CoinSiteAssignment.unit,
        show C.unit Jᶜ = C.unit (Jᶜ \ S) * C.unit S from (prod_sdiff m.le_compl_right).symm]
      conv_rhs => rw [← abs_of_pos this, ← abs_mul, abs_of_pos this]
      congr 1; simp [add_mul]; field
    · rw [Finset.disjoint_left] at m
      have := q (R ∪ S) (n - #(Jᶜ \ S))
      rw [show univ \ (R ∪ S) = J \ R ∪ Jᶜ \ S by ext; simp; clear * - m r; grind, card_union_of_disjoint (by simp +contextual [Finset.disjoint_left]),
        Nat.cast_add, sub_add_add_cancel, Weight.mul, show (R ∪ S) ∩ J = R by clear * - m r; grind, show (R ∪ S) \ J = S by clear * - m r; grind] at this
      rw [j, show J.piecewise (vertex R) (vertex (J ∪ S)) = vertex (R ∪ S) by ext; simp [Finset.piecewise, vertex]; clear * - m r; grind, this, ← mul_assoc]
      congr 1; · simp only [Weight.turn, uu]; field
      congr 1; simp only [Weight.turn]; push_cast; ring
  · simp only [h_absorb so f]
    refine (H' Ω C θ D rfl ⟨so, on, v, T, ne, o, fun S n => ?_⟩ _ (Cx.In.mul (fun n S => ⟨f.right n S, g' n S⟩) fun n S => ⟨f.left n S, g n S⟩) F).trans (by linarith)
    have := u (univ \ S)
    rw [q]; simp [CoinSiteAssignment.table, Weight.turn, Weight.mul, sub_sub, show C.unit univ = C.unit (univ \ S) * C.unit S from (prod_sdiff S.subset_univ).symm]; field

end SteinbergForms.Descent.Shadow.Nice

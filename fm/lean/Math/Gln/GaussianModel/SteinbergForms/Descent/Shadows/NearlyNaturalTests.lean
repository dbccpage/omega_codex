import Gln.GaussianModel.SteinbergForms.Descent.Shadows.TestSequences
import Gln.GaussianModel.SteinbergForms.Descent.Kernels.Defs

noncomputable section
namespace SteinbergForms.Descent.Shadow
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Real Kernel

variable {I Λ : Type} [DecidableEq I] [Fintype I] [DecidableEq Λ] [Fintype Λ] {J S₀ : Finset I} {line : I → Λ}

namespace Nice

theorem weight_nonneg {w : Weight I} (s : w.IsStable) (S) : 0 ≤ (w S).1 :=
  let ⟨_, r, c⟩ := approached s; ge_of_tendsto' (c S).1 fun m => ((r m).pos S).le

theorem bump_sub (x : ℝ) (n : ℤ) : bump (x - n * π) = if ⌊x / π⌋ = n then |sin x| else 0 := by
  have e : x - n * π ∈ Set.Ico 0 π ↔ ⌊x / π⌋ = n := by rw [Int.floor_eq_iff, le_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]; grind
  simp only [bump, e]; split_ifs with e
  · rw [← e, sin_sub_int_mul_pi, Seq.abs_eq_sign (sin_sign x)]
  · rfl

theorem h_add_eq_mul_bump {T : Table Λ} {u r x} {k : ℕ} (z : 0 ≤ r) (h : T.p u = (-1) ^ k * (r * sin x) ∧ (T.p u ≠ 0 → T.deg u = ⌊x / π⌋ + k)) (n : ℤ) :
    T.h (n + k) u = r * bump (x - n * π) := by
  have : |T.p u| = r * |sin x| := by simp [h.1, abs_of_nonneg z]
  rw [bump_sub, mul_ite, ← this, Table.h]
  by_cases e : T.p u = 0 <;> simp [e, h.2]

theorem norm_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : (Λ → ℝ) → E → Prop} {M R : ℝ} (z : 0 ≤ M) (h : ∀ S, ∃ x, ‖x‖ ≤ M ∧ Q (vertex S) x)
    (k : ∀ u l x y, Q (Function.update u l (-1)) x → Q (Function.update u l 0) y → Q u (x + (u l + 1) • (y - x))) {u} (r : ‖u‖ ≤ R) :
    ∃ x, ‖x‖ ≤ M * (2 * R + 1) ^ Fintype.card Λ ∧ Q u x := by
  suffices ∀ u : Λ → ℝ, ∃ x, ‖x‖ ≤ M * ∏ l, (|u l| + |u l + 1|) ∧ Q u x from (this u).imp fun x h => ⟨h.1.trans (by
    rw [← card_univ, ← prod_const]; gcongr M * ∏ l, ?_ with l; have : |u l| ≤ R := (norm_le_pi_norm u l).trans r; clear * - this; grind), h.2⟩
  refine box_induction (fun _ => -1) (fun _ => 0) (fun S => ?_) fun u l ⟨x, a, p⟩ ⟨y, b, q⟩ => ⟨_, ?_, k u l x y p q⟩
  · rw [prod_eq_one fun l _ => by by_cases m : l ∈ S <;> simp [m], mul_one]; exact h S
  have e (s) : ∏ k ∈ {l}ᶜ, (|Function.update u l s k| + |Function.update u l s k + 1|) = ∏ k ∈ {l}ᶜ, (|u k| + |u k + 1|) := prod_congr rfl (by simp +contextual)
  simp only [Fintype.prod_eq_mul_prod_compl l, e, Function.update_self] at a b ⊢
  grw [show x + (u l + 1) • (y - x) = (u l + 1) • y - u l • x by module, norm_sub_le, norm_smul, norm_smul, a, b]; simp; linarith

theorem abs_le {T : Table Λ} {M R : ℝ} (h : ∀ S, |T.p (vertex S)| ≤ M) {u} (r : ‖u‖ ≤ R) : |T.p u| ≤ M * (2 * R + 1) ^ Fintype.card Λ := by
  obtain ⟨_, h, rfl⟩ := norm_le (Q := (T.p · = ·)) ((abs_nonneg _).trans (h ∅)) (fun S => ⟨_, h S, rfl⟩)
    (by rintro u l _ _ rfl rfl; simpa using T.affine.interpolate u l (a := -1) (b := 0) (by simp)) r
  exact h

theorem sum_le_finsum {f g : ℤ → ℝ} (a : f.support.Finite) (b : g.support.Finite) (F : Finset ℤ) : ∑ n ∈ F, |f n - g n| ≤ ∑ᶠ n, |f n - g n| := by
  rw [finsum_eq_sum_of_support_subset (s := F ∪ (a.union b).toFinset) _ (by simp [Set.subset_def]; grind)]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (by simp)

theorem finsum_le {f : ℤ → ℝ} {M} (h : ∀ F, ∑ n ∈ F, f n ≤ M) : ∑ᶠ n, f n ≤ M := by classical rw [finsum_def]; split; exacts [h _, h ∅]

theorem sum_le {Ω : Lin} [Tensor Ω] {K : Kernel Ω I Λ} {T v R ε j} (h : K.Near T v R ε) (r : ‖pos v j‖ ≤ R) (F : Finset ℤ) :
    ∑ n ∈ F, |K.h n j - T.h n (pos v j)| ≤ ε :=
  (sum_le_finsum (f := (K.h · j)) (Cx.finite_h _ ()) ((Set.finite_singleton (T.deg (pos v j))).subset (by simp +contextual [Table.h])) F).trans (h.near r)

end Nice

section
variable {Ω : Lin} [Tensor Ω] {w : Weight I}

structure Datum.Near (D : Datum Ω I Λ) (T : Table Λ) (v m : ℕ) : Prop where
  lt : m < v
  vol : D.v = fun _ => v
  small : |D.ε| ≤ 1 / (m + 1)
  near : D.K.Near T v (m + 1) (1 / (m + 1))

theorem Datum.Near.window {D : Datum Ω I Λ} {T v m j R} (h : D.Near T v m) (z : 0 ≤ R) : D.Window j R ↔ ‖pos v j‖ ≤ R := by
  simp [Datum.Window, h.vol, pi_norm_le_iff_of_nonneg z, pos, div_le_iff₀, Nat.zero_lt_of_lt h.lt]

theorem Datum.Near.pos_sub {D : Datum Ω I Λ} {T v m C S} (h : D.Near T v m) (s : D.Sound C line J) (u : S ⊆ J) (j) :
    pos v (j - ∑ k ∈ S, (D.s k).width) = pos v j - ∑ k ∈ S, Pi.single (line k) 1 := by
  ext l; simp only [pos, Pi.sub_apply, Finset.sum_apply, Int.cast_sub, Int.cast_sum, sub_div, sum_div]
  congr! 2 with k m
  obtain ⟨g, e⟩ := s.form k (u m)
  rw [e]; by_cases e : l = line k <;> simp [e, h.vol, Nat.ne_zero_of_lt h.lt]

structure Datum.Nice (D : Datum Ω I I) (C : CoinSiteAssignment Ω I) (w : Weight I) (θ : ℝ) (J S₀ : Finset I) (m : ℕ) : Prop where
  sound : D.Sound C id J
  only : D.K.Only J
  near : ∃ v T, D.Near T v m ∧ T.Only J ∧
    ∀ S (n : ℤ), C.table w (θ + n * π) S = if S \ J = S₀ then C.unit (J \ S) * T.h (n + #(J \ S)) (vertex S) else 0

variable [Complete Ω] [IsRich Ω] (C : CoinSiteAssignment Ω I) {R : Set Site}

theorem eventually_near {T : Table Λ} {L} (h : T.Natural Ω) (o : T.Only L) (line : I → Λ) (J : Finset I) (m : ℕ) :
    ∀ᶠ v in atTop, ∀ R : Set Site, R.Countable → ∃ D : Datum Ω I Λ, D.Sound C line J ∧ D.K.Only L ∧ D.Near T v m ∧ Disjoint D.Z R := by
  have e : (0 : ℝ) < 1 / (m + 1) := by positivity
  filter_upwards [h.only (I := I) o Set.countable_empty (m + 1) e, eventually_gt_atTop m] with v ⟨K, o, _, n⟩ l R r
  obtain ⟨K, o, a, n⟩ : ∃ K : Kernel Ω I Λ, K.Only L ∧ On (R ∪ C.all)ᶜ K.sub ∧ K.Near T v (m + 1) (1 / (m + 1)) :=
    let ⟨g, a⟩ := exists_on_compl (r.union C.countable_all) K.sub; ⟨_, o.map _, a, n.map (perm g)⟩
  obtain ⟨Z, z, c, a⟩ := On.exists_countable a
  obtain ⟨Q, q, p⟩ : ∃ Q : I → Set Site, (∀ k ∈ J, ∃ g : Ω.Sub (Fin (v + 1)), (Q k).Countable ∧ Disjoint (Q k) (R ∪ C.all ∪ Z) ∧ rk g = C.μ k ∧
      Generic (C.sites k) (C.spare k) (Q k) (C.swap k) g (1 / (m + 1))) ∧ ∀ k ∈ J, ∀ l ∈ J, k ≠ l → Disjoint (Q k) (Q l) := by
    induction J using Finset.induction with
    | empty => simp
    | insert k J n H =>
      obtain ⟨Q, q, p⟩ := H
      obtain ⟨U, g, u, d, x⟩ := exists_generic (Fin (v + 1)) (C.countable k) (C.disjoint k) (C.packing k) (C.on_swap k)
        (((r.union C.countable_all).union c).union (J.countable_toSet.biUnion fun l m => (q l m).choose_spec.1)) (C.μ_pos k) (C.μ_le k) e
      rw [Set.disjoint_union_right, Set.disjoint_iUnion₂_right] at d
      refine ⟨Function.update Q k U, fun l m => ?_, by have := d.2; clear * - this p; grind⟩
      obtain rfl | e := eq_or_ne l k
      · rw [Function.update_self]; exact ⟨g, u, d.1, x⟩
      · rw [Function.update_of_ne e]; exact q l (mem_of_mem_insert_of_ne m e)
  choose! g q d x y using q
  have k : Disjoint (Z ∪ ⋃ k ∈ J, Q k) (R ∪ C.all) :=
    .union_left (Set.subset_compl_iff_disjoint_right.1 z) (Set.disjoint_iUnion₂_left.2 fun k m => (d k m).mono_right Set.subset_union_left)
  exact ⟨⟨K, fun k => .line (line k) v (g k), fun _ => v, Q, Z ∪ ⋃ k ∈ J, Q k, 1 / (m + 1)⟩,
    ⟨n.coins, c.union (J.countable_toSet.biUnion q), On.inl a, fun _ _ => ⟨_, rfl⟩, x, y, fun l _ => k.mono_right ((C.subset_all l).trans Set.subset_union_right),
      fun l m _ h => .inr (Set.mem_biUnion m h), fun l m => On.compl (On.inr a) (d l m), p⟩, o, ⟨l, rfl, (abs_of_pos e).le, n⟩, k.mono_right Set.subset_union_left⟩

theorem eventually_nice (s : w.IsStable) (θ : ℝ) (d : Disjoint S₀ J) (z : ∀ S, S \ J ≠ S₀ → (w S).1 = 0) (m : ℕ) :
    ∀ᶠ v in atTop, ∀ R : Set Site, R.Countable → ∃ D : Datum Ω I I, D.Nice C w θ J S₀ m ∧ Disjoint D.Z R ∧ D.v = fun _ => v := by
  have u := C.unit_pos (J ∪ S₀)
  replace s := s.turn 0 (inv_pos.2 u).le
  obtain ⟨p, ⟨K, deg, t⟩, f⟩ := natural_fits Ω s (J ∪ S₀) θ
  obtain ⟨i, g⟩ := s.exists_shift Ω (T := t.table) f
  obtain ⟨T, n, a, b⟩ := (t.subst (fun l => if l ∈ J then some l else none) (by grind) (J.piecewise 0 (vertex S₀))).shift i
  simp only [subst_piecewise] at a b
  have o : T.Only J := fun u u' e => by simp only [a, b, J.piecewise_congr e fun _ _ => rfl, and_self]
  filter_upwards [eventually_near C n o id J m] with v h R r
  obtain ⟨D, x, y, h, k⟩ := h R r
  refine ⟨D, ⟨x, y, v, T, h, o, fun S n => ?_⟩, k, h.vol⟩
  split_ifs with e
  swap; · simp [CoinSiteAssignment.table, z S e]
  subst e
  have e : J.piecewise (vertex S) (vertex (S \ J)) = vertex S := by ext l; by_cases m : l ∈ J <;> simp [m, vertex]
  have l : S ⊆ J ∪ S \ J := by simp
  have c : (J ∪ S \ J) \ S = J \ S := by simp [union_sdiff_right]
  rw [Nice.h_add_eq_mul_bump (Nice.weight_nonneg s S) (by simp only [a, b, e]; rw [← c]; exact ⟨f S l, fun n => sub_eq_of_eq_add (g S l n)⟩)]
  have := C.unit_pos S; have := C.unit_pos (J \ S)
  simp only [CoinSiteAssignment.table, Weight.turn, add_zero, sub_sub, show C.unit (J ∪ S \ J) = C.unit (J \ S) * C.unit S from c ▸ (prod_sdiff l).symm]; field

theorem exists_nice (s : w.IsStable) (θ : ℝ) (d : Disjoint S₀ J) (z : ∀ S, S \ J ≠ S₀ → (w S).1 = 0) (r : R.Countable) (m : ℕ) :
    ∃ D : Datum Ω I I, D.Nice C w θ J S₀ m ∧ Disjoint D.Z R :=
  let ⟨D, a, b, _⟩ := (eventually_nice C s θ d z m).exists.choose_spec R r; ⟨D, a, b⟩

end

variable {Ω : ℕ → Lin} [∀ i, Tensor (Ω i)] {C : ∀ i, CoinSiteAssignment (Ω i) I} {w : ℕ → Weight I} {θ : ℕ → ℝ} {v m : ℕ → ℕ} {T : ℕ → Table Λ} {M R : ℝ}

theorem natural_of_near {D : ∀ i, Datum (Ω i) I Λ} (h : ∀ i, (D i).Near (T i) (v i) (m i)) (t : Tendsto m atTop atTop)
    (b : ∀ i S, |(T i).p (vertex S)| ≤ M) : Natural D 1 := by
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t
  replace t := (tendsto_natCast_atTop_atTop (R := ℝ)).comp t
  have w {i j R} (w : (D i).Window j R) : ‖pos (v i) j‖ ≤ |R| := ((h i).window (abs_nonneg R)).1 fun l => by grw [w l, ← le_abs_self]
  refine ⟨fun l => tendsto_atTop_mono (fun i => by simpa [(h i).vol] using (h i).lt.le) t, squeeze_zero_norm (h · |>.small) z,
    fun R => (t.eventually_ge_atTop |R|).mono fun i r j k => (h i).near.exact (by grw [w k, r]; simp), fun R => ⟨M * (2 * |R| + 1) ^ Fintype.card Λ + 1, fun ε e => ?_⟩⟩
  filter_upwards [t.eventually_ge_atTop |R|, z.eventually_le_const e, z.eventually_le_const one_pos] with i r x y j k
  have s := Nice.sum_le (h i).near (j := j) (by grw [w k, r]; simp)
  refine ⟨(T i).deg (pos (v i) j), ?_, fun F n => le_trans (sum_le_sum fun d m => ?_) ((s F).trans x)⟩
  · have := (s {(T i).deg (pos (v i) j)}).trans y
    simp [Table.h] at this ⊢; linarith [le_of_abs_le this, Nice.abs_le (b i) (w k)]
  · simp [Table.h, (ne_of_mem_of_not_mem m n).symm, le_abs_self]

theorem null_of_near {D : ∀ i, Datum (Ω i) I Λ} {j : ℕ → Λ → ℤ} (h : ∀ i, (D i).Near (T i) (v i) (m i)) (t : Tendsto m atTop atTop)
    (s : ∀ i, (D i).Sound (C i) line J) (r : ∀ᶠ i in atTop, ‖pos (v i) (j i)‖ ≤ R) (S) : Null fun i n => (D i).table J (j i) S₀ S n -
      if S \ J = S₀ then (C i).unit (J \ S) * (T i).h (n + #(J \ S)) (pos (v i) (j i) - ∑ k ∈ J \ S, Pi.single (line k) 1) else 0 := by
  intro ε e
  filter_upwards [r, (tendsto_one_div_add_atTop_nhds_zero_nat.comp t).eventually_le_const e,
    (tendsto_natCast_atTop_atTop.comp t).eventually_ge_atTop (R + ‖∑ k ∈ J \ S, (Pi.single (line k) 1 : Λ → ℝ)‖)] with i r x y F
  unfold Datum.table; split_ifs
  swap; · simpa using e.le
  have p := (h i).pos_sub (s i) (sdiff_subset (t := S)) (j i)
  refine le_trans ?_ ((Nice.sum_le (h i).near (by rw [p]; grw [norm_sub_le, r, y]; simp) (F.map (addRightEmbedding #(J \ S)))).trans x)
  rw [sum_map, p, prod_congr rfl fun k m => (s i).rk_eq k (mem_sdiff.1 m).1]
  refine sum_le_sum fun n _ => ?_
  rw [← CoinSiteAssignment.unit, ← mul_sub, abs_mul, abs_of_pos (CoinSiteAssignment.unit_pos ..)]
  exact mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀ (fun k _ => ((C i).μ_pos k).le) fun k _ => (C i).μ_le k)

theorem Nice.h_vertex {T : Table I} (o : T.Only J) (S n) : T.h n (0 - ∑ k ∈ J \ S, Pi.single k 1) = T.h n (vertex S) := by
  simp only [Table.h, o (u := 0 - ∑ k ∈ J \ S, Pi.single k 1) (u' := vertex S) fun l m => by by_cases e : l ∈ S <;> simp [vertex, e, mem_coe.1 m]]

theorem Nice.table_le {Ω : Lin} [Tensor Ω] {C : CoinSiteAssignment Ω I} {w : Weight I} {θ} {T : Table I} (o : T.Only J) (s : w.IsStable) (d : Disjoint S₀ J) (b : ∀ S, (w S).1 ≤ M)
    (e : ∀ S (n : ℤ), C.table w (θ + n * π) S = if S \ J = S₀ then C.unit (J \ S) * T.h (n + #(J \ S)) (vertex S) else 0) (S) :
    |T.p (vertex S)| ≤ M / C.unit (J ∪ S₀) := by
  rw [Finset.disjoint_left] at d
  have e := e (S ∩ J ∪ S₀) (T.deg (vertex (S ∩ J ∪ S₀)) - #(J \ (S ∩ J ∪ S₀)))
  rw [ite_eq_left (by clear * - d; grind), Table.h, ite_eq_left (by simp), CoinSiteAssignment.table, ← sub_sub, bump_sub, div_eq_iff (C.unit_pos _).ne'] at e
  rw [(o (u' := vertex (S ∩ J ∪ S₀)) (by clear * - d; grind [vertex])).1, le_div_iff₀ (C.unit_pos _),
    show J ∪ S₀ = J \ (S ∩ J ∪ S₀) ∪ (S ∩ J ∪ S₀) by clear * -; grind, CoinSiteAssignment.unit, prod_union sdiff_disjoint]
  refine le_trans (le_of_eq (.trans (by unfold CoinSiteAssignment.unit; ring) e.symm)) ((mul_le_of_le_one_right (weight_nonneg s _) ?_).trans (b _))
  split <;> simp [abs_sin_le_one]

theorem approx_of_nice {D : ∀ i, Datum (Ω i) I I} (h : ∀ i, (D i).Nice (C i) (w i) (θ i) J S₀ (m i)) (t : Tendsto m atTop atTop)
    (μ : ∀ i, (C i).μ = (C 0).μ) (s : ∀ i, (w i).IsStable) (b : ∃ M, ∀ i S, (w i S).1 ≤ M) (d : Disjoint S₀ J) : Approx C w θ D 1 J 0 S₀ := by
  choose v T n o e using fun i => (h i).near
  obtain ⟨M, b⟩ := b
  have z (v) : pos v (0 : I → ℤ) = 0 := by ext; simp [pos]
  refine ⟨μ, s, ⟨M, b⟩, ⟨id, (h · |>.sound)⟩, natural_of_near (M := M / (C 0).unit (J ∪ S₀)) n t fun i S => ?_, ⟨0, by simp [Datum.Window]⟩, d, fun S =>
    (null_of_near (S₀ := S₀) (j := 0) (R := 0) n t (h · |>.sound) (by simp [z]) S).congr fun i k => ?_⟩
  · simpa only [CoinSiteAssignment.unit, μ i] using Nice.table_le (o i) (s i) d (b i) (e i) S
  · simp only [Pi.zero_apply, z, id, Nice.h_vertex (o i), e]; simp

end SteinbergForms.Descent.Shadow

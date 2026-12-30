import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.NearlyPolynomialMatrices

noncomputable section
namespace FormsAsCovers.Near.Diagonal
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety Set
variable {K F G H : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup G] [PartialOrder G] [AddCommGroup H] [PartialOrder H]
  (A : Cells K F G) (B : Cells K F H) {η δ : ℝ} {u : F} {T : Set Site} {α : Type} [MulAction 𝔖 α] {a : α}

abbrev both : Set Site := A.S ∪ A.g '' A.S

theorem countable_both : (both A).Countable := A.countable.union (A.countable.image _)

def Above (T : Set Site) (φ : G → H) : Prop := T.Countable ∧ Disjoint A.S T ∧ B.S = A.S ∪ T ∧ ∃ (f : B.ι → A.ι) (y : B.ι → F), Tendsto f B.thin A.thin ∧
  (∀ k, Lies T (y k)) ∧ (∀ k, ‖y k‖ * ‖A.p (f k)‖ ≤ ‖B.p k‖) ∧ ∀ v k, B.e k * emb K F (B.V (φ v)) = y k * (A.e (f k) * emb K F (A.V v))

variable {A B}

theorem Low.lift {x} (h : Low A η x) (t : T.Countable) (o : Lies Tᶜ x) {f : B.ι → A.ι} {y : B.ι → F} (lim : Tendsto f B.thin A.thin) (on : ∀ k, Lies T (y k))
    (r : ∀ k, ‖y k‖ * ‖A.p (f k)‖ ≤ ‖B.p k‖) : Low B η fun k => y k * x (f k) := by
  obtain ⟨z, oz, l, h⟩ := h.off t o
  refine ⟨z, l, (lim.eventually h).mono fun k h => ?_⟩
  have := o.apply (f k)
  rw [mul_assoc, Apart.rank_mul ⟨T, on k, by sited⟩]
  nlinarith [r k, norm_nonneg (y k)]

theorem Above.into {φ t v} (h : Above A B T φ) (o : Lies B.Sᶜ u) (k : Into A η u t v) : Into B η u (φ t) (φ v) := by
  obtain ⟨c, d, s, f, y, lim, on, r, e⟩ := h
  replace o : Lies Tᶜ u := o.mono (by simp [s])
  have off := d.subset_compl_right
  obtain ⟨γ, oγ, k⟩ := k.off c off o
  refine ⟨γ, (k.lift c (by sited) lim on r).of (funext fun k => ?_)⟩
  simp only [Pi.sub_apply, Pi.mul_apply, fn_apply, cs_apply, e]
  simp only [mul_sub, mul_assoc, (comm' (on k) o).left_comm]

theorem Above.spans {φ Q v w n} (h : Above A B T φ) (k : Spans A n η Q v w) (m : Movable A Q) : ∃ (u : Fin n → F) (γ : Fin n → K),
    (∀ r, Lies B.Sᶜ (u r) ∧ Q (u r)) ∧ Low B η (pad B (φ (v + w)) - ∑ r, fn B (u r) * pad B (φ w) * cs B (γ r)) := by
  obtain ⟨c, d, s, f, y, lim, on, r, e⟩ := h
  have off := d.subset_compl_right
  obtain ⟨u, γ, o, oγ, into, k⟩ := k.off m c d
  refine ⟨u, γ, fun r => ⟨by simpa [s] using (into r).1.inter (o r), (into r).2⟩, (k.lift c (by sited) lim on r).of (funext fun k => ?_)⟩
  simp only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, fn_apply, cs_apply, e]
  simp only [mul_sub, Finset.mul_sum, mul_assoc, (comm' (on k) (o _)).left_comm]

variable (d : Disjoint (both A) (both B))
include d

theorem fix_both (s) (m : s ∈ both A) : B.g s = s := B.fix s (d.subset_compl_right m)

theorem commute_g : Commute A.g B.g := Equiv.Perm.Disjoint.commute fun s => (em (s ∈ both A)).symm.imp (A.fix s) (fix_both d s)

theorem image_left : (A.g * B.g) '' A.S = A.g '' A.S := image_congr fun s m => congrArg A.g (fix_both d s (.inl m))

theorem image_prod : (A.g * B.g) '' (A.S ∪ B.S) = A.g '' A.S ∪ B.g '' B.S := by rw [image_union, image_left d, (commute_g d).eq, image_left d.symm]

theorem smul_prod {R : Type} [OpField R] {x y : R} (a : Lies (both A) x) (b : Lies (both B) y) : (A.g * B.g) • (x * y) = A.g • x * B.g • y := by
  rw [smul_mul', mul_smul, a.fixed (fix_both d), (commute_g d).eq, mul_smul, b.fixed (fix_both d.symm)]

theorem disjoint_S : Disjoint A.S B.S := d.mono subset_union_left subset_union_left

theorem apart {R : Type} [OpField R] {x y : R} (a : Lies A.S x := by sited) (b : Lies B.S y := by sited) : x ⫫ y := a.apart b (disjoint_S d)

abbrev prod : Cells K F (G × H) where
  ι := A.ι × B.ι
  thin := A.thin ×ˢ B.thin
  S := A.S ∪ B.S
  countable := A.countable.union B.countable
  g := A.g * B.g
  mul_self := by rw [(commute_g d).symm.mul_mul_mul_comm, A.mul_self, B.mul_self, one_mul]
  disjoint := by
    rw [image_prod d]
    exact (A.disjoint.union_right (d.mono subset_union_left subset_union_right)).union_left ((d.symm.mono subset_union_left subset_union_right).union_right B.disjoint)
  fix s n := by
    rw [image_prod d, union_union_union_comm] at n
    rw [Equiv.Perm.mul_apply, B.fix s (n <| .inr ·), A.fix s (n <| .inl ·)]
  top := (A.top, B.top)
  V v := A.V v.1 * B.V v.2
  p i := A.p i.1 * B.p i.2
  e i := A.e i.1 * B.e i.2
  lies_V _ := lies_mul (lies_V subset_union_left) (lies_V subset_union_right)
  lies_p _ := lies_mul (lies_p subset_union_left) (lies_p subset_union_right)
  lies_e _ := lies_mul (lies_at subset_union_left) (lies_at subset_union_right)
  idem_V _ := by rw [(apart d (A.lies_V _) (B.lies_V _)).commute.symm.mul_mul_mul_comm, A.idem_V, B.idem_V]
  idem_p _ := by rw [(apart d (A.lies_p _) (B.lies_p _)).commute.symm.mul_mul_mul_comm, A.idem_p, B.idem_p]

theorem rank_V (v w) : ‖A.V v * B.V w‖ = ‖A.V v‖ * ‖B.V w‖ := (apart d).rank_mul
theorem rank_p (i j) : ‖A.p i * B.p j‖ = ‖A.p i‖ * ‖B.p j‖ := (apart d).rank_mul

theorem V_ne {v} : (prod d).V v ≠ 0 ↔ A.V v.1 ≠ 0 ∧ B.V v.2 ≠ 0 := by rw [← norm_ne_zero_iff, rank_V d]; simp

theorem swap_mid {R : Type} [OpField R] {w x y z : R} (a : Lies A.S y) (b : Lies B.S x) : w * x * (y * z) = w * y * (x * z) :=
  (apart d a b).commute.symm.mul_mul_mul_comm ..

theorem above_left (h : Even B) (w) : Above A (prod d) B.S (·, w) :=
  ⟨B.countable, disjoint_S d, rfl, Prod.fst, fun k => B.e k.2 * emb K F (B.V w), tendsto_fst, fun _ => by sited,
    fun _ => by grw [rank_p d, rank_mul_le_left, h.rank_e, mul_comm], fun _ _ => by rw [map_mul, swap_mid d (by sited) (by sited)]; exact (apart d).commute⟩

theorem above_right (h : Even A) (v) : Above B (prod d) A.S (v, ·) :=
  ⟨A.countable, disjoint_S d.symm, union_comm .., Prod.snd, fun k => A.e k.1 * emb K F (A.V v), tendsto_snd, fun _ => by sited,
    fun _ => by grw [rank_p d, rank_mul_le_left, h.rank_e], fun _ _ => by rw [map_mul, swap_mid d (by sited) (by sited)]⟩

omit d in
theorem mul_near {a b x y : ℝ} (h : x ≤ a + δ) (k : y ≤ b + δ) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (a1 : a ≤ 1) (b1 : b ≤ 1) (l : 0 < δ ∧ δ ≤ 1 ∧ 3 * δ ≤ η) : x * y ≤ a * b + η := by
  nlinarith [mul_le_mul h k y0 (x0.trans h)]

omit d in
theorem exists_third (p : 0 < η) : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ 3 * δ ≤ η := ⟨min 1 (η / 3), by grind⟩

theorem Even.prod (h : Even A) (k : Even B) (f : ShareGeRelativeRankOn A {B.e j * emb K F c | (j) (c)}) : Even (prod d) where
  target _ := by rw [map_mul, swap_mid d (by sited) (by sited), h.target, k.target]
  retract _ := by rw [map_mul, swap_mid d (by sited) (by sited), h.retract, k.retract]
  pos _ := by rw [rank_p d]; exact mul_pos (h.pos _) (k.pos _)
  tiny p := (tendsto_fst.eventually (h.tiny p)).mono fun _ => (rank_mul_le_left ..).trans
  full := let ⟨v, a⟩ := h.full; let ⟨w, b⟩ := k.full; ⟨(v, w), by simp [a, b]⟩
  fair t η p := by
    obtain ⟨δ, l⟩ := exists_third p
    have := l.1
    filter_upwards [(f t.1 δ l.1).prod_mk (k.fair t.2 δ l.1)]
    rintro ⟨i, j⟩ ⟨a, b⟩ _ ⟨z, rfl⟩
    specialize a _ ⟨j, B.V t.2 * z, rfl⟩; specialize b _ ⟨A.V t.1 * z, rfl⟩
    simp only [map_mul, mul_assoc, rank_p d, rank_V d, (apart d (x := emb K F (A.V t.1)) (y := emb K F (B.V t.2))).commute.left_comm,
      (apart d (x := emb K F (A.V t.1)) (y := B.e j)).commute.left_comm] at a b ⊢
    grw [b, mul_left_comm, a, ← mul_assoc, mul_comm (_ + δ), mul_near le_rfl le_rfl (by positivity) (by positivity) (rank_le_one _) (rank_le_one _) l]

omit d in
theorem lies_times (i) : Lies (both A) (times A i) := lies_mul (lies_fn (((A.lies_e i).image _).mono subset_union_right)) (lies_e subset_union_left)

omit d in
theorem lies_pairs (v w) : Lies (both A) (A.pairs v w) := lies_mul (((A.lies_V v).image _).mono subset_union_right) (lies_V subset_union_left)

theorem smul_mul_prod {R : Type} [OpField R] {x y x' y' : R} (a : Lies A.S x) (b : Lies B.S y) (c : Lies A.S x') :
    (A.g * B.g) • (x * y) * (x' * y') = A.g • x * x' * (B.g • y * y') := by
  rw [smul_prod d (a.mono subset_union_left) (b.mono subset_union_left),
    (c.apart (b.image _) (d.mono subset_union_left subset_union_right)).commute.symm.mul_mul_mul_comm]

theorem Spans.prod {P Q R : F → Prop} {n m θ} {v w : G × H} (x : Spans A n δ P v.1 w.1) (y : Spans B m θ Q v.2 w.2) (h : Even A) (k : Even B) (a : Movable A P)
    (b : Movable B Q) (l : δ + n * θ ≤ η) (mul : ∀ ⦃u s⦄, Lies (A.S ∪ B.S)ᶜ u ∧ P u → Lies (A.S ∪ B.S)ᶜ s ∧ Q s → R (u * s)) : Spans (prod d) (n * m) η R v w := by
  obtain ⟨u, γ, i, x⟩ := (above_left d k (v.2 + w.2)).spans x a
  obtain ⟨u', γ', i', y⟩ := (above_right d h w.1).spans y b
  refine ⟨(fun r => u r.1 * u' r.2) ∘ finProdFinEquiv.symm, (fun r => γ' r.2 * γ r.1) ∘ finProdFinEquiv.symm, fun r => ⟨lies_mul (i _).1 (i' _).1, mul (i _) (i' _)⟩,
    (x.add (Low.sum fun r => (y.right (γ r)).left (fn _ (u r)))).of ?_ (by simpa)⟩
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Function.comp, Equiv.symm_apply_apply, ← Prod.add_def, Prod.mk.eta]
  generalize pad (Diagonal.prod d) (v + w) = P, pad (Diagonal.prod d) w = Q, pad (Diagonal.prod d) _ = R
  simp only [map_mul, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]; abel

theorem Seed.prod (h : Seed A) (k : Seed B) (f : ShareGeRelativeRankOn A {B.e j * emb K F c | (j) (c)}) : Seed (prod d) where
  toEven := h.toEven.prod d k.toEven f
  nonneg n := ((V_ne d).1 n).imp h.nonneg k.nonneg
  top := (V_ne d).2 ⟨h.top, k.top⟩
  nested l := by rw [swap_mid d (by sited) (by sited), h.nested l.1, k.nested l.2]
  base n := ((h.base ((V_ne d).1 n).1).prod_mk (k.base ((V_ne d).1 n).2)).mono fun _ e => by rw [swap_mid d (by sited) (by sited), e.1, e.2]
  narrow n p := by
    obtain ⟨δ, l⟩ := exists_third p
    obtain ⟨t, w, e, a, b, r⟩ := h.narrow ((V_ne d).1 n).1 l.1
    obtain ⟨t', w', e', a', b', r'⟩ := k.narrow ((V_ne d).1 n).2 l.1
    refine ⟨(t, t'), (w, w'), Prod.ext e e', (V_ne d).2 ⟨a, a'⟩, ⟨b, b'⟩, ?_⟩
    simpa only [rank_V d] using mul_near r r' (norm_nonneg _) (norm_nonneg _) (rank_le_one _) (rank_le_one _) l
  count {v w η} a a' b b' p := by
    obtain ⟨δ, l⟩ := exists_third p
    have := l.1
    filter_upwards [(h.count a.1 a'.1 b.1 b'.1 l.1).prod_mk (k.count a.2 a'.2 b.2 b'.2 l.1)]
    rintro ⟨i, j⟩ ⟨⟨q, ⟨o, c, e⟩, null, r⟩, q', ⟨o', c', e'⟩, null', r'⟩
    have flip {G} {A : Cells K F G} {q : K} (o : Lies (both A) q) : Lies (both A) (A.g • q) :=
      (o.image _).mono (by rw [image_union, ← image_comp, ← Equiv.Perm.coe_mul, A.mul_self, union_comm]; simp)
    refine ⟨q * q', ⟨?_, c' * c, ?_⟩, fun ε z => ?_, ?_⟩
    · rw [image_prod d, union_union_union_comm]; exact lies_mul (o.mono subset_union_left) (o'.mono subset_union_right)
    · rw [smul_prod d o o', ((flip o).apart (flip o') d).commute.eq, e', mul_assoc, ← ((flip o).apart o' d).commute.eq, e]; simp only [mul_assoc]
    · have x := (null _ (half_pos z)).lift (B := Diagonal.prod d) (countable_both B)
        ((lies_sub (lies_times i) (lies_mul (lies_times i) (lies_cs o))).mono d.subset_compl_right) tendsto_fst (fun n => (lies_times j).apply n.2)
        fun n => by grw [rank_p d, times, Pi.mul_apply, rank_mul_le_right, k.rank_e, mul_comm]
      have y := (null' _ (half_pos z)).lift (B := Diagonal.prod d) (countable_both A)
        ((lies_sub (lies_times j) (lies_mul (lies_times j) (lies_cs o'))).mono d.subset_compl_left) tendsto_snd (fun n => (lies_times i).apply n.1)
        fun n => by grw [rank_p d, times, Pi.mul_apply, rank_mul_le_right, h.rank_e]
      refine ((x.right q').add y).of (funext fun n => ?_)
      have e : times (Diagonal.prod d) (i, j) n = times A i n.1 * times B j n.2 := smul_mul_prod d (A.lies_e _) (B.lies_e _) (A.lies_e _)
      have c := (((lies_times i).apply n.1).apart ((lies_times j).apply n.2) d).commute
      generalize times (Diagonal.prod d) _ = X, times A _ = Y, times B _ = Z at e c ⊢
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, cs_apply, cs_apply (C := Diagonal.prod d), e, map_mul, mul_sub, sub_mul, ← mul_assoc, c.eq]; abel
    · rw [show (Diagonal.prod d).pairs v w = A.pairs v.1 w.1 * B.pairs v.2 w.2 from smul_mul_prod d (A.lies_V _) (B.lies_V _) (A.lies_V _),
        ((lies_pairs _ _).apart o' d).commute.symm.mul_mul_mul_comm, ((lies_mul o (lies_pairs _ _)).apart (lies_mul o' (lies_pairs _ _)) d).rank_mul, rank_p d, rank_V d]
      grw [r, r', mul_mul_mul_comm, mul_near le_rfl le_rfl (by positivity) (by positivity) (rank_le_one _) (rank_le_one _) l]; rfl
  span {v w η} a a' b b' p := by
    rw [V_ne] at a b
    obtain ⟨n, x⟩ := h.span a.1 a'.1 b.1 b'.1 (half_pos p)
    obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt (half_pos p) n
    obtain ⟨m, y⟩ := k.span a.2 a'.2 b.2 b'.2 θ0
    refine ⟨n * m, fun ε z => ?_⟩
    obtain ⟨δ, l⟩ := exists_third z
    obtain ⟨t, top, ne, r, x⟩ := x δ l.1
    obtain ⟨t', top', ne', r', y⟩ := y δ l.1
    refine ⟨(t, t'), ⟨top, top'⟩, (V_ne d).2 ⟨ne, ne'⟩, ?_, fun δ z => ?_⟩
    · simpa only [rank_V d] using! mul_near r r' (norm_nonneg _) (norm_nonneg _) (rank_le_one _) (rank_le_one _) l
    exact Spans.prod d (x _ (half_pos z)) (y _ (half_pos z)) h.toEven k.toEven movable_into movable_into (by linarith) fun _ _ i j =>
      (((above_left d k.toEven v.2).into i.1 i.2).mul ((above_right d h.toEven t).into j.1 j.2)).mono (by linarith)

theorem IsPoly.left {v} (k : Even B) (h : IsPoly A η u v) (o : Lies (A.S ∪ B.S)ᶜ u) : IsPoly (prod d) η u (v, 0) := fun w z l => by
  simpa [Prod.add_def] using (above_left d k w.2).into o (h w.1 z.1 l.1)

theorem IsPoly.right {v} (k : Even A) (h : IsPoly B η u v) (o : Lies (A.S ∪ B.S)ᶜ u) : IsPoly (prod d) η u (0, v) := fun w z l => by
  simpa [Prod.add_def] using (above_right d k w.1).into o (h w.2 z.2 l.2)

end FormsAsCovers.Near.Diagonal

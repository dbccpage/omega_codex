import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.CellPacking

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.Thin.Layout
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd)

local notation "I" => ℕ × ℕ × ℕ

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {v w : ℝ × ℝ} {ε η : ℝ} {C : Thin K F} (L : C.Layout) {q : I} {m θ x : K}

abbrev plain : Set Site := C.S ∪ C.g '' C.S ∪ (L.A ∪ L.B)ᶜ

theorem smul_ev (o : Lies L.plain x) : L.γ • ev x = ev (C.g • x) :=
  ((lies_move even o).congr (h := TestsBoundedBy.spare C.g) (Set.forall_mem_image.2 fun t m => by simp [L.agrees t m])).trans (move_smul even (by simp) x).symm

theorem off_plain : Disjoint (L.B \ C.g '' C.S) L.plain :=
  ((L.disjoint.symm.mono Set.inter_subset_left L.left).union_right Set.disjoint_sdiff_left).union_right (Set.disjoint_left.2 fun _ m n => n (.inr m.1))

theorem apart {X : Type} [MulAction 𝔖 X] {x : X} (o : Lies L.plain x) (n) : L.c n ⫫ x := (L.lies_c n).apart o L.off_plain

theorem first {X : Type} [MulAction 𝔖 X] {x : X} (o : Lies C.S x) : Lies L.plain x := o.mono fun _ m => .inl (.inl m)
theorem copy {X : Type} [MulAction 𝔖 X] {x : X} (o : Lies C.S x) : Lies L.plain (C.g • x) := (o.image _).mono fun _ m => .inl (.inr m)

theorem mul_proj (q l) : C.g • C.p (C.seq q.2.1) * (L.W q).proj l = (L.W q).proj l := by rw [← (L.W q).mul_proj l]; simp only [← mul_assoc, ← smul_mul', C.idem_p]

abbrev twin : Twin K F where
  toPads := L.pads
  m := C.m
  V' q v := C.g • C.V (shrink q.1 v) * L.c (C.κ q)
  E' q j l := emb K F ((L.W q).inj (j, l)) * C.g • C.pad q.1 (C.seq q.2.1)
  U q j l := (L.W q).proj (j, l)
  γ := L.γ
  A := L.A
  B := L.B
  countable := L.countable
  disjoint := L.disjoint
  lies_V _ _ := (C.lies_V _).mono L.left
  lies_E q l := (lying F _).mul_mem ((emb K F).lies_iff.2 (L.lies_u q l)) ((C.lies_pad _ _).mono L.left)
  lies_V' _ _ := (lying K _).mul_mem (((C.lies_V _).image _).mono L.right) ((L.lies_c _).mono Set.inter_subset_left)
  lies_E' _ _ _ := (lying F _).mul_mem ((emb K F).lies_iff.2 (L.lies_W ..).1) (((C.lies_pad _ _).image _).mono L.right)
  lies_U _ _ _ := (L.lies_W ..).2
  mul_self := L.mul_self
  smul_cut q v := by rw [Pads.cut, smul_mul', L.smul_c, L.smul_ev (L.first (C.lies_V _)), map_mul]
  fix t n := by rw [L.agrees t (.inr n), C.fix t (n <| ·.imp (L.left ·) (L.right ·))]
  moves o := (exists_moved ((o.image L.γ).mono L.moves)).imp fun _ => .imp_right Eq.symm
  one := by
    refine ((mk₃_eq_iff (b := 1)).2 (squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) (mul_zero (2 : ℝ) ▸ C.tendsto_p.1.const_mul 2))).trans mk₃.map_one
    have e (l) : C.g • C.pad q.1 (C.seq q.2.1) * emb K F ((L.W q).proj l) = emb K F ((L.W q).proj l) := by
      rw [← L.mul_proj, map_mul, ← mul_assoc, show emb K F (C.g • _) = _ from OpHom.map_smul' .., ← smul_mul']; exact congrArg (C.g • · * _) (C.retract _ _)
    have ap : C.g • C.p (C.seq q.2.1) * L.c (C.κ q) ⫫ (1 : Matrix (Fin (C.m q) × Fin (C.n q)) (Fin (C.m q) × Fin (C.n q)) K) :=
      (Apart.of_fixed fun g => Matrix.ext fun a b => by simp [Matrix.one_apply]).symm
    simp only [mul_assoc, e, ← map_mul, ← map_sum]
    rw [← Fintype.sum_prod_type fun l => (L.W q).inj l * (L.W q).proj l, ← Mx.pack_one, Pi.one_apply, ← map_one (emb K F), ← map_sub, OpHom.rank_map, norm_sub_rev,
      rank_one_sub (by rw [← Mx.pack_mul, mul_one]; intro a b; rw [Matrix.one_apply]; split_ifs <;> simp), ← rkOf_field, Mx.rk_pack _ _ ap, Mx.rk_one, rkOf_field,
      (L.apart (L.copy (C.lies_p _)) _).symm.rank_mul, (corner_of (L.smul_c _)).2]
    simp only [Laurent.rank_smul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linear_combination (C.m_mul q).1 + mul_le_mul_of_nonneg_right (add_le_add (C.n_le q) (one_le_pow₀ (n := 2) (le_add_of_nonneg_left q.1.cast_nonneg))) (norm_nonneg (C.p (C.seq q.2.1)))
  low {δ} p := C.eventually <| (C.eventually_rank (δ, δ)).mono fun N e => (C.base (norm_pos_iff.1 (e.trans_gt (by unfold area; positivity)))).mono fun i h => .of_forall <| by
    rintro _ q rfl rfl - j l
    rw [← (L.W q).mul_proj, ← mul_assoc, (L.apart (L.copy (C.lies_p _)) _).commute.mul_mul_mul_comm, ← smul_mul', h, (corner_of (L.smul_c _)).1]

def times (q : I) (m : K) (d : Fin (C.m q) → Fin (C.n q) → Fin (C.n q) → K) (l : Fin (C.n q)) : K := ∑ p, ev ((L.W q).inj p) * (ev m * d p.1 p.2 l)

def Works (q : I) (ε : ℝ) (m θ : K) (v w : ℝ × ℝ) : Prop := ∀ d, L.twin.HasPair v w d → ∃ (t : K) (y : F), ‖1 - t‖ ≤ ε ∧ ‖y‖ ≤ ε ∧
  (∀ j a b, ev ((1 - C.V (shrink q.1 (v + w))) * m) * (d q j a b * t) = 0 ∧ ev (θ * m - C.g • m) * (d q j a b * t) = 0) ∧
    ev y ∣ ∑ j, ∑ a, ev (L.twin.E' q j a) * comb K (ev <| L.twin.E q ·) (op t • d q j a) - comb K (ev <| L.twin.E q ·) (L.times q m (op t • d q))

theorem absorbs {d} (h : L.twin.HasPair v w d) (q j a b) : ev (C.pairs (shrink q.1 v) (shrink q.1 w)) * d q j a b = d q j a b ∧ ev (L.c (C.κ q)) * d q j a b = d q j a b ∧
    od (corner K (C.κ q)) * d q j a b = d q j a b := by
  have k {x y z : K} (c : Commute x y) (i : x * x = x) (j : y * y = y) (e : x * y * z = z) : x * z = z ∧ y * z = z := by
    rw [← e]; exact ⟨by simp only [← mul_assoc, i], by rw [← mul_assoc, c.symm.left_comm, j]⟩
  have s := k ((L.apart (L.copy (C.lies_V _)) _).commute.symm.map ev) (by rw [← map_mul, ← smul_mul', C.idem_V]) (by rw [← map_mul, (corner_of (L.smul_c _)).1])
    ((congrArg (· * _) (map_mul ev ..).symm).trans (h q j a b).1)
  have t := k (evenEmbedding_apart_oddEmbedding ..).commute (by rw [← map_mul, C.idem_V]) (by rw [← map_mul, corner_spec.1]) (h q j a b).2
  exact ⟨by rw [FormsAsCovers.Near.Cells.pairs, map_mul, mul_assoc, t.1, s.1], s.2, t.2⟩

theorem eventually_works {N i} (p : 0 ≤ η) (s : (withPad C.toCells (C.lies_pad N)).Swaps i η m θ (shrink N v) (shrink N w)) (o : Lies L.plain (m, θ, C.g • m)) :
    ∀ᶠ k in C.thin, ∀ q : I, q.1 = N → C.seq q.2.1 = i → C.seq q.2.2 = k → L.Works q (3 * η * (N + 1) ^ 2) m θ v w := by
  simp only [lies_prod] at o
  have on : Lies (C.S ∪ C.g '' C.S) (C.pairs (shrink N v) (shrink N w)) :=
    (lying K _).mul_mem (((C.lies_V _).image _).mono Set.subset_union_right) ((C.lies_V _).mono Set.subset_union_left)
  obtain ⟨⟨T, lT, cT, oT⟩, U, lU, cU, oU⟩ := And.intro o.1.exists_countable (lies_pi.2 L.lies_c).exists_countable
  obtain ⟨z, small, off, h⟩ := s.acts.off ((C.countable.union (C.countable.image C.g)).union cT) cU (L.off_plain.symm.mono (Set.union_subset Set.subset_union_left lT) lU) fun k =>
    have e := (C.lies_pad N k).mono (T := C.S ∪ C.g '' C.S ∪ T) fun _ m => .inl (.inl m)
    (lying F _).mul_mem (sub_mem (mul_mem e ((emb K F).lies_iff.2 (oT.mono Set.subset_union_right))) (mul_mem (((C.lies_pad N i).image _).mono fun _ m => .inl (.inr m)) e))
      ((emb K F).lies_iff.2 (on.mono Set.subset_union_left))
  refine h.mono ?_
  rintro _ ⟨y, far, share⟩ q rfl rfl rfl d has
  obtain ⟨Δ, eq⟩ : ∃ Δ, (C.pad q.1 (C.seq q.2.2) * emb K F m - C.g • C.pad q.1 (C.seq q.2.1) * C.pad q.1 (C.seq q.2.2)) * emb K F (C.pairs (shrink q.1 v) (shrink q.1 w)) - y * emb K F z = Δ := ⟨_, rfl⟩
  replace far : Lies Uᶜ Δ := eq ▸ far
  replace share : ‖Δ‖ ≤ η * ‖C.p (C.seq q.2.1)‖ * ‖C.p (C.seq q.2.2)‖ := eq ▸ share
  replace on : Lies L.plain _ := on.mono Set.subset_union_left
  have size := (corner_of (L.smul_c (C.κ q))).2
  have κ := C.κ_pos q
  have rank {x : K} (ap : L.c (C.κ q) ⫫ x) (l : ‖x‖ ≤ η * ‖C.p (C.seq q.2.1)‖) (j a b) : ‖ev x * d q j a b‖ ≤ η * ‖C.p (C.seq q.2.1)‖ / C.κ q / C.κ q := by
    rw [← (L.absorbs has ..).2.1, ← (L.absorbs has ..).2.2, ← mul_assoc, ← mul_assoc, ← map_mul]
    grw [rank_mul_le_left, (evenEmbedding_apart_oddEmbedding ..).rank_mul, norm_ev, norm_auxMap, ap.symm.rank_mul, size, corner_spec.2, l]; rfl
  let f := ![z, (1 - C.V (shrink q.1 v + shrink q.1 w)) * m * C.pairs (shrink q.1 v) (shrink q.1 w), (θ * m - C.g • m) * C.pairs (shrink q.1 v) (shrink q.1 w)]
  obtain ⟨t, kill, lt⟩ := exists_fix_all .univ fun (r, j, a, b) => ev (f r) * d q j a b
  obtain ⟨Y, dvd, lY⟩ := exists_dvd_all .univ fun (p, b) => emb K F ((L.u q).inj b) * emb K F ((L.W q).inj p) * (Δ * emb K F (L.c (C.κ q)))
  replace kill (r j a b) : ev (f r) * (d q j a b * (1 - t)) = 0 := by rw [← mul_assoc, mul_one_sub, kill (r, j, a, b) (by simp), sub_self]
  have pairs (j a b) : ev (C.pairs _ _) * (d q j a b * (1 - t)) = _ := (mul_assoc ..).symm.trans (congrArg (· * (1 - t)) (L.absorbs has q j a b).1)
  refine ⟨1 - t, Y, ?_, lY.trans ((Finset.sum_le_card_nsmul _ _ (η * ‖C.p (C.seq q.2.1)‖ * ‖C.p (C.seq q.2.2)‖ / C.κ q) fun _ _ => ?_).trans ?_), fun j a b => ?_, ?_⟩
  · rw [sub_sub_cancel]
    refine lt.trans ((Finset.sum_le_card_nsmul _ _ _ fun x _ => rank ((?_ : ∀ r, L.c (C.κ q) ⫫ f r) x.1) ((?_ : ∀ r, ‖f r‖ ≤ _) x.1) x.2.1 x.2.2.1 x.2.2.2).trans ?_)
    · intro r; fin_cases r
      exacts [⟨_, oU.apply _, off⟩, L.apart ((lying K _).mul_mem (mul_mem (sub_mem (one_mem _) (L.first (C.lies_V _))) o.1) on) _,
        L.apart ((lying K _).mul_mem (sub_mem (mul_mem o.2.1 o.1) o.2.2) on) _]
    · intro r; fin_cases r; exacts [small, s.deg, s.symm]
    have := mul_le_mul_of_nonneg_left (mul_le_mul (C.m_mul q).2 (C.n_le q) (by positivity) zero_le_one) p
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; linear_combination 3 * this
  · grw [rank_mul_le_right, ((emb K F).apart ⟨_, oU.apply _, far⟩).symm.rank_mul, OpHom.rank_map, size, share]; rfl
  · have := mul_le_mul_of_nonneg_left (mul_le_mul (C.m_mul q).2 (C.n_mul q).2 (by positivity) zero_le_one) p
    refine le_trans (b := η) ?_ (le_mul_of_le_mul_of_nonneg_left (by linarith) (one_le_pow₀ (le_add_of_nonneg_left q.1.cast_nonneg)) (by positivity))
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; linear_combination this
  · rw [← pairs, shrink_add]; simp only [← mul_assoc _ (ev (C.pairs ..)), ← map_mul]; exact ⟨kill 1 j a b, kill 2 j a b⟩
  simp only [comb_eq, times, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm (t := (.univ : Finset (_ × _))), Fintype.sum_prod_type]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => (map_dvd ev (dvd ((j, a), b) (by simp))).trans ⟨-emb K F (d q j a b * (1 - t)), ?_⟩
  have comm {x y : F} (a : Lies L.A x) (b : Lies L.B y) : Commute (ev x) (ev y) := (a.apart b L.disjoint).commute.map ev
  have W := (emb K F).lies_iff.2 (L.lies_W q (j, a)).1
  have u := (emb K F).lies_iff.2 (L.lies_u q b)
  have c := congrArg (emb K F <| · * (1 - t)) (L.absorbs has q j a b).2.1
  replace kill := congrArg (emb K F) (kill 0 j a b)
  replace pairs := congrArg (emb K F) (pairs j a b)
  simp only [Pi.smul_apply, op_smul_eq_mul, mul_assoc] at c ⊢
  generalize d q j a b * (1 - t) = D at *
  simp only [map_mul, map_ev, map_zero, f, Matrix.cons_val_zero] at c kill pairs
  simp only [← eq, map_mul, map_ev, map_sub, mul_neg, mul_assoc, c, sub_mul, kill, pairs, mul_zero, sub_zero, mul_sub, neg_sub, (comm ((C.lies_pad _ _).mono L.left) W).left_comm,
    (comm u (((C.lies_pad _ _).image _).mono L.right)).symm.left_comm, (comm u W).symm.left_comm]

theorem eq_zero {d} (h : L.twin.HasPair v w d) (n : ¬0 ≤ w) : d = 0 := by
  ext q j a b
  rw [← (h q j a b).2]
  simp [Pads.cut, of_not_not fun z : C.V (shrink q.1 w) ≠ 0 => n (nonneg_of_smul_nonneg_of_pos_left (C.nonneg z) (by positivity))]

theorem exists_product (v w) : ∃ m θ : I → K, (∀ q, Lies L.plain (m q) ∧ C.g • C.p (C.seq q.2.1) * m q = m q) ∧ ∀ {v' w' d}, (v', w') = (v, w) ∨ (v', w') = (w, v) →
    L.twin.HasPair v' w' d → ∃ t : I → K, mk₃ t = 1 ∧ letI c q := L.times q (m q) (op (t q) • d q)
      L.twin.Has (v' + w') c ∧ L.twin.out c = L.twin.both d ∧ ∀ q j a b, ev (θ q * m q - C.g • m q) * (d q j a b * t q) = 0 := by
  obtain ⟨x, h, lim⟩ := exists_slow' (fun q (x : K × K × ℝ) => (Lies L.plain x.1 ∧ C.g • C.p (C.seq q.2.1) * x.1 = x.1) ∧ L.Works q x.2.2 x.1 x.2.1 v w ∧ L.Works q x.2.2 x.1 x.2.1 w v)
    (fun _ x => x.2.2) (fun q => ⟨(0, 0, 1), ⟨.of_fixed smul_zero, mul_zero _⟩, by constructor <;> exact fun _ _ => ⟨0, 1, by simp⟩⟩) fun ε p => by
      by_cases z : 0 ≤ v ∧ 0 ≤ w
      swap
      · have k {v w} (z : ¬(0 ≤ v ∧ 0 ≤ w)) (q) : L.Works q 0 0 0 v w := fun d h => by
          obtain rfl : d = 0 := (not_and_or.1 z).elim (fun n => by rw [← L.twin.swap_swap d, L.eq_zero h.swap n, map_zero]) (L.eq_zero h)
          exact ⟨1, 0, by simp [times]⟩
        exact .of_forall fun q => ⟨0, ⟨⟨.of_fixed smul_zero, mul_zero _⟩, k z q, k (z ·.symm) q⟩, p.le⟩
      refine C.eventually ((eventually_shrink (v + w)).mono fun N l => (C.swaps N (η := ε / (3 * (N + 1) ^ 2)) (shrink_nonneg N z.1) (shrink_nonneg N z.2)
        (shrink_add .. ▸ l) (by positivity)).mono fun i ⟨m, θ, e, a, b⟩ => ?_)
      obtain ⟨g, fix, o⟩ := Free.exists_into (C.countable.union (C.countable.image C.g)) (Nominal.lies (m, θ)) L.spare
      replace o := lies_prod.1 (o.mono (Set.union_subset_union Set.inter_subset_left L.off_spare.subset_compl_right))
      have k := lies_prod.2 ⟨o.1, lies_prod.2 ⟨o.2, (o.1.image C.g).mono <| Set.image_subset_iff.2 <| by
        rintro t ((m | ⟨t, m, rfl⟩) | n)
        exacts [.inl (.inr ⟨t, m, rfl⟩), .inl (.inl (Set.mem_of_eq_of_mem (C.smul_smul t) m)), .inr (Set.mem_of_eq_of_mem (C.fix t (n <| ·.imp (L.left ·) (L.right ·))) n)]⟩⟩
      filter_upwards [L.eventually_works (by positivity) (a.smul fix) k, L.eventually_works (by positivity) (b.smul fix) k] with _ a b q x y z
      exact ⟨(_, _, _), ⟨⟨o.1, by rw [y, ← (((C.lies_p i).image C.g).mono Set.subset_union_right).fixed fix, ← smul_mul', e]⟩, a q x y z, b q x y z⟩, le_of_eq (by dsimp; field_simp)⟩
  refine ⟨(x · |>.1), (x · |>.2.1), (h · |>.1), fun {v' w' d} e has => ?_⟩
  choose t y a b k dvd using fun q => (show L.Works q (x q).2.2 (x q).1 (x q).2.1 v' w' by rcases e with e | e <;> cases e; exacts [(h q).2.1, (h q).2.2]) d has
  have one : mk₃ t = 1 := ((mk₃_eq_iff (a := 1) (b := t)).2 (mk₃_eq_zero.1 ((null_iff (a := (1 - t ·))).2 fun ε p => (lim ε p).mono fun q => (a q).trans))).symm.trans mk₃.map_one
  refine ⟨t, one, fun q l => ?_, ?_, (k · · · · |>.2)⟩
  · simp only [times, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    replace k := (k q p.1 p.2 l).1
    rw [one_sub_mul, map_sub, sub_mul, sub_eq_zero, map_mul, mul_assoc] at k
    rw [(L.twin.commute_cut (L.twin.off (L.lies_W ..).1) ..).left_comm, Pads.cut, mul_assoc, (evenEmbedding_apart_oddEmbedding (x q).1 (corner K _)).commute.symm.left_comm]
    simp only [Pi.smul_apply, op_smul_eq_mul]; rw [← mul_assoc (od _), (L.absorbs has ..).2.2, ← k]
  rw [← one_smul (Up K)ᵐᵒᵖ (L.twin.both d), ← op_one, ← one, Twin.op_both]
  exact (vec_eq_vec (vec_share (null_iff.2 fun ε p => (lim ε p).mono fun q => (b q).trans) dvd)).symm

abbrev exchange : Exchange K F where
  toTwin := L.twin
  both_mem {v w} _ h := let ⟨_, _, _, k⟩ := L.exists_product v w; let ⟨_, _, a, b, _⟩ := k (.inl rfl) h; ⟨_, a, b⟩
  symmetric {v w d} h z := by
    obtain ⟨m, θ, on, k⟩ := L.exists_product v w
    obtain ⟨t, one, has, e, symm⟩ := k (.inl rfl) h
    obtain ⟨s, two, zero⟩ := has.exists_kill (e.trans z)
    obtain ⟨u, -, -, e, -⟩ := k (.inr rfl) (d := fun q => op (L.γ • (t * s) q) • L.twin.swap d q) fun q j a b => by
      simp only [Pi.smul_apply, op_smul_eq_mul, ← mul_assoc]; exact ⟨congrArg (· * _) (h.swap q j a b).1, congrArg (· * _) (h.swap q j a b).2⟩
    rw [← L.twin.op_both fun q => L.γ • (t * s) q, ← smul_mk₃, RingHom.map_mul, one, two, mul_one, smul_one, op_one, one_smul] at e
    refine e.symm.trans (.trans (congrArg _ (funext₂ fun q l => Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ ?_)) L.twin.out.map_zero)
    replace zero := congrArg (ev ((L.W q).proj (p.1, l)) * ·) (zero q p.2)
    simp only [times, ← mul_assoc _ _ (s q), Finset.mul_sum, ← mul_assoc (ev ((L.W q).proj _)), ← map_mul] at zero
    rw [Fintype.sum_eq_single (p.1, l) fun _ n => by simp [(L.W q).proj_inj_of_ne n.symm], (L.W q).proj_inj, ← mul_assoc, ← map_mul, (L.apart (on q).1 _).commute.right_comm,
      (on q).2, map_mul] at zero
    simp only [Pi.smul_apply, op_smul_eq_mul, Twin.swap_apply, Pi.mul_apply] at zero ⊢
    rw [mul_assoc (ev _), ← mul_assoc (ev (L.c _)), (L.absorbs h ..).2.1, mul_zero] at zero
    replace symm := congrArg (· * s q) (symm q p.1 l p.2)
    simp only [map_sub, sub_mul, map_mul, mul_assoc (ev (θ q)), zero, mul_zero, zero_mul, zero_sub, neg_eq_zero, ← L.smul_ev (on q).1] at symm
    replace symm := congrArg (L.γ • ·) symm
    simp only [smul_mul', ← mul_smul, L.mul_self, one_smul, smul_zero] at symm
    simp only [← mul_assoc, smul_mul'] at symm ⊢; rw [symm, zero_mul]

end FormsAsCovers.Summit.Prime.Yoneda.Thin.Layout

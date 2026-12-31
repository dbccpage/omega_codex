import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.Main

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Model.Over Matrix NearSectionPair
open Grand.Limit (Divisors)
open Fintype (card)

variable {K F α β γ : Type} [OpField K] [OpField F] [Fintype α] [Fintype β] [Fintype γ] {u v : ℝ × ℝ} {r : ℝ} {k l : ℕ}

variable [Consts K F] [Serves K F] in
theorem Pads.exists_mixed (S : Pads K F) {y : Matrix γ β (Up F)} {z : Matrix γ α (Up F)} (h : Rk (S.image y v) (S.image z u) < .ofReal (r * area v)) :
    ∃ (q : Matrix β β (Up F)) (p : Matrix α β (Up F)), (∀ a b, S.IsSample v (q a b)) ∧ (∀ a b, S.IsSample u (p a b)) ∧ y * q = z * p ∧ card β - r ≤ Mx.rk q := by
  have zero {v} : S.IsSample v 0 := ⟨0, .trans (congrArg _ (funext fun _ => map_zero _)) mk₃.map_zero⟩
  obtain le | lt := le_or_gt (card β : ℝ) r
  · exact ⟨0, 0, fun _ _ => zero, fun _ _ => zero, by simp, by simpa [Mx.rk_zero]⟩
  have pos := ENNReal.ofReal_pos.1 (bot_le.trans_lt h)
  have A : 0 < area v := (area_nonneg v).lt_of_ne' (right_ne_zero_of_mul pos.ne')
  obtain ⟨Z, le, g, l⟩ := Rk.exists_fg_of_lt (r := .ofReal ((card β - r) * area v)) (X := S.cols β v ⊓ (S.image z u).comap (lin K y)) (Y := ⊥) <| not_le.1 fun l => by
    have k := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top l) h l
    rw [Rk.map_add_comap (f := lin K y) (Y' := S.image z u) bot_le, S.Rk_cols, ← ENNReal.ofReal_add pos.le (by nlinarith)] at k
    exact k.ne (congrArg _ (by ring))
  obtain ⟨n, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 g
  replace le (i) := le (Submodule.subset_span ⟨i, rfl⟩)
  choose x' m e using fun i => (le i).2
  obtain ⟨Q, sample, null, k⟩ := S.exists_solutions (v := Sum.elim (fun _ => v) fun _ => u) (fromCols y (-z)) (x := fun i => Sum.elim (x i) (x' i))
    (fun i => Sum.rec (fun b => S.O_le _ ((le i).1 b trivial)) fun a => S.O_le _ (m i a trivial)) fun i g => by
      simpa [add_neg_eq_zero, lin_apply] using (congrFun (e i) g).symm
  obtain ⟨w, t, same⟩ := exists_sample (Up K) Q.toRows₁
  replace sample (a b) : S.IsSample (Sum.elim (fun _ => v) (fun _ => u) a) ((Q * w.map (emb _ (Up F))) a b) := .comb (sample a) (w · b)
  rw [← fromRows_toRows Q, fromCols_mul_fromRows, Matrix.neg_mul, add_neg_eq_zero] at null
  refine ⟨Q.toRows₁ * w.map (emb _ (Up F)), Q.toRows₂ * w.map (emb _ (Up F)), (sample <| .inl ·), (sample <| .inr ·), by simp only [← Matrix.mul_assoc, null], ?_⟩
  grw [S.even_cols (v := v) (z := Q.toRows₁) (Submodule.span_le.2 (Set.range_subset_iff.2 (le · |>.1)))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (k i).imp fun _ h => funext (h <| .inl ·)))] at l
  exact (lt_of_mul_lt_mul_right (ENNReal.ofReal_lt_ofReal_iff'.1 l).1 A.le).le.trans ((congrArg Mx.rk same).ge.trans (Mx.rk_mul_le_left ..))

theorem exists_inverse_of_rk {z : Matrix α β K} {p : Matrix β β K} {q : Matrix α α K} (a : z * p = z) (b : q * z = z) (l : Mx.rk p ≤ Mx.rk z) (k : Mx.rk q ≤ Mx.rk z) :
    ∃ w : Matrix β α K, w * z = p ∧ z * w = q := by
  classical
  obtain ⟨w, e, -⟩ := Mx.regular z
  have x := rk_add_rk_le (y := z) (z := p) (p := 1 - w * z) (by rw [← Matrix.mul_assoc, a, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.mul_one, sub_self])
  have y := rk_frobenius (1 - z * w) q z
  rw [show (1 - z * w) * q * z = 0 by rw [Matrix.mul_assoc, b, Matrix.sub_mul, e, Matrix.one_mul, sub_self], Mx.rk_zero] at y
  rw [a, mul_one_sub] at x; rw [b, one_sub_mul] at y
  refine ⟨p * w * q, ?_, ?_⟩ <;> [rw [Matrix.mul_assoc, b, Matrix.mul_assoc]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a]] <;> exact (sub_eq_zero.1 (eq_zero_of_rk fun _ _ => by linarith)).symm

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {a b o : Deg H} {M : Y.Mod H}
  {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {B : Ground} {A : B.Tame tripleUltrafilter}

theorem NearSectionPair.Generates.rk_le (g : T.Generates L a) (h : T.Generates L b) {𝒪} (U : T.Frame L 𝒪 a k) (V : T.Frame L 𝒪 b l) {n : ℕ} (e : a + T.deg (n, n) = b) : Mx.rk U.P ≤ Mx.rk V.P :=
  le_of_tendsto_of_tendsto ((g.tendsto_dim U).comp (tendsto_add_atTop_nat n)) (h.tendsto_dim V) <| (eventually_gt_atTop 0).mono fun m p => by
    simp only [Function.comp, ← e, add_assoc, ← map_add, Prod.mk_add_mk, Nat.cast_add, add_comm (m : ℝ)]
    exact div_le_div_of_nonneg_left dim_nonneg (by positivity) (by gcongr; simp)

theorem Link.le_of (N : Link A S.toTwin) (V : T.Frame L N.order b l) {Z : Matrix (Fin l) γ (Up F)} (isLocal : N.Local Z) (c m)
    (h : ∀ t > (0 : ℚ), ∀ (r) (e : Fin r → T.Letter M b), ∃ (α : Type) (_ : Fintype α) (x : Matrix γ α (Up F)) (u : _), N.Local x ∧
      Rk (S.image (mx V.G e) (t, t)) (S.image (Z * x) u) < .ofReal (t * area (t, t))) : Mx.rk V.P ≤ Mx.rk (N.on c m Z) := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨u, z, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (N.narrow c l (half_pos p))
  obtain ⟨t, z, lt⟩ := exists_rat_btwn (show 0 < u from z)
  have step {α : Type} [Fintype α] {y : Matrix (Fin l) (Fin l) (Up F)} {x : Matrix (Fin l) α (Up F)} {u} (a : N.Local y) (b : N.Local x) :
      (∃ (q : Matrix (Fin l) (Fin l) (Up F)) (p : Matrix α (Fin l) (Up F)), (∀ a b, S.IsSample (t, t) (q a b)) ∧ (∀ a b, S.IsSample u (p a b)) ∧ y * q = x * p ∧ (card (Fin l) : ℝ) - t ≤ Mx.rk q) →
      Mx.rk (N.on c m y) ≤ Mx.rk (N.on c m x) + ε / 2 := by
    rintro ⟨q, p, i, j, e, large⟩
    have := Mx.rk_sylvester (N.on c m y) (N.on c m q)
    rw [← on_mul c m a fun _ _ => N.mem_ring.2 (N.sample (i ..)).1, e, on_mul c m b fun _ _ => N.mem_ring.2 (N.sample (j ..)).1] at this
    rw [Fintype.card_fin] at this large; linarith [Mx.rk_mul_le_left (N.on c m x) (N.on c m p), show _ ≤ Mx.rk (N.on c m q) from sub ⟨z, lt⟩ m q i large]
  have pos : 0 < t := mod_cast z
  obtain ⟨_, e, -, -, first⟩ := V.narrow pos z
  obtain ⟨w, -, u, C, int, -, -, same⟩ := V.coords.exists_frame (k := l) (T.isRow L b) N.order e (by simpa using Mx.rk_le_rows (mx V.G e))
  obtain ⟨α, _, x, v, mem, small⟩ := h t pos _ e
  have const (c) : emb (Up Y.C) (Up F) c ∈ N.ring := N.mem_ring.2 (N.isLocal (N.order.const _))
  have loc := (local_G V e).mul (y := w) fun i j => let ⟨_, _, e⟩ := C i j; e ▸ const _
  replace first := step (y := V.one) (fun _ _ => const _) (local_G V _) first
  have second := step loc (isLocal.mul mem) (S.exists_mixed ((Rk.mono_left (Letters.image_mul (C · · |>.poly) ..)).trans_lt small))
  rw [on_mul c m isLocal mem] at second
  rw [← same, on_mul c m loc fun _ _ => N.mem_ring.2 (N.isLocal (int ..)), rk_const] at first
  linarith [Mx.rk_mul_le_left (N.on c m (mx V.G e * w)) (N.on c m u), Mx.rk_mul_le_left (N.on c m Z) (N.on c m x)]

theorem Link.le_of_onto (N : Link A S.toTwin) (U : T.Frame L N.order a k) (V : T.Frame L N.order b l) (f : γ → T.Maps M a b) (h : ∀ v ≥ 0, ⨆ j, ((f j).lim L v).range = ⊤) (c m) :
    Mx.rk V.P ≤ Mx.rk (N.on c m (.of fun i (p : Fin k × γ) => NearSectionPair.mat U V (f p.2) i p.1)) := N.le_of V (Z := .of fun i (p : Fin k × γ) => NearSectionPair.mat U V (f p.2) i p.1) (fun _ _ => local_mat U V _ _ _) c m fun t pos r e' => by
  classical
  obtain ⟨η, q, few⟩ := exists_pos_mul_lt (Rat.cast_pos (K := ℝ).2 pos) (card γ)
  obtain ⟨r, e, -, small, -⟩ := U.narrow pos q
  have same : Matrix.of (fun i (p : Fin k × γ) => NearSectionPair.mat U V (f p.2) i p.1) * blockDiagonal (fun _ : γ => mx U.G e) = mx V.G fun p : Fin r × γ => Letter.map (e p.1) (f p.2) := by
    ext; simp [mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, ← mat_G U V, mulVec, dotProduct]
  refine ⟨Fin r × γ, inferInstance, blockDiagonal fun _ => mx U.G e, (t, t), fun _ _ => by rw [blockDiagonal_apply]; split_ifs; exacts [local_G U e _ _, zero_mem _],
    (congrArg (Rk _ <| S.image · _) same).trans_lt ?_⟩
  have A : 0 < area (t, t) := by unfold area; positivity
  refine (V.coords.obeys.Rk_le (T.isRow L b) ..).trans_lt <| (Rk.mono_left (X' := ⨆ j, Submodule.map (PermutationTwist.map (K := Up Y.C) S.γ ((f j).lim L (t, t))) ⊤) fun x _ => ?_).trans_lt <|
    (Rk.iSup_le_sum ..).trans_lt <| (Finset.sum_le_card_nsmul _ _ _ fun j _ => le_trans (le_trans (Rk.anti_right ?_) (Rk.map_le ..)) small.le).trans_lt ?_
  · exact Submodule.iSup_induction (fun j => ((f j).lim L (t, t)).range) (motive := fun x => (PermutationTwist.val S.γ).symm x ∈ ⨆ j, Submodule.map (PermutationTwist.map (K := Up Y.C) S.γ ((f j).lim L (t, t))) ⊤)
      ((h (t, t) (by simp [Prod.le_def, pos.le])).ge trivial) (fun j _ ⟨y, e⟩ => Submodule.mem_iSup_of_mem j ⟨y, trivial, e⟩) (Submodule.zero_mem _) fun _ _ => Submodule.add_mem _
  · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    refine ⟨fun p => if p.2 = j then x p.1 else 0, fun p _ => by dsimp only; split_ifs; exacts [m _ trivial, Submodule.zero_mem _], ?_⟩
    rw [Letters.sum_apply, Letters.sum_apply, map_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => (Fintype.sum_eq_single j (by simp +contextual)).trans (.trans (by simp) (NearSectionPair.ψ_map L _ (f j) (m i trivial)))
  rw [← ENNReal.ofReal_nsmul, ENNReal.ofReal_lt_ofReal_iff (by positivity), nsmul_eq_mul, ← mul_assoc]; exact mul_lt_mul_of_pos_right few A

theorem Link.le_on (N : Link A S.toTwin) (g : T.Generates L a) (U : T.Frame L N.order a k) (V : T.Frame L N.order b l) {n : ℕ} (eq : a + T.deg (n, n) = b) (le : a.1 ≤ b.1) (c m) :
    Mx.rk V.P ≤ Mx.rk (N.on c m (NearSectionPair.mat U V ((T.isFree_one le).maps M))) := N.le_of V (local_mat U V _) c m fun t pos _ e' => by
  obtain ⟨η, q, few⟩ := exists_pos_mul_lt (show 0 < t * area (t, t) by unfold area; positivity) (area ((n + t : ℚ), (n + t : ℚ)))
  obtain ⟨_, e, -, small⟩ := g.exists_letters pos q
  replace small := (small (n + t) (by simp)).trans_le (ENNReal.ofReal_le_ofReal ((mul_comm ..).trans_le few.le))
  obtain ⟨v, small, big, row⟩ : ∃ v, Rk ⊤ ((T.letters L a).image S.toTwin e v) < .ofReal (t * area (t, t)) ∧ ((t : ℝ), (t : ℝ)) ≤ v ∧ b + T.deg (t, t) = a + T.deg v :=
    ⟨_, small, by simp, by rw [← eq, add_assoc, ← map_add]; simp⟩
  have lim := T.lim_one L le v
  generalize (T.isFree_one le).maps M = f at lim ⊢
  refine ⟨_, inferInstance, _, v, local_G U e, lt_of_le_of_lt (by
    rw [NearSectionPair.mat_mul_matrix]
    refine (le_trans (b := Rk ((S.cols _ (t, t)).map ((T.letters L b).sum e' v))
      ((T.letters L b).image S.toTwin (fun i => (e i).map f) v)) ?_ (le_trans (Rk.mono ?_ ?_) (Rk.map_le (PermutationTwist.map (K := Up Y.C) S.γ (f.lim L v)) ..)))
    · rw [Rk.map_left, Rk.map_left, ← Rk.self_inf _ (Submodule.comap ((T.letters L b).sum e' v) _)]
      refine Rk.anti_right fun x ⟨m, y, n, k⟩ => ⟨y, n, funext fun r => ?_⟩
      have := V.coords.obeys.eq_zero (T.isRow L b) (v := v) (e := Sum.elim (fun i => (e i).map f) e') (x := Sum.elim y (-x))
        (Sum.rec (fun i _ => n i trivial) fun i _ => Submodule.neg_mem _ (S.O_mono big (m i trivial))) <| by
          rw [← add_neg_eq_zero, ← LinearMap.map_neg, Letters.sum_apply, Letters.sum_apply] at k; rw [Letters.sum_apply, Fintype.sum_sum_type]; exact k
      simpa [lin_apply, add_neg_eq_zero] using congrFun this r
    · rintro _ ⟨x, m, rfl⟩
      rw [Letters.sum_apply]
      refine Submodule.sum_mem _ fun i _ => ?_
      have k {o} (e : o = a + T.deg v) (x) : ∃ y, f.lim L v y = Free.act L o _ 1 x := by subst e; exact ⟨x, lim x⟩
      exact (k row _).imp fun _ h => ⟨trivial, h.trans ((Letter.val_ψ L _ (S.O_mono big (m i trivial))).trans (Letter.π_one L _ big (S.Θ_mem (m i trivial)))).symm⟩
    · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨x, m, by rw [Letters.sum_apply, Letters.sum_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => NearSectionPair.ψ_map L _ f (m i trivial)⟩) small⟩

namespace Sites
variable {N : Sites T A} {n : Deg H → ℕ} (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a)) (c : B.Cell tripleUltrafilter) (m : ℕ)

theorem rk_on {s} (j : Joins a b s) : Mx.rk ((inner R).on c m a b s) = Mx.rk (N.on c m (sec (R a j.1).1 (R b j.2).1 (QuaternionForms.move T.free s))) := by
  have const {k} (x : Matrix (Fin k) (Fin k) (Up Y.C)) : N.Local (x.map (emb _ (Up F))) := fun _ _ => N.mem_ring.2 (N.isLocal (N.order.const _))
  have le {k l} {x : Matrix (Fin k) (Fin l) (Up F)} (h : N.Local x) (U : Matrix (Fin k) (Fin k) (Up Y.C)) (V : Matrix (Fin l) (Fin l) (Up Y.C)) :
      Mx.rk (N.on c m (U.map (emb _ (Up F)) * x * V.map (emb _ (Up F)))) ≤ Mx.rk (N.on c m x) := by
    grw [Link.on_mul c m ((const _).mul h) (const _), Link.on_mul c m (const _) h, Mx.rk_mul_le_left, Mx.rk_mul_le_right]
  refine (congrArg (fun x => Mx.rk (Matrix.map x (c.loc m))) (ι_act R j)).trans ((le (by rw [sec_eq _ _ (j.isFree T o)]; exact Link.local_mat _ _ _) ..).antisymm
    (le_trans (le_of_eq ?_) (le (x := (R a j.1).mat (R b j.2) s) (Row.mat_mem _ _ j · · |>.1) (R b j.2).V (R a j.1).U)))
  simp only [Row.mat, ← Matrix.mul_assoc, ← Matrix.map_mul, Row.inv, sec_eq _ _ (j.isFree T o)]; rw [Matrix.mul_assoc, ← Matrix.map_mul, Row.inv, one_mat, NearSectionPair.mat_one]; rfl

theorem exists_inverse (j : Joins a b (1 : ℕ × ℕ × ℕ → Y.Ring)) {r : ℕ} (le : b.1 ≤ ↑(a + T.deg (r, r))) :
    ∃ w : Matrix (Fin ((inner R).n a)) (Fin ((inner R).n b)) (Op (c.Λ m).L), w * (inner R).on c m a b 1 = (inner R).on c m a a 1 ∧ (inner R).on c m a b 1 * w = (inner R).on c m b b 1 := by
  have z : (0 : ℝ × ℝ) ≤ (↑r, ↑r) := ⟨r.cast_nonneg, r.cast_nonneg⟩
  have up {a b : Deg H} (p : Grand.Limit.IsConvex a.1) (q : Grand.Limit.IsConvex b.1) (l : a.1 ≤ ↑(b + T.deg (r, r))) : Joins a (b + T.deg (r, r)) (1 : ℕ × ℕ × ℕ → Y.Ring) :=
    ⟨p, Grand.Limit.IsConvex.add q (T.isConvex z), fun _ => Y.all.one (sub_nonneg.2 l)⟩
  have full {a : Deg H} (p : Grand.Limit.IsConvex a.1) : 
      Mx.rk ((inner R).on c m (a + T.deg (r, r)) (a + T.deg (r, r)) 1) ∈ Set.Icc (Mx.rk ((inner R).on c m a a 1)) (Mx.rk ((inner R).on c m a (a + T.deg (r, r)) 1)) := by
    have j := up p p (le_add_of_nonneg_right (T.nonneg z))
    have l : (a + o).1 ≤ ↑(a + T.deg (r, r) + o) := add_le_add (le_add_of_nonneg_right (T.nonneg z)) le_rfl
    rw [rk_on R c m (.one p), rk_on R c m (.one j.2), rk_on R c m j, 
      (exists_move_eq T.free (1 : ℕ × ℕ × ℕ → Y.Ring)).choose_spec, smul_one, sec_one, sec_one, Link.rk_const, Link.rk_const, sec_eq _ _ (T.isFree_one l)]
    exact ⟨(R a p).generates.rk_le (R _ j.2).generates _ _ (add_right_comm ..), N.le_on (R a p).generates _ _ (add_right_comm ..) l c m⟩
  have k := up j.2 j.1 le
  have mul {a b e} (p : Joins a b (1 : ℕ × ℕ × ℕ → Y.Ring)) (q : Joins b e (1 : ℕ × ℕ × ℕ → Y.Ring)) : (inner R).on c m b e 1 * (inner R).on c m a b 1 = (inner R).on c m a e 1 := by rw [Inner.on_mul _ N.splits c m p q, _root_.mul_one]
  have big := (full j.1).2.trans (mul j k ▸ Mx.rk_mul_le_right ..)
  refine exists_inverse_of_rk (mul (.one j.1) j) (mul j (.one j.2)) ((full j.1).1.trans big) ((full j.2).1.trans ((full j.2).2.trans (le_trans ?_ big)))
  grw [← mul k (e := b + T.deg (r, r)) ⟨k.2, Grand.Limit.IsConvex.add j.2 (T.isConvex z), by rw [add_sub_add_right_eq_sub]; exact j.mem⟩, Mx.rk_mul_le_right, ← mul k (.one k.2), Mx.rk_mul_le_left]

end FormsAsCovers.Summit.Prime.Yoneda.Sites

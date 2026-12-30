import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Connectedness.SeparatingCoordinate

noncomputable section
namespace SteinbergForms.Canonical.Graph
open GaussianFoundations Maass RankTwoForms ValuedField Filter Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n l : ℕ} [n.AtLeastTwo] {G : Type} [Group G] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (T : Y.Toric G) {B t v η : ℝ} {w : Fin 2 → ℝ}
  {f : Y.Pt → Bop K}

def rel (Y : Fibre n K) (y : Y.Pt) (j : Fin 2) (i : Fin n) : ℝ := Y.ord y (.coord j i) - Y.ord y (.coord j 0)

def Sits (Y : Fibre n K) (ρ : Fin 2 → ℝ) (y : Y.Pt) : Prop := ∀ j i, rel Y y j i = if i = 0 then 0 else ρ j

theorem ord_sits : ∀ᶠ y in Y.large, ∀ {ρ}, Sits Y ρ y → ∀ j i, Y.ord y (.coord j i) = if i = 0 then max (-ρ j) 0 else max (ρ j) 0 := Y.ord_coord.mono fun y h ρ s j i => by
  obtain ⟨m, z⟩ := (h j).1
  have := (h j).2 ⟨0, rfl⟩; have := (h j).2 ⟨1, rfl⟩; have a := s j m; have b := s j i; have c := s j 1
  have : (1 : Fin n) ≠ 0 := by simp [Nat.AtLeastTwo.ne_one]
  unfold rel at a b c; clear h s; grind

theorem height_line (ρ) (j i x) : (Cover.Points.deep T ρ).height (.single (.coord j i) x) = x * if i = 0 then 0 else ρ j := by
  rw [← Finsupp.smul_single_one, map_smul, ← one_smul SL(n, ℚ_[ℓ]) (Wall.coord _ _)]; exact congrArg _ (T.height_eq ..)

theorem height_std (ρ) : (Cover.Points.deep T ρ).height (.std n w) = 0 := by simp [Divisor.std_apply, height_line]

theorem sits (ρ) : ∀ᶠ y in (Cover.Points.deep T ρ).mean.ae, Sits Y ρ y := eventually_all.2 fun j => eventually_all.2 fun i =>
  ((Cover.Points.deep T ρ).height_eq (.single (.coord j i) 1 - .single (.coord j 0) 1)).mono fun y e => by
    simpa [height_line, Frames.List.weight, Filling.Forms.weight, rel] using e

theorem weight_std (y) : Y.weight y (.std n w) = w 0 * Y.ord y (.coord 0 0) + w 1 * Y.ord y (.coord 1 0) := by simp [Divisor.std_apply, Filling.Forms.weight]

theorem vanishes_line {ρ} (m : f ∈ Y.forms (.std n w)) : (Cover.Points.deep T ρ).Vanishes (.std n w) v f ↔ ∀ᶠ y in (Cover.Points.deep T ρ).mean.ae, Deep v (f y) := by
  simp only [Frames.Vertex.vanishes_iff_ae _ m, height_std, sub_zero, Bop.deep_iff]

theorem deep_of_line {ρ} (p : 0 ≤ ρ) (q : 0 ≤ η) (h : (Cover.Points.deep T ρ).Vanishes (.std n fun _ => η) v f) :
    ∀ᶠ y in Y.large, ∀ {σ}, Sits Y σ y → Deep (v - η * (ρ 0 + ρ 1 + max (-σ 0) 0 + max (-σ 1) 0)) (f y) := by
  filter_upwards [h.le, ord_sits, Y.ord_coord] with y l o least σ s
  have m (k) : η * (Cover.Points.deep T ρ).metric k y ≤ η * ρ k := mul_le_mul_of_nonneg_left ((T.metric_eq ..).trans_le (ciSup_le fun i =>
    (sub_le_self _ (by rw [one_smul]; exact (least k).2 ⟨i, rfl⟩)).trans (by split; exacts [p k, le_rfl]))) q
  refine (show Deep (v - (Cover.Points.deep T ρ).weight y (.std n fun _ => η)) (f y) by simpa only [Deep, neg_sub] using l).mono ?_
  simp [Frames.List.weight, weight_std, o s, -tsub_le_iff_right]; linarith [m 0, m 1]

theorem three_circles {ρ σ} {u x} (m : t ∈ Set.Icc 0 1) (h : (Cover.Points.deep T ρ).Vanishes (.std n w) u f) (k : (Cover.Points.deep T σ).Vanishes (.std n w) v f)
    (lt : x < t * u + (1 - t) * v) : (Cover.Points.deep T (t • ρ + (1 - t) • σ)).Vanishes (.std n w) x f := by
  obtain ⟨ε, pε, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (2 * max ‖t • ρ + (1 - t) • σ - ρ‖ ‖t • ρ + (1 - t) • σ - σ‖)
  obtain ⟨g, -, o⟩ := Y.exists_perm_off (a := Empty.elim) (b := fun _ : Unit => f) Y.countable nofun nofun fun _ => ⟨_, h.mem⟩
  rw [← add_sub_cancel_right (Divisor.std n w) (ε • .std n 1)] at h k ⊢
  refine inv_smul_smul g f ▸ (Frames.Vertex.vanishes_of_act_le _ (Divisor.ample_std.smul pε) ⟨(h.perm g).mem, o ()⟩ ?_).perm g⁻¹
  have H {τ u} (h : (Cover.Points.deep T τ).Vanishes (Divisor.std n w + ε • .std n 1 - ε • .std n 1) u f)
      (l : ‖t • ρ + (1 - t) • σ - τ‖ ≤ max ‖t • ρ + (1 - t) • σ - ρ‖ ‖t • ρ + (1 - t) • σ - σ‖) {d} (b : d ≤ -(2 * max ‖t • ρ + (1 - t) • σ - ρ‖ ‖t • ρ + (1 - t) • σ - σ‖ * ε)) :
      (Y.act (ε • .std n 1) (.std n w + ε • .std n 1) (g • f)).act ((Cover.Points.deep T (t • ρ + (1 - t) • σ)).lattice _) ≤ twist (d + u) ((Cover.Points.deep T τ).lattice _) := by
    refine (act_mono _ (Limit.lattice_le T (r' := fun k i => if i = 0 then 0 else τ k) (t := d) (fun _ => by simpa using pε.le) (fun j _ => le_trans (by
      split; exacts [by simp, (le_abs_self _).trans (norm_le_pi_norm (t • ρ + (1 - t) • σ - τ) j)]) l) (b.trans_eq (by simp; ring)))).trans ?_
    rw [act_twist, ← twist_twist]; exact (twist d).mono ((Cover.Points.deep T τ).act_le (h.perm g) (o ()))
  refine ((le_inf (H h le_sup_left (neg_le_neg small.le)) (H k le_sup_right (neg_le_neg small.le))).trans (T.concave 1 _ _ _ _ _ m)).trans (twist_le_twist (by linarith) ?_)
  exact (congrArg (fun r => (T.vertex 1 r).lattice _) (by ext j i; by_cases i = 0 <;> simp [*])).le

theorem ord_turn (l) : ∀ᶠ y in Y.large, ∀ j i, Y.ord y (turn n l • .coord j i) = (![1, -1] j * slope l i : ℤ) * T.size j + Y.ord y (.coord j i) :=
  eventually_all.2 fun j => eventually_all.2 fun i => by
    simpa using! T.ord_smul (l := .coord j i) (l' := turn n l • .coord j i) (c := ℓ ^ (![1, -1] j * slope l i)) rfl (by
      rw [Wall.form_smul]; fin_cases j
      · change (turn n l).1.mulVec _ = _; simp [turn, Wall.coord, ← Pi.single_smul]
      · change (turn n l)⁻¹.1.transpose.mulVec _ = _; rw [turn_inv]; simp [Wall.coord, ← Pi.single_smul])

theorem sits_turn (l : ℕ) : ∀ᶠ y in Y.large, ∀ ρ, Sits Y (ρ + ![-(n * l * T.size 0), n * l * T.size 1]) (T.move (1, turn n l) y) ↔ Sits Y ρ y := by
  filter_upwards [ord_turn T l, eventually_all.2 fun j => eventually_all.2 fun i => T.ord_move (1, turn n l) (.coord j i)] with y a b ρ
  refine forall₂_congr fun j i => ?_
  obtain rfl | z := eq_or_ne i 0; · simp [rel]
  simp only [rel, b, a, slope, z, ite_true, ite_false, show ∀ i : Fin n, (Wall.coord j i).side = j from fun _ => rfl]
  fin_cases j <;> constructor <;> intro h <;> simp at h ⊢ <;> linarith

theorem exists_turn (l) (m : f ∈ Y.forms (.std n w)) : ∃ g ∈ Y.forms (.std n w), ∀ᶠ y in Y.large, (g y).lattice = (f (T.move (1, turn n l) y)).lattice := by
  have e : (Divisor.std n w).mapDomain (turn n l • ·) = ∑ j, .single (turn n l • .coord j 0) (w j) := by simp [Divisor.std_apply, Finsupp.mapDomain_add]
  obtain ⟨a, _, inv, -⟩ := Y.exists_unit (D := Divisor.std n w - (Divisor.std n w).mapDomain (turn n l • ·)) (by
    rw [e]; ext k; fin_cases k <;> simp [show ∀ j, (turn n l • Wall.coord j (0 : Fin n)).side = j from fun _ => rfl]) Set.countable_empty
  refine ⟨f ∘ T.move (1, turn n l) * (pw (-∑ j, w j * ((![1, -1] j * slope l (0 : Fin n) : ℤ) * T.size j)) * a),
    Y.mul_mem' (T.move_mem _ m) (Y.mul_mem (Y.const_mem _) inv.1.mem) (by simp), ?_⟩
  filter_upwards [inv.lattice, ord_turn T l] with y u o
  rw [Pi.mul_apply, Bop.lattice_mul]; refine congrArg _ ?_
  rw [e] at u; simp [u, Divisor.std_apply, Filling.Forms.weight, o]; ring_nf

theorem spread {ι : Type} [Finite ι] {e : ι → Y.Pt → Bop K} {bad : Y.Pt → Prop} {q θ c C M : ℝ} (size : T.size 0 = 1 ∧ T.size 1 = q) (one : 1 ≤ q) (pθ : 0 < θ) (pc : 0 ≤ c)
    (hC : C = 8 * (c + 1)) (hi : n * l ≤ M) (lo : 2 * M + C + 1 ≤ 3 * (n * l)) (int : Y.Integral (.std n fun _ => θ * (64 * q)⁻¹) f)
    (low : ∀ᶠ x in Y.large, Sits Y ![1, q * C + n * l * q] x → ¬bad x → Deep (θ * M) (f x))
    (h : ∀ α, (∃ w, e α ∈ Y.forms (.std n w)) ∧ ∀ᶠ x in Y.large, ∀ t, Sits Y ![t, q * C] x → (-C ≤ t → Deep 0 (e α x)) ∧
      (t = n * l + 1 → bad (T.move (1, turn n l) x) → Deep (θ * (n * l)) (e α x)))
    (cover : ∀ᶠ x in Y.large, Sits Y ![1, q * C] x → ∃ α, ball (θ * c) ≤ (e α x).lattice) : ∀ᶠ x in Y.gauss.mean.ae, Deep (θ / 4 * M) (f x) := by
  obtain ⟨g, mem, same⟩ := exists_turn T l int.mem
  replace same := same.mono fun y e t => show Deep t (g y) ↔ Deep t (f (T.move (1, turn n l) y)) by rw [Bop.deep_iff, Bop.deep_iff, e]
  have moved := sits_turn T l
  have pN : (0 : ℝ) ≤ n * l := by positivity
  have C1 : 1 ≤ C := by linarith
  rw [size.1, size.2] at moved; generalize (n * l : ℝ) = N at *
  obtain ⟨η, pη, hη, rfl⟩ : ∃ η > 0, θ * (64 * q)⁻¹ = η ∧ 64 * q * η = θ := ⟨_, by positivity, rfl, by field_simp⟩
  rw [hη] at mem int
  have pos : 0 ≤ ![1, q * C] := Fin.forall_fin_two.2 ⟨zero_le_one, show 0 ≤ q * C by positivity⟩
  have step {v} (le : v ≤ 32 * q * η * M) (k : (Cover.Points.deep T ![1, q * C]).Vanishes (.std n fun _ => η) v g) :
      (Cover.Points.deep T ![1, q * C]).Vanishes (.std n fun _ => η) (v + 64 * q * η) g := by
    have H (α) : ∀ᶠ x in (Cover.Points.deep T ![1, q * C]).mean.ae, Deep (v + 8 * q * η * C) (g x * e α x) := by
      obtain ⟨⟨w, m⟩, h⟩ := h α
      replace m := Y.mul_mem' mem m (map_add ..).symm
      obtain ⟨t, pt, et⟩ : ∃ t > 0, t * (N + C) = C := ⟨C / (N + C), by positivity, by field_simp⟩
      have := three_circles T (x := v + 8 * q * η * C) (t := t) (ρ := ![N + 1, q * C]) (σ := ![1 - C, q * C]) (u := 64 * q * η * N) (v := v - 2 * q * η * C) ⟨pt.le, by nlinarith only [et, pN, C1, pt]⟩
        ((vanishes_line T m).2 (by
          filter_upwards [sits T _, Frames.List.ae_le _ (h.and (same.and (moved.and ((T.tendsto_move (1, turn n l)).eventually (low.and (ord_sits.and int.lattice_le))))))]
            with x s ⟨h, same, moved, low, o, int⟩
          replace moved : Sits Y ![1, q * C + N * q] (T.move (1, turn n l) x) := by simpa using (moved _).2 s
          by_cases b : bad (T.move (1, turn n l) x)
          · exact Deep.mul ((same 0).2 (Bop.deep_iff.2 (int.trans (ball_le_ball (by
              simp [weight_std, o moved, max_eq_right (neg_nonpos.2 (show 0 ≤ q * C + N * q by positivity)), -neg_add_rev]))))) ((h _ s).2 rfl b) (zero_add _).ge
          · exact Deep.mul ((same _).2 (low moved b)) ((h _ s).1 (by linarith)) (by rw [add_zero]; gcongr)))
        ((vanishes_line T m).2 (by
          filter_upwards [sits T _, Frames.List.ae_le _ (h.and (deep_of_line T pos pη.le k))] with x s h
          exact Deep.mul (h.2 s) ((h.1 _ s).1 (by linarith)) (by
            simp [C1, show 0 ≤ q * C from pos 1, -tsub_le_iff_right]; nlinarith only [one, show 0 ≤ η * C by positivity])))
      rw [show t • ![N + 1, q * C] + (1 - t) • ![1 - C, q * C] = ![1, q * C] by ext j; fin_cases j <;> simp <;> linarith only [et]] at this
      refine (vanishes_line T m).1 (this ?_)
      have pos : 0 < q * η * t := by positivity
      have p := pos.le
      linarith only [congr(q * η * $et), mul_le_mul_of_nonneg_left lo p, mul_le_mul_of_nonneg_left le pt.le, mul_le_mul_of_nonneg_left C1 p, pos, show 0 ≤ q * η * C by positivity]
    refine (vanishes_line T mem).2 ?_
    filter_upwards [eventually_all.2 H, sits T _, Frames.List.ae_le _ cover] with x H s c
    obtain ⟨α, l⟩ := c s
    have := (act_mono (Bop.val (g x)) l).trans ((Bop.lattice_mul ..).ge.trans (Bop.deep_iff.1 (H α)))
    rw [← add_zero (64 * q * η * _), ← twist_ball, act_twist, twist_le_iff, twist_ball] at this
    exact (Bop.deep_iff.2 this).mono (by rw [hC]; linarith only)
  obtain ⟨v, k⟩ := (Cover.Points.deep T ![1, q * C]).exists_vanishes mem
  obtain ⟨m, big⟩ := exists_lt_nsmul pθ (32 * q * η * M - v)
  have H (m : ℕ) : ∀ u ≤ 32 * q * η * M, u ≤ v + m • (64 * q * η) → (Cover.Points.deep T ![1, q * C]).Vanishes (.std n fun _ => η) u g :=
    m.rec (fun _ _ l => k.mono (by simpa using l)) fun m h u a b => by
      rw [succ_nsmul] at b; simpa using step (v := u - 64 * q * η) (by linarith) (h _ (by linarith) (by linarith))
  have zero := sits T 0
  simp only [Cover.Points.deep, Pi.zero_apply, ite_self] at zero; erw [T.vertex_zero] at zero
  filter_upwards [zero, Y.gauss.ae_le ((T.tendsto_move (1, turn n l)⁻¹).eventually (same.and (moved.and (deep_of_line T pos pη.le (H m _ le_rfl (by linarith))))))] with x s h
  rw [← T.move_mul, inv_mul_cancel, T.move_one, id] at h
  refine ((h.1 _).1 (h.2.2 ((h.2.1 ![N, -(N * q)]).1 (by convert s using 1; ext j; fin_cases j <;> simp)))).mono ?_
  have p : 0 ≤ q * η := by positivity
  simp [pN, show 0 ≤ N * q by positivity]; nlinarith only [mul_le_mul_of_nonneg_left lo p, mul_le_mul_of_nonneg_left hi p, mul_nonneg p pN, one, pη]

end SteinbergForms.Canonical.Graph

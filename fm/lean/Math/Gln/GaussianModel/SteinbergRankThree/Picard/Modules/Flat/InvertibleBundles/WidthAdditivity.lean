import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.WideVolume
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety

namespace SteinbergRankThree.Picard.Modules.Inverse

open GaussianFoundations Maass Hodge Family Pads Filter Topology Finset

theorem eventually_forall_of_seq {α : Type*} [Nonempty α] {𝒰 : Ultrafilter ℕ} {P Q : ℕ → α → Prop}
    (h : ∀ x : ℕ → α, (∀ᶠ n in 𝒰, P n (x n)) → ∀ᶠ n in 𝒰, Q n (x n)) : ∀ᶠ n in 𝒰, ∀ x, P n x → Q n x := by
  by_contra! c
  obtain ⟨x, c⟩ := skolem.1 c
  obtain ⟨n, a, b⟩ := (c.and (h x (c.mono fun _ h => h.1))).exists
  exact a.2 b

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {w w' p p' a b c η γ Λ : ℝ}

def Stack (X : Sys Ω) (w p : ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (L : _) (α : ι → Profile G), v.Leaves ⊥ L α ∧
  |∑ i, (L i).width - w| + S.bound * ∑ i, (α i).peak ≤ p ∧ ∏ i, v.pad (L i) (α i) = X

variable {v}

theorem stack_pad {T α} (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) (l : S.bound * α.peak ≤ p) : Stack v (v.pad T α) T.width p :=
  ⟨Unit, inferInstance, fun _ => T, fun _ => α, ⟨fun _ => m, fun _ => f, by simp, fun _ => z⟩, by simpa, by simp⟩

namespace Stack

variable {X Y : Sys Ω} (h : Stack v X w p)
include h

theorem mono (l : p + |w - w'| ≤ p') : Stack v X w' p' :=
  let ⟨ι, i, L, α, s, a, e⟩ := h; ⟨ι, i, L, α, s, by linarith [abs_sub_le (∑ i, (L i).width) w w'], e⟩

theorem mul (k : Stack v Y w' p') : Stack v (X * Y) (w + w') (p + p') := by
  obtain ⟨ι, _, L, α, ⟨_, _, _, _⟩, a, rfl⟩ := h
  obtain ⟨κ, _, M, β, ⟨_, _, _, _⟩, b, rfl⟩ := k
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim L M, Sum.elim α β, by constructor <;> simp [*], ?_, by simp⟩
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  grw [add_sub_add_comm, abs_add_le]
  linarith

theorem pow : ∀ m : ℕ, Stack v (X ^ m) (m * w) (m * p)
  | 0 => ⟨Empty, inferInstance, nofun, nofun, by constructor <;> simp, by simp, by simp⟩
  | m + 1 => by simpa [pow_succ, add_mul] using (pow m).mul h

theorem width : v.Width ⊥ X (w + 2 * p) := by
  obtain ⟨ι, _, L, α, s, a, rfl⟩ := h
  refine s.width.mono ?_
  rw [sum_add_distrib, ← mul_sum]
  linarith [le_abs_self (∑ i, (L i).width - w), abs_nonneg (∑ i, (L i).width - w)]

variable [IsRich Ω] [v.Pointed]

theorem finite : v.variety.Finite X := .of_width h.width

theorem hull_mem (z : 0 < p) (w0 : 0 ≤ w) (l : 0 ≤ Λ) (e : 0 < η) : ∀ᶠ q in v.variety.pads p,
    (q.1 * X).hull v.const (q.2 * Λ) / q.2 ∈ Set.Icc (min (w ^ 2) Λ - 14 * (2 * p + w) * p - p ^ 2) (min ((3 * p + w) ^ 2 + η + η * Λ) Λ) := by
  have up := h.width.hull_le v.tower.small z e
  have x := h.finite.over
  obtain ⟨ι, _, L, α, s, a, rfl⟩ := h
  have t : 0 ≤ S.bound * ∑ i, (α i).peak := mul_nonneg S.bound_pos.le (sum_nonneg fun i _ => (α i).peak_nonneg)
  obtain ⟨b, c⟩ := abs_le.1 ((le_add_of_nonneg_right t).trans a)
  replace a := (le_add_of_nonneg_left (abs_nonneg _)).trans a
  refine Surface.Var.eventually_pads.2 fun T m d => ?_
  filter_upwards [up, s.le_hull v.tower.small z rfl rfl a (pow_pos z 2), v.tower.thin_fits m] with β up lo n
  simp only [one_div_mul_eq_div, div_div_eq_mul_div, div_one, mul_comm _ β.area]
  refine ⟨le_trans ?_ (lo T m d Λ l), le_min (by linarith [up T m d Λ l]) ((le_div_iff₀' (Divisor.area_pos.2 n.ne_zero)).1 ?_)⟩
  · rw [min_comm]; gcongr min _ (?_ ^ 2) - 14 * ?_ * ?_ - _ <;> linarith
  · exact Sys.hull_le (n.over.mul x).source (div_nonneg l β.area_nonneg)

end Stack

variable [IsRich Ω] [v.Pointed] {𝓕 : Family v.variety} {X Y N q : ℕ → Sys Ω} {k m : ℕ → ℕ}

variable (v) in
theorem eventually_stack (w) (z : 0 < p) : ∀ᶠ q in v.variety.pads w, Stack v q.1 w p := Surface.Var.eventually_pads.2 fun T m e => by
  filter_upwards [v.tower.thin_fits m, ((Level.tendsto_peak _).const_mul S.bound).eventually_le_const (u := p) (by simpa)] with α f l
  exact e ▸ stack_pad m f.fits f.ne_zero l

variable (𝓕) in
def Even (X : ℕ → Sys Ω) (a : ℝ) : Prop := ∀ δ > 0, ∀ᶠ n in 𝓕.𝒰, Stack v (X n) (a * 𝓕.unit n) (δ * 𝓕.unit n)

theorem even_of_stack (h : ∀ᶠ n in 𝓕.𝒰, Stack v (X n) (a * 𝓕.unit n) 1) : Even 𝓕 X a := fun δ d => by
  filter_upwards [h, (𝓕.large.const_mul_atTop d).eventually_ge_atTop 1] with n h l using h.mono (by simpa)

variable (𝓕) in
theorem pads_stack (w) : ∀ᶠ L in 𝓕.pads w, ∀ᶠ n in 𝓕.𝒰, Stack v (L n).1 (w n) 1 := pads_of_eventually (.of_forall fun _ => eventually_stack v _ one_pos)

namespace Even

variable (x : Even 𝓕 X a)
include x

theorem mul (y : Even 𝓕 Y b) : Even 𝓕 (X * Y) (a + b) := fun δ d => by
  filter_upwards [x _ (half_pos d), y _ (half_pos d)] with n x y using by simpa [← add_mul] using x.mul y

theorem pow (j : ℕ) : Even 𝓕 (X ^ j) (j * a) := fun _ d => let ⟨_, e, l⟩ := exists_pos_mul_lt d j
  (x _ e).mono fun n h => (h.pow j).mono (by simpa [← mul_assoc, 𝓕.unit_pos] using l.le)

theorem up (p : ∀ n, 0 < k n) : Even (𝓕.scale k) (fun n => X n ^ k n) a := fun δ d => (x δ d).mono fun n h => by
  rw [𝓕.unit_scale p]; convert h.pow (k n) using 1 <;> ring

theorem wide (l : a < b) : Pads.Wide 𝓕 X b := (x _ (half_pos (sub_pos.2 l))).mono fun _ h => h.width.mono (by linarith)

theorem rational : 𝓕.Rational X := .of_width (x.wide (lt_add_one a))

theorem hull_eq (z : 0 ≤ a) (l : 0 ≤ Λ) : 𝓕.hull X Λ = min (a ^ 2) Λ := by
  have o := x.rational.over.sourced
  let f (η : ℝ) := min (a ^ 2) Λ - 14 * (2 * η + a) * η - η ^ 2
  let g (η : ℝ) := min ((3 * η + a) ^ 2 + η + η * Λ) Λ
  have {η} (e : 0 < η) : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in v.variety.pads (η * 𝓕.unit n), f η ≤ 𝓕.term X Λ (n, p) ∧ 𝓕.term X Λ (n, p) ≤ g η := by
    filter_upwards [x η e, 𝓕.one_le] with n h u
    filter_upwards [h.hull_mem (Λ := 𝓕.unit n ^ 2 * Λ) (by positivity) (by positivity) (by positivity) e] with p h
    have s : 1 ≤ 𝓕.unit n ^ 2 := one_le_pow₀ u
    rw [Family.term, ← div_div, mul_assoc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    simp only [f, g, sub_mul, min_mul_of_nonneg _ _ (sq_nonneg _)]
    exact ⟨h.1.trans' (by ring_nf; rfl), h.2.trans (min_le_min (by linear_combination η * s) (by linarith))⟩
  simp only [eventually_and] at this
  have t {f : ℝ → ℝ} (c : Continuous f) (e) := (c.tendsto' 0 (min (a ^ 2) Λ) e).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact tendsto_nhds_unique (tendsto_hullAt o l) ((t (f := f) (by fun_prop) (by simp [f])).squeeze' (t (f := g) (by fun_prop) (by simp [g]))
    (eventually_nhdsWithin_of_forall fun _ e => le_hullAt_of_eventually o e l (this e).1)
    (eventually_nhdsWithin_of_forall fun _ e => hullAt_le_of_eventually o e l (this e).2))

theorem vol_eq (z : 0 ≤ a) : 𝓕.vol X = a ^ 2 := by
  obtain ⟨k, p, h, e⟩ := (slow_pos.and x.rational.slow_pure).exists
  have l : 0 ≤ a ^ 2 + 1 := by positivity
  grind [h.hull_eq l, (x.up p).hull_eq z l]

theorem inter_eq (n : Even 𝓕 N 1) (z : 0 ≤ a) : 𝓕.inter N X = a := by
  linarith [vol_mul n.rational x.rational, (n.mul x).vol_eq (by positivity), n.vol_eq zero_le_one, x.vol_eq z]

theorem good (n : Even 𝓕 N 1) (z : 0 < a) : Good 𝓕 N X a :=
  ⟨z, x.rational, fun j => by simp [(x.mul (n.pow j)).hull_eq (by positivity) (sq_nonneg _)], (x.inter_eq n z.le).le⟩

end Even

theorem slow_has {W : ℕ → Sys Ω} {Q : ℕ → ℕ → Sys Ω → Prop} {i σ} (w : Pencil 𝓕 W)
    (h : ∀ᶠ j in atTop, ∀ L, (∀ᶠ n in 𝓕.𝒰, Q j n (L n)) → Has 𝓕 W 1 (i * j) L σ) :
    ∀ᶠ k in 𝓕.slow, ∀ L, (∀ᶠ n in 𝓕.𝒰, Q (k n) n (L n)) → 𝓕.Over L → Has (𝓕.scale k) W k i L σ := by
  let P (δ w : ℝ) (j n : ℕ) (X : Sys Ω) (S : Sys Ω × Sys Ω) := v.variety.Narrow S.1 (δ * w) δ ∧
    Long v.variety.const (W n) (i * j) (δ / j * (S.1 * X).rank) (S.1 * X) S.2 ∧ σ - δ ≤ S.2.rank / ((W n).rank ^ (i * j) * (S.1 * X).rank)
  have mono {δ ε w w' j n X S} (d : 0 < δ) (l : δ ≤ ε) (z : 0 ≤ w') (l' : w ≤ w') (h : P δ w j n X S) : P ε w' j n X S :=
    ⟨h.1.mono (by grw [l', l]) l, h.2.1.mono (by have := (S.1 * X).rank_nonneg; gcongr), by linarith [h.2.2]⟩
  have : ∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, ∀ X, Q j n X → ∃ S, P (1 / j) (𝓕.unit n) j n X S := by
    filter_upwards [h, eventually_gt_atTop 0] with j h p
    have d : (0 : ℝ) < 1 / j := by positivity
    refine eventually_forall_of_seq fun L m => ?_
    obtain ⟨O, S, τ, o, c, l⟩ := h L m
    filter_upwards [o _ d, c.long (1 / j / j) (by positivity), c.share.eventually_const_le ((sub_lt_self σ d).trans_le l)] with n x y z
    exact ⟨(O n, S n), x, by simpa using y, by simpa using z⟩
  filter_upwards [slow_of_eventually this, slow_tendsto, slow_pos] with k h t p L m x
  obtain ⟨S, s⟩ := exists_diagonal_pos (l := 𝓕.𝒰) (p := fun δ n => P δ ((𝓕.scale k).unit n) (k n) n (L n)) (fun δ d => by
    filter_upwards [h, m, ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t).eventually_le_const d] with n h m (l : 1 / _ ≤ _)
    exact (h _ m).imp fun _ => mono (by have := p n; positivity) l (unit_pos ..).le (𝓕.unit_le_scale k n)) fun d l => mono d l (unit_pos ..).le le_rfl
  simp only [P, eventually_and] at s
  have o : (𝓕.scale k).Null fun n => (S n).1 := fun δ d => (s δ d).1
  obtain ⟨T, τ, c, e⟩ := Pencil.exists_cuts (𝓕 := 𝓕.scale k) (i := i) (k := k) (P := fun n T => T = (S n).2) ⟨w.over, w.size⟩ (o.over.mul x)
    fun δ d => (s δ d).2.1.mono fun _ h => ⟨_, h, rfl⟩
  exact ⟨_, T, τ, o, c, le_of_forall_sub_le fun δ d => ge_of_tendsto c.share (by filter_upwards [e, (s δ d).2.2] with n e h; rwa [e])⟩

variable (𝓕) in
def Roofs (N : ℕ → Sys Ω) (A i : ℕ) (γ : ℝ) : Prop := ∀ L, (∀ᶠ n in 𝓕.𝒰, Stack v (L n) (A * 𝓕.unit n) 1) → ∃ R Y σ,
  𝓕.Rational R ∧ 𝓕.Over Y ∧ Factor 𝓕 L R ∧ 𝓕.HasShare (Y * N ^ i) R σ ∧ 1 - γ ≤ σ ∧ 𝓕.inter N R ≤ A * (1 + γ)

theorem Even.frequently_roofs (n : Even 𝓕 N 1) (γ0 : 0 < γ) (γ1 : γ < 1) : ∃ᶠ m in 𝓕.slow, ∃ A i : ℕ, 0 < A ∧ i ≤ A ∧ (1 - γ) * A ≤ i ∧
    ∀ᶠ k in 𝓕.slow, Roofs ((𝓕.scale m).scale k) (fun n => (N n ^ m n) ^ k n) A i γ := by
  obtain ⟨i, I, big, le, near, loss⟩ := exists_blocks γ0
  have i0 := Nat.cast_pos.1 (pos_of_mul_pos_right (one_pos.trans_le big) γ0.le)
  obtain ⟨θ, θ0, has, θ1⟩ := ((eventually_has (V := v.variety) le).and (eventually_le_nhds (by positivity : 0 < I * γ / (2 * i + 1)))).exists_gt
  refine (frequently_inverts (n.wide one_lt_two) (by simpa using n.vol_eq) θ0).mp (slow_pos.mono fun m p ⟨W, G, B, b, two, inverse⟩ => ?_)
  have b0 : 0 < B := Nat.pos_of_ne_zero fun z => by simpa [z] using one_pos.trans_le b.long
  refine ⟨I * B, i * B, by positivity, by gcongr, by push_cast; linear_combination (B : ℝ) * near, ?_⟩
  replace n := n.up p
  change ∀ᶠ k in (𝓕.scale m).slow, _
  generalize 𝓕.scale m = 𝓖 at *
  have scale {k} (p : ∀ n, 0 < k n) (a n) : a * (𝓖.scale k).unit n = a * k n * 𝓖.unit n := by rw [𝓖.unit_scale p]; ring
  have divides : ∀ᶠ k in 𝓖.slow, Divides (𝓖.scale k) (fun n => (N n ^ m n) ^ k n) W (fun n => G n ^ k n) k B θ := by
    filter_upwards [b.slow, Has.diagonal inverse, slow_tendsto] with k b h t using ⟨b, t, by convert h using 2; simp [mul_pow, pow_right_comm _ B]⟩
  let Q (j n : ℕ) (X : Sys Ω) := Stack v X (I * B * j * 𝓖.unit n) 1
  replace has : ∀ᶠ j in atTop, ∀ L, (∀ᶠ n in 𝓖.𝒰, Q j n (L n)) → Has 𝓖 W 1 (i * B * j) L (1 - γ) := by
    have {α : Type} {P : α → Prop} (Q : α → Prop) (h : ∃ z, P z) : ∃ z, P z ∧ (Q z → ∀ z, P z → Q z) := by by_cases ∀ z, P z → Q z <;> grind
    obtain ⟨L, h⟩ := skolem.1 ((eventually_gt_atTop 0).mono fun (j : ℕ) _ => this (Has 𝓖 W 1 (i * B * j) · (1 - γ)) <|
      (skolem (F := 𝓖.𝒰) (P := Q j)).1 <| .of_forall fun n =>
        let ⟨_, h⟩ := @Eventually.exists _ _ _ (v.variety.pads_neBot (by have := 𝓖.unit_pos n; positivity))
          (eventually_stack v (I * B * j * 𝓖.unit n) one_pos); ⟨_, h⟩)
    obtain ⟨h, worst⟩ := eventually_and.1 h
    exact ((has 𝓖 _ W G B L b two ((h.and (eventually_gt_atTop 0)).mono fun j ⟨h, p⟩ => (even_of_stack h).good n (by positivity))
      (divides.and ((slow_pos.and (slow_of_eventually h)).mono fun k h =>
        (even_of_stack (by simp only [scale h.1]; exact h.2)).good (n.up h.1) (by positivity)))).and worst).mono fun _ h => h.2 (h.1.mono (by linarith))
  rw [le_div_iff₀ (by positivity)] at θ1
  filter_upwards [slow_has two has, divides, slow_pos] with k has d p L x
  rw [Nat.cast_mul] at x ⊢
  have g := (even_of_stack x).good (n.up p) (by positivity)
  obtain ⟨O, S, σ, o, s, l⟩ := has L (by simp only [scale p] at x; exact x) g.rational.over
  obtain ⟨R, Y, r, y, f, sub, degree⟩ := d.exists_rational_roof_inter_le g o s
  exact ⟨R, _, σ, r, (s.over (by linarith)).mul y.over, f, sub, l, by linear_combination degree + (B : ℝ) * θ1⟩

variable (v) in
structure Thinning (w : ℝ) where
  q : ℕ → Sys Ω
  stack (n) : Stack v (q n) w (1 / (n + 1))
  tendsto : Tendsto (fun n => v.variety.cls (q n)) atTop (𝓝 (w • v.H))

variable (v) in
theorem nonempty_thinning (z : 0 < w) : Nonempty (Thinning v w) := by
  have := v.variety.pads_neBot z
  choose q s d using fun n : ℕ => have e : (0 : ℝ) < 1 / (n + 1) := by positivity
    ((eventually_stack v w e).and (Metric.tendsto_nhds.1 (v.tower.tendsto_pads z) _ e)).exists
  exact ⟨_, s, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (d n).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

theorem Thinning.even (T : Thinning v w) (t : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 c)) : Even 𝓕 (fun n => T.q n ^ m n) (c * w) := fun δ d => by
  filter_upwards [((t.mul (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left 𝓕.le_atTop)).add ((t.sub_const c).mul_const w).abs).eventually_le_const
    (u := δ) (by simpa)] with n l
  have u := 𝓕.unit_pos n
  refine ((T.stack n).pow _).mono ((div_le_iff₀ u).1 (l.trans_eq' ?_))
  rw [add_div, ← abs_of_pos u, ← abs_div, abs_of_pos u]
  congr 1
  exacts [by ring, by field_simp]

end SteinbergRankThree.Picard.Modules.Inverse

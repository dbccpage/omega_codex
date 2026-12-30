import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.PackingMass
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.Domination

noncomputable section

namespace SteinbergRankThree.Hodge.Form.Packing
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {P : Packing} {X N : ℕ → Sys Ω} {K Z : ℕ → List V.points.Pt → Sys Ω}
  {p : ℕ → Sys Ω × ℝ} {c u Λ : ℝ}

theorem IsIdeal.rational {t} (i : P.IsIdeal 𝓕 t X K) (x : 𝓕.Rational X) : ∀ᶠ E in P.generic 𝓕, 𝓕.Rational fun n => K n (E n) :=
  i.hasShare.mono fun _ s => s.rational x one_pos

theorem Tight.hull_le {t} (h : P.Tight 𝓕 p c (fun n => (p n).1 * X n) K) (i : P.IsIdeal 𝓕 t (fun n => (p n).1 * X n) K) (s : 𝓕.Stabilises p X) :
    ∀ᶠ E in P.generic 𝓕, ∀ Λ ≥ 0, 𝓕.hull X Λ ≤ 𝓕.hull (fun n => K n (E n)) Λ + c := by
  filter_upwards [i.hasShare, eventually_countable_forall.2 fun ε : {ε : ℚ // (0 : ℝ) < ε} => seqs_of_eventually (h ε ε.2)] with E k h Λ l
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d, lt⟩ := exists_rat_btwn e
  linarith [s l k (h ⟨δ, d⟩)]

theorem IsIdeal.le_rawHull_packing_kernel {t ε} (i : P.IsIdeal 𝓕 t X K) (u0 : 0 ≤ u) (l : u ≤ Λ) (e : 0 < ε) (h : ∀ᶠ E in P.generic 𝓕, u ≤ 𝓕.hull (fun n => K n (E n)) u) :
    ∀ᶠ p in bases 𝓕, ∀ᶠ n in 𝓕.𝒰, ∀ᶠ E in P.lists V n,
      (u - ε) * ((p n).2 * 𝓕.unit n ^ 2) * ((p n).1 * X n).rank ≤ ((p n).1 * K n E).raw V.const ((p n).2 * 𝓕.unit n ^ 2 * Λ) := by
  apply bases_of_pads (𝓕 := 𝓕) (R := fun n p => ∀ᶠ E in P.lists V n,
    (u - ε) * (p.2 * 𝓕.unit n ^ 2) * (p.1 * X n).rank ≤ (p.1 * K n E).raw V.const (p.2 * 𝓕.unit n ^ 2 * Λ))
  intro η w
  apply eventually_of_pads
  filter_upwards [𝓕.eventually_isPad (η := η) (by positivity)] with p pad
  apply eventually_of_seqs
  refine ((h.and i.hasShare).mono fun E ⟨h, s⟩ => ?_).frequently
  have o := s.over i.over one_pos
  have t := (tendsto_hullIn (X := fun n => (p n).1 * K n (E n)) (pad.over.mul o) pad.pos (u0.trans l)).mul s.share
  filter_upwards [t.eventually_const_le (show u - ε < _ by linarith [pad.hull_le o (u0.trans l), hull_mono o u0 l]), o, i.over, pad.over, pad.pos]
    with n h o x q z
  have := x.pos; have := q.pos; have := 𝓕.unit_pos n
  rw [(q.mul o).raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_mul]
  linear_combination (norm := (apply le_of_eq; field)) (p n).2 * 𝓕.unit n ^ 2 * (p n).1.rank * (X n).rank * h

theorem slow_le_hull_generic (r : ∀ᶠ E in P.generic 𝓕, 𝓕.Rational fun n => K n (E n)) (u0 : 0 ≤ u)
    (h : ∃ᶠ E in P.generic 𝓕, u ≤ 𝓕.vol fun n => K n (E n)) :
    ∀ᶠ k in 𝓕.slow, ∀ᶠ E in P.generic 𝓕, u ≤ (𝓕.scale k).hull (fun n => K n (E n) ^ k n) u := by
  have (i : ℕ+) (c : {c : ℚ // c < u}) := slow_of_seqs (𝒰 := 𝓕.𝒰) (u := P.lists V)
    (p := fun j n E => ∀ᶠ q in V.pads ((i : ℝ)⁻¹ * (𝓕.scale fun _ => j).unit n), c < (𝓕.scale fun _ => j).term (fun _ => K n E ^ j) u (n, q))
    ((h.and_eventually r).mono fun E ⟨h, r⟩ => r.slow_pure.mono fun k ⟨p, v⟩ => by
      have := eventually_lt_term (η := (i : ℝ)⁻¹) (c := c) p.rational.over.sourced (by positivity) u0
        (by rw [p.hull_eq u0, v, min_eq_right h]; exact c.2)
      simpa only [term, scale_unit, scale_𝒰] using this)
  simp only [← eventually_countable_forall (l := 𝓕.slow), ← eventually_countable_forall (l := P.generic 𝓕)] at this
  filter_upwards [this] with k h
  filter_upwards [h, r] with E h r
  have s : (𝓕.scale k).Sourced fun n => K n (E n) ^ k n := (r.over.pows k).sourced
  exact ge_of_tendsto ((tendsto_hullAt s u0).comp tendsto_inv_nat) ((eventually_gt_atTop 0).mono fun i z =>
    le_of_forall_rat_lt_imp_le fun c l => le_hullAt_of_eventually s (by positivity) u0 ((h ⟨i, z⟩ ⟨c, l⟩).mono fun _ h => h.mono fun _ => le_of_lt))

namespace Thin
variable {t : ℚ} (h : P.Thin 𝓕) (t0 : 0 < t)
include h t0

theorem vol_add_le (x : 𝓕.Rational X) (i : P.IsIdeal 𝓕 t X K) : ∀ᶠ E in P.generic 𝓕, 𝓕.vol (fun n => K n (E n)) + t ^ 2 ≤ 𝓕.vol X := by
  have (u : ℚ) : ∀ᶠ E in P.generic 𝓕, max (u : ℝ) 0 ≤ 𝓕.vol (fun n => K n (E n)) → u ≤ 𝓕.vol X - t ^ 2 := eventually_imp_distrib_right.2 fun f => by
    obtain ⟨k, a, h, i, p, v⟩ := ((slow_le_hull_generic (i.rational x) (le_max_right ..) f).and (h.slow.and (i.slow.and x.slow_pure))).exists
    obtain ⟨E, a, g⟩ := (a.and (h.gain t0 i (le_max_right (u : ℝ) 0))).exists
    grw [p.hull_eq (by positivity), min_le_left, v, ← a, ← le_max_left] at g
    linarith
  filter_upwards [eventually_countable_forall.2 this, i.rational x] with E h r
  exact le_sub_iff_add_le.1 (le_of_forall_rat_lt_imp_le fun u l => h u (max_le l.le (vol_nonneg r)))

theorem exists_tight (x : 𝓕.Rational X) : ∀ᶠ p in bases 𝓕, ∃ (Q : ℕ → Sys Ω) (K : _), (∀ᶠ n in 𝓕.𝒰, IsConst V (Q n)) ∧
    P.Vanishes 𝓕 t (fun n => (p n).1 * (X * Q) n) K ∧ P.Tight 𝓕 p (t ^ 2) (fun n => (p n).1 * (X * Q) n) K := by
  filter_upwards [h.eventually_subsystemCodimAtPointsLe t0 x, bases_isBase 𝓕] with p c b
  obtain ⟨e, -, z, c⟩ := exists_slow_pos c
  obtain ⟨d, c⟩ := c.choice
  obtain ⟨Q, w⟩ := ((c.and (b.over.mul x.over)).mono fun n h => h.1.2 _ (.refl h.2.source)).choice
  obtain ⟨K, w⟩ := w.choice
  simp only [mul_assoc (p _).1] at w
  refine ⟨Q, K, w.mono fun _ => And.left, fun ε p => ?_, fun ε p => ?_⟩
  · filter_upwards [c, w, z.eventually_le_const p] with n c w l
    exact w.2.1.mono le_rfl (mul_le_mul_of_nonneg_right (c.1.trans l) (Sys.rank_nonneg _))
  filter_upwards [c, w, z.eventually_le_const (show 0 < ε / t ^ 2 by positivity), b.pos] with n c w l p0
  filter_upwards [w.2.2] with E w
  grw [c.1, l] at w
  exacts [w.trans_eq (by dsimp; field), Sys.rank_nonneg _, Sys.rank_nonneg _]

theorem exists_kernel (x : 𝓕.Rational X) (i : P.IsIdeal 𝓕 t X Z) : ∀ᶠ p in bases 𝓕, ∃ (Q : ℕ → Sys Ω) (K : _), (∀ᶠ n in 𝓕.𝒰, IsConst V (Q n)) ∧
    P.IsIdeal 𝓕 t (fun n => (p n).1 * (X * Q) n) K ∧ P.Tight 𝓕 p (t ^ 2) (fun n => (p n).1 * (X * Q) n) K ∧
      ∀ᶠ E in P.generic 𝓕, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ v > 0, v ≤ 𝓕.hull X v → a ^ 2 * v ≤ 𝓕.hull (fun n => Z n (E n)) (a ^ 2 * v) →
        v - 2 * t ^ 2 / (1 + a) ≤ 𝓕.vol fun n => K n (E n) := by
  filter_upwards [h.exists_tight t0 x, bases_isBase 𝓕, eventually_bases_dominate x.over] with p ⟨Q, K, c, v, w⟩ b s
  have q {F} : ∀ᶠ n in 𝓕.𝒰, (Q n).Over V.const F := c.mono fun _ h => h.over
  have i' := (i.mul_right q).mul_left b.over
  obtain ⟨L, j, sub⟩ := i'.sup v
  replace w : P.Tight 𝓕 p (t ^ 2) (fun n => (p n).1 * (X * Q) n) L := fun ε e => by
    filter_upwards [w ε e, sub] with n w sub using w.mono fun E w => by linarith [(sub E).2.size_le]
  refine ⟨Q, L, c, j, w, ?_⟩
  filter_upwards [w.hull_le j (s.mul_const b x.over q).hull_le_sub, i.hasShare, i'.hasShare, j.hasShare,
    j.rational (b.rational.mul (x.mul (null_const q).rational))] with E w z z' l r a m v v0 hv hz
  refine le_vol_of_chord r m.1 m.2 v0 ?_ (hv.trans (((null_const q).hull_mul x.over v0.le).ge.trans (w v v0.le)))
  obtain ⟨σ, k⟩ := exists_hasShare (sub.mono fun n h => (h (E n)).1)
  obtain rfl : σ = 1 := by simpa using tendsto_nhds_unique (k.trans l).share z'.share
  replace z := z.over x.over one_pos
  refine hz.trans (le_trans ?_ ((k.incl.covers (k.over r.over one_pos) r.over).hull_le r.over (k.over r.over one_pos) (by positivity)))
  exact ((b.null.mul_hull (z.mul q) (by positivity)).trans ((null_const q).hull_mul z (by positivity))).ge

theorem slow_ideal (pure : ∀ j, 𝓕.Pure (N ^ j)) {θ : ℚ} (θ0 : 0 < θ) (θ1 : θ ≤ 1) (small : 64 * (t : ℝ) ^ 2 ≤ θ ^ 2 * 𝓕.vol N) :
    ∀ᶠ k in 𝓕.slow, ∃ D Z, (𝓕.scale k).Null D ∧ P.IsIdeal (𝓕.scale k) t (D * fun n => N n ^ k n) Z ∧
      ∀ᶠ E in P.generic 𝓕, (1 - θ) ^ 2 * 𝓕.vol N ≤ (𝓕.scale k).hull (fun n => Z n (E n)) ((1 - θ) ^ 2 * 𝓕.vol N) := by
  have one : 𝓕.Pure N := by simpa using pure 1
  have x := one.rational
  have v0 : 0 < 𝓕.vol N := pos_of_mul_pos_right (small.trans_lt' (by positivity)) (by positivity)
  obtain ⟨p, ⟨Q, K, c, v, w⟩, b, s⟩ := ((h.exists_tight (t := 4 * t / θ) (by positivity) x).and ((bases_isBase 𝓕).and (eventually_bases_dominate x.over))).exists
  have q {F} : ∀ᶠ n in 𝓕.𝒰, (Q n).Over V.const F := c.mono fun _ h => h.over
  have o : 𝓕.Over fun n => (p n).1 * (N * Q) n := b.over.mul (x.over.mul q)
  have half : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ E in P.lists V n, ((p n).1 * (N * Q) n).rank / 2 ≤ (K n E).rank := by
    have := tendsto_hullIn o b.pos v0.le
    rw [(s.mul_const b x.over q).hull_eq v0.le, (null_const q).hull_mul x.over v0.le, one.hull_eq v0.le, min_self] at this
    filter_upwards [this.eventually_const_le (show 7 / 8 * 𝓕.vol N < _ by linarith), w (𝓕.vol N / 8) (by positivity), v 1 one_pos, o, b.pos]
      with n l w v o z
    filter_upwards [w] with E w
    have κ := mul_pos z (𝓕.sq_unit_pos n)
    have r := (v.isSub E).cost_raw_le_size_sub_add_mul_rank (mul_pos κ v0).le
    have := o.pos
    rw [o.raw_eq_rank_mul_hull] at r
    push_cast at w
    generalize (p n).2 * 𝓕.unit n ^ 2 = c at *
    linear_combination (norm := (apply le_of_eq; field))
      ((r + w) / c + ((p n).1 * (N * Q) n).rank * (l + small / (4 * θ ^ 2))) / 𝓕.vol N
  have le (j : ℕ) : ⌊(θ : ℝ) * j⌋₊ ≤ j := Nat.floor_le_of_le (mul_le_of_le_one_left j.cast_nonneg (mod_cast θ1))
  have large : Tendsto (fun j : ℕ => ⌊(θ : ℝ) * j⌋₊ / 3) atTop atTop :=
    (Nat.tendsto_div_const_atTop (by simp)).comp (tendsto_nat_floor_mul_atTop _ (by positivity))
  have rest := slow_le_hull (𝓕 := 𝓕) (X := fun j => (fun n => (p n).1 * (N * Q) n) ^ (j - ⌊(θ : ℝ) * j⌋₊)) (c := (1 - θ) ^ 2 * 𝓕.vol N)
    (Λ := (1 - θ) ^ 2 * 𝓕.vol N) (.of_forall fun _ => o.pow _) (by positivity) fun ε e => .of_forall fun j => by
      have : (1 - θ : ℝ) * j ≤ (j - ⌊(θ : ℝ) * j⌋₊ : ℕ) := by grw [Nat.cast_sub (le j), Nat.floor_le (by positivity)]; linarith
      have z : (0 : ℝ) ≤ 1 - θ := mod_cast sub_nonneg.2 θ1
      rw [show (fun n => (p n).1 * (N * Q) n) = N * ((fun n => (p n).1) * Q) from funext fun _ => mul_left_comm .., mul_pow,
        ((b.null.mul (null_const q)).pow _).hull_mul (x.over.pow _) (by positivity), (pure _).hull_eq (by positivity), vol_pow x]
      grw [← this]
      have : 0 ≤ ε * j ^ 2 := by positivity
      exact le_min (by linarith) (by linarith)
  filter_upwards [rest, slow_pos, slow_tendsto, (b.null.mul (null_const q)).slow,
    slow_of_eventually (.of_forall fun j => v ((1 / 6) ^ j) (by positivity))] with k rest k0 tk null v
  obtain ⟨Z, z⟩ := (v.mono fun n v => v.words (P.order_pos 𝓕 (by positivity) n).le (by positivity) (⌊(θ : ℝ) * k n⌋₊ / 3) ⌊(θ : ℝ) * k n⌋₊).choice
  have i : P.IsIdeal (𝓕.scale k) t (fun n => ((p n).1 * (N * Q) n) ^ ⌊(θ : ℝ) * k n⌋₊) Z := by
    refine ⟨o.pows _, fun ε e => ?_, fun ε e => ?_⟩
    · filter_upwards [z, (large.comp tk).eventually_ge_atTop 3,
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by simp) (by linarith)).comp tk).eventually_le_const e] with n z big l
      refine z.1.mono ?_ (mul_le_mul_of_nonneg_right (le_trans ?_ l) (Sys.rank_nonneg _))
      · have : (θ : ℝ) * k n ≤ 4 * (⌊(θ : ℝ) * k n⌋₊ / 3 : ℕ) := (Nat.lt_floor_add_one _).le.trans (by dsimp at big; generalize ⌊(θ : ℝ) * k n⌋₊ = b at *; norm_cast; lia)
        have pos := P.order_pos 𝓕 (t := t) (by positivity) n
        rw [P.order_scale 𝓕 k0]
        linear_combination (norm := (apply le_of_eq; simp only [order]; push_cast; field)) P.order 𝓕 t n / θ * this
      · grw [le, ← mul_pow] <;> norm_num
    · filter_upwards [z, half, ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 * (3 / 4) ^ 3 : ℝ)) (by norm_num) (by norm_num)).comp
        (large.comp tk)).eventually_le_const e] with n z half l
      refine half.mono fun E h => le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (le_trans ?_ l) _) (Sys.rank_nonneg _)) (z.2 E h)
      simp only [Function.comp, mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_div_le ..)) (by positivity)
  have o' : (𝓕.scale k).Over _ := o.pows fun n => k n - ⌊(θ : ℝ) * k n⌋₊
  refine ⟨_, fun n E => Z n E * ((p n).1 * (N * Q) n) ^ (k n - ⌊(θ : ℝ) * k n⌋₊), null.scale k, ?_, i.hasShare.mono fun E s => rest.trans ?_⟩
  · convert i.mul_right o' using 1
    funext n
    simp only [Pi.mul_apply, ← pow_add, Nat.add_sub_cancel' (le _), ← mul_pow]
    ac_rfl
  · exact (hull_le_mul o' (s.over i.over one_pos) (by positivity)).trans_eq (by rw [mul_comm]; rfl)

end Thin
end SteinbergRankThree.Hodge.Form.Packing

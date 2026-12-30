import Gln.GaussianModel.RankTwo.Multipliers.Tails.RigidTransport
import Gln.GaussianModel.RankTwo.Multipliers.Tails.SharpBound
import Gln.GaussianModel.MaassForms.Variety.Cut.Main

noncomputable section
namespace RankTwoForms.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Real

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {φ : Points 𝓕} {𝓛 : Submonoid (∀ n, Sys (Ω n))}
  {f : Fin 2 → ∀ n, Sys (Ω n)} {X Y P Q Z G H : ∀ n, Sys (Ω n)} {a : Fin 2} {ε M u x y : ℝ} {w t : ℕ} {q q' : Fin 2 → ℝ}

variable (𝓕) in
structure Supplies (𝓛 : Submonoid (∀ n, Sys (Ω n))) (f : Fin 2 → ∀ n, Sys (Ω n)) (a : Fin 2) (ε M : ℝ) (w t : ℕ) (G H : ∀ n, Sys (Ω n)) : Prop where
  block : IsBlock 𝓕 a ε M w t G H
  axis (k) : f k ∈ 𝓛
  source : (fun n => sys (H n).source ⊥) ∈ 𝓛
  fill (m : ℕ) : (fun n => ((f a ^ m) n).fill (𝓕.const n)) ∈ 𝓛
  pad (n l : ℕ) : M ≤ n → ∃ T ∈ 𝓛, ∃ j b, 𝓕.Box T b ∧ (∀ k, b k ≤ 1 / (l + 1)) ∧ 𝓕.Timed (f a ^ (w * n)) j (n : ℝ)⁻¹ ∧
    𝓕.HasCut (f a ^ (w * n)) j (exp (-(n : ℝ)⁻¹)) (T * f a ^ w) ∧ 𝓕.HasCut (f a ^ (w * n)) j (1 - ε) (T * (f 0 * f 1) ^ t * G)

theorem box_axis (b : 𝓕.Box X (Pi.single a 1)) (m : ℕ) : 𝓕.Box (X ^ m) (Pi.single a m) := by
  convert Stable.box_pow b m; simp [Pi.single_apply]

theorem IsBlock.exists_supplies (h : IsBlock 𝓕 a ε M w t G H) (b : ∀ k, 𝓕.Box (f k) (Pi.single k 1)) :
    ∃ s : Set (∀ n, Sys (Ω n)), s.Countable ∧ (∀ X ∈ s, ∃ b, 𝓕.Box X b) ∧ ∀ 𝓛 : Submonoid _, s ⊆ 𝓛 → Supplies 𝓕 𝓛 f a ε M w t G H := by
  have w0 : (0 : ℝ) < w := Nat.cast_pos.2 h.pos
  have pad (n : {n : ℕ // M ≤ n}) (l : ℕ) : ∃ T j b, 𝓕.Box T b ∧ (∀ k, b k ≤ 1 / (l + 1)) ∧ 𝓕.Timed (f a ^ (w * n)) j (n : ℝ)⁻¹ ∧
      𝓕.HasCut (f a ^ (w * n)) j (exp (-(n : ℝ)⁻¹)) (T * f a ^ w) ∧ 𝓕.HasCut (f a ^ (w * n)) j (1 - ε) (T * (f 0 * f 1) ^ t * G) := by
    obtain ⟨n, le⟩ := n
    have n0 : (0 : ℝ) < n := w0.trans_le (h.width.trans le)
    have v := box_axis (b a) (w * n)
    have c := box_axis (b a) w
    rw [Nat.cast_mul] at v
    obtain ⟨j, time⟩ := exists_timed v.even.over (v.even.thin (Pi.single_ne_zero_iff.2 (by positivity))) (inv_nonneg.2 n0.le)
    obtain ⟨X, x, δ, δ0, _, late⟩ := eventually_iff_exists_absorbed_width.1 <| h.cut (j := j) (F := (f 0 * f 1) ^ t) (le.trans (le_mul_of_one_le_left n0.le (mod_cast h.pos))) v
      (by rwa [div_mul_cancel_left₀ w0.ne']) (by convert Stable.box_pow ((b 0).mul (b 1)) t with k; fin_cases k <;> simp)
    obtain ⟨T, width, o⟩ := exists_pad (𝓕 := 𝓕) (X := fun r : Option ℕ => r.elim X fun r => f a ^ w * (f a ^ (w * n)) ^ r) (a := fun _ => min δ (1 / (l + 1)))
      (Option.rec x fun r => c.even.over.mul (v.even.over.pow r)) fun _ => by positivity
    exact ⟨T.sys, j, _, T.box, by simp [width], time, (T.isPad_mul c (by simpa using o (some 0))).hasCut_exact time v.even
      (fun r => mul_assoc T.sys .. ▸ o (some r)) (by simpa [mul_comm (w : ℝ), n0.ne'] using T.width_pos a), late T (o none) (by simp [width]) (by simp)⟩
  choose T pad using pad
  refine ⟨insert (fun n => sys (H n).source ⊥) (.range f ∪ .range (fun m n => ((f a ^ (m : ℕ)) n).fill (𝓕.const n)) ∪ .range T.uncurry), by simp [Set.countable_range], ?_,
    fun 𝓛 s => ⟨h, fun k => s (by simp), s (.inl rfl), fun m => s (.inr (.inl (.inr ⟨m, rfl⟩))), fun n l le => ⟨_, s (.inr (.inr ⟨(⟨n, le⟩, l), rfl⟩)), pad ⟨n, le⟩ l⟩⟩⟩
  rintro _ (rfl | (⟨k, rfl⟩ | ⟨m, rfl⟩) | ⟨⟨n, l⟩, rfl⟩)
  · have o : 𝓕.Over fun n => sys (H n).source ⊥ :=
      h.rational.over.mono fun n o => Sys.over_sys.2 ⟨o.source, Class.bot _, excess_bot₂ (H n).source ▸ o.pos.trans_le (H n).rank_le_size⟩
    obtain ⟨r, d⟩ := o.rational (a := 0) fun i Λ => o.tilt_le Λ.cast_nonneg <| h.rational.over.mono fun n o => by
      simp [Height.tilt_const _ o.source (Class.bot _) (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)]
    exact ⟨_, (r.even_zero fun i => (d i).antisymm (deg_nonneg ..)).box (i := 0) (by simp)⟩
  · exact ⟨_, b k⟩
  · have v := (box_axis (b a) m).even
    refine ⟨_, Even.box (i := a) (a := Pi.single a m) ⟨v.over.mono fun n => Norms.over_fill (𝓕.term n).le (𝓕.term n).rich, fun i ε e => ?_⟩ (by simp +contextual)⟩
    filter_upwards [v.over, v.even i ε e] with n o even
    obtain ⟨J, m, eq, even⟩ := Cut.even_fill (𝓕.term n).rich o even (𝓕.mul_unit_nonneg_for_price e.le n)
    rwa [← eq, Height.even_sys _ (Class.top _) m, PHom.map_top]
  · obtain ⟨_, b, x, -⟩ := pad n l
    exact ⟨b, x⟩

variable (𝓕 𝓛 f) in
def Within (q : Fin 2 → ℝ) (X : ∀ n, Sys (Ω n)) : Prop :=
  ∃ E ∈ 𝓛, ∃ (b : _) (m : Fin 2 → ℕ), 𝓕.Box E b ∧ (∀ k, b k < 1) ∧ (∀ k, m k ≤ q k) ∧ E * (f 0 ^ m 0 * f 1 ^ m 1) = X

omit [∀ n, Complete (Ω n)] in
theorem Within.mono (h : Within 𝓕 𝓛 f q X) (l : ∀ k, q k ≤ q' k) : Within 𝓕 𝓛 f q' X :=
  let ⟨E, e, b, m, x, y, z, eq⟩ := h; ⟨E, e, b, m, x, y, fun k => (z k).trans (l k), eq⟩

theorem Within.box (h : Within 𝓕 𝓛 f q X) (b : ∀ k, 𝓕.Box (f k) (Pi.single k 1)) : ∃ b, 𝓕.Box X b ∧ ∀ k, b k ≤ q k + 1 := by
  obtain ⟨E, -, c, m, x, y, z, rfl⟩ := h
  exact ⟨_, x.mul ((box_axis (b 0) _).mul (box_axis (b 1) _)), Fin.forall_fin_two.2 ⟨by simp; linarith [y 0, z 0], by simp; linarith [y 1, z 1]⟩⟩

omit [∀ n, Complete (Ω n)] in
theorem Within.mem (h : Within 𝓕 𝓛 f q X) (m : ∀ k, f k ∈ 𝓛) : X ∈ 𝓛 :=
  let ⟨_, e, _, _, _, _, _, eq⟩ := h; eq ▸ mul_mem e (mul_mem (pow_mem (m 0) _) (pow_mem (m 1) _))

def phaseConst (ε M : ℝ) : ℝ := 32 * (4 * M / ε) ^ 4

theorem exists_counts (e0 : 0 < ε) (e1 : 16 * ε ≤ 1) (M3 : 3 ≤ M) (w0 : 0 < w) (wM : w ≤ M) (large : phaseConst ε M ≤ x) (y0 : 0 ≤ y) (yx : y ≤ x) :
    4 * M ≤ phaseConst ε M ∧ ∃ n m N : ℕ, M ≤ n ∧ y + 1 ≤ w * m ∧ m < N ∧ 6 * ε * N ≤ N - m ∧ w * N ≤ y + 13 * ε * x ∧ w * (2 * n ^ 2 + n) ≤ ε * x ∧
      16 * N / n ^ 3 ≤ phaseConst ε M / √x := by
  unfold phaseConst at *
  have eq : 4 * M = 4 * M / ε * ε := (div_mul_cancel₀ _ e0.ne').symm
  have κ0 : 0 < 4 * M / ε := by positivity
  generalize 4 * M / ε = κ at *
  have κM : 64 * M ≤ κ := by nlinarith
  have w1 : (1 : ℝ) ≤ w := mod_cast w0
  have x0 : 0 < x := large.trans_lt' (by positivity)
  obtain ⟨r, r0, rfl⟩ : ∃ r, 0 < r ∧ x = (κ * r) ^ 2 := ⟨√x / κ, by positivity, by rw [mul_div_cancel₀ _ κ0.ne', sq_sqrt x0.le]⟩
  have κr : κ ≤ r := le_of_mul_le_mul_left (le_of_sq_le_sq (by nlinarith) (by positivity)) κ0
  have n₁ := Nat.le_ceil r
  have n₂ := Nat.ceil_le_two_mul (a := r) (by linarith)
  obtain ⟨m, m₁, m₂⟩ : ∃ m : ℕ, y + 1 ≤ w * m ∧ w * m ≤ y + 1 + w := ⟨⌈(y + 1) / w⌉₊, (div_le_iff₀' (by positivity)).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by positivity)]; exact le_of_eq (by field_simp)⟩
  have m0 : (0 : ℝ) < m := by nlinarith
  have d₁ := Nat.le_ceil (12 * ε * m)
  have d₂ := Nat.ceil_lt_add_one (show 0 ≤ 12 * ε * m by positivity)
  have room : ε * (κ * r) ^ 2 = 4 * M * κ * r ^ 2 := by rw [eq]; ring
  have big : 4 * M * 1 * 1 ^ 2 ≤ 4 * M * κ * r ^ 2 := by gcongr <;> linarith
  have total : w * (m + ⌈12 * ε * m⌉₊ : ℕ) ≤ y + 13 * ε * (κ * r) ^ 2 := by
    push_cast; linear_combination (w : ℝ) * d₂.le + (1 + 12 * ε) * m₂ + (2 + 12 * ε) * wM + 12 * ε * yx + 3 / 4 * (1 + M) * e1 + big - room + 5 / 4 * M3
  refine ⟨by linarith [le_self_pow₀ (a := κ) (by linarith) four_ne_zero], ⌈r⌉₊, m, m + ⌈12 * ε * m⌉₊, by linarith, m₁, lt_add_of_pos_right _ (by positivity),
    by push_cast; nlinarith, total, ?_, ?_⟩
  · grw [room, wM, n₂]
    have : 2 * (2 * r) ^ 2 + 2 * r ≤ 4 * κ * r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right (show 3 ≤ κ by linarith) (sq_nonneg r)]
    linear_combination M * this
  · grw [← n₁, show ((m + ⌈12 * ε * m⌉₊ : ℕ) : ℝ) ≤ 2 * (κ * r) ^ 2 by nlinarith [Nat.cast_nonneg (α := ℝ) (m + ⌈12 * ε * m⌉₊)]]
    rw [sqrt_sq (by positivity)]
    field_simp
    linarith only [κM, M3]

variable (good : ∀ X ∈ 𝓛, φ.Good X)
include good

theorem upper_mul_mono (x : X ∈ 𝓛) (y : Y ∈ 𝓛) (e : X * Y = Z) (p : 𝓕.Rational P) (i) (u0 : 0 ≤ u) : 𝓕.upper (φ.jets X * P) i u ≤ 𝓕.upper (φ.jets Z * P) i u :=
  have z := good _ (mul_mem x y)
  e ▸ (((good _ x).incl z (good _ y).over).mul_right p.over).upper_le ((good _ x).rational.mul p).over (z.rational.mul p) i u0

theorem upper_mono (x : X ∈ 𝓛) (y : Y ∈ 𝓛) (e : X * Y = Z) (i) (u0 : 0 ≤ u) : 𝓕.upper (φ.jets X) i u ≤ 𝓕.upper (φ.jets Z) i u := by
  simpa using upper_mul_mono good x y e .one i u0

theorem deg_mono (x : X ∈ 𝓛) (y : Y ∈ 𝓛) (e : X * Y = Z) (i) : 𝓕.deg (φ.jets X) i ≤ 𝓕.deg (φ.jets Z) i := by simpa using upper_mono good x y e i le_rfl

variable (s : Supplies 𝓕 𝓛 f a ε M w t G H) (rigid : φ.Rigid Z G H) (z : Z ∈ 𝓛) (e0 : 0 < ε) (e1 : 16 * ε ≤ 1) (M3 : 3 ≤ M)
include s rigid z e0 e1 M3

theorem Supplies.walk {n m N : ℕ} (Mn : M ≤ n) (mN : m < N) (small : 6 * ε * N ≤ N - m) (l : ℕ) (q : Q ∈ 𝓛) (i) :
    ∃ T ∈ 𝓛, ∃ b, 𝓕.Box T b ∧ (∀ k, b k ≤ 1 / (l + 1)) ∧ ∀ u, 0 ≤ u → letI X (r : ℕ) := φ.jets (Q * T ^ n ^ 3 * f a ^ (w * r) * (T * (f 0 * f 1) ^ t) ^ N)
      𝓕.upper (φ.jets (Q * f a ^ (w * m))) i u - 𝓕.upper (φ.jets 1) i u ≤ 2 * (𝓕.upper (X (2 * n ^ 2) * H ^ N) i u - 𝓕.upper (φ.jets 1) i u) +
        16 * N / n ^ 3 * (𝓕.deg (X (2 * n ^ 2 + N + n)) i - 𝓕.deg (φ.jets 1) i) := by
  obtain ⟨T, mT, j, b, box, thin, time, exact, cut⟩ := s.pad n l Mn
  refine ⟨T, mT, b, box, thin, fun u u0 => ?_⟩
  have mF := mul_mem mT (pow_mem (mul_mem (s.axis 0) (s.axis 1)) t)
  generalize T * (f 0 * f 1) ^ t = F at *
  have n3 := M3.trans Mn
  have n0 : 0 < n := by rify; linarith
  have h := s.block.rational
  let X (d r s : ℕ) := Q * T ^ d * f a ^ (w * r) * F ^ s
  have mem' {Q} (q : Q ∈ 𝓛) (d r k : ℕ) := mul_mem (mul_mem (mul_mem q (pow_mem mT d)) (pow_mem (s.axis a) (w * r))) (pow_mem mF k)
  have mem (d r k) : X d r k ∈ 𝓛 := mem' q d r k
  have mono {d r k d' r' k' u} (m : ℕ) (u0 : 0 ≤ u) (x : d ≤ d') (y : r ≤ r') (z : k ≤ k') :
      𝓕.upper (φ.jets (X d r k) * H ^ m) i u ≤ 𝓕.upper (φ.jets (X d' r' k') * H ^ m) i u := by
    obtain ⟨⟨d', rfl⟩, ⟨r', rfl⟩, k', rfl⟩ := And.intro (exists_add_of_le x) (And.intro (exists_add_of_le y) (exists_add_of_le z))
    exact upper_mul_mono good (mem ..) (mem' (one_mem _) d' r' k') (by simp only [X, mul_add, pow_add, mul_one, mul_assoc, mul_comm, mul_left_comm]) (h.pow m) i u0
  let J (d r k) := 𝓕.deg (φ.jets (X d r k)) i - 𝓕.deg (φ.jets 1) i
  have J0 (d r k) : 0 ≤ J d r k := sub_nonneg.2 (deg_mono good (one_mem _) (mem ..) (one_mul _) i)
  have le {d r k d' r' k'} (x : d ≤ d') (y : r ≤ r') (z : k ≤ k') : J d r k ≤ J d' r' k' := by simpa [J] using mono 0 le_rfl x y z
  have τ : (n : ℝ)⁻¹ ≤ 3⁻¹ := by gcongr
  have c₁ := add_one_le_exp (-(n : ℝ)⁻¹)
  have c₂ : exp (-(n : ℝ)⁻¹) ≤ n / (n + 1) := by grw [exp_neg, ← add_one_le_exp]; exact le_of_eq (by field_simp; ring)
  have c0 := exp_pos (-(n : ℝ)⁻¹)
  have := walk_le (a := fun d r k => 𝓕.upper (φ.jets (X d r k) * H ^ k) i u - 𝓕.upper (φ.jets 1) i u) (B := 2 * J (n ^ 3) (2 * n ^ 2 + N + n) N) (ε := 3 * ε)
    (j := fun d r k => min (J d r (k + 1)) (J (n ^ 3) (2 * n ^ 2 + N + n) N) / exp (-(n : ℝ)⁻¹)) n0 ⟨by positivity, by linarith⟩ mN (by linarith)
    (sub_nonneg.2 (upper_mono good (one_mem _) (mem 0 m 0) (one_mul _) i u0))
    (fun _ _ _ => ⟨div_nonneg (le_min (J0 ..) (J0 ..)) c0.le, (div_le_iff₀ c0).2 (min_le_of_right_le (by nlinarith [J0 (n ^ 3) (2 * n ^ 2 + N + n) N]))⟩)
    (fun d hd r hr k hk => ?_)
    (fun d r => by simpa using upper_mono good (one_mem _) (mem d r 0) (one_mul _) i u0) (fun d r l => by simpa using mono 0 u0 d.zero_le l (le_refl 0))
    fun d x r y => sub_le_sub_right (mono N u0 x.le y.le le_rfl) _
  · simp only [J, X, pow_zero, mul_one] at this
    linear_combination this
  rw [min_eq_left (le hd (by omega) hk), min_eq_left (le hd.le (by omega) hk), min_eq_left (le hd.le (by omega) hk)]
  have step := Points.transport good rigid (mem d r k) (mul_mem mT (pow_mem (s.axis a) w)) mF z (pow_mem (s.axis a) _) (s.fill _) s.source s.block.over h (h.pow k)
    s.block.size s.block.rank time (by linarith) exact cut e0 (by linarith) i u0
  rw [show X d r k * (F * (T * f a ^ w)) = X (d + 1) (r + 1) (k + 1) by simp only [X, mul_add, pow_add, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm],
    show X d r k * (F * f a ^ (w * n)) = X d (r + n) (k + 1) by simp only [X, mul_add, pow_add, pow_one, mul_assoc, mul_comm, mul_left_comm],
    show X d r k * (T * f a ^ w) = X (d + 1) (r + 1) k by simp only [X, mul_add, pow_add, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm],
    show X d r k * F = X d r (k + 1) by simp only [X, pow_succ, mul_assoc], ← pow_succ] at step
  rw [← mul_div_assoc, ← add_div, div_right_comm, ← sub_div, ← sub_le_iff_le_add', le_div_iff₀ c0,
    show ∀ x y : ℝ, (n * x + y) / (n + 1) = y - n / (n + 1) * (y - x) from fun _ _ => by field_simp; ring]
  have one := mul_le_mul_of_nonneg_right c₂ (sub_nonneg.2 (le (le_refl d) (r.le_add_right n) (le_refl (k + 1))))
  have two := mul_le_mul_of_nonneg_left (mono k u0 (d.le_add_right 1) (le_refl (r + 1)) (le_refl k)) (mul_nonneg c0.le (show 0 ≤ 1 - 3 * ε by linarith))
  simp only [J] at one ⊢
  linear_combination step + one + two

theorem Supplies.phase (large : phaseConst ε M ≤ x) (hq : ∀ k, q k ∈ Set.Icc 0 (2 * x)) (hy : y ∈ Set.Icc 0 x) (h : Within 𝓕 𝓛 f (q + Pi.single a y) X) (i) :
    ∃ Y Y' P, Within 𝓕 𝓛 f (fun k => q k + 15 * ε * x) Y ∧ Within 𝓕 𝓛 f (fun _ => 9 * x) Y' ∧ 𝓕.Rational P ∧
      2 * 𝓕.upper P i ((Pi.single a y : Fin 2 → ℝ) i + 15 * ε * x) ≤ phaseConst ε M * √x ∧ ∀ u, 0 ≤ u →
      𝓕.upper (φ.jets X) i u - 𝓕.upper (φ.jets 1) i u ≤ 2 * (𝓕.upper (φ.jets Y * P) i u - 𝓕.upper (φ.jets 1) i u) +
        phaseConst ε M / √x * (𝓕.deg (φ.jets Y') i - 𝓕.deg (φ.jets 1) i) := by
  obtain ⟨c, n, m, N, Mn, far, mN, small, total, room, rate⟩ := exists_counts e0 e1 M3 s.block.pos s.block.width large hy.1 hy.2
  have mX := h.mem s.axis
  obtain ⟨E, mE, b, d, box, lt, le, rfl⟩ := h
  obtain ⟨l, thin⟩ := (eventually_all.2 fun k => ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((n ^ 3 + N : ℕ) : ℝ)).const_add (b k)).eventually_lt_const
    (u := 1) (by simpa using lt k)).exists
  have pow (d : Fin 2 → ℕ) := mul_mem (pow_mem (s.axis 0) (d 0)) (pow_mem (s.axis 1) (d 1))
  obtain ⟨T, mT, b', box', le', walk⟩ := s.walk good rigid z e0 e1 M3 Mn mN small l (mul_mem mE (pow fun k => ⌊q k⌋₊)) i
  have within (r : ℕ) : Within 𝓕 𝓛 f (fun k => q k + w * r + t * N) (E * (f 0 ^ ⌊q 0⌋₊ * f 1 ^ ⌊q 1⌋₊) * T ^ n ^ 3 * f a ^ (w * r) * (T * (f 0 * f 1) ^ t) ^ N) := by
    refine ⟨_, mul_mem mE (pow_mem mT (n ^ 3 + N)), _, fun k => ⌊q k⌋₊ + (if k = a then w * r else 0) + t * N, box.mul (Stable.box_pow box' _),
      fun k => (thin k).trans_le' (by grw [Pi.add_apply, le']), fun k => ?_, ?_⟩
    · push_cast; gcongr; exacts [Nat.floor_le (hq k).1, by split_ifs; exacts [le_rfl, by positivity]]
    · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      all_goals simp only [pow_add, mul_pow, ← pow_mul, ↓reduceIte, Fin.reduceEq, pow_zero, mul_one, mul_assoc, mul_comm, mul_left_comm]
  have x0 := hy.1.trans hy.2
  have εx : 16 * ε * x ≤ x := mul_le_of_le_one_left x0 e1
  have twice : w * N ≤ 2 * x := by linarith [hy.2]
  have side : t * N ≤ ε * (2 * x) := by grw [s.block.thin, mul_assoc, twice]
  have r := s.block.rational.pow N
  refine ⟨_, _, H ^ N, (within (2 * n ^ 2)).mono fun k => ?_, (within (2 * n ^ 2 + N + n)).mono fun k => by push_cast; linarith [(hq k).2], r, ?_, fun u u0 => ?_⟩
  · push_cast; linarith [mul_nonneg e0.le x0, show (0 : ℝ) ≤ w * n by positivity]
  · grw [r.upper_anti i (u := N * (((Pi.single a 1 : Fin 2 → ℝ) i + ε) * w)) (by rw [Pi.single_apply]; positivity)
      (by simp only [Pi.single_apply]; split_ifs <;> nlinarith), s.block.upper, ← c]
    have : √N ≤ 2 * √x := sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, sq_sqrt x0]; linarith [le_mul_of_one_le_left N.cast_nonneg (Nat.one_le_cast (α := ℝ).2 s.block.pos)]⟩
    nlinarith
  have rest (k) : ∃ c, ⌊q k⌋₊ + (if k = a then w * m else 0) = d k + c := exists_add_of_le <| by
    have := le k
    simp only [Pi.add_apply, Pi.single_apply] at this
    split_ifs at this ⊢
    exacts [by rify; linarith only [this, far, Nat.lt_floor_add_one (q k)], Nat.le_floor (by simpa using this)]
  choose c rest using rest
  have first := upper_mono good (Z := E * (f 0 ^ ⌊q 0⌋₊ * f 1 ^ ⌊q 1⌋₊) * f a ^ (w * m)) mX (pow c) (by
    rw [mul_assoc, mul_mul_mul_comm, ← pow_add, ← pow_add, ← rest, ← rest]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    all_goals simp only [pow_add, ↓reduceIte, Fin.reduceEq, pow_zero, mul_one, mul_assoc, mul_comm, mul_left_comm]) i u0
  linarith only [first, walk u u0,
    mul_le_mul_of_nonneg_right rate (sub_nonneg.2 (deg_mono good (one_mem _) ((within (2 * n ^ 2 + N + n)).mem s.axis) (one_mul _) i))]

end RankTwoForms.Tails

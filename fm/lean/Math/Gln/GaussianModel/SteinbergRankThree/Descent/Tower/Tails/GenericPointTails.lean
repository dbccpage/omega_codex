import Gln.GaussianModel.RankTwo.Multipliers.Tails.RigidSum
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Tails.Transport

noncomputable section
namespace SteinbergRankThree.Descent.Tower.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Real RankTwoForms RankTwoForms.Tails

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {φ : Points 𝓕} {𝓛 : Submonoid (∀ n, Sys (Ω n))}
  {f : Fin 2 → ∀ n, Sys (Ω n)} {X Q G H : ∀ n, Sys (Ω n)} {a : Fin 2} {ε M K x y : ℝ} {w t : ℕ} {q : Fin 2 → ℝ}

section
variable (good : ∀ X ∈ 𝓛, φ.Good X) (s : Supplies 𝓕 𝓛 f a ε M w t G H) (rigid : NearlyRigid φ 𝓛 G H) (e0 : 0 < ε) (e1 : 16 * ε ≤ 1) (M3 : 3 ≤ M)
include good s rigid e0 e1 M3

theorem walk {n m N : ℕ} (Mn : M ≤ n) (mN : m < N) (small : 6 * ε * N ≤ N - m) (l : ℕ) (q : Q ∈ 𝓛) (i) :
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
  have step := transport good rigid (mem d r k) (mul_mem mT (pow_mem (s.axis a) w)) mF (pow_mem (s.axis a) _) (s.fill _) s.source s.block.over h (h.pow k)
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

theorem phase (large : phaseConst ε M ≤ x) (hq : ∀ k, q k ∈ Set.Icc 0 (2 * x)) (hy : y ∈ Set.Icc 0 x) (h : Within 𝓕 𝓛 f (q + Pi.single a y) X) (i) :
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
  obtain ⟨T, mT, b', box', le', walk⟩ := walk good s rigid e0 e1 M3 Mn mN small l (mul_mem mE (pow fun k => ⌊q k⌋₊)) i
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

end

variable (φ 𝓛 f ε M) in
structure Ready : Prop where
  pos : 0 < ε
  small : 2000 * ε ≤ 1
  large : 3 ≤ M
  good : ∀ X ∈ 𝓛, φ.Good X
  block (a : Fin 2) : ∃ w t G H, Supplies 𝓕 𝓛 f a ε M w t G H ∧ NearlyRigid φ 𝓛 G H

namespace Ready
variable {i : Fin 2} (h : Ready φ 𝓛 f ε M)
include h

theorem mem (x : Within 𝓕 𝓛 f q X) : X ∈ 𝓛 := let ⟨_, _, _, _, s, _⟩ := h.block 0; x.mem s.axis

theorem const_large : 1 ≤ ε * phaseConst ε M ∧ 64 ≤ phaseConst ε M := by
  have ⟨_, _, _, _, _⟩ := h
  have := le_self_pow₀ (a := 4 * M / ε) ((one_le_div h.pos).2 (by linarith)) four_ne_zero
  rw [div_le_iff₀ h.pos] at this
  unfold phaseConst
  constructor <;> nlinarith

theorem upper_le (k : 1 ≤ K) (b : ∀ x, 1 ≤ x → ∀ X, Within 𝓕 𝓛 f (fun _ => x) X → 𝓕.deg (φ.jets X) i ≤ K * x ^ 2) (x1 : 1 ≤ x) (m : ∀ k, q k ∈ Set.Icc 0 x)
    (w : Within 𝓕 𝓛 f q X) : 𝓕.upper (φ.jets X) i (q i + 6 * (15 * ε) * x) ≤ (1000 * phaseConst ε M) ^ 3 * K * √x := by
  have e0 := h.pos
  have ⟨c₁, c₂⟩ := h.const_large
  have r {q X} (w : Within 𝓕 𝓛 f q X) := (h.good _ (h.mem w)).rational
  refine Rules.sharp (P := fun q u y => ∀ X, Within 𝓕 𝓛 f q X → 𝓕.upper (φ.jets X) i u ≤ y) ⟨?_, ?_, ?_⟩ ⟨by positivity, by linarith [h.small]⟩ c₂ (by linarith) k
    (by simpa using b) x1 m X w
  · exact fun p u0 l l' l'' X w => ((r w).upper_anti i u0 l').trans ((p X (w.mono l)).trans l'')
  · exact fun p u0 X w => by grw [upper_zero, (r w).deg_le_upper i u0, p X w]
  intro a x y u B z q large hq hy u0 deg tail X w
  obtain ⟨_, _, _, _, s, rigid⟩ := h.block a
  obtain ⟨Y, Y', P, wY, wY', p, pay, le⟩ := phase h.good s rigid e0 (by linarith [h.small]) h.large large hq hy w i
  have y0 := hy.1
  have x0 := y0.trans hy.2
  rw [add_assoc u]
  have v0 : 0 ≤ (Pi.single a y : Fin 2 → ℝ) i + 15 * ε * x := by rw [Pi.single_apply]; positivity
  simp only [upper_zero] at deg
  linear_combination le _ (add_nonneg u0 v0) + pay + 2 * ((r wY).upper_mul p i u0 v0 + tail Y wY) + (h.good _ (one_mem _)).rational.upper_nonneg i (add_nonneg u0 v0) +
    phaseConst ε M / √x * (deg Y' wY' + 𝓕.deg_nonneg (φ.jets 1) i)

end Ready
end SteinbergRankThree.Descent.Tower.Tails

import Gln.GaussianModel.RankTwo.Square.ModerateSize.Kernels

noncomputable section
namespace RankTwoForms.Square.Moderate
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {I ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor]
  {P : SubField L} {l : Filter I} {t : I → ℝ} {A B : I → Posn → L.Sub ι} {δ ε : ℝ}

theorem eventually_big (h : Tendsto t l atTop) (d : 0 < δ) (n : ℝ) : ∀ᶠ i in l, n ≤ exp (δ * t i) ∧ (exp (δ * t i))⁻¹ ≤ δ ∧ 2 ≤ t i :=
  have k := tendsto_exp_atTop.comp (h.const_mul_atTop d)
  (k.eventually_ge_atTop n).and ((k.inv_tendsto_atTop.eventually_le_const d).and (h.eventually_ge_atTop 2))

theorem rational_of_pow (C : ℕ) (tt : Tendsto t l atTop) (f : ∀ᶠ i in l, Q.IsFn P (A i))
    (h : ∀ δ > 0, ∀ᶠ i in l, ∃ B, Q.Sized P (C * δ) (exp (δ * t i) ^ C) B ∧ ∀ σ : Posn, σ.1 ≥ t i → dist (A i σ) (B σ) ≤ 2 * δ) : Q.Rational P l t A := by
  refine ⟨tt, f, fun ε e => ?_⟩
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (C + 2)
  filter_upwards [h δ d, tt.eventually_ge_atTop 0] with i ⟨B, b, k⟩ z
  exact ⟨B, b.mono (by linarith) (by rw [← exp_nat_mul, ← mul_assoc]; gcongr; linarith), fun σ s => (k σ s).trans (by nlinarith [C.cast_nonneg (α := ℝ)])⟩

theorem rational_of_sized (C : ℕ) (tt : Tendsto t l atTop) (h : ∀ δ > 0, ∀ᶠ i in l, Q.Sized P (exp (δ * t i))⁻¹ (exp (δ * t i) ^ C) (A i)) :
    Q.Rational P l t A := rational_of_pow (C + 1) tt ((h 1 one_pos).mono fun _ a => a.isFn) fun δ d => by
  filter_upwards [h δ d, eventually_big tt d 1] with i a ⟨o, s, _⟩
  exact ⟨_, a.mono (s.trans (le_mul_of_one_le_left d.le (by simp))) (by gcongr; simp), by simp [d.le]⟩

variable [Q.Kernels] [Q.FarImages] [Q.Interpolation]

theorem save_agrees (a : Q.Rational P l t A) (b : Q.Rational P l t B) (e : 0 < ε) {η} (n : 0 < η) :
    ∃ δ > 0, ∀ᶠ i in l, Q.Save (exp (η * t i)) (Q.Agrees ε (δ * t i) (t i) (A i) (B i)) := by
  obtain ⟨C, k⟩ := Sized.agrees Q
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (lt_min e (lt_min n one_pos)) (C + 16)
  simp only [lt_min_iff] at small; have : 0 ≤ C * δ := by positivity
  refine ⟨δ, d, ?_⟩
  filter_upwards [a.isFn, b.isFn, a.near δ d, b.near δ d, eventually_big a.tendsto d (Nat.card ι + 2)] with i a b ⟨A', a', u⟩ ⟨B', b', v⟩ ⟨card, s, two⟩
  refine (k a'.toTop b'.toTop card s).mono (by rw [← exp_nat_mul, ← mul_assoc]; gcongr; linarith) fun x _ h σ late θ p y z => ?_
  have h := h σ (by nlinarith) θ p y z
  have f := Q.abs_reductionRankModulo_sub_le x θ (A i σ) (B i σ) (A' σ) (B' σ)
  have g := abs_taylor_sub (ξ := σ - x.1.frob) (ξ' := σ - x.1.frob) a.toTop b.toTop a'.isFn.toTop b'.isFn.toTop p
    ((Posn.eventually_ge_atTop (log x.1)).mono fun s _ => have l : t i ≤ σ.1 - log x.1 + s.1 := (by linarith); add_le_add (u _ l) (v _ l))
  rw [abs_le] at h f g ⊢; constructor <;> linarith [u σ late, v σ late]

variable [HasCopies L]

theorem laws (le : Θ.field ≤ P) (tt : Tendsto t l atTop) : Q.RationalLaws P l t where
  const h := ⟨tt, (h 1 one_pos).mono fun _ h => .const h.1, fun ε e => by
    filter_upwards [h ε e, eventually_big tt e 1] with i ⟨_, B, m, b, d, k⟩ o
    exact ⟨_, (Sized.const le m b k o.1).mono e.le le_rfl, fun _ _ => (dist_comm ..).trans_le d⟩⟩
  fixed {ι _ P' _ A} k l a := ⟨tt, .of_forall fun _ => a.mono l, fun ε e => by
    obtain ⟨B, H, b, d⟩ := Sized.exists_near a k e
    obtain ⟨T, d⟩ := Posn.eventually_atTop.1 d
    filter_upwards [eventually_big tt e H, tt.eventually_ge_atTop T] with i h z
    exact ⟨B, (b.field l).mono le_rfl h.1, fun σ s => d σ (z.trans s)⟩⟩
  kernel {F ξ ℓ h} m := by
    obtain ⟨C, k⟩ := Sized.kernel Q
    refine rational_of_sized C tt fun δ d => ?_
    filter_upwards [m δ d, eventually_big tt d (Nat.card Unit + 2)] with i ⟨a, b, c⟩ n
    have w := (F i).width_pos; have := inv_pos.2 w; have := inv_pos.2 a.1; have := inv_pos.2 b; have := exp_pos |(ξ i).1|
    simpa only [pow_unit] using k Unit (F i) (ξ := ξ i) le a ⟨b, by linarith⟩ n.1 (by linarith) (by linarith)
  values {ι _ F ℓ h U} c m := by
    obtain ⟨C, k⟩ := Sized.values Q
    refine rational_of_sized C tt fun δ d => ?_
    filter_upwards [m δ d, eventually_big tt d (Nat.card ι + 2)] with i ⟨n, p, b, o, l, h, f, g⟩ card
    exact k (c i) le n p b o ⟨l.1, h, f⟩ l.2 card.1 g
  inf {ι _ A B} a b := by
    obtain ⟨C, -, k⟩ := Sized.lattice Q
    refine rational_of_pow C tt ((a.isFn.and b.isFn).mono fun _ h => h.1.inf h.2) fun δ d => ?_
    filter_upwards [a.near δ d, b.near δ d, eventually_big tt d (Nat.card ι + 2)] with i ⟨A', a, u⟩ ⟨B', b, v⟩ n
    exact ⟨_, (k le a b n.1 n.2.1).1, fun σ s => by grw [dist_inf_inf, u σ s, v σ s, two_mul]⟩
  map {ι κ _ _ A} f a := by
    obtain ⟨C, k⟩ := Sized.closed Q
    refine rational_of_pow C tt (a.isFn.mono fun _ h => h.map f) fun δ d => ?_
    filter_upwards [a.near δ d, eventually_big tt d (Nat.card ι + 2)] with i ⟨A', a, u⟩ n
    exact ⟨_, (k le a n.1 n.2.1).1 f, fun σ s => by grw [dist_map_le, u σ s]; linarith⟩
  comap {ι κ _ _ A} f a := by
    obtain ⟨C, k⟩ := Sized.closed Q
    refine rational_of_pow C tt (a.isFn.mono fun _ h => h.comap f) fun δ d => ?_
    filter_upwards [a.near δ d, eventually_big tt d (Nat.card ι + 2)] with i ⟨A', a, u⟩ n
    exact ⟨_, (k le a n.1 n.2.1).2 f, fun σ s => by grw [dist_comap_le, u σ s]; linarith⟩
  copy g a := ⟨tt, a.isFn.mono fun _ h => h.perm _, fun ε e => (a.near ε e).mono fun i ⟨_, b, d⟩ => ⟨_, b.perm le (g i), by simpa using d⟩⟩
  generic {ι _ A B} a b ε e := by
    obtain ⟨C, k⟩ := Sized.generic Q
    obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (lt_min e one_pos) (C + 4)
    rw [lt_min_iff] at small
    filter_upwards [a.isFn, b.isFn, a.near δ d, b.near δ d, eventually_big tt d (Nat.card ι + 2)] with i a b ⟨A', a', u⟩ ⟨B', b', v⟩ ⟨card, s, two⟩ σ late
    have h := k (t := σ) a'.toTop b'.toTop card s (by rw [← exp_nat_mul]; gcongr; nlinarith)
    have f (σ : Posn) (s : t i ≤ σ.1) := (abs_excess_sub_le₅ ..).trans (add_le_add (u σ s) (v σ s))
    have g := le_of_tendsto (((a.tendsto_excess₂ b).sub (a'.isFn.tendsto_excess₂ b'.isFn)).abs.mono_left Posn.atTop_le_cocompact) (Posn.eventually_atTop.2 ⟨_, f⟩)
    replace f := f σ late
    rw [abs_le] at h f g ⊢; constructor <;> linarith
  exists_loss a b _ e := save_agrees a b e e
  reduced a b ε e := by
    obtain ⟨c, -, k⟩ := Q.exists_window e
    have q : (0 : ℝ) < 4⁻¹ := by simp
    refine (save_agrees a b e q).imp fun δ ⟨d, h⟩ => ⟨d, ?_⟩
    filter_upwards [h, eventually_big tt q c] with i h ⟨g, _, two⟩ s late
    exact k _ s _ h (one_le_exp (by positivity)) (by grw [g, ← exp_add]; gcongr; linarith)

instance rationals : Q.Rationals := ⟨laws, fun a o _ => a.jets_le o⟩

end RankTwoForms.Square.Moderate

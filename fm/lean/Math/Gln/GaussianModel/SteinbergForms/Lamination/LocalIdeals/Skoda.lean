import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.BrianconSkoda
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function Finset
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {P H κ : Type} [Leaf P] [TopologicalSpace H] {α : Type*} {t u w : ℝ}

omit [SteinbergRankThree.Datum] in
theorem sup_pow_eq (S : Finset α) (f : α → ℝ≥0) {n : ℕ} (p : 0 < n) : S.sup f ^ n = S.sup (f · ^ n) := by
  induction S using cons_induction with
  | empty => simp [p.ne']
  | cons a S _ h => rw [sup_cons, sup_cons, ← h]; exact (pow_left_mono n).map_max

section
variable [MeasurableSpace H] {r r' : H → P → ℝ≥0} {θ θ' : P → ℝ≥0} {μ ρ : σ → H → P → ℝ≥0}

variable (σ) in
structure IsSemi (r : H → P → ℝ≥0) : Prop where
  isWeight : IsWeight fun _ : σ => r
  out : ∀ᶠ 𝕜 in atTop, ∀ R g, ∃ n > 0, NefOn 𝕜 (region P R) (r g ^ n)

namespace IsSemi

theorem of_nef (h : IsNef fun _ : σ => r) : IsSemi σ r := ⟨h.1, h.nef.mono fun _ h R g => ⟨1, one_pos, by simpa using h g R⟩⟩

theorem common [Fintype κ] {r : κ → H → P → ℝ≥0} (h : ∀ k, IsSemi σ (r k)) : ∀ᶠ 𝕜 in atTop, ∀ R g, ∃ n > 0, ∀ k, NefOn 𝕜 (region P R) (r k g ^ n) := by
  filter_upwards [eventually_all.2 fun k => (h k).out] with 𝕜 h R g
  choose n p h using (h · R g)
  refine ⟨∏ k, n k, prod_pos fun k _ => p k, fun k => ?_⟩
  obtain ⟨c, e⟩ := dvd_prod_of_mem n (mem_univ k)
  rw [e, pow_mul]; exact (h k).pow c

theorem prod {S : Finset κ} {r : κ → H → P → ℝ≥0} (h : ∀ k ∈ S, IsSemi σ (r k)) : IsSemi σ fun g z => ∏ k ∈ S, r k g z :=
  ⟨.prod fun k m => (h k m).1, (common fun k : S => h k k.2).mono fun _ h R g => (h R g).imp fun n h => ⟨h.1,
    (NefOn.prod (s := S) (ρ := (r · g ^ n)) fun k m => h.2 ⟨k, m⟩).congr fun z _ => by simp [prod_pow]⟩⟩

theorem finsetSup {S : Finset κ} {r : κ → H → P → ℝ≥0} (h : ∀ k ∈ S, IsSemi σ (r k)) : IsSemi σ fun g z => S.sup (r · g z) :=
  ⟨.finsetSup fun k m => (h k m).1, (common fun k : S => h k k.2).mono fun _ h R g => (h R g).imp fun n h => ⟨h.1,
    (NefOn.finsetSup (s := S) (ρ := (r · g ^ n)) fun k m => h.2 ⟨k, m⟩).congr fun z _ => by simp [sup_pow_eq _ _ h.1]⟩⟩

theorem mul (a : IsSemi σ r) (b : IsSemi σ r') : IsSemi σ fun g z => r g z * r' g z := by
  simpa using prod (σ := σ) (S := univ) (r := ![r, r']) (by simp [a, b])

theorem isNef (h : IsSemi σ r) (t) : IsNef fun (i : σ) g z => r g z ^ expo t i := ⟨h.1.power (.expo t), h.2.exists.imp fun _ h R g =>
  let ⟨n, p, h⟩ := h R g
  (NefSeq.power h ((IsCount.expo t).div (n := fun _ => n))).congr ((eventually_dvd_exponent t p.ne').mono fun i d z _ => by simp [← pow_mul, Nat.mul_div_cancel' d])⟩

end IsSemi

variable (σ) in
structure IsSemiAfterTwist (θ : P → ℝ≥0) (r : H → P → ℝ≥0) : Prop where
  isWeight : IsWeight fun _ : σ => r
  le_one (g z) : r g z ≤ 1
  isSemi : IsSemi σ fun g z => θ z * r g z

namespace IsSemiAfterTwist

theorem one (h : IsNef fun (_ : σ) (_ : H) => θ) : IsSemiAfterTwist σ θ fun (_ : H) _ => 1 := ⟨.const 1, by simp, by simpa using IsSemi.of_nef h⟩

theorem mul (a : IsSemiAfterTwist σ θ r) (b : IsSemiAfterTwist σ θ' r') : IsSemiAfterTwist σ (fun z => θ z * θ' z) fun g z => r g z * r' g z :=
  ⟨a.1.mul b.1, fun g z => mul_le_one' (a.2 g z) (b.2 g z), by simpa only [mul_mul_mul_comm (θ _) (r ..)] using a.3.mul b.3⟩

theorem prod {S : Finset κ} {θ : κ → P → ℝ≥0} {r : κ → H → P → ℝ≥0} (h : ∀ k ∈ S, IsSemiAfterTwist σ (θ k) (r k)) :
    IsSemiAfterTwist σ (fun z => ∏ k ∈ S, θ k z) fun g z => ∏ k ∈ S, r k g z :=
  ⟨.prod fun k m => (h k m).1, fun g z => prod_le_one fun k m => (h k m).2 g z, by simpa only [prod_mul_distrib] using IsSemi.prod fun k m => (h k m).3⟩

theorem pow (h : IsSemiAfterTwist σ θ r) (n : ℕ) : IsSemiAfterTwist σ (θ · ^ n) fun g z => r g z ^ n := by simpa using prod (S := range n) fun _ _ => h

theorem pow_of_le (h : IsSemiAfterTwist σ θ r) (k : IsNef fun (_ : σ) (_ : H) => θ) {n M : ℕ} (l : n ≤ M) : IsSemiAfterTwist σ (θ · ^ M) fun g z => r g z ^ n := by
  simpa [← pow_add, l] using (h.pow n).mul ((one k).pow (M - n))

theorem to_prod [Fintype κ] {θ : κ → P → ℝ≥0} {k} (h : IsSemiAfterTwist σ (θ k) r) (n : ∀ k, IsNef fun (_ : σ) (_ : H) => θ k) : IsSemiAfterTwist σ (fun z => ∏ k, θ k z) r := by
  classical
  simpa [prod_erase_mul] using (one (.prod (s := univ.erase k) fun k _ => n k)).mul h

theorem finsetSup {S : Finset κ} {r : κ → H → P → ℝ≥0} (h : ∀ k ∈ S, IsSemiAfterTwist σ θ (r k)) : IsSemiAfterTwist σ θ fun g z => S.sup (r · g z) :=
  ⟨.finsetSup fun k m => (h k m).1, fun g z => Finset.sup_le fun k m => (h k m).2 g z,
    by simpa only [NNReal.mul_finset_sup] using IsSemi.finsetSup fun k m => (h k m).3⟩

end IsSemiAfterTwist

structure IsNefTimesTwistPower (μ : σ → H → P → ℝ≥0) (θ : P → ℝ≥0) (w : ℝ) : Prop where
  isWeight : IsWeight μ
  nef : IsNef fun (_ : σ) (_ : H) => θ
  out : ∃ ρ, IsNef ρ ∧ ∀ᶠ i in σ.𝒰, ∀ g z, μ i g z = ρ i g z * θ z ^ expo w i

namespace IsNefTimesTwistPower

theorem of_nef (h : IsNef ρ) (k : IsNef fun (_ : σ) (_ : H) => θ) (w) : IsNefTimesTwistPower (fun i g z => ρ i g z * θ z ^ expo w i) θ w :=
  ⟨h.1.mul (k.1.power (.expo w)), k, ρ, h, by simp⟩

theorem isNef (h : IsNefTimesTwistPower μ θ w) : IsNef μ :=
  let ⟨_, a, e⟩ := h.out; (a.mul (h.nef.power (.expo w))).congr h.1 fun _ g => e.mono fun _ e z _ => (e g z).symm

theorem mul_left (h : IsNefTimesTwistPower μ θ w) (n : IsNef ρ) : IsNefTimesTwistPower (fun i g z => ρ i g z * μ i g z) θ w :=
  let ⟨_, a, e⟩ := h.out; ⟨n.1.mul h.1, h.2, _, n.mul a, e.mono fun _ e g z => by rw [e, mul_assoc]⟩

theorem mul (h : IsNefTimesTwistPower μ θ w) (c : IsSemiAfterTwist σ θ r) (p : 0 ≤ t) (q : 0 ≤ u) (l : t + u ≤ w) : IsNefTimesTwistPower (fun i g z => μ i g z * r g z ^ expo t i) θ u := by
  obtain ⟨ρ, a, e⟩ := h.out
  refine ⟨h.1.mul (c.1.power (.expo t)), h.2, _, (a.mul (c.3.isNef t)).mul (h.2.power (.expo (w - (t + u)))), ?_⟩
  filter_upwards [e, eventually_exponent_eq_add_sub (add_nonneg p q) l, scaledExponent_add p q] with i e x y g z
  rw [e, x, y]; ring

theorem mono (h : IsNefTimesTwistPower μ θ w) (q : 0 ≤ u) (l : u ≤ w) : IsNefTimesTwistPower μ θ u := by simpa using h.mul (.one h.2) le_rfl q (by simpa)

theorem of_mul {ω : P → ℝ≥0} (h : IsNefTimesTwistPower μ ω w) (a : IsNef fun (_ : σ) (_ : H) => θ) (b : IsNef fun (_ : σ) (_ : H) => θ') (e : ∀ z, ω z = θ z * θ' z) : IsNefTimesTwistPower μ θ w :=
  let ⟨_, n, k⟩ := h.out; ⟨h.1, a, _, n.mul (b.power (.expo w)), k.mono fun i k g z => by rw [k, e]; ring⟩

theorem pow {n : ℕ} (h : IsNefTimesTwistPower μ θ (n * w)) : IsNefTimesTwistPower μ (θ · ^ n) w :=
  ⟨h.1, h.2.pow n, h.3.imp fun _ k => ⟨k.1, by filter_upwards [k.2, eventually_exponent_nat_mul n w] with i e a g z; rw [e, a, pow_mul]⟩⟩

end IsNefTimesTwistPower

variable [Fintype κ]

open Classical in
theorem splits_means {r : κ → H → P → ℝ≥0} (h : ∀ k, IsSemiAfterTwist σ θ (r k)) (q : 0 < u) (M : ℕ) (l : M * u < w) :
    Forests.Splits (fun (i : σ) g z => θ z ^ expo w i * univ.sup (r · g z) ^ expo w i)
      fun (a : (Iic fun _ : κ => M).filter fun a => M ≤ ∑ k, a k + Fintype.card κ ∧ ∑ k, a k ≤ M) i g z =>
        θ z ^ expo w i * ∏ k, r k g z ^ (a.1 k * expo u i) := by
  filter_upwards [IsSemi.common fun k => (h k).3] with 𝕜 nef R g 𝓡 N
  obtain ⟨n, p, nef⟩ := nef R g
  have x : 0 < (w - M * u) / n := div_pos (sub_pos.2 l) (by simpa)
  have y : 0 < u / n := by positivity
  filter_upwards [(tendsto_exponent_atTop x).eventually (Forests.generate_sup (domain_region 𝕜 R) N nef), scaledExponent_pos y, eventually_exponent_nat_mul n (u / n),
    eventually_exponent_nat_mul n ((w - M * u) / n), eventually_exponent_nat_mul M u, eventually_exponent_eq_add_sub (by positivity) l.le] with i gen pos a b c d Θ m η o
  rw [mul_div_cancel₀ _ (by positivity)] at a b
  generalize expo (u / n) i = U at *; generalize expo ((w - M * u) / n) i = E at *
  replace d : expo w i = n * (E + M * U) := by rw [d, c, b, a]; ring
  have s (z) : (univ.sup fun k => (fun z => θ z * r k g z) ^ n) z = (θ z * univ.sup (r · g z)) ^ n := by simp [NNReal.mul_finset_sup, sup_pow_eq _ _ p]
  rw [show (fun z => θ z ^ expo w i * univ.sup (r · g z) ^ expo w i) = (univ.sup fun k => (fun z => θ z * r k g z) ^ n) ^ (E + M * U) from
    funext fun z => by rw [Pi.pow_apply, s, ← pow_mul, ← d, mul_pow]]
  refine (gen Θ m _ η o).trans (sup_le_sup_right (iSup₂_le fun e sum => ?_) _)
  have le : ∑ k, e k / U ≤ M := Nat.le_of_mul_le_mul_right (by rw [← sum, sum_mul]; exact sum_le_sum fun _ _ => Nat.div_mul_le_self ..) pos
  refine le_iSup_of_le ⟨(e · / U), mem_filter.2 ⟨mem_Iic.2 fun k => (single_le_sum_of_canonicallyOrdered (f := (e · / U)) (mem_univ k)).trans le,
    Nat.le_of_mul_le_mul_right ?_ pos, le⟩⟩ (Sec_mono le_rfl fun z _ => ?_)
  · simpa [← sum, add_mul, sum_mul, sum_add_distrib] using sum_le_sum (s := univ) fun k _ => (Nat.lt_div_mul_add (a := e k) pos).le
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, s]
  grw [Finset.sup_le fun k _ => (h k).2 g z]
  calc _ = Θ z * (θ z ^ expo w i * ∏ k, r k g z ^ (n * e k)) := by simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, sum, d, pow_mul]; ring
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right (prod_le_prod fun k _ => pow_le_pow_right_of_le_one' ((h k).2 g z)
      (by rw [a, mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))) _) _

end

variable [MeasureSpace H] [OpensMeasurableSpace H] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Cuts K P H} {s : L.Fun}
  {r r' : H → P → ℝ≥0} {θ : P → ℝ≥0} {μ ρ : σ → H → P → ℝ≥0} [Fintype κ]

theorem exists_sum_of_splits {B : κ → σ → H → P → ℝ≥0} (h : Forests.Splits ρ B) (a : IsWeight ρ) (b : ∀ k, IsWeight (B k)) (l : L.Le s ρ) :
    ∃ u : κ → L.Fun, (∀ k, L.Le (u k) (B k)) ∧ ∑ k, u k = s := by
  refine (l.split (B := fun _ _ f => f) a b (by ordinary) ?_).imp fun _ h => by simpa using h
  filter_upwards [h] with 𝕜 h R t ε o
  refine ⟨R, fun g _ => ?_⟩
  obtain ⟨c, a⟩ := a.le R g
  filter_upwards [h R g ∅ (by simp), a] with i h a f m
  specialize h 1 (one_mem _) (size (t - c) i) (by simp)
  simp only [one_mul] at h
  obtain ⟨x, u, y, v, rfl⟩ := Submodule.mem_sup.1 (h m)
  obtain ⟨x, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := univ) (fun k => Sec 𝕜 (region P R) (B k i g)) x).1 (by simpa using u)
  refine ⟨(x ·), fun k => Sec_mono le_rfl (fun _ _ => le_mul_of_one_le_left' (by simp [o.le])) (x k).2, fun z m => ?_⟩
  simpa [← size_add] using (v.2 z m).trans (mul_le_mul_right (a z m) _)

namespace IsNefTimesTwistPower
variable (h : IsNefTimesTwistPower μ θ w)
include h

theorem skoda {r : κ → H → P → ℝ≥0} (c : ∀ k, IsSemiAfterTwist σ θ (r k)) (o : 0 ≤ w) (l : t < w) (b : L.Le s fun i g z => μ i g z * univ.sup (r · g z) ^ expo w i)
    {A : AddSubmonoid L.Fun} (k : ∀ a : κ → ℝ, 0 ≤ a → t < ∑ k, a k → ∑ k, a k ≤ w → ∀ s, (L.Le s fun i g z => μ i g z * ∏ k, r k g z ^ expo (a k) i) → s ∈ A) :
    s ∈ A := by
  obtain rfl | o := o.eq_or_lt
  · exact k 0 le_rfl (by simpa) (by simp) s (by simpa using b)
  obtain ⟨u, q, x⟩ := exists_pos_mul_lt (sub_pos.2 l) (Fintype.card κ + 1)
  obtain ⟨M, y, z⟩ : ∃ M : ℕ, M * u < w ∧ w ≤ (M + 1) * u := by
    obtain ⟨M, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (div_pos o q)).ne'
    exact ⟨M, by simpa [lt_div_iff₀ q, div_le_iff₀ q] using (Nat.ceil_eq_iff M.succ_ne_zero).1 e⟩
  obtain ⟨ρ, n, e⟩ := h.out
  have W := h.2.1.power (.expo w)
  obtain ⟨v, f, rfl⟩ := exists_sum_of_splits ((splits_means c q M y).mul n) (n.1.mul (W.mul ((IsWeight.finsetSup fun k _ => (c k).1).power (.expo w))))
    (fun a => n.1.mul (W.mul (.prod fun k _ => (c k).1.power ((IsCount.expo u).const_mul _))))
    (b.mono fun _ => e.mono fun i e g _ z _ => by simp only [Pi.mul_apply, e, mul_assoc, le_rfl])
  refine sum_mem fun a _ => ?_
  obtain ⟨-, a₁, a₂⟩ := mem_filter.1 a.2
  rw [← Nat.cast_le (α := ℝ)] at a₁ a₂; push_cast at a₁ a₂
  refine k (a.1 · * u) (fun _ => by dsimp; positivity) (by rw [← sum_mul]; nlinarith) (by rw [← sum_mul]; nlinarith) _ ((f a).mono fun _ => ?_)
  filter_upwards [e, eventually_all.2 fun k => eventually_exponent_nat_mul (a.1 k) u] with i e d g _ z _
  simp only [Pi.mul_apply, e, d, mul_assoc, le_rfl]

theorem skoda_single {r : κ → H → P → ℝ≥0} (c : ∀ k, IsSemiAfterTwist σ θ (r k)) (o : 0 ≤ w) {t : κ → ℝ} (l : ∑ k, t k < w)
    (b : L.Le s fun i g z => μ i g z * univ.sup (r · g z) ^ expo w i) {A : AddSubmonoid L.Fun}
    (k : ∀ k s, (L.Le s fun i g z => μ i g z * r k g z ^ expo (t k) i) → s ∈ A) : s ∈ A := h.skoda c o l b fun a _ l _ s b => by
  obtain ⟨n, -, l⟩ := exists_lt_of_sum_lt l
  refine k n s (b.mono fun _ => (scaledExponent_mono l.le).mono fun i l g _ z _ => mul_le_mul_right ?_ _)
  exact (prod_le_prod_of_subset_of_le_one (subset_univ {n}) fun n _ _ => pow_le_one' ((c n).2 g z) _).trans
    (by simpa using pow_le_pow_right_of_le_one' ((c n).2 g z) l)

theorem skoda_two (c : IsSemiAfterTwist σ θ r) (c' : IsSemiAfterTwist σ θ r') (o : 0 ≤ w) (l : t + u < w) (b : L.Le s fun i g z => μ i g z * (r g z ⊔ r' g z) ^ expo w i) :
    ∃ x, (L.Le x fun i g z => μ i g z * r g z ^ expo t i) ∧ L.Le (s - x) fun i g z => μ i g z * r' g z ^ expo u i := by
  let A : AddSubmonoid L.Fun :=
    { carrier := {s | ∃ x, (L.Le x fun i g z => μ i g z * r g z ^ expo t i) ∧ L.Le (s - x) fun i g z => μ i g z * r' g z ^ expo u i}
      add_mem' := fun ⟨x, a, b⟩ ⟨y, c, d⟩ => ⟨x + y, a.add c, by rw [add_sub_add_comm]; exact b.add d⟩
      zero_mem' := ⟨0, .zero, by rw [sub_self]; exact .zero⟩ }
  refine h.skoda_single (r := fun k => bif k then r else r') (Bool.rec c' c) o (t := fun k => bif k then t else u) (by simpa using l) (s := s) (A := A)
    (b.trans fun i g z => by simp) (Bool.rec (fun s h => ⟨0, .zero, ?_⟩) fun s h => ⟨s, h, ?_⟩)
  · rw [sub_zero]; exact h
  · rw [sub_self]; exact .zero

theorem le_of_approx (c : IsSemiAfterTwist σ θ r) (o : 0 ≤ t) (l : t < w) (b : ∀ η > 0, L.Le s fun i g z => μ i g z * (r g z ⊔ η) ^ expo w i) :
    L.Le s fun i g z => μ i g z * r g z ^ expo t i := by
  obtain ⟨𝕜, k⟩ := L.exists_field (h.mul c o le_rfl (by linarith)).isNef
  obtain ⟨ε, q, x⟩ := exists_pos_add_of_lt' (left_lt_add_div_two.2 l)
  choose v a d using fun n : ℕ => h.skoda_two (t := t) (u := ε) c (r' := fun _ _ => (ℓ : ℝ≥0)⁻¹ ^ n)
    ⟨.const _, fun _ _ => pow_le_one' ell_inv_le_one _, .of_nef (h.2.mul (.pow .inv_ell n))⟩ (o.trans l.le) (by linarith) (b _ (pow_pos (inv_pos.2 ell_pos) n))
  have : Tendsto (s - v ·) atTop (𝓝 0) := tendsto_zero_of_le h.1 (t := fun n : ℕ => n * -(ε / 2)) (fun n => (d n).mono fun _ =>
    (inv_pow_exponent_le_size (neg_lt_neg (half_lt_self q))).mono fun i l g _ z _ => by grw [pow_right_comm, l, size_pow, mul_comm])
    (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by linarith))
  exact ⟨(b 1 one_pos).1, 𝕜, isClosed_leOver.mem_of_tendsto (f := v) (b := atTop) (by simpa using this.const_sub s)
    (.of_forall fun n => by simpa using k (v n) 0 (by simpa using a n))⟩

end IsNefTimesTwistPower
end SteinbergForms.Lam

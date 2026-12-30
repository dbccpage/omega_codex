import Mathlib

noncomputable section

open Filter Real Finset

namespace FontaineMazurTheory.Fine

structure Scale (I : Type*) where
  size : I → ℝ
  size_nonneg : ∀ i, 0 ≤ size i
  Small : (I → ℝ) → Prop
  small_one : Small fun _ => 1
  add' : ∀ {f g}, Small f → Small g → Small fun i => f i + g i
  mono' : ∀ {f g}, Small g → (∀ i, f i ≤ g i) → Small f
  max_zero' : ∀ {f}, Small f → Small fun i => max (f i) 0
  sqrt' : ∀ {f}, (∀ i, 0 ≤ f i) → Small f → Small fun i => √(size i * f i)

namespace Scale

variable {I J : Type*} (S : Scale I) {f g : I → ℝ} {c : ℝ}

def Short (d : I → ℝ) : Prop := S.Small fun i => d i ^ 2

def Bounded (f : I → ℝ) : Prop := ∃ C : ℝ, S.Small fun i => f i - C * S.size i

variable {S}

theorem Small.add (hf : S.Small f) (hg : S.Small g) : S.Small fun i => f i + g i := S.add' hf hg

theorem Small.mono (hg : S.Small g) (le : ∀ i, f i ≤ g i) : S.Small f := S.mono' hg le

theorem small_of_nonpos (h : ∀ i, f i ≤ 0) : S.Small f := S.small_one.mono fun i => (h i).trans zero_le_one

theorem Small.max (hf : S.Small f) (hg : S.Small g) : S.Small fun i => max (f i) (g i) :=
  ((S.max_zero' hf).add (S.max_zero' hg)).mono fun i => by grind

theorem Small.exists_nonneg (h : S.Small f) : ∃ g, S.Small g ∧ (∀ i, 0 ≤ g i) ∧ ∀ i, f i ≤ g i :=
  ⟨_, S.max_zero' h, fun _ => le_max_right .., fun _ => le_max_left ..⟩

theorem small_sum {s : Finset J} {f : J → I → ℝ} (h : ∀ j ∈ s, S.Small (f j)) :
    S.Small fun i => ∑ j ∈ s, f j i := by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction f S.Small (fun _ _ => Small.add) (small_of_nonpos fun _ => le_rfl) h

theorem Small.const_mul (h : S.Small f) (c : ℝ) (nonneg : 0 ≤ c := by positivity) :
    S.Small fun i => c * f i := by
  obtain ⟨g, hg, pos, le⟩ := h.exists_nonneg
  refine (small_sum (s := range ⌈c⌉₊) fun _ _ => hg).mono fun i => ?_
  simp only [sum_const, card_range, nsmul_eq_mul]
  nlinarith [Nat.le_ceil c, pos i, le i]

variable (S) in
theorem small_const (c : ℝ) : S.Small fun _ => c :=
  (S.small_one.const_mul |c|).mono fun _ => by simpa using le_abs_self c

theorem Small.bounded (h : S.Small f) : S.Bounded f := ⟨0, by simpa using h⟩

theorem bounded_of_le (C : ℝ) (h : ∀ i, f i ≤ C * S.size i) : S.Bounded f :=
  ⟨C, small_of_nonpos fun i => sub_nonpos.2 (h i)⟩

variable (S) in
theorem bounded_size : S.Bounded S.size := bounded_of_le 1 (by simp)

theorem Bounded.mono (h : S.Bounded g) (le : ∀ i, f i ≤ g i) : S.Bounded f :=
  h.imp fun _ h => h.mono fun i => by linarith [le i]

theorem Bounded.add : S.Bounded f → S.Bounded g → S.Bounded fun i => f i + g i
  | ⟨C, h⟩, ⟨D, k⟩ => ⟨C + D, (h.add k).mono fun i => by linarith⟩

theorem Bounded.const_mul (h : S.Bounded f) (c : ℝ) (nonneg : 0 ≤ c := by positivity) :
    S.Bounded fun i => c * f i :=
  let ⟨C, h⟩ := h
  ⟨c * C, (h.const_mul c).mono fun i => by linarith⟩

theorem bounded_sum {s : Finset J} {f : J → I → ℝ} (h : ∀ j ∈ s, S.Bounded (f j)) :
    S.Bounded fun i => ∑ j ∈ s, f j i := by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction f S.Bounded (fun _ _ => Bounded.add) (S.small_const 0).bounded h

theorem Short.small (h : S.Short f) : S.Small fun i => f i ^ 2 := h

theorem Small.short_sqrt (h : S.Small f) : S.Short fun i => √(f i) :=
  (S.max_zero' h).mono fun _ => sq_sqrt'.le

variable (S) in
theorem short_const (c : ℝ) : S.Short fun _ => c := S.small_const _

theorem Short.mono (h : S.Short g) (nonneg : ∀ i, 0 ≤ f i) (le : ∀ i, f i ≤ g i) : S.Short f :=
  h.small.mono fun i => pow_le_pow_left₀ (nonneg i) (le i) 2

theorem Short.add (hf : S.Short f) (hg : S.Short g) : S.Short fun i => f i + g i :=
  ((hf.small.add hg).const_mul 2).mono fun _ => add_sq_le

theorem Short.const_mul (h : S.Short f) (c : ℝ) : S.Short fun i => c * f i :=
  (h.small.const_mul (c ^ 2)).mono fun _ => (mul_pow ..).le

theorem Short.mul (hf : S.Short f) (hg : S.Bounded fun i => g i ^ 2) : S.Small fun i => f i * g i := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨e, he, pos, le⟩ := hC.exists_nonneg
  refine ((S.sqrt' (fun _ => by positivity) (hf.small.const_mul |C|)).add (hf.small.add he)).mono fun i => ?_
  have t := S.size_nonneg i
  have e0 := pos i
  have h : g i ^ 2 ≤ |C| * S.size i + e i := by nlinarith [le i, le_abs_self C]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [add_sq, sq_sqrt (by positivity)]
  have : 0 ≤ 2 * √(S.size i * (|C| * f i ^ 2)) * (f i ^ 2 + e i) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (f i)), sq_nonneg (f i ^ 2 - e i),
    mul_nonneg (sq_nonneg (f i)) e0]

theorem Bounded.sqrt_sq (h : S.Bounded f) : S.Bounded fun i => √(f i) ^ 2 := by
  obtain ⟨C, h⟩ := h
  refine ⟨|C|, (S.max_zero' h).mono fun i => ?_⟩
  have a := mul_le_mul_of_nonneg_right (le_abs_self C) (S.size_nonneg i)
  have b := mul_nonneg (abs_nonneg C) (S.size_nonneg i)
  simp only [sq_sqrt']
  grind

theorem Short.mul_sqrt (hf : S.Short f) (hg : S.Bounded g) : S.Small fun i => f i * √(g i) :=
  hf.mul hg.sqrt_sq

theorem Bounded.small_sqrt (h : S.Bounded f) : S.Small fun i => √(f i) := by
  simpa using (S.short_const 1).mul_sqrt h

theorem Bounded.small_log (h : S.Bounded f) (nonneg : ∀ i, 0 ≤ f i) : S.Small fun i => log (f i) :=
  (h.small_sqrt.const_mul 2).mono fun i => by
    linarith [log_sqrt (nonneg i), log_le_self (sqrt_nonneg (f i))]

@[simps size] def power (l : Filter I) (t : I → ℝ) (one_le : ∀ i, 1 ≤ t i) : Scale I :=
  have pos i : 0 < t i := one_pos.trans_le (one_le i)
  { size := t
    size_nonneg i := (pos i).le
    Small f := ∃ a C : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 ≤ C ∧ ∀ᶠ i in l, f i ≤ C * t i ^ a
    small_one := ⟨0, 1, by simp⟩
    add' := fun ⟨a, C, a0, a1, C0, h⟩ ⟨b, D, _, b1, D0, k⟩ =>
      ⟨max a b, C + D, by positivity, max_lt a1 b1, by positivity, by
        filter_upwards [h, k] with i h k
        have := one_le i
        grw [h, k, add_mul]
        gcongr <;> simp⟩
    mono' := fun ⟨a, C, a0, a1, C0, h⟩ le => ⟨a, C, a0, a1, C0, h.mono fun i => (le i).trans⟩
    max_zero' := fun ⟨a, C, a0, a1, C0, h⟩ =>
      ⟨a, C, a0, a1, C0, h.mono fun i h => max_le h (by have := pos i; positivity)⟩
    sqrt' := fun _ ⟨a, C, a0, a1, C0, h⟩ =>
      ⟨(1 + a) / 2, √C, by positivity, by linarith, by positivity, h.mono fun i h => by
        have := pos i
        rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt C0, sq, ← rpow_add this, add_halves,
          rpow_add this, rpow_one]
        nlinarith⟩ }

theorem power_small {l : Filter I} {t : I → ℝ} {h} :
    (power l t h).Small f ↔ ∃ a C : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 ≤ C ∧ ∀ᶠ i in l, f i ≤ C * t i ^ a := .rfl

theorem small_power {l : Filter I} {t : I → ℝ} {h} {a C : ℝ} (lt : a < 1)
    (le : ∀ᶠ i in l, f i ≤ C * t i ^ a) : (power l t h).Small f :=
  ⟨max a 0, |C|, by simp, by simpa, by simp, le.mono fun i k => k.trans <| by
    have := h i
    gcongr
    exacts [le_abs_self C, le_max_left ..]⟩

@[simps size] def littleO (l : Filter I) (t : I → ℝ) (nonneg : ∀ i, 0 ≤ t i) (top : Tendsto t l atTop) :
    Scale I where
  size := t
  size_nonneg := nonneg
  Small f := ∀ ε > (0 : ℝ), ∀ᶠ i in l, f i ≤ ε * t i
  small_one _ h := (top.const_mul_atTop h).eventually_ge_atTop 1
  add' h k ε pos := by
    filter_upwards [h _ (half_pos pos), k _ (half_pos pos)] with i h k
    linarith
  mono' h le ε pos := (h ε pos).mono fun i => (le i).trans
  max_zero' h ε pos := (h ε pos).mono fun i h => max_le h (mul_nonneg pos.le (nonneg i))
  sqrt' _ h ε pos := (h (ε ^ 2) (by positivity)).mono fun i h => by
    rw [sqrt_le_left (mul_nonneg pos.le (nonneg i))]
    nlinarith [nonneg i]

theorem littleO_small {l : Filter I} {t : I → ℝ} {h k} :
    (littleO l t h k).Small f ↔ ∀ ε > (0 : ℝ), ∀ᶠ i in l, f i ≤ ε * t i := .rfl

variable (S) in
@[simps size] def comap (p : J → I) : Scale J where
  size j := S.size (p j)
  size_nonneg _ := S.size_nonneg _
  Small f := ∃ g, S.Small g ∧ ∀ j, f j ≤ g (p j)
  small_one := ⟨_, S.small_one, fun _ => le_rfl⟩
  add' := fun ⟨_, h, le⟩ ⟨_, k, le'⟩ => ⟨_, h.add k, fun j => add_le_add (le j) (le' j)⟩
  mono' := fun ⟨_, h, le⟩ le' => ⟨_, h, fun j => (le' j).trans (le j)⟩
  max_zero' := fun ⟨_, h, le⟩ => ⟨_, S.max_zero' h, fun j => max_le_max_right _ (le j)⟩
  sqrt' := fun _ ⟨_, h, le⟩ => ⟨_, S.sqrt' (fun _ => le_max_right ..) (S.max_zero' h), fun j =>
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_max_of_le_left (le j)) (S.size_nonneg _))⟩

theorem comap_small {p : J → I} {f : J → ℝ} :
    (S.comap p).Small f ↔ ∃ g, S.Small g ∧ ∀ j, f j ≤ g (p j) := .rfl

theorem Small.comap (h : S.Small f) (p : J → I) : (S.comap p).Small fun j => f (p j) :=
  ⟨f, h, fun _ => le_rfl⟩

theorem Bounded.comap (h : S.Bounded f) (p : J → I) : (S.comap p).Bounded fun j => f (p j) :=
  h.imp fun _ h => h.comap p

variable {V : I → Type*} [∀ i, Fintype (V i)] {w : ∀ i, V i → ℝ} {nonneg : ∀ i v, 0 ≤ w i v}
  {total : ∀ i, ∑ v, w i v ≤ 1} {F : (Σ i, V i) → ℝ}

variable (S w nonneg total) in
@[simps size] def mean : Scale (Σ i, V i) where
  size j := S.size j.1
  size_nonneg _ := S.size_nonneg _
  Small f := S.Small fun i => ∑ v, w i v * max (f ⟨i, v⟩) 0
  small_one := S.small_one.mono (by simpa using total)
  add' h k := (h.add k).mono fun i => by
    simp only [← sum_add_distrib, ← mul_add]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by grind) (nonneg i v)
  mono' h le := h.mono fun i =>
    sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (max_le_max_right _ (le _)) (nonneg i v)
  max_zero' h := by simpa using h
  sqrt' {f} pos h := by
    simp only [max_eq_left, pos, sqrt_nonneg] at h ⊢
    have each i v : 0 ≤ w i v * f ⟨i, v⟩ := mul_nonneg (nonneg ..) (pos _)
    refine (S.sqrt' (fun i => sum_nonneg fun v _ => each i v) h).mono fun i => le_sqrt_of_sq_le ?_
    have each' v := mul_nonneg (S.size_nonneg i) (each i v)
    rw [mul_sum]
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun v _ => nonneg i v) (fun v _ => each' v) fun v _ => ?_).trans
      (mul_le_of_le_one_left (sum_nonneg fun v _ => each' v) (total i))
    rw [mul_pow, sq_sqrt (mul_nonneg (S.size_nonneg i) (pos _))]
    linarith

theorem mean_small :
    (S.mean w nonneg total).Small F ↔ S.Small fun i => ∑ v, w i v * max (F ⟨i, v⟩) 0 := .rfl

theorem Small.mean (h : S.Small f) : (S.mean w nonneg total).Small fun j => f j.1 :=
  mean_small.2 <| (S.max_zero' h).mono fun i => by
    simpa only [sum_mul] using mul_le_of_le_one_left (le_max_right (f i) 0) (total i)

theorem Small.mean_of_comap : (S.comap Sigma.fst).Small F → (S.mean w nonneg total).Small F
  | ⟨_, h, le⟩ => h.mean.mono le

theorem Bounded.mean (h : S.Bounded f) : (S.mean w nonneg total).Bounded fun j => f j.1 :=
  h.imp fun _ h => h.mean

theorem Small.sum_mul (h : (S.mean w nonneg total).Small F) : S.Small fun i => ∑ v, w i v * F ⟨i, v⟩ :=
  (mean_small.1 h).mono fun i => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (le_max_left ..) (nonneg i v)

theorem Small.mean_of_sum (h : S.Small fun i => ∑ v, w i v * F ⟨i, v⟩)
    (low : (S.mean w nonneg total).Small fun j => -F j) : (S.mean w nonneg total).Small F :=
  mean_small.2 <| (h.add (mean_small.1 low)).mono fun i => by
    simp only [← sum_add_distrib, ← mul_add]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by grind) (nonneg i v)

variable (S) in
class Moderate (A : I → Type) : Prop where
  finite : ∀ i, Finite (A i)
  bounded : S.Bounded fun i => log (Nat.card (A i))

variable {A B : I → Type}

theorem log_natCast_mul_le (m n : ℕ) : log (m * n : ℕ) ≤ log m + log n := by
  obtain rfl | hm := eq_or_ne m 0
  · simpa using log_natCast_nonneg n
  obtain rfl | hn := eq_or_ne n 0
  · simpa using log_natCast_nonneg m
  · rw [Nat.cast_mul, log_mul (by simpa) (by simpa)]

theorem log_natCast_mono {m n : ℕ} (h : m ≤ n) : log m ≤ log n := by
  obtain rfl | hm := eq_or_ne m 0
  · simpa using log_natCast_nonneg n
  · gcongr

instance [a : S.Moderate A] [b : S.Moderate B] : S.Moderate fun i => A i × B i :=
  have := a.finite
  have := b.finite
  ⟨inferInstance, (a.bounded.add b.bounded).mono fun i => by rw [Nat.card_prod]; exact log_natCast_mul_le ..⟩

instance {J : Type} [Finite J] [a : S.Moderate A] : S.Moderate fun i => J → A i :=
  have := a.finite
  ⟨inferInstance, (a.bounded.const_mul (Nat.card J)).mono fun i => by simp [Nat.card_fun]⟩

theorem moderate_const {J : Type} [Finite J] : S.Moderate fun _ => J := ⟨inferInstance, (S.small_const _).bounded⟩

theorem Moderate.of_injective (b : S.Moderate B) (f : ∀ i, A i → B i) (h : ∀ i, (f i).Injective) :
    S.Moderate A :=
  have := b.finite
  ⟨fun i => .of_injective _ (h i), b.bounded.mono fun i => log_natCast_mono (Nat.card_le_card_of_injective _ (h i))⟩

theorem Moderate.of_surjective (a : S.Moderate A) (f : ∀ i, A i → B i) (h : ∀ i, (f i).Surjective) :
    S.Moderate B := a.of_injective _ fun i => Function.injective_surjInv (h i)

instance [a : S.Moderate A] (p : ∀ i, A i → Prop) : S.Moderate fun i => Subtype (p i) :=
  a.of_injective _ fun _ => Subtype.val_injective

instance {_ : ∀ i, AddCommGroup (A i)} [a : S.Moderate A] (K : ∀ i, AddSubgroup (A i)) :
    S.Moderate fun i => A i ⧸ K i := a.of_surjective _ fun _ => QuotientAddGroup.mk_surjective

theorem Moderate.comap (a : S.Moderate A) (p : J → I) : (S.comap p).Moderate fun j => A (p j) :=
  ⟨fun _ => a.finite _, a.bounded.comap p⟩

theorem Moderate.mean (a : S.Moderate A) : (S.mean w nonneg total).Moderate fun j => A j.1 :=
  ⟨fun _ => a.finite _, a.bounded.mean⟩

end Scale

end FontaineMazurTheory.Fine

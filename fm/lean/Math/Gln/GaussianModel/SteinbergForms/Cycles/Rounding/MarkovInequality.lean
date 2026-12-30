import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.ChineseRemainder

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Set
open scoped NNReal

variable {σ : Type} {𝔅 : Bundles σ} {F G : Cx 𝔅} {w w' w'' m m' : ℝ} {N N' N'' : ℝ≥0} {s : Sec 𝔅 w N} {n c : ℕ} {K K₁ K₂ K₃ : Theory 𝔅}

def Sec.Beats (s t : Sec 𝔅 w N) : Prop := ∀ (K : Theory 𝔅) {F G : Cx 𝔅} (f : F ⟶ G), K.rank f t ≤ K.rank f s

namespace Sec.Beats
variable {t : Sec 𝔅 w N} (h : s.Beats t) (K : Theory 𝔅) (f : F ⟶ G)
include h

theorem nullity : K.nullity f s ≤ K.nullity f t := sub_le_sub_left (h K f) _
theorem corank : K.corank f s ≤ K.corank f t := sub_le_sub_left (h K f) _
theorem cut (F) : (K.cut s).h F ≤ (K.cut t).h F := by grw [K.h_cut, K.h_cut, h.corank, h.nullity]

end Sec.Beats

namespace Theory

def Nil (s : Sec 𝔅 w N) : ℕ → Theory 𝔅 → Prop
  | 0, K => ∀ F, K.h F ≤ 0
  | n + 1, K => Nil s n (K.cut s)

theorem Nil.of_le (a : Nil s n K₁) (b : Nil s n K₂) (c : ℝ≥0) (l : ∀ F, K.h F ≤ c * K₁.h F + K₂.h F) : Nil s n K := by
  induction n generalizing K K₁ K₂ with
  | zero => intro F; grw [l F, a F, b F]; simp
  | succ n i => exact i a b fun F => by simp only [cut, h, smul_ρ, tensor_ρ, tensor_id] at *; grw [l]; exact le_of_eq (by ring)

theorem Nil.tensor (h : Nil s n K) (Z) : Nil s n (K.tensor Z) := by
  induction n generalizing K with
  | zero => exact fun F => (K.le_source _).trans (h _)
  | succ n i => simpa [Nil] using i h

theorem Nil.tw (h : Nil s n K) (j t) : Nil s n (K.tw j t) := h.tensor _
theorem Nil.smul (h : Nil s n K) (c : ℝ≥0) : Nil s n (c • K) := h.of_le h c fun _ => by simp
theorem Nil.cut (h : Nil s n K) (t : Sec 𝔅 w' N') : Nil s n (K.cut t) := (h.tensor _).smul _

def Cuts (s : Sec 𝔅 w N) (t : Sec 𝔅 w' N') : Prop := ∀ ⦃n K⦄, Nil s (n + 1) K → Nil s n (K.cut t)

theorem Cuts.refl : Cuts s s := fun _ _ => id

theorem Cuts.mul {t : Sec 𝔅 w' N'} (c : Cuts s t) (h : w' + w = w'') (e : N' * N = N'') : Cuts s (t.mul s h e) := fun _ _ k =>
  (c k).of_le ((Cuts.refl k).tw 0 w') N fun _ => h_cut_mul ..

theorem Cuts.pow : ∀ k, Cuts s (s.pow k)
  | 0 => fun _ K k => (Cuts.refl k).of_le k 0 fun _ => by rw [h_cut, nullity_pow_zero, corank_pow_zero]; simp
  | k + 1 => by rw [s.pow_succ]; exact (pow k).mul ..

theorem Cuts.nil {t : Sec 𝔅 w' N'} (c : Cuts s t) (h : Nil s n K) : Nil t n K := by
  induction n generalizing K with
  | zero => exact h
  | succ n i => exact i (c h)

theorem Nil.beats {t : Sec 𝔅 w N} (h : Nil s n K) (b : t.Beats s) : Nil t n K :=
  Cuts.nil (fun _ K k => (Cuts.refl k).of_le k 0 fun F => by simpa using b.cut K F) h

def Dim (K : Theory 𝔅) (n : ℕ) : Prop := ∀ (t : ℝ) (w : σ → ℝ), (∀ a, w a ∈ Icc 0 t) →
  ∃ s : Sec 𝔅 t 1, Nil s n K ∧ ∀ (K : Theory 𝔅) F, K.rank (𝟙 F) s ≤ (K.twist 0 w).h F

theorem Dim.tensor (h : K.Dim n) (Z) : (K.tensor Z).Dim n := fun t w l => (h t w l).imp fun _ k => ⟨k.1.tensor Z, k.2⟩
theorem Dim.smul (h : K.Dim n) (c : ℝ≥0) : (c • K).Dim n := fun t w l => (h t w l).imp fun _ k => ⟨k.1.smul c, k.2⟩
theorem Dim.tw (h : K.Dim n) (j t) : (K.tw j t).Dim n := h.tensor _
theorem Dim.cut (h : K.Dim n) (s : Sec 𝔅 w N) : (K.cut s).Dim n := (h.tensor _).smul _
theorem Dim.exists (h : K.Dim n) (p : 0 ≤ w) : ∃ s : Sec 𝔅 w 1, Nil s n K := (h w 0 fun _ => ⟨le_rfl, p⟩).imp fun _ k => k.1

theorem Nil.newton {s : Sec 𝔅 1 1} (h : Nil s n K) (p : 0 ≤ m) (b : ∀ j : ℤ, j.natAbs ≤ n → ∀ k < n, (K.tw j k).h F ≤ m) {k R : ℕ} (l : k ≤ R) :
    (K.tw 0 k).h F ≤ (2 * R + 1) ^ n * m := by
  induction n generalizing K m k with
  | zero => exact (h.tw 0 k F).trans (by simpa)
  | succ n i =>
    have a {k} := @i (2 * m) (K.cut s) h (by positivity) (fun j u k v => by
      have := ((K.tri_cut s).trd.tw j k).ρ_le (𝟙 F)
      have x := b (1 + j) (by omega) k (by omega)
      have y := b j (by omega) (1 + k) (by omega)
      simp at this y; linarith) k
    have : (K.tw 0 k).h F ≤ m + k * ((2 * R + 1) ^ n * (2 * m)) := by
      induction k with
      | zero => simpa using b 0 (by simp) 0 (by simp)
      | succ k r =>
        have := ((K.tw 0 k).tri_cut s).snd.ρ_le (𝟙 F)
        simp at this; push_cast; linarith [r (by omega), @a k (by omega)]
    grw [this, l, pow_succ]
    linarith [le_mul_of_one_le_left p (one_le_pow₀ (n := n) (a := (2 * R + 1 : ℝ)) (by simp))]

theorem Mid.rank_mul (h : Mid K₁ K₂ K₃) (s : Sec 𝔅 w 1) (e : w + w = w') (o : 1 * 1 = N) :
    K₂.rank (𝟙 F) (s.mul s e o) ≤ K₃.rank (𝟙 F) s + (K₁.tw 0 w).rank (𝟙 F) s := s.cancel <| s.cancel <| by
  have := h (𝟙 F ⊡ s.x ⊡ 𝟙 s.A) (𝟙 F ⊡ 𝟙 s.B ⊡ s.x)
  simp [-tensor_id, ρ_source, ρ_sec, rank_tensor, tensor_target] at this
  simpa [Theory.rank_mul, mul_div_cancel₀, mul_add] using this

theorem Nil.ghost {s : Sec 𝔅 w 1} (h : Nil s n K) (p : 0 ≤ m)
    (b : ∀ j : ℤ, j.natAbs ≤ n → ∀ k : ℕ, k + 2 ≤ 2 ^ n → (K.tw j (k * w)).rank (𝟙 F) s ≤ m) : K.h F ≤ 3 ^ n * m := by
  induction n generalizing K m w with
  | zero => exact (h F).trans (by simpa)
  | succ n i =>
    have a := i (m := 2 * m) ((Cuts.refl.mul rfl (one_mul 1)).nil ((Cuts.refl h).tw (-1) 0)) (by positivity) fun j u k v => by
      have x := b j (by omega) (2 * k) (by omega)
      have y := b (j - 1) (by omega) (2 * k + 2) (by omega)
      grw [(((K.tri_cut s).trd.tw (-1) 0).tw j _).rank_mul, two_mul]
      refine add_le_add (le_of_eq_of_le ?_ x) (le_of_eq_of_le ?_ y) <;> simp <;> congr 2 <;> ring
    have x := b 0 (by simp) 0 (by grind [Nat.two_pow_pos])
    rw [← tw_cut, h_cut] at a
    simp [nullity] at a x
    rw [pow_succ]
    linarith [le_mul_of_one_le_left p (one_le_pow₀ (n := n) (a := (3 : ℝ)) (by simp)), (K.tw (-1) 0).corank_nonneg (𝟙 F) s]

def spread (n R : ℕ) : ℝ≥0 := 3 ^ n * (2 * (R + 2 ^ n * (2 * R) : ℕ) + 1) ^ n

theorem Dim.twist_le (h : K.Dim n) (p : 0 ≤ m) (b : ∀ j : ℤ, j.natAbs ≤ 2 * n → ∀ k < n, (K.tw j k).h F ≤ m) {R : ℕ} {w : σ → ℝ} (l : ∀ a, |w a| ≤ R) :
    (K.twist 0 w).h F ≤ spread n R * m := by
  obtain ⟨s, a, t⟩ := h (2 * R) (fun a => R - w a) fun a => by have := abs_le.1 (l a); constructor <;> linarith
  obtain ⟨o, c⟩ := h.exists zero_le_one
  refine (Nil.ghost (a.tensor _) (m := (2 * (R + 2 ^ n * (2 * R) : ℕ) + 1) ^ n * m) (by positivity) fun j u k v => (t ..).trans ?_).trans_eq
    (by simp [spread, mul_assoc])
  convert (c.tw j 0).newton (F := F) p (fun i x k y => by simpa using b (j + i) (by omega) k y) (k := R + k * (2 * R)) (R := R + 2 ^ n * (2 * R))
    (by gcongr; omega) using 2
  change ((K.twist 0 w).tw ..).twist .. = _
  simp only [Theory.tw, twist_twist, zero_add]; congr 1; ext; simp; ring

def Small (K : Theory 𝔅) (F : Cx 𝔅) (c : ℕ) (m : ℝ) : Prop := ∀ j : ℤ, j.natAbs ≤ c → ∀ t : ℝ, |t| ≤ c → (K.tw j t).h F ≤ m

theorem Small.h (h : K.Small F c m) : K.h F ≤ m := by simpa using h 0 (by simp) 0
theorem Small.nonneg (h : K.Small F c m) : 0 ≤ m := (K.nonneg _).trans h.h

theorem Small.tw (h : K.Small F c m) (j : ℤ) {t : ℝ} (e : ℕ) (v : |t| ≤ e) {k} (l : k + e ≤ c := by omega) (u : j.natAbs ≤ e := by omega) :
    (K.tw j t).Small F k m := fun i a r b => by
  rw [tw_tw]; exact h _ (by omega) _ (by grw [abs_add_le, v, b, ← l]; simp [add_comm])

theorem Small.mono (h : K.Small F c m) {k} (l : k ≤ c := by omega) : K.Small F k m := by simpa using h.tw 0 (t := 0) 0 (by simp) (k := k)

theorem Dim.small (h : K.Dim n) (p : 0 ≤ m) (b : ∀ j : ℤ, j.natAbs ≤ c + 2 * n → ∀ k < n, (K.tw j k).h F ≤ m) : K.Small F c (spread n c * m) :=
  fun j u t v => by
    have : ((K.tw j 0).tw 0 t).h F ≤ _ := (h.tw j 0).twist_le p (fun i x k y => by simpa using b (j + i) (by omega) k y) fun _ => v
    simpa

theorem Dim.exists_small (h : K.Dim n) (F : Cx 𝔅) (c : ℕ) : ∃ m, K.Small F c m := by
  obtain ⟨m, b⟩ := (((finite_Icc (-(c + 2 * n) : ℤ) (c + 2 * n)).prod (finite_Iio n)).image fun p => (K.tw p.1 p.2).h F).bddAbove
  exact ⟨_, h.small (abs_nonneg m) fun j u k v => (b ⟨(j, k), ⟨by constructor <;> dsimp <;> omega, v⟩, rfl⟩).trans (le_abs_self m)⟩

theorem Nil.markov_aux {K : Theory 𝔅} {m : ℝ} {s : Sec 𝔅 w 1} {p : ℕ} (o : p * w = 1) (k : ℕ) {e l : ℕ} (h : Nil s (e + l) K) (u : 3 * e + l ≤ k) (b : K.Small F (2 * k) m) :
    p ^ l * ((fun K => Theory.cut K s)^[l] K).h F ≤ 3 ^ k * m := by
  induction k using Nat.strong_induction_on generalizing K m e l with | _ k ih
  have z := b.nonneg
  obtain _ | e := e
  · have : ∀ l K, Nil s l K → ((fun K => Theory.cut K s)^[l] K).h F ≤ 0 := Nat.rec (fun _ h => h F) fun _ i _ h => i _ h
    grw [this l K (by simpa using h), mul_zero]; positivity
  obtain _ | l := l
  · simpa using b.h.trans (le_mul_of_one_le_left z (one_le_pow₀ (by simp)))
  obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have q : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at o))
  have v : 0 < w := by nlinarith
  have T (j t l K) : (fun K => Theory.cut K s)^[l] (Theory.tw K j t) = ((fun K => Theory.cut K s)^[l] K).tw j t :=
    Function.Commute.iterate_left (g := (Theory.tw · j t)) (fun K => K.tw_cut s j t) l K
  have S (K) : (fun K => Theory.cut K s)^[l] (Theory.cut K (s.pow p)) = ((fun K => Theory.cut K s)^[l] K).cut (s.pow p) :=
    Function.Commute.iterate_left (g := (Theory.cut · (s.pow p))) (fun K => K.cut_comm ..) l K
  have x := @ih k (by omega) _ (2 * m) (e + 1) l (Cuts.pow p (h.tw 0 (w - 1))) (by omega) fun j a t c => by
    have b := ((b.tw 0 (t := w - 1) 1 (by rw [abs_le]; constructor <;> push_cast <;> nlinarith) (k := 2 * k + 1)).tw j _ c (k := 1))
    have := (((K.tw 0 (w - 1)).tw j t).tri_cut (s.pow p)).trd.ρ_le (𝟙 F)
    rw [← tw_cut]; simp only [smul_tw, Theory.h, smul_ρ, one_pow, NNReal.coe_one] at this
    linarith [b 1 le_rfl 0 (by simp), b 0 (by simp) (p * w) (by simp [o])]
  have y := ((fun K => Theory.cut K s)^[l] (K.tw 0 (w - 1))).remainder_pow (𝟙 F) s le_rfl (m := 3 ^ k * m / p ^ (l + 2)) (by positivity) p fun i c => by
    have c : (i + 1 : ℝ) ≤ p := mod_cast c
    have := ih k (by omega) (e := e) (l := l + 2) (by convert h.tw 0 (w - 1 + i * w) using 1; omega) (by omega)
      (b.tw 0 (t := w - 1 + i * w) 1 (by rw [abs_le]; constructor <;> push_cast <;> nlinarith [i.cast_nonneg (α := ℝ)]))
    rw [le_div_iff₀' (by positivity)]; simpa only [T, Function.iterate_succ_apply', tw_cut, tw_tw, add_zero] using this
  rw [S] at x
  generalize (Theory.cut _ (s.pow p)) = L at x y
  simp [T, o] at y
  rw [pow_succ, mul_assoc, Function.iterate_succ_apply', Theory.h]; rw [Theory.h] at x; grw [y, mul_add, x]; apply le_of_eq; field_simp; ring

def reach (n : ℕ) : ℕ := 2 * (3 * n + 1)
def cost (n : ℕ) : ℝ≥0 := 3 ^ (3 * n + 1)

theorem Nil.markov {s : Sec 𝔅 w 1} {p : ℕ} (h : Nil s n K) (o : p * w = 1) (b : K.Small F (reach n) m) : (K.cut s).h F ≤ w * (cost n * m) := by
  have v : 0 < w := pos_of_mul_pos_right (o ▸ one_pos) p.cast_nonneg
  have : p * (K.cut s).h F ≤ cost n * m := by simpa [cost] using Nil.markov_aux o _ (e := n) (l := 1) (h.cut s) le_rfl b
  grw [← this, ← mul_assoc, mul_comm w, o, one_mul]

end Theory
end SteinbergForms.Round

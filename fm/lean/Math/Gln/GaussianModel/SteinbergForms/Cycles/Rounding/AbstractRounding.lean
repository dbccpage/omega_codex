import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.SheafCohomology

noncomputable section

namespace SteinbergForms.Round.Theory
open CategoryTheory Cx

variable {σ : Type} {𝔅 : Bundles σ} {E : Cx 𝔅} {H K : Theory 𝔅} {m ε : ℝ} {n : ℕ}

theorem Extends.twist_le (e : K.Extends H n) {T : ℝ} (born : E.Born T) (z : 0 ≤ m) {b : ℤ}
    (h : ∀ j : ℤ, j.natAbs ≤ 2 * n → ∀ k < n, (K.tw (b + j) (T + k)).h E ≤ m) {R : ℝ} {w : σ → ℝ} (l : ∀ s, T ≤ w s) (u : ∀ s, w s ≤ R) :
    (H.twist b w).h E ≤ spread n ⌈R - T⌉₊ * m := by
  rw [Theory.h, ← e.twist _ born born b l]
  convert (e.dim.tw b T).twist_le (F := E) z (by simpa using h) (R := ⌈R - T⌉₊) (w := fun s => w s - T) fun s => by
    grw [abs_of_nonneg (sub_nonneg.2 (l s)), u s, ← Nat.le_ceil] using 2
  simp [tw, Pi.add_def]

def loss (n l : ℕ) : ℕ := (l + 10 * n + 3) * n
def window (n l : ℕ) : ℕ := n * (reach n + 3) + (n + loss n l)
def price (n l : ℕ) : NNReal := (∑ k ∈ .range (n + 1), lagrange n k) * ((cost n + n) ^ n * spread n (window n l))

theorem Extends.round [𝔅.Perfect] (e : K.Extends H n) (c : K.Cells) (born : E.Born 0) (z : 0 ≤ m) (b : ℤ) (l : ℕ)
    (h : ∀ j, (j - b).natAbs ≤ window n l + l + 8 * n + 1 → ∀ k < n, (H.tw j k).h E ≤ m) (R R' : ℝ) (y : 0 < ε) :
    ∃ p : Part E, p.X.Born (loss n l) ∧ (∀ i, p.X.deg i ≤ b + (6 * n + 1)) ∧ ∀ j ≥ b - l, ∀ w : σ → ℝ, (∀ s, loss n l ≤ w s) →
      ((∀ s, w s ≤ R) → (H.twist j w).h p.X ≤ spread n ⌈R - loss n l⌉₊ * price n l * m + ε) ∧ (j ≤ b → (∀ s, w s ≤ R') → (H.twist j w).h (cone p.b) ≤ ε) := by
  have d := e.dim
  obtain ⟨δ, y, small⟩ := exists_pos_mul_lt y (2 * spread n ⌈R - loss n l⌉₊ + 6 * spread n ⌈R' - loss n l⌉₊ : ℝ)
  let τ : ℝ := (n + loss n l : ℕ)
  obtain ⟨θ, x, second⟩ := c.finite d (b + (6 * n + 1)) τ (l + 10 * n + 1) n y
  obtain ⟨κ, o, first⟩ := c.finite d (b + (6 * n + 1)) τ (l + 10 * n + 1) (n + loss n l) (lt_min x y)
  have d' := d.tw (b + (4 * n + 1)) τ
  have := d.tame
  have s := c.spanned.tw (b + (4 * n + 1)) τ
  set S := (K.tw (b + (4 * n + 1)) τ).lower n E
  have size j (k : ℕ) {m} (h : (K.tw j τ).Small E (n * (reach n + 3)) m) : (system S).Bound (K.tw j (τ - k)) (lagrange n k * ((cost n + n) ^ n * m)) := by
    simpa [← sub_eq_add_neg] using lower_le (j := j - (b + (4 * n + 1))) (E := E) (m := m) d' s k (by rwa [tw_tw, add_sub_cancel, add_zero])
  obtain ⟨p, hp, -⟩ := first S ⟨_, (Closed.core (T := .univ) ⟨trivial, fun _ _ => trivial⟩).zero⟩ (fun j k => ⟨_, size j k ((d.tw j τ).exists_small E _).choose_spec⟩)
    fun j u k _ => .mono (by simpa [← sub_eq_add_neg] using lower_vanishes (j := j - (b + (4 * n + 1))) (E := E) d' k (by omega)) o.le
  obtain ⟨q, born', hq⟩ := e.exists_born p born
  have top j (u : b + (6 * n + 1) < j) k (v : k ≤ n + loss n l) : (K.tw j (τ - k)).h q.X ≤ 0 + min θ δ := (hq ..).1.trans <| (hp j (by omega) k v 0).1 <| by
    simpa [← sub_eq_add_neg] using lower_vanishes (j := j - (b + (4 * n + 1))) (E := E) d' k (by omega)
  have one {K : Theory 𝔅} {m} (h : K.h q.X ≤ m) : (system {q}).Bound K m := .of_le (by rintro ⟨_, rfl⟩; exact h)
  obtain ⟨r, hr, new⟩ := second {q} (by simp) (fun _ _ => ⟨_, one le_rfl⟩) fun j u k v => one ((top j u k v).trans (by simp))
  obtain ⟨B, D⟩ := new (by rintro _ rfl; exact born'.mono (sub_self τ).ge)
  replace B : r.X.Born (loss n l) := B.mono (by simp [τ])
  have time k (u : k < n) : loss n l + k = τ - (n - k : ℕ) := by simp [τ, u.le]
  refine ⟨r, B, D, fun j u w v => ⟨fun t => ?_, fun a t => ?_⟩⟩
  · refine (e.twist_le (m := price n l * m + δ + δ) B (by positivity) (fun i a k g => ?_) v t).trans
      (by linarith [show 0 ≤ spread n ⌈R' - loss n l⌉₊ * δ by positivity])
    rw [time k g]; refine (hr _ (by omega) _ (by omega) _).1 (one ?_)
    obtain f | f := lt_or_ge (b + (6 * n + 1)) (j + i)
    · exact (top _ f _ (by omega)).trans (add_le_add (by positivity) inf_le_right)
    have := ((d.tw (j + i) 0).small (F := E) (c := window n l) z fun r x k y => by
      rw [tw_tw, zero_add]; exact (e.twist (𝟙 E) born born (j + i + r) fun _ => k.cast_nonneg).trans_le (h _ (by omega) k y)).tw 0 (t := τ) (n + loss n l)
        (Nat.abs_cast _).le le_rfl
    grw [(hq ..).1, (hp _ (by omega) _ (by omega) _).1 (size _ (n - k) (by simpa using this)), min_le_right,
      Finset.single_le_sum (f := lagrange n) (s := .range (n + 1)) (by simp) (by simp)]
    simp [price, mul_assoc]
  · refine (e.twist_le (E := cone r.b) (m := 2 * (2 * (0 + δ) + δ)) (Sum.rec (born.mono (by simp)) B) (by positivity) (fun i a k g => ?_) v t).trans
      (by linarith [show 0 ≤ spread n ⌈R - loss n l⌉₊ * δ by positivity])
    rw [time k g]; refine (hr _ (by omega) _ (by omega) _).2 (.of_le ?_)
    rintro ⟨_, rfl⟩
    grw [(hq ..).2, (hp _ (by omega) _ (by omega) 0).2, min_le_right]
    simpa [← sub_eq_add_neg] using upper_vanishes (j := j + i - (b + (4 * n + 1))) (E := E) d' s (n - k) (by omega)

end SteinbergForms.Round.Theory

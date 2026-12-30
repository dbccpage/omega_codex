import Gln.Reciprocity.FontaineMazur.FineMarks.PureTraceLattice
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.SmallNumbers

noncomputable section

open Real Filter FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped BigOperators

namespace FontaineMazurTheory.Fine

namespace Scale

variable {I J : Type*} (S : Scale I) (V : I → Type) [∀ i, Fintype (V i)]

def average : Scale (Σ i, V i) :=
  S.mean (fun i _ => (Fintype.card (V i) : ℝ)⁻¹) (fun _ _ => by positivity) fun _ => by simp [mul_inv_le_one]

variable {S V} {F : (Σ i, V i) → ℝ} {f : I → ℝ}

@[simp] theorem average_size (j) : (S.average V).size j = S.size j.1 := rfl

private theorem expect_eq {α : Type} [Fintype α] (g : α → ℝ) : 𝔼 v, g v = ∑ v, (Fintype.card α : ℝ)⁻¹ * g v := by
  rw [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, div_eq_inv_mul]

theorem average_small : (S.average V).Small F ↔ S.Small fun i => 𝔼 v, max (F ⟨i, v⟩) 0 := by
  simp only [expect_eq]; rfl

theorem Small.average (h : S.Small f) : (S.average V).Small fun j => f j.1 := h.mean

theorem Small.expect (h : (S.average V).Small F) : S.Small fun i => 𝔼 v, F ⟨i, v⟩ :=
  h.sum_mul.mono fun _ => (expect_eq _).le

theorem Small.average_of_expect (h : S.Small fun i => 𝔼 v, F ⟨i, v⟩)
    (low : (S.average V).Small fun j => -F j) : (S.average V).Small F :=
  Small.mean_of_sum (h.mono fun _ => (expect_eq _).ge) low

def Pulls (S : Scale I) (S' : Scale J) (p : J → I) : Prop := ∀ {f}, S.Small f → S'.Small fun j => f (p j)

theorem Pulls.average {S' : Scale J} {p : J → I} (h : S.Pulls S' p) :
    (S.average V).Pulls (S'.average fun j => V (p j)) fun j => ⟨p j.1, j.2⟩ :=
  fun small => average_small.2 (h (average_small.1 small))

theorem pulls_power {l : Filter I} {l' : Filter J} {t : I → ℝ} {t' : J → ℝ} {h h'} {p : J → I}
    (lim : Tendsto p l' l) (le : ∀ j, t (p j) ≤ 2 * t' j) : (power l t h).Pulls (power l' t' h') p := by
  rintro f ⟨a, C, a0, a1, C0, bound⟩
  refine small_power a1 (C := C * 2 ^ a) ((lim.eventually bound).mono fun j k => k.trans ?_)
  rw [mul_assoc, ← mul_rpow zero_le_two (zero_le_one.trans (h' j))]
  gcongr
  exacts [zero_le_one.trans (h _), le j]

end Scale

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {T : Member B W}

theorem Member.Sees.mono {S : W.Stage} {X X' : ℝ} (h : T.Sees S X') (le : X ≤ X') : T.Sees S X :=
  ⟨h.coarse, fun n k => h.kernel n (k.trans le), fun n k => h.χ n (k.trans le)⟩

namespace HalfLevelBoxReading

variable (T) in
structure Case where
  S : W.Stage
  (k n q : ℕ)
  (X δ : ℝ)
  k_pos : 1 ≤ k
  k_le_n : k ≤ n
  n_le : n ≤ log X ^ 3
  prime : q.Prime
  good : q ∉ W.bad
  one_le : 1 ≤ X
  large : ∀ p ∈ W.bad, p < X
  sees : T.Sees S X

namespace Case

variable (c : Case T) {p : ℕ}

theorem pos : 0 < c.X := one_pos.trans_le c.one_le

theorem one_le_k : (1 : ℝ) ≤ c.k := mod_cast c.k_pos

theorem k_le : c.k ≤ log c.X ^ 3 := (Nat.cast_le.2 c.k_le_n).trans c.n_le

theorem isFrob (h : p ∈ window 1 c.X) (v : c.S.Place p) : W.IsFrob p (c.S.frob v) :=
  c.S.isFrob (mem_window.1 h).1 (fun bad => (c.large p bad).not_ge (mem_window.1 h).2.1) v

variable (T)

def filter : Filter (Case T) where
  sets := {s | ∀ q : ℕ, q.Prime → q ∉ W.bad → ∀ θ : ℝ, 0 < θ →
    ∀ᶠ X in atTop, ∀ c : Case T, c.q = q → c.X = X → θ * c.X ≤ c.δ → c ∈ s}
  univ_sets := by simp
  sets_of_superset h le q a b θ pos := (h q a b θ pos).mono fun _ k c e f g => le (k c e f g)
  inter_sets h h' q a b θ pos :=
    ((h q a b θ pos).and (h' q a b θ pos)).mono fun _ k c e f g => ⟨k.1 c e f g, k.2 c e f g⟩

def scale : Scale (Case T) := .power (filter T) (fun c => c.k) one_le_k

abbrev places := (scale T).average fun c => c.S.Place c.q

variable {T} {Q : Case T → Prop} {f : Case T → ℝ}

@[simp] theorem scale_size : (scale T).size c = c.k := rfl

theorem eventually_iff : (∀ᶠ c in filter T, Q c) ↔ ∀ q : ℕ, q.Prime → q ∉ W.bad → ∀ θ : ℝ, 0 < θ →
    ∀ᶠ X in atTop, ∀ c : Case T, c.q = q → c.X = X → θ * c.X ≤ c.δ → Q c := .rfl

theorem eventually_of_atTop {Q : ℝ → Prop} (h : ∀ᶠ X in atTop, Q X) : ∀ᶠ c in filter T, Q c.X :=
  eventually_iff.2 fun _ _ _ _ _ => h.mono fun _ k _ _ e _ => e ▸ k

theorem eventually_pow_le (a : ℝ) (m : ℕ) :
    ∀ᶠ c in filter T, (a * c.q * log c.X) ^ m ≤ c.X ∧ (a * c.q * log c.X) ^ m ≤ c.δ := by
  refine eventually_iff.2 fun q _ _ θ pos => ?_
  have h := (isLittleO_pow_log_id_atTop (n := m)).const_mul_left ((a * q) ^ m)
  filter_upwards [h.bound one_pos, h.bound pos]
  rintro _ h₁ h₂ c rfl rfl le
  simp only [id, ← mul_pow, Real.norm_eq_abs, abs_of_pos c.pos, one_mul] at h₁ h₂
  exact ⟨(le_abs_self _).trans h₁, (le_abs_self _).trans (h₂.trans le)⟩

theorem small_of_eventually {g : Case T → ℝ} (h : (scale T).Small g) (le : ∀ᶠ c in filter T, f c ≤ g c) :
    (scale T).Small f :=
  let ⟨_, _, _, a1, _, k⟩ := h
  Scale.small_power a1 ((le.and k).mono fun _ h => h.1.trans h.2)

end Case

end HalfLevelBoxReading

end FontaineMazurTheory.Fine

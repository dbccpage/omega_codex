import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.MeanRank

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Spectrum
open Set Filter Topology GaussianFoundations.Flag

variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {G : α → α → ℝ} {G' : β → β → ℝ} {d v : α → ℝ} {X Y Z : α} {η f : ℝ}

def Stable (v : α → ℝ) (η : ℝ) (X Y : α) : Prop := X ≤ Y ∧ 0 < η ∧ ∀ Z ∈ Icc X Y, v X ≤ v Z + η ∧ v Y ≤ v Z + η

theorem sum_odd_mul {x : ℕ → ℝ} {M c : ℝ} (c0 : 0 ≤ c) (h : ∀ k, x k ∈ Icc 0 M) (m : ℕ) :
    2 * c * ∑ k ∈ .range m, x k - M * c ^ 2 ≤ ∑ k ∈ .range m, (2 * k + 1) * x k := by
  have M0 := (h 0).1.trans (h 0).2
  refine le_trans (le_add_of_nonneg_right (b := M * max (c - m) 0 ^ 2) (by positivity)) ?_
  induction m with
  | zero => simp [c0]
  | succ m ih =>
    obtain ⟨a, b⟩ := h m
    simp only [Finset.sum_range_succ, Nat.cast_succ]
    suffices (2 * (c - m) - 1) * x m + M * max (c - (m + 1)) 0 ^ 2 ≤ M * max (c - m) 0 ^ 2 by linarith
    obtain l | l := le_total (c - (m + 1)) 0
    · rw [max_eq_right l]; nlinarith [le_max_left (c - m) 0, mul_nonneg a (sq_nonneg (max (c - m) 0 - 1)), sq_nonneg (max (c - m) 0)]
    · rw [max_eq_left l, max_eq_left (by linarith)]; nlinarith

theorem exists_correlated {I : Type*} {l : Filter I} [l.NeBot] (C : I → α) (y : α → ℝ) {p : ℝ} (m : Modular v) (s : Stable v η X Y)
    (lt : X < Y) (f0 : 0 < f) (super : ∀ A B, y A + y B ≤ y (A ⊔ B) + y (A ⊓ B)) (inc : ∀ A B, A ≤ B → y B - y A ∈ Icc 0 (rk B - rk A))
    (h : ∀ᶠ i in l, C i ∈ Icc X Y ∧ rk (C i) - rk X = p * (rk Y - rk X) ∧ v (C i) ≤ v X + 2 * η ∧
      p * (y Y - y X) + f * (rk Y - rk X) ≤ y (C i) - y X) :
    ∃ Z ∈ Icc X Y, v Z ≤ v X + (2 + 12 / f ^ 2) * η ∧ ∃ᶠ i in l, p * (rk Z - rk X) + f ^ 2 / 4 * (rk Y - rk X) ≤ rk (Z ⊓ C i) - rk X := by
  by_contra! n
  obtain ⟨le, η0, s⟩ := s
  have w0 := sub_pos.2 (rk_strictMono lt)
  obtain ⟨w, hw⟩ : ∃ w, rk Y - rk X = w := ⟨_, rfl⟩
  rw [hw] at h n w0
  obtain ⟨p0, p1⟩ : 0 ≤ p ∧ p ≤ 1 := by
    obtain ⟨i, c, r, -⟩ := h.exists; constructor <;> nlinarith [rk_mono c.1, rk_mono c.2]
  obtain ⟨K, K0, hK⟩ : ∃ K > 0, K * η = f ^ 2 * w / 12 := ⟨f ^ 2 * w / 12 / η, by positivity, by field⟩
  replace n (Z) (z : Z ∈ Icc X Y) : ∀ᶠ i in l, rk (Z ⊓ C i) - rk X ≤ p * (rk Z - rk X) + K * (v Z - v X) + f ^ 2 * w / 3 := by
    obtain c | c := le_total (v Z) (v X + (2 + 12 / f ^ 2) * η)
    · exact (n Z z c).mono fun i k => by linear_combination k.le + K * (s Z z).1 + hK
    refine .of_forall fun i => ?_
    have : K * (12 / f ^ 2 * η) = w := by field_simp; linarith
    nlinarith [rk_mono (inf_le_of_left_le z.2 : Z ⊓ C i ≤ Y), rk_mono z.1, mul_pos K0 η0]
  have key (j : ℕ) : ∃ Z : ℕ → α, Antitone Z ∧ (∀ k, Z k ∈ Icc X Y) ∧ Z j = X ∧ ∑ k ∈ .range j, (rk (Z k) - rk X) = j * (p * w) ∧
      ∑ k ∈ .range j, (v (Z k) - v X) ≤ j * (2 * η) ∧ j * (p * (y Y - y X) + f * w) ≤ ∑ k ∈ .range j, (y (Z k) - y X) ∧
      ∑ k ∈ .range j, (2 * k + 1) * (rk (Z k) - rk X) ≤ j * w + j * (j - 1) * (p ^ 2 + f ^ 2 / 2) * w := by
    induction j with
    | zero => exact ⟨fun _ => X, antitone_const, by simp [le]⟩
    | succ j ih =>
    obtain ⟨Z, a, z, e, h₁, h₂, h₃, h₄⟩ := ih
    obtain ⟨i, ⟨c, c₁, c₂, c₃⟩, g⟩ := (h.and ((Finset.range j).eventually_all.2 fun k _ => n _ (z k))).exists
    replace g := Finset.sum_le_sum g
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h₁, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at g
    let D : ℕ → α := fun | 0 => C i | k + 1 => Z k ⊓ C i
    have hD k : Z k ⊓ D k = D (k + 1) := by cases k with | zero => rfl | succ k => simp [D, ← inf_assoc, a k.le_succ]
    have dD k : D k ≤ Y := by cases k; exacts [c.2, inf_le_of_right_le c.2]
    have last : D (j + 1) = X := by simp [D, e, c.1]
    have tele (u : α → ℝ) (hu : ∀ A B, u A + u B ≤ u (A ⊔ B) + u (A ⊓ B)) :
        ∑ k ∈ .range j, (u (Z k) - u X) + (u (C i) - u X) ≤ ∑ k ∈ .range (j + 1), (u (Z k ⊔ D k) - u X) := by
      refine le_trans ?_ (Finset.sum_le_sum fun k _ => show u (Z k) - u X + (u (D k) - u (D (k + 1))) ≤ _ by linarith [hD k ▸ hu (Z k) (D k)])
      rw [Finset.sum_add_distrib, Finset.sum_range_sub' (u <| D ·), Finset.sum_range_succ, e, last, sub_self, add_zero]
    have tele' (u : α → ℝ) (hu : Modular u) := (tele u fun A B => (hu A B).ge).antisymm (by
      have := tele (-u ·) fun A B => by linarith [hu A B]
      simp only [← neg_sub', Finset.sum_neg_distrib] at this; linarith)
    have sq : ∑ k ∈ .range (j + 1), (2 * k + 1) * (rk (Z k ⊔ D k) - rk X) = ∑ k ∈ .range (j + 1), ((2 * k + 1) * (rk (Z k) - rk X) +
        2 * (rk (Z k ⊓ C i) - rk X) + ((2 * k + 1) * (rk (D k) - rk X) - (2 * (k + 1 : ℕ) + 1) * (rk (D (k + 1)) - rk X))) :=
      Finset.sum_congr rfl fun k _ => by have := hD k ▸ rk_sup_add_inf (Z k) (D k); push_cast; rw [show Z k ⊓ C i = D (k + 1) from rfl]; linear_combination (2 * k + 1) * this
    refine ⟨fun k => Z k ⊔ D k, a.sup (antitone_nat_of_succ_le fun k => hD k ▸ inf_le_right), fun k => ⟨le_sup_of_le_left (z k).1, sup_le (z k).2 (dD k)⟩,
      by simpa [last, e] using a j.le_succ, ?_, ?_, ?_, ?_⟩
    · push_cast; linarith [tele' rk rk_sup_add_inf]
    · push_cast; linarith [tele' v m]
    · push_cast; linarith [tele y super]
    rw [sq, Finset.sum_add_distrib, Finset.sum_range_sub' (fun k : ℕ => (2 * k + 1) * (rk (D k) - rk X)), Finset.sum_range_succ, last, e,
      inf_eq_left.2 c.1, Finset.sum_add_distrib, ← Finset.mul_sum, show D 0 = C i from rfl]
    push_cast; linear_combination h₄ + 2 * g + c₁ + 2 * K * h₂ + 4 * j * hK + w * p1
  obtain ⟨j, big⟩ := exists_nat_gt (2 / f ^ 2)
  have j0 : (0 : ℝ) < j := big.trans' (by positivity)
  obtain ⟨Z, -, z, -, h₁, -, h₃, h₄⟩ := key j
  have a := sum_odd_mul (c := j * (p + f)) (by positivity) (fun k => inc _ _ (z k).1 |>.imp_right fun _ =>
    show _ ≤ y Y - y X by linarith [(inc _ _ (z k).2).1]) j
  have b := sum_odd_mul (c := j * p) (x := fun k => rk (Z k) - rk X - (y (Z k) - y X)) (M := w - (y Y - y X)) (by positivity)
    (fun k => by constructor <;> linarith [(inc _ _ (z k).2).2, (inc _ _ (z k).1).2]) j
  simp only [mul_sub _ (rk (Z _) - rk X), Finset.sum_sub_distrib (f := fun k => rk (Z k) - rk X), h₁,
    Finset.sum_sub_distrib (f := fun k : ℕ => (2 * k + 1) * (rk (Z k) - rk X))] at b
  rw [div_lt_iff₀ (by positivity)] at big
  have : 0 ≤ j * (p ^ 2 + f ^ 2 / 2) * w := by positivity
  refine lt_irrefl (0 : ℝ) ?_
  linear_combination a + b + h₄ + 2 * j * f * h₃ + (j * f) ^ 2 * ((inc _ _ le).2 + hw) + j * w / 2 * big + this

variable (G G') in
def Transfer (σ : α → β) (v : α → ℝ) : Prop := ∀ {f η ℓ : ℝ} {X Y A B}, 0 < f → Stable v η X Y → X < Y → G X Y = ℓ * (rk Y - rk X) →
  σ X ≤ A → A ≤ B → B ≤ σ Y → G' A B + 2 * f * (rk Y - rk X) ≤ ℓ * (rk B - rk A) → ∃ Z ∈ Icc X Y, v Z ≤ v X + (2 + 12 / f ^ 2) * η ∧
    (G X Z + f ^ 2 / 4 * (rk Y - rk X) ≤ ℓ * (rk Z - rk X) ∨ G Z Y + f ^ 2 / 4 * (rk Y - rk X) ≤ ℓ * (rk Y - rk Z))

theorem regular (c : Cuts G) (c' : Cuts G') (σ : Flag.Map α β) (e : σ.IsEmb) (f0 : 0 < f) {A B : β} (l : A ≤ B) :
    ∃ K ≥ 0, ∀ {v r η X Y}, r ≤ 2 → Transfer G G' σ v → (∀ X Y, X ≤ Y → r * (rk Y - rk X) - G X Y ≤ |v Y - v X|) → Stable v η X Y →
      let b Z := r * (rk (B ⊓ σ Z) - rk (A ⊓ σ Z)) - G' (A ⊓ σ Z) (B ⊓ σ Z)
      b Y - b X ≤ 3 * f * (rk Y - rk X) + K * η := by
  obtain ⟨n, big⟩ := exists_nat_gt (2 / (f * (f ^ 2 / 4) ^ 2))
  rw [div_lt_iff₀ (by positivity)] at big
  have K1 (n : ℕ) : 1 ≤ (2 * (3 + 12 / f ^ 2)) ^ n := one_le_pow₀ (by linarith [show 0 < 12 / f ^ 2 by positivity])
  refine ⟨(2 * (3 + 12 / f ^ 2)) ^ n, by positivity, fun {v r η X Y} r2 T g s => ?_⟩
  intro b
  have ratio {X Y} (k : X ≤ Y) : ∃ ℓ ∈ Icc (0 : ℝ) 1, G X Y = ℓ * (rk Y - rk X) := by
    have w := sub_nonneg.2 (rk_mono k)
    exact ⟨_, ⟨div_nonneg (c.nonneg k) w, div_le_one_of_le₀ (c.le k) w⟩, (div_mul_cancel_of_imp fun z => (z ▸ c.le k).antisymm (c.nonneg k)).symm⟩
  suffices key : ∀ (n : ℕ) {η X Y}, Stable v η X Y → ∀ ℓ ∈ Icc (0 : ℝ) 1, G X Y = ℓ * (rk Y - rk X) → ∀ a ≥ 2 * f, 2 ≤ a + n * (f * (f ^ 2 / 4) ^ 2) →
      b Y - b X ≤ (a + f * (1 - (1 - ℓ) ^ 2)) * (rk Y - rk X) + (2 * (3 + 12 / f ^ 2)) ^ n * η by
    obtain ⟨ℓ, m, q⟩ := ratio s.1
    refine (key n s ℓ m q _ le_rfl (by linarith)).trans ?_
    have := sub_nonneg.2 (rk_mono s.1); gcongr; nlinarith [sq_nonneg (1 - ℓ)]
  have piece {X Y} (k : X ≤ Y) : ∃ A' B', σ X ≤ A' ∧ A' ≤ B' ∧ B' ≤ σ Y ∧ rk B' - rk A' ≤ rk Y - rk X ∧ b Y - b X ≤ r * (rk B' - rk A') - G' A' B' := by
    have top : B ⊓ σ Y ⊔ σ X ≤ σ Y := sup_le inf_le_right (σ.mono k)
    refine ⟨A ⊓ σ Y ⊔ σ X, _, le_sup_right, by gcongr, top, by rw [← e.rk_eq, ← e.rk_eq]; gcongr; simp, ?_⟩
    have h := c'.split (σ X) (inf_le_inf_right (σ Y) l)
    have h₁ := rk_sup_add_inf (A ⊓ σ Y) (σ X); have h₂ := rk_sup_add_inf (B ⊓ σ Y) (σ X)
    simp only [inf_assoc, inf_eq_right.2 (σ.mono k)] at h h₁ h₂
    linear_combination h + r * h₁ - r * h₂
  intro n
  induction n with
  | zero =>
    intro η X Y s ℓ m _ a _ h
    obtain ⟨A', B', -, k, -, w, p⟩ := piece s.1
    have : 0 ≤ f * (1 - (1 - ℓ) ^ 2) := mul_nonneg f0.le (by nlinarith [m.1, m.2])
    simp at h; nlinarith [c'.nonneg k, s.2.1, rk_mono k]
  | succ n ih =>
  intro η X Y s ℓ m q a ha h
  have η0 := s.2.1
  obtain rfl | lt := s.1.eq_or_lt
  · simp; positivity
  obtain ⟨A', B', k₁, k, k₂, w, p⟩ := piece s.1
  have w0 := sub_pos.2 (rk_strictMono lt)
  obtain hom | bad := le_total (ℓ * (rk B' - rk A')) (G' A' B' + 2 * f * (rk Y - rk X))
  · have p₁ : 0 ≤ f * (1 - (1 - ℓ) ^ 2) := mul_nonneg f0.le (by nlinarith only [m.1, m.2])
    have p₂ := (g X Y s.1).trans (abs_sub_le_iff (c := η) |>.2 ⟨by linarith [(s.2.2 X ⟨le_rfl, s.1⟩).2], by linarith [(s.2.2 Y ⟨s.1, le_rfl⟩).1]⟩)
    have p₃ : (r - ℓ) * (rk B' - rk A') ≤ η := by obtain i | i := le_total r ℓ <;> nlinarith only [i, rk_mono k, η0, p₂, q, w]
    linear_combination p + hom + p₃ + η * K1 (n + 1) + (rk Y - rk X) * (p₁ + ha.le)
  obtain ⟨Z, z, vz, gain⟩ := T f0 s lt q k₁ k k₂ bad
  obtain ⟨ℓ₁, m₁, q₁⟩ := ratio z.1; obtain ⟨ℓ₂, m₂, q₂⟩ := ratio z.2
  have pos : 0 < 12 / f ^ 2 * η := by positivity
  have i₁ := ih (η := (3 + 12 / f ^ 2) * η) ⟨z.1, by positivity, fun W w => by
    obtain ⟨_, _⟩ := s.2.2 W ⟨w.1, w.2.trans z.2⟩; constructor <;> linarith⟩ ℓ₁ m₁ q₁ (a + f * (f ^ 2 / 4) ^ 2)
    (le_add_of_le_of_nonneg ha (by positivity)) (by push_cast at h; linarith)
  have i₂ := ih (η := (3 + 12 / f ^ 2) * η) ⟨z.2, by positivity, fun W w => by
    obtain ⟨_, _⟩ := s.2.2 W ⟨z.1.trans w.1, w.2⟩; constructor <;> linarith⟩ ℓ₂ m₂ q₂ (a + f * (f ^ 2 / 4) ^ 2)
    (le_add_of_le_of_nonneg ha (by positivity)) (by push_cast at h; linarith)
  suffices en : ((1 - ℓ) ^ 2 + (f ^ 2 / 4) ^ 2) * (rk Y - rk X) ≤ (1 - ℓ₁) ^ 2 * (rk Z - rk X) + (1 - ℓ₂) ^ 2 * (rk Y - rk Z) by
    linear_combination i₁ + i₂ + f * en
  have add := c.add z.1 z.2
  have w₁ := sub_nonneg.2 (rk_mono z.1); have w₂ := sub_nonneg.2 (rk_mono z.2); have u := sub_nonneg.2 m.2
  rw [q₁, q₂] at add gain; rw [q] at add
  obtain gain | gain := gain
  · linear_combination 2 * (1 - ℓ) * add + f ^ 2 / 2 * gain + (ℓ - ℓ₁ - f ^ 2 / 4) ^ 2 * w₁ + ((ℓ - ℓ₂) ^ 2 + (f ^ 2 / 4) ^ 2) * w₂
  · linear_combination 2 * (1 - ℓ) * add + f ^ 2 / 2 * gain + (ℓ - ℓ₂ - f ^ 2 / 4) ^ 2 * w₂ + ((ℓ - ℓ₁) ^ 2 + (f ^ 2 / 4) ^ 2) * w₁

end GaussianFoundations.Nullstellensatz.Spectrum

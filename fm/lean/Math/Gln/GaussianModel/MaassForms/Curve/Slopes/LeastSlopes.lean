import Gln.GaussianModel.Foundations.Slopes.TensorSlopes

namespace Maass.Slopes

open GaussianFoundations HarderNarasimhanLattice Filter Topology

variable {α β γ : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] [Lattice γ] [OrderBot γ]
  [RankLattice γ] {P A : α → Prop} {P' B : β → Prop} {P'' : γ → Prop} {d : α → ℝ} {d' : β → ℝ} {d'' : γ → ℝ}
  {S : HarderNarasimhanLattice P rk d} {T : HarderNarasimhanLattice P' rk d'} {U : HarderNarasimhanLattice P'' rk d''} {m : α → β → γ} {a b : α} {a' b' : β} {z : γ} {s t c C K : ℝ}

structure Lower (S : HarderNarasimhanLattice P rk d) (T : HarderNarasimhanLattice P' rk d') (U : HarderNarasimhanLattice P'' rk d'') (A : α → Prop) (B : β → Prop) (m : α → β → γ) : Prop where
  left {a b : α} : Pair A a b → Pair P a b ∧ ∀ t, A (S.step a b t)
  right {a b : β} : Pair B a b → Pair P' a b ∧ ∀ t, B (T.step a b t)
  inf (a b : α) (a' b' : β) : m a a' ⊓ m b b' = m (a ⊓ b) (a' ⊓ b')
  apply {a : α} {b : β} : A a → B b → P'' (m a b) ∧ rk (m a b) = rk a * rk b
  ge {a b : α} {a' b' : β} {s t : ℝ} : Pair A a b → Pair B a' b' → S.QuotientSlopesGe a b s → T.QuotientSlopesGe a' b' t → U.QuotientSlopesGe (m a b' ⊔ m b a') (m b b') (s + t)

variable [S.IsComplete] [T.IsComplete] [U.IsComplete]

theorem sum_steps {φ : α → ℝ} (h : Pair P a b) (ha : A a) (st : ∀ t, A (S.step a b t)) (p : 0 ≤ C)
    (H : ∀ x y, ∀ t ≤ s, Pair A x y → y ≤ b → S.QuotientSlopesGe x y t → (C * t + K) * (rk y - rk x) ≤ φ y - φ x)
    (usc : ∀ ε > 0, ∃ L, ∀ x, A x → x ≤ b → φ x ≤ φ b + ε + L * (rk b - rk x)) :
    C * (d b - d a - S.h0 a b (-s)) + K * (rk b - rk a) ≤ φ b - φ a := by
  let f (x : α) := φ x - C * d x - K * rk x
  have anti (t) (l : t ≤ s) : f (S.step a b s) ≤ f (S.step a b t) :=
    le_of_increments (f := fun t => f (S.step a b t)) (m := fun t => -C * rk (S.step a b t)) l fun t u _ l l' => by
      have k := S.step_anti h l
      have := H _ _ t (l.trans l') ⟨st u, st t, k⟩ (S.step_le h t) ((S.ge_step h t).quot (S.le_step h u))
      have := mul_le_mul_of_nonneg_left (S.le_quot_step h u _ (S.step_mem h t) k (S.step_le h t)) p
      simp only [f]; linarith
  have : f (S.step a b s) ≤ f b := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨L, u⟩ := usc ε e
    have := (((S.tendsto_step_atBot h).const_sub (rk b)).const_mul (L + K)).const_add (f b + ε)
    rw [sub_self, mul_zero, add_zero] at this
    refine ge_of_tendsto this ?_
    filter_upwards [eventually_le_atBot s, eventually_le_atBot 0] with t l n
    have : d b ≤ d (S.step a b t) := by nlinarith [S.h1_step h t, S.h1_nonneg h (-t), rk_mono (S.step_le h t)]
    refine (anti t l).trans ?_
    simp only [f]; nlinarith [u _ (st t) (S.step_le h t)]
  simp only [f] at this
  rw [S.h0_step h]; linarith [H _ _ s le_rfl ⟨ha, st s, S.le_step h s⟩ (S.step_le h s) (S.ge_step h s)]

def Above (_ : HarderNarasimhanLattice P'' rk d'') (x y : γ) (c n : ℝ) : Prop := ∀ z, P'' z → x ≤ z → n ≤ d'' (y ⊔ z) - c * rk (y ⊔ z) - (d'' z - c * rk z)

namespace Lower

variable (p : Lower S T U A B m)
include p

theorem flip : Lower T S U B A fun b a => m a b :=
  ⟨p.right, p.left, fun _ _ _ _ => p.inf .., fun b a => by rw [mul_comm]; exact p.apply a b, fun h h' g g' => by
    rw [sup_comm, add_comm]; exact p.ge h' h g' g⟩

theorem mono (l : a ≤ b) (l' : a' ≤ b') : m a a' ≤ m b b' := inf_eq_left.1 (by rw [p.inf, inf_eq_left.2 l, inf_eq_left.2 l'])

variable (h : Pair A a b) (h' : Pair B a' b')
include h h'

theorem inf_eq : m a b' ⊓ m b a' = m a a' := by rw [p.inf, inf_eq_left.2 h.le, inf_eq_right.2 h'.le]

theorem pair : Pair P'' (m a b' ⊔ m b a') (m b b') :=
  ⟨U.sup (p.apply h.1 h'.2).1 (p.apply h.2 h'.1).1, (p.apply h.2 h'.2).1, sup_le (p.mono h.le le_rfl) (p.mono le_rfl h'.le)⟩

theorem rk_eq : rk (m b b') - rk (m a b' ⊔ m b a') = (rk b - rk a) * (rk b' - rk a') := by
  have := rk_sup_add_inf (m a b') (m b a')
  rw [p.inf_eq h h'] at this
  linarith [(p.apply h.1 h'.1).2, (p.apply h.1 h'.2).2, (p.apply h.2 h'.1).2, (p.apply h.2 h'.2).2]

theorem above (g : S.QuotientSlopesGe a b s) (g' : T.QuotientSlopesGe a' b' t) (l : s + t ≤ c) :
    Above U (m a b' ⊔ m b a') (m b b') c ((s + t - c) * ((rk b - rk a) * (rk b' - rk a'))) := fun z q k => by
  have w := p.pair h h'
  have := p.ge h h' g g' _ (U.inf w.2 q) (le_inf w.le k) inf_le_left
  rw [← p.rk_eq h h', eq_sub_of_add_eq (rk_sup_add_inf (m b b') z)]
  nlinarith [U.supermodular w.2 q, rk_mono (le_inf w.le k)]

theorem above_of_steps (n : 0 ≤ C)
    (H : ∀ x y, ∀ t ≤ s, Pair A x y → S.QuotientSlopesGe x y t → Above U (m x b' ⊔ m y a') (m y b') c ((C * t + K) * (rk y - rk x))) :
    Above U (m a b' ⊔ m b a') (m b b') c (C * (d b - d a - S.h0 a b (-s)) + K * (rk b - rk a)) := fun z q k => by
  have r {x} (i : A x) := U.sup (p.apply i h'.2).1 q
  have := sum_steps (φ := fun x => d'' (m x b' ⊔ z) - c * rk (m x b' ⊔ z)) (s := s) (K := K) (p.left h).1 h.1 (p.left h).2 n ?_ fun ε e => ?_
  · rwa [sup_eq_right.2 (le_sup_left.trans k)] at this
  · intro x y t l w u g
    have := H x y t l w g _ (r w.1) (sup_le_sup_left ((p.mono u le_rfl).trans (le_sup_right.trans k)) _)
    rwa [← sup_assoc, sup_eq_left.2 (p.mono w.le le_rfl)] at this
  · have o : Pair P'' z (m b b' ⊔ z) := ⟨q, r h.2, le_sup_right⟩
    obtain ⟨w, small, big⟩ := (((U.tendsto_h1 o).eventually_le_const e).and (eventually_ge_atTop (-c))).exists
    refine ⟨(w + c) * rk b', fun x i l => ?_⟩
    have u := p.mono l (le_refl b')
    have := excess_sup_right_le (m b b') (m x b') z
    rw [excess_of_ge₂ u, excess_of_ge₂ (sup_le_sup_right u z), (p.apply i h'.2).2, (p.apply h.2 h'.2).2] at this
    nlinarith [U.le_h1 o (r i) le_sup_right (sup_le_sup_right u z) w]

theorem le_degree (s t : ℝ) (q : P'' z) (k : m a b' ⊔ m b a' ≤ z) (l : z ≤ m b b') :
    (rk b' - rk a') * (d b - d a - S.h0 a b (-s)) + (rk b - rk a) * (d' b' - d' a' - T.h0 a' b' (-t)) ≤
      d'' (m b b') - d'' z + (s + t) * (rk z - rk (m a b' ⊔ m b a')) := by
  have := p.above_of_steps h h' (s := s) (c := s + t) (K := d' b' - d' a' - T.h0 a' b' (-t) - (s + t) * (rk b' - rk a'))
    (sub_nonneg.2 (rk_mono h'.le)) (fun x y u l w g z q k => ?_) z q k
  · rw [sup_eq_left.2 l] at this; linear_combination this + (-(s + t)) * p.rk_eq h h'
  refine le_of_eq_of_le (by ring) (p.flip.above_of_steps h' w (s := t) (c := s + t) (K := (u - (s + t)) * (rk y - rk x))
    (sub_nonneg.2 (rk_mono w.le)) (fun x' y' u' l' w' g' z q k => ?_) z q ((sup_comm ..).trans_le k))
  exact le_of_eq_of_le (by ring) (p.above w w' g g' (add_le_add l l') z q ((sup_comm ..).trans_le k))

theorem degree_le : (rk b' - rk a') * (d b - d a) + (rk b - rk a) * (d' b' - d' a') ≤ d'' (m b b') - d'' (m a b' ⊔ m b a') := by
  have := ((((S.tendsto_h0 (p.left h).1 (S.saturated _ _)).const_sub (d b - d a)).const_mul (rk b' - rk a')).add
    (((T.tendsto_h0 (p.right h').1 (T.saturated _ _)).const_sub (d' b' - d' a')).const_mul (rk b - rk a)))
  simp only [sub_zero] at this
  exact le_of_tendsto' this fun w => by simpa using p.le_degree h h' (-w) (-w) (p.pair h h').1 le_rfl (p.pair h h').le

omit h h' in
theorem product (h : Pair A ⊥ ⊤) (h' : Pair B ⊥ ⊤) (e : d ⊥ = 0) (e' : d' ⊥ = 0) (e'' : d'' ⊥ = 0)
    (top : d'' (m ⊤ ⊤) ≤ rk (⊤ : β) * d ⊤ + rk (⊤ : α) * d' ⊤) : Product S T U A B m := by
  have z {a} (i : A a) : m a ⊥ = ⊥ := rk_eq_zero.1 (by rw [(p.apply i h'.1).2, rk_bot, mul_zero])
  have z' {b} (i : B b) : m ⊥ b = ⊥ := rk_eq_zero.1 (by rw [(p.apply h.1 i).2, rk_bot, zero_mul])
  have deg {a b} (i : A a) (j : B b) : d'' (m a b) = rk b * d a + rk a * d' b := by
    have h₁ := p.degree_le ⟨h.1, i, bot_le⟩ ⟨h'.1, j, bot_le⟩
    have h₂ := p.degree_le ⟨i, h.2, le_top⟩ ⟨h'.1, j, bot_le⟩
    have h₃ := p.degree_le h ⟨j, h'.2, le_top⟩
    simp only [z i, z h.2, z' j, z' h'.2, sup_bot_eq, bot_sup_eq, rk_bot, e, e', e''] at h₁ h₂ h₃
    linarith
  have quot {a b a' b'} (h : Pair A a b) (h' : Pair B a' b') : d'' (m a b' ⊔ m b a') = d'' (m a b') + d'' (m b a') - d'' (m a a') := by
    have := U.supermodular (p.apply h.1 h'.2).1 (p.apply h.2 h'.1).1
    rw [p.inf_eq h h'] at this
    linarith [p.degree_le h h', deg h.1 h'.1, deg h.1 h'.2, deg h.2 h'.1, deg h.2 h'.2]
  refine ⟨p.left, p.right, p.inf, fun i j => ⟨(p.apply i j).1, (p.apply i j).2, deg i j⟩, quot, fun s t h h' l l' z q k u => ?_⟩
  have := p.le_degree h h' s t q k u
  rw [l.h0_eq (p.left h).1 (by simp), l'.h0_eq (p.right h').1 (by simp)] at this
  linarith [quot h h', deg h.1 h'.1, deg h.1 h'.2, deg h.2 h'.1, deg h.2 h'.2]

end Lower

end Maass.Slopes

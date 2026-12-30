import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.Basic

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Sample

section Lattice

variable {L : Type*} [CompleteMetricLattice L]

theorem relVal_bot (a : L) : relVal a ⊥ = val a := by simp [relVal, CompleteMetricLattice.val_bot]

theorem relVal_sup_eq_add (a b S : L) : relVal (a ⊔ b) S = relVal a S + relVal b (a ⊔ S) := by
  simp only [relVal_eq_val_sup_sub, sup_assoc, sup_left_comm b a]
  ring

theorem relVal_sup_le_add (a b a' b' : L) : relVal (a ⊔ a') (b ⊔ b') ≤ relVal a b + relVal a' b' :=
  (le_add_of_nonneg_left (relVal_nonneg ..)).trans (relVal_inf_add_relVal_sup_le ..)

theorem relVal_inf_inf_le (a b Z : L) : relVal (a ⊓ Z) (b ⊓ Z) ≤ relVal a b :=
  (relVal_inf_eq_of_le inf_le_right b).trans_le (relVal_mono inf_le_left le_rfl)

theorem val_inf_le_relVal_add (a b Z : L) : val (a ⊓ Z) ≤ relVal a b + val (b ⊓ Z) := by
  linarith [relVal_inf_inf_le a b Z, val_sub_val (a ⊓ Z) (b ⊓ Z), relVal_nonneg (b ⊓ Z) (a ⊓ Z)]

theorem relVal_inf_le_compl (X S Z N : L) : relVal (X ⊓ Z) S ≤ relVal X (S ⊓ Z ⊔ N) + val (N ⊓ Z) := by
  have h := relVal_inf_inf_le X (S ⊓ Z ⊔ N) Z
  rw [sup_inf_assoc_of_le _ inf_le_right, sup_comm _ (N ⊓ Z)] at h
  have k := relVal_triangle (X ⊓ Z) (N ⊓ Z ⊔ S ⊓ Z) S
  rw [relVal_sup_eq_of_le inf_le_left] at k
  linarith [relVal_mono (le_refl (N ⊓ Z)) (bot_le (a := S)), relVal_bot (N ⊓ Z)]

theorem relVal_compl_le_inf (X S Z N : L) : relVal X (S ⊓ Z ⊔ N) ≤ relVal (X ⊓ Z) S + relVal X (X ⊓ Z ⊔ N) := by
  linarith [relVal_triangle X (X ⊓ Z ⊔ N) (S ⊓ Z ⊔ N), relVal_sup_sup_le (X ⊓ Z) (S ⊓ Z) N,
    relVal_inf_eq_of_le (inf_le_right (a := X) (b := Z)) S]

end Lattice

variable {Λ : DepthSpace} {G : Ground Λ}

theorem val_left (S : G.Sub) : val (G.tensor.left S) = val S := by rw [G.left_eq, Embedding.val_sub]

theorem relVal_left (S T : G.Sub) : relVal (G.tensor.left S) (G.tensor.left T) = relVal S T := by
  rw [G.left_eq, Embedding.relVal_sub]

theorem relVal_times (τ : Tensor G.toBundle G.toBundle G.toBundle) (S T v : G.Sub) :
    relVal (τ.left S ⊓ τ.right v) (τ.left T ⊓ τ.right v) = relVal S T * val v := by
  rw [relVal_inf_eq_of_le inf_le_right, τ.relVal_inf_left]

def Fills (P : PrimeDepths Λ) (t η : ℝ) (β T : ℝ → G.Sub) : Prop :=
  ∀ S : ℝ → G.Sub, Rational P atTop S → ∀ᶠ u in atTop,
    t * relVal (G.tensor.left (T u)) (S u) ≤ relVal (G.tensor.left (β u)) (S u) + η

structure IsPiece (P : PrimeDepths Λ) (A : ℝ → G.Sub) (t σ r η : ℝ) (T' β T : ℝ → G.Sub) : Prop where
  lower : Rational P atTop T'
  tame : Tame P atTop β
  upper : Rational P atTop T
  ge : ∀ u, T' u ≤ β u
  le : ∀ u, β u ≤ T u
  fills : Fills P t η β T
  small : ∀ᶠ u in atTop, relVal (β u) (T' u) ≤ (1 + σ) * t * r + η
  closure : ∃ R : ℝ → G.Sub, Rational P atTop R ∧ ∀ᶠ u in atTop,
    relVal (G.tensor.left (β u) ⊓ G.tensor.right (A u)) (R u) ≤ σ * t * r ∧
      relVal (R u) (G.tensor.left (T' u)) ≤ (val (A u) + σ) * r + η

variable {P : PrimeDepths Λ} {A T' β T U' γ U N : ℝ → G.Sub} {t σ r s η ζ ε : ℝ} {Z v v' : G.Sub}

theorem Fills.mono (h : Fills P t η β T) (le : η ≤ ζ) : Fills P t ζ β T :=
  fun S hS => (h S hS).mono fun _ k => k.trans (by gcongr)

theorem Fills.rename (h : Fills P t η β T) (f : ℕ ↪ ℕ) :
    Fills P t η (fun u => (G.rename f).sub (β u)) fun u => (G.rename f).sub (T u) := fun S hS => by
  obtain ⟨g, hg⟩ := exists_rename_eq_left G (f.trans IndexRelabelling.even)
  filter_upwards [h _ (hS.map (G.rename g))] with u k
  rwa [← hg, ← hg, Embedding.relVal_sub, Embedding.relVal_sub, ← G.rename_rename_sub, ← G.rename_rename_sub,
    ← G.left_eq] at k

theorem Fills.inf (h : Fills P t η β T) (ht : 0 ≤ t) (hN : Rational P atTop N)
    (near : ∀ᶠ u in atTop, val (N u ⊓ Z) ≤ ε ∧ relVal (β u) (β u ⊓ Z ⊔ N u) ≤ ε) :
    Fills P t (η + (1 + t) * ε) (fun u => β u ⊓ Z) fun u => T u ⊓ Z := fun S hS => by
  filter_upwards [h _ ((hS.inf (.const_germ (G.tensor.left Z))).sup hN.left), near] with u k near
  have a := relVal_inf_le_compl (G.tensor.left (T u)) (S u) (G.tensor.left Z) (G.tensor.left (N u))
  have b := relVal_compl_le_inf (G.tensor.left (β u)) (S u) (G.tensor.left Z) (G.tensor.left (N u))
  simp only [← InfHomClass.map_inf, ← SupHomClass.map_sup, val_left, relVal_left] at a b
  linarith [mul_le_mul_of_nonneg_left a ht, mul_le_mul_of_nonneg_left near.1 ht, near.2]

namespace IsPiece

theorem bot : IsPiece P A t σ 0 0 (fun _ => ⊥) (fun _ => ⊥) fun _ => ⊥ := by
  have zero (S : G.Sub) : relVal ⊥ S = 0 := relVal_eq_zero_iff.2 bot_le
  exact ⟨.bot, .bot, .bot, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => by simp [zero], by simp [zero], _, .bot, by simp [zero]⟩

theorem mono (h : IsPiece P A t σ r η T' β T) (le : η ≤ ζ) : IsPiece P A t σ r ζ T' β T :=
  { h with
    fills := h.fills.mono le
    small := h.small.mono fun _ k => k.trans (by gcongr)
    closure := h.closure.imp fun _ k => ⟨k.1, k.2.mono fun _ k => ⟨k.1, k.2.trans (by gcongr)⟩⟩ }

theorem sup (h : IsPiece P A t σ r η T' β T) (h' : IsPiece P A t σ s ζ U' γ U) :
    IsPiece P A t σ (r + s) (η + ζ) (fun u => T' u ⊔ U' u) (fun u => β u ⊔ γ u) fun u => T u ⊔ U u where
  lower := h.lower.sup h'.lower
  tame := h.tame.sup h'.tame
  upper := h.upper.sup h'.upper
  ge u := sup_le_sup (h.ge u) (h'.ge u)
  le u := sup_le_sup (h.le u) (h'.le u)
  fills S hS := by
    filter_upwards [h.fills S hS, h'.fills _ (h.upper.left.sup hS)] with u k k'
    simp only [SupHomClass.map_sup, relVal_sup_eq_add]
    linarith [relVal_mono (le_refl (G.tensor.left (γ u))) (sup_le_sup_right (G.tensor.left_mono (h.le u)) (S u))]
  small := by
    filter_upwards [h.small, h'.small] with u k k' using (relVal_sup_le_add ..).trans (by linarith)
  closure := by
    obtain ⟨R, hR, k⟩ := h.closure
    obtain ⟨R', hR', k'⟩ := h'.closure
    refine ⟨_, hR.sup hR', ?_⟩
    filter_upwards [k, k'] with u k k'
    rw [Tensor.left_sup_inf_right, SupHomClass.map_sup]
    exact ⟨(relVal_sup_le_add ..).trans (by linarith [k.1, k'.1]), (relVal_sup_le_add ..).trans (by linarith [k.2, k'.2])⟩

theorem rename (h : IsPiece P A t σ r η T' β T) (f : ℕ ↪ ℕ) : IsPiece P A t σ r η (fun u => (G.rename f).sub (T' u))
    (fun u => (G.rename f).sub (β u)) fun u => (G.rename f).sub (T u) := by
  obtain ⟨R, hR, k⟩ := h.closure
  refine ⟨h.lower.map _, h.tame.map _, h.upper.map _, by simpa using h.ge, by simpa using h.le, h.fills.rename f,
    by simpa only [Embedding.relVal_sub] using h.small, _, hR.map (G.rename (Move.both f (.refl ℕ))), k.mono fun u k => ?_⟩
  rw [← (G.rename (Move.both f (.refl ℕ))).relVal_sub _ (R u), ← (G.rename (Move.both f (.refl ℕ))).relVal_sub (R u)] at k
  simpa only [InfHomClass.map_inf, both_left, both_right, G.rename_refl, Embedding.refl_sub] using k

theorem times (h : IsPiece P A t σ r η T' β T) (ht : 0 ≤ t) (hη : 0 ≤ η) (compl : IsCompl v v') :
    IsPiece P A t σ (r * val v) η (fun u => G.tensor.left (T' u) ⊓ G.tensor.right v)
      (fun u => G.tensor.left (β u) ⊓ G.tensor.right v) fun u => G.tensor.left (T u) ⊓ G.tensor.right v where
  lower := h.lower.left.inf (.const_germ _)
  tame := h.tame.left.inf (.const_germ _)
  upper := h.upper.left.inf (.const_germ _)
  ge u := inf_le_inf_right _ (G.tensor.left_mono (h.ge u))
  le u := inf_le_inf_right _ (G.tensor.left_mono (h.le u))
  fills := by
    have k := h.fills.rename IndexRelabelling.even
    rw [← G.left_eq] at k
    refine (k.inf (ε := 0) ht (.const_germ (G.tensor.right v')) (.of_forall fun u => ⟨?_, ?_⟩)).mono (by simp)
    · rw [← InfHomClass.map_inf, compl.symm.inf_eq_bot, BotHomClass.map_bot, CompleteMetricLattice.val_bot]
    · have split := G.tensor.left_inf_right_sup (β u) v v'
      rw [compl.sup_eq_top, TopHomClass.map_top, inf_top_eq] at split
      exact relVal_nonpos_iff.2 (split.le.trans (sup_le_sup_left inf_le_right _))
  small := h.small.mono fun u k => by
    rw [relVal_times]
    linarith [mul_le_mul_of_nonneg_right k (CompleteMetricLattice.val_nonneg v), mul_le_mul_of_nonneg_left (val_le_one v) hη]
  closure := by
    obtain ⟨R, hR, k⟩ := h.closure
    have ne (m n : ℕ) : Move.both IndexRelabelling.even (.refl ℕ) m ≠ IndexRelabelling.odd.trans IndexRelabelling.even n := by
      change (if m % 2 = 0 then 2 * (2 * (m / 2)) else 2 * (m / 2) + 1) ≠ 2 * (2 * n + 1)
      split_ifs <;> omega
    have key (S T : G.Sub) := relVal_times (G.tensorOn _ _ ne) S T v
    simp only [Ground.tensorOn_left, Ground.tensorOn_right, ← G.rename_rename_sub, ← G.left_eq, ← G.right_eq] at key
    refine ⟨_, (hR.map (G.rename (Move.both IndexRelabelling.even (.refl ℕ)))).inf (.const_germ (G.tensor.left (G.tensor.right v))),
      k.mono fun u k => ?_⟩
    have a := key (G.tensor.left (β u) ⊓ G.tensor.right (A u)) (R u)
    have b := key (R u) (G.tensor.left (T' u))
    simp only [InfHomClass.map_inf, both_left, both_right, G.rename_refl, Embedding.refl_sub, ← G.left_eq] at a b ⊢
    rw [inf_right_comm, a, b]
    have pos := CompleteMetricLattice.val_nonneg v
    exact ⟨by linarith [mul_le_mul_of_nonneg_right k.1 pos],
      by linarith [mul_le_mul_of_nonneg_right k.2 pos, mul_le_mul_of_nonneg_left (val_le_one v) hη]⟩

theorem inf (h : IsPiece P A t σ r η T' β T) (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (near : ∀ᶠ u in atTop, val (T' u ⊓ Z) ≤ ε ∧ 1 - ε ≤ val (T' u ⊔ Z)) :
    IsPiece P A t σ r (η + (1 + t) * ε) (fun _ => ⊥) (fun u => β u ⊓ Z) fun u => T u ⊓ Z where
  lower := .bot
  tame := h.tame.inf (.const_germ _)
  upper := h.upper.inf (.const_germ _)
  ge _ := bot_le
  le u := inf_le_inf_right _ (h.le u)
  fills := h.fills.inf ht h.lower <| near.mono fun u k => ⟨k.1, by
    rw [inf_sup_assoc_of_le _ (h.ge u), inf_comm, relVal_inf_eq_of_le le_rfl, relVal_eq_val_sup_sub, sup_comm Z]
    linarith [k.2, val_le_one (β u ⊔ (T' u ⊔ Z))]⟩
  small := by
    filter_upwards [h.small, near] with u k near
    linarith [relVal_bot (β u ⊓ Z), val_inf_le_relVal_add (β u) (T' u) Z, near.1, mul_nonneg ht hε]
  closure := by
    obtain ⟨R, hR, k⟩ := h.closure
    refine ⟨_, hR.inf (.const_germ (G.tensor.left Z)), ?_⟩
    filter_upwards [k, near] with u k near
    have le := val_inf_le_relVal_add (R u) (G.tensor.left (T' u)) (G.tensor.left Z)
    rw [← InfHomClass.map_inf, val_left] at le
    rw [InfHomClass.map_inf, inf_right_comm, BotHomClass.map_bot, relVal_bot]
    exact ⟨(relVal_inf_inf_le ..).trans k.1, by linarith [k.2, near.1, mul_nonneg ht hε]⟩

end IsPiece

end Sample

end FontaineMazurTheory.Monodromy

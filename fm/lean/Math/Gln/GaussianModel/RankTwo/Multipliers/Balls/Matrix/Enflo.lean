import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace RankTwoForms
open GaussianFoundations Flag MeasureTheory Filter Topology Finset

variable {α σ : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [DecidableEq σ]

theorem exists_flag_ceil {x : ℕ → α} {n} (a : Antitone x) (top : x 0 = ⊤) (bot : x n = ⊥) : ∃ y : GaussianFoundations.Flag α, ∀ t, y t = x ⌈t⌉₊ :=
  ⟨ofSteps (fun t => x ⌈t⌉₊) (.of_bounded (a := 0) (b := n) (a.comp_monotone Nat.ceil_mono) (by simpa) (by simpa)) fun t =>
    tendsto_const_nhds.congr' ((tendsto_pure.1 (tendsto_ceil_left_pure_ceil t)).filter_mono (nhdsWithin_mono _ Set.Iio_subset_Iic_self) |>.mono fun s h => by
      simp only [← Int.ceil_toNat, h]), fun _ => rfl⟩

theorem ae_joint_le {y z : GaussianFoundations.Flag α} (h : ∀ t, y (t + 1) ≤ z t) : ∀ᵐ p ∂joint y z, p.1 ≤ p.2 + 1 := by
  have (t : ℚ) : ∀ᵐ p : ℝ × ℝ ∂joint y z, ¬((t : ℝ) + 1 ≤ p.1 ∧ p.2 < t) := by
    simp only [ae_iff, not_not]
    rw [← measureReal_eq_zero_iff, joint_real_eq_excess, excess_eq_zero₂]; exact h t
  filter_upwards [ae_all_iff.2 this] with p h
  by_contra! n
  obtain ⟨t, a, b⟩ := exists_rat_btwn (lt_sub_iff_add_lt.2 n)
  exact h t ⟨by linarith, a⟩

theorem enflo_inequality₂ [CompleteSpace α] {u s t : Finset σ} {x : Finset σ → ℕ → α} (anti : ∀ s ⊆ u, Antitone (x s)) (top : ∀ s ⊆ u, x s 0 = ⊤) (bot : ∀ s ⊆ u, x s (#s + 1) = ⊥)
    (near : ∀ s ⊆ u, ∀ t ⊆ u, #(s \ t) ≤ 1 → ∀ i, x s (i + 1) ≤ x t i)
    (symm : ∀ e : Equiv.Perm σ, u.map e.toEmbedding = u → ∀ s ⊆ u, ∀ t ⊆ u, ∀ i j, rk (x (s.map e.toEmbedding) i ⊔ x (t.map e.toEmbedding) j) = rk (x s i ⊔ x t j))
    (hs : s ⊆ u) (ht : t ⊆ u) (card : #s = #t) (r d : ℕ) : d ^ 2 * exc (x s (r + d)) (x t r) ≤ #s * rk (⊤ : α) := by
  have : Nonempty (GaussianFoundations.Flag α) := ⟨0⟩
  choose! y e using fun s h => exists_flag_ceil (anti s h) (top s h) (bot s h)
  have key : d2 (y s) (y t) ^ 2 ≤ #(s \ t) * rk (⊤ : α) := by
    induction n : #(s \ t) generalizing t with
    | zero => simp [eq_of_subset_of_card_le (by simpa using n) card.ge]
    | succ m ih =>
      obtain ⟨a, ha⟩ := (card_pos (s := s \ t)).1 (by omega)
      obtain ⟨b, hb⟩ := (card_pos (s := t \ s)).1 (by have := card_sdiff_comm card; omega)
      let f (s : Finset σ) := s.map (Equiv.swap a b).toEmbedding
      have mem (s i) : i ∈ f s ↔ (if i = a then b else if i = b then a else i) ∈ s := by simp [f, Equiv.swap_apply_def]
      have fu : f u = u := by ext; rw [mem]; clear * - ha hb hs ht; grind
      have sub {s} (h : s ⊆ u) : f s ⊆ u := fu ▸ map_subset_map.2 h
      have ff (s) : f (f s) = s := by ext; simp [f]
      have eq {s t} (hs : s ⊆ u) (ht : t ⊆ u) : d2 (y (f s)) (y (f t)) = d2 (y s) (y t) := by
        rw [d2, d2, joint_eq _ _ (J := joint (y s) (y t)) fun i j => ?_]
        have p := symm _ fu s hs s hs ⌈i⌉₊ ⌈i⌉₊
        have q := symm _ fu t ht t ht ⌈j⌉₊ ⌈j⌉₊
        rw [sup_idem, sup_idem] at p q
        rw [joint_quadrant, e _ hs, e _ ht, e _ (sub hs), e _ (sub ht)]
        linarith [symm _ fu s hs t ht ⌈i⌉₊ ⌈j⌉₊, rk_sup_add_inf (x s ⌈i⌉₊) (x t ⌈j⌉₊), rk_sup_add_inf (x (f s) ⌈i⌉₊) (x (f t) ⌈j⌉₊)]
      have ae {s} (h : s ⊆ u) : ∀ᵐ p ∂joint (y s) (y (f s)), p.1 ≤ p.2 + 1 := ae_joint_le fun i => by
        rw [e _ h, e _ (sub h)]
        obtain l | l := le_total i 0
        · simp [Nat.ceil_eq_zero.2 l, top _ (sub h)]
        · rw [Nat.ceil_add_one l]; exact near _ h _ (sub h) (card_le_one.2 (by simp only [Finset.mem_sdiff, mem]; clear * -; grind)) _
      have one {s} (h : s ⊆ u) : d2 (y s) (y (f s)) ^ 2 ≤ rk (⊤ : α) := by
        have := ae (sub h)
        rw [ff, joint_swap] at this
        rw [d2_sq_eq_integral]
        refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const 1) ?_).trans (by simp)
        filter_upwards [ae h, ae_of_ae_map (by fun_prop) this] with p a b
        dsimp at b; nlinarith
      have h := ih (sub ht) (by simpa [f]) (by rw [show s \ f t = (s \ t).erase a by ext; simp only [Finset.mem_sdiff, mem]; clear * - ha hb; grind, card_erase_of_mem ha, n]; rfl)
      have q := quadrilateral (y s) (y (f t)) (y t) (y (f s))
      rw [d2_comm (y (f t)) (y (f s)), eq hs ht, d2_comm (y (f t)), d2_comm (y (f s)), d2_comm (y t) (y (f s)), ← eq (sub hs) ht, ff] at q
      push_cast; linarith [one hs, one ht]
  refine le_trans ?_ (key.trans (by gcongr; exacts [rk_nonneg _, sdiff_subset]))
  rw [d2_sq_eq_integral, ← Nat.ceil_natCast (R := ℝ) (r + d), ← e _ hs, ← Nat.ceil_natCast (R := ℝ) r, ← e _ ht, ← joint_real_eq_excess]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun p ⟨a, b⟩ => ?_) (sq_nonneg _))
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) ((memLp_fst ..).sub (memLp_snd ..)).integrable_sq ((d : ℝ) ^ 2))
  simp only [Nat.ceil_natCast, Nat.cast_add] at a
  exact pow_le_pow_left₀ (a := (d : ℝ)) (b := p.1 - p.2) d.cast_nonneg (by linarith) 2

end RankTwoForms

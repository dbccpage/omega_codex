import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.FlagCycle

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Volume Filter Finset
open Grand.Variety (Consts)
open scoped Pointwise

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] [Countable I] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {d o : ℕ} {𝓦 : Polar 𝓒 d}
  {A : ℕ → ℕ → Set (I → F)} {b : I → F}

theorem exists_cycle {X : ℕ → ℕ → I → Finset F} (deg : ∀ i a, ∀ c ∈ A i a, 𝓒.Sub (single c) (𝓦.W (i + a))) (secs : ∀ a c, 𝓒.Sub (single c) (𝓦.W a) → c ∈ A 0 a)
    (size : ∀ j r, 𝓒.Sub (X j r) (𝓦.W (j + r + o))) (gens : ∀ i a, ∀ c ∈ A i a, ∀ j r, Takes 𝓒 c (X j r) (X (j + i) (r + a))) (t N : ℕ) : ∃ C : Cycle 𝓦 A t N o,
      (∀ m r s : ℕ, 2 * m ≤ s → r ≤ s → 𝓒.Sub (X 0 r) (C.G m s)) ∧ ∀ (m : ZMod (N + 1)) M, ∀ s < t,
        (∀ (j : ℕ) (k : ℤ), j + 2 * k.natAbs ≤ s → j + k = m → 𝓒.StableHullLe (X j (s - j)) M) → 𝓒.StableHullLe (C.G m s) M := by
  classical
  let J (m : ZMod (N + 1)) (s : ℕ) := (range (s + 1)).filter fun j : ℕ => ∃ k : ℤ, j + 2 * k.natAbs ≤ s ∧ j + k = m
  obtain ⟨G, low, high⟩ : ∃ G : ZMod (N + 1) → ℕ → I → Finset F, (∀ m, ∀ s < t, G m s = (J m s).sup fun j => X j (s - j)) ∧ ∀ m, ∀ s ≥ t, G m s = 𝓦.W (s + o) :=
    ⟨fun m s => if s < t then _ else _, fun _ _ l => ite_eq_left l, fun _ _ l => ite_eq_right l.not_gt⟩
  have bound {j r s} (l : j + r ≤ s) : 𝓒.Sub (X j r) (𝓦.W (s + o)) := (size j r).trans (𝓦.mono (by omega))
  have mem {j r s : ℕ} {m : ZMod (N + 1)} (k : ℤ) (l : j + r ≤ s) (n : j + 2 * k.natAbs ≤ s) (e : j + k = m) : 𝓒.Sub (X j r) (G m s) := by
    obtain h | h := lt_or_ge s t
    · rw [low m s h]
      refine .trans ?_ (.of_le (le_sup (f := fun j => X j (s - j)) (b := j) (mem_filter.2 ⟨by simp; omega, k, n, e⟩)))
      convert takes_one.1 (gens _ _ _ (secs (s - j - r) 1 (𝓦.one _)) j r) using 2 <;> omega
    · exact high m s h ▸ bound l
  have key {c} {a a' i : ℕ} {m m' : ZMod (N + 1)} (k : ℤ) (s) (h : c ∈ A i a') (l : i + a' ≤ a) (n : i + 2 * k.natAbs ≤ a) (e : m + i + k = m') :
      Takes 𝓒 c (G m s) (G m' (s + a)) := by
    obtain p | p := lt_or_ge s t
    · rw [low m s p]
      refine .finsetSup fun j q => ?_
      obtain ⟨-, k', q, rfl⟩ := mem_filter.1 q
      exact (gens _ _ _ h j _).trans (mem (k + k') (by omega) (by omega) (by rw [← e]; push_cast; ring))
    · rw [high m s p, high _ _ (by omega)]; exact Graded.takes_W (deg _ _ _ h) (.refl _) (by omega)
  have same := secs 0 1 (𝓦.one 0)
  refine ⟨⟨G, fun m s => ?_, fun m => .of_le (high m t le_rfl).ge, fun m s => takes_one.1 (key 1 s same (by simp) le_rfl (by simp)),
    fun m s => takes_one.1 (key (-1) s same (by simp) le_rfl (by simp)), fun h m s => key 0 s (secs _ _ h) (by simp) (by simp) (by simp),
    fun j a c h m s => key 0 s h le_rfl (by simp) (by simp)⟩, fun m r s l n => mem m (by simpa) (by omega) (by simp), fun m M s l h => ?_⟩
  · obtain h | h := lt_or_ge s t
    · rw [low m s h]; exact .finsetSup fun j q => bound (by have := mem_range.1 (mem_filter.1 q).1; omega)
    · rw [high m s h]
  · change 𝓒.StableHullLe (G m s) M
    rw [low m s l]
    exact sup_induction (p := (𝓒.StableHullLe · M)) (.of_le bot_le) (fun _ a _ b => a.sup b) fun j q => let ⟨k, n, e⟩ := (mem_filter.1 q).2; h j k n e

theorem Follows.loses (h : Follows 𝓦 A b) (u : IsUnit b) (deg : 𝓒.Sub (single b) (𝓦.W 1)) (degs : ∀ i a, ∀ c ∈ A i a, 𝓒.Sub (single c) (𝓦.W (i + a)))
    (secs : ∀ a c, 𝓒.Sub (single c) (𝓦.W a) → c ∈ A 0 a) (R : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ η : ℕ in atTop, ∀ᶠ Λ in atTop, ∀ X : ℕ → ℕ → I → Finset F, (∀ j r, 𝓒.Sub (X j r) (𝓦.W (j + r + R * η))) →
      (∀ i a, ∀ c ∈ A i a, ∀ j r, Takes 𝓒 c (X j r) (X (j + i) (r + a))) →
      ∀ n ≤ R * η, ∀ M, (∀ j s, n ≤ j + 4 * η → j + s ≤ n + 3 * η → 𝓒.StableHullLe (X j s) M) → Loses 𝓒 Λ b n (X 0 0) M (ε * η ^ d) := by
  have vol := 𝓦.pos
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos (R * 𝓦.vol * (2 * R + 3) ^ d * (2 * R + 7))
  obtain ⟨T, h⟩ := h δ δ0
  filter_upwards [eventually_gt_atTop T] with η late
  obtain ⟨t, ht⟩ : ∃ t, t = R * η + 3 * η := ⟨_, rfl⟩
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (𝓦.vol * (t + R * η : ℕ) ^ d)] with Λ p large X size gens n le M inside
  obtain ⟨C, first, last⟩ := exists_cycle degs secs size gens t (2 * t)
  obtain ⟨l, lT, e, e0, loses, total⟩ := h t (by omega) _ _ Λ C large
  have l0 : 0 < l := Nat.pos_of_ne_zero fun z => total.not_ge (by simpa [z] using sum_nonneg fun _ _ => sum_nonneg fun _ _ => e0 _ _)
  obtain ⟨k, r, rl, rfl⟩ : ∃ k r, r < l ∧ r + k * l = n := ⟨n / l, n % l, n.mod_lt l0, Nat.mod_add_div' ..⟩
  have path (m s k) (q : s + k * l ≤ t) : Loses 𝓒 Λ b (k * l) (C.G m s) (C.G (m + (k * l : ℕ)) (s + k * l)) (∑ i ∈ range k, e (m + (i * l : ℕ)) (s + i * l)) := by
    induction k with
    | zero => simpa using (takes_one.2 (.refl (C.G m s))).loses (b := b) (fun _ => .zero) p
    | succ k ih =>
      rw [Nat.succ_mul] at q ⊢
      rw [sum_range_succ, Nat.cast_add, ← add_assoc, ← add_assoc]
      exact (ih (by omega)).trans p (loses _ _ (by omega)) u
  obtain ⟨⟨s, m⟩, mem, cheap⟩ := exists_le_of_sum_le (s := Ico (2 * η) (3 * η) ×ˢ range η) (g := fun _ => ε * η ^ d)
    (f := fun x => ∑ i ∈ range k, e (x.2 + (i * l : ℕ)) (x.1 + i * l)) (by simp; omega) <| by
    have η1 : (1 : ℝ) ≤ η := Nat.one_le_cast.2 (by omega)
    have kl : (k * l : ℝ) ≤ R * η := by norm_cast; omega
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ _ fun i q => le_trans ?_ total.le).trans ?_
    · have := Nat.succ_mul i l ▸ Nat.mul_le_mul_right l (mem_range.1 q)
      rw [← sum_product']
      refine sum_le_sum_of_injOn (fun x : ℕ × ℕ => (x.1 + i * l, (x.2 + (i * l : ℕ) : ZMod (2 * t + 1)))) (fun x a y b q => ?_)
        (image_subset_iff.2 fun x a => by simp at a ⊢; omega) (fun _ _ => le_rfl) fun _ _ _ => e0 ..
      simp only [Prod.mk.injEq, add_left_inj, ZMod.natCast_eq_natCast_iff] at q
      exact Prod.ext q.1 (q.2.eq_of_lt_of_lt (by simp at a; omega) (by simp at b; omega))
    rw [sum_const, card_product, Nat.card_Ico, card_range, card_range, show 3 * η - 2 * η = η by omega, show t + R * η = (2 * R + 3) * η by rw [ht]; ring, ht,
      nsmul_eq_mul, nsmul_eq_mul]
    simp only [← mul_assoc]
    push_cast
    grw [kl, ← small, mul_pow, show (2 * (R * η + 3 * η) + 1 : ℝ) ≤ (2 * R + 7) * η by linarith]
    exact le_of_eq (by ring)
  simp only [mem_product, mem_Ico, mem_range] at mem
  obtain ⟨c, q, -⟩ := exists_power b r ⊥
  have start := ((gens _ _ _ (secs _ _ (Graded.sub_power deg q)) 0 0).trans (first m _ s (by omega) (by omega))).loses q p
  refine fun c q a => ((start.trans p (path m s k (by omega)) u).mono p u (.of_le le_rfl) (last _ M _ (by omega) fun j i n e => ?_) c q a).trans (by simpa using cheap)
  have z : (j + i - (m + k * l : ℕ) : ℤ) = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * t + 1)).1 (by simpa [sub_eq_zero] using e)) (by omega)
  exact inside _ _ (by omega) (by omega)

end FormsAsCovers.Blur.Skoda

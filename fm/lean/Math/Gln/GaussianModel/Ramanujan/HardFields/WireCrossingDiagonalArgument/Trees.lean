import Gln.GaussianModel.Ramanujan.HardFields.WireCrossingDiagonalArgument.Defs
import Gln.GaussianModel.Ramanujan.HardFields.WireCrossingDiagonalArgument.IntegerWeights
import Gln.GaussianModel.Foundations.PlanarCrossing.Trees.Main

open Finset Filter GaussianFoundations.Seed GaussianFoundations.Seed.Trees

namespace RamanujanBound.HardFields.Seed

variable {M X : Type} [AddCommGroup M] {S : Set M} {p q b k s : ℕ}

lemma isSumOfFewTerms_nsmul {T : M} (h : IsSumOfAtMost S s T) (c : ℕ) : IsSumOfAtMost S (c * s) (c • T) := by
  simpa using IsSumOfAtMost.sum (u := range c) fun _ _ => h

def UncrossingProperty (k q s : ℕ) : Prop := ∃ R Z, IsSumOfAtMost (thin k) s R ∧ crossing (2 ^ k) = R + q • Z

theorem uncross [NeZero q] (H : HardFields.CrossingBuilt q) (t : ℕ) :
    ∀ᶠ k in atTop, ∃ s, 0 < s ∧ s ^ (t + 1) ≤ 2 ^ k ∧ UncrossingProperty k q s := by
  filter_upwards [H (14 * (t + 1) : ℕ)⁻¹ (by positivity), eventually_ge_atTop (2 * (q + 13) * (t + 1))]
    with k ⟨𝓕, hc, hthin, hX⟩ hk
  obtain ⟨r, hr, hr'⟩ : ∃ r, k ≤ 14 * (t + 1) * r ∧ (7 * r + q + 6) * (t + 1) ≤ k :=
    ⟨k / (14 * (t + 1)) + 1, (Nat.lt_mul_div_succ _ (by omega)).le, by linarith [Nat.mul_div_le k (14 * (t + 1))]⟩
  replace hr : ((14 * (t + 1) : ℕ) : ℝ)⁻¹ * k ≤ r := by rw [inv_mul_le_iff₀ (by positivity)]; exact_mod_cast hr
  replace hc : 𝓕.card ≤ 2 ^ r := by exact_mod_cast hc.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hr)
  obtain ⟨c, e⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 hX
  have dvd (ξ) : (q : ℤ) ∣ crossing (2 ^ k) ξ - (∑ F ∈ 𝓕, (c F).val • F) ξ := by
    simp only [← ZMod.intCast_eq_intCast_iff_dvd_sub, Finset.sum_apply, Pi.smul_apply]; simpa using congrFun e ξ
  choose Z hZ using dvd
  refine ⟨2 ^ (7 * r + q + 6), by positivity, by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos hr',
    ∑ F ∈ 𝓕, (c F).val • F, Z, ?_, funext fun ξ => eq_add_of_sub_eq' ((hZ ξ).trans (by simp))⟩
  refine (IsSumOfAtMost.sum fun F h => (isSumOfFewTerms_nsmul (few_thin_of_isThin (hthin F h) hr) _).le
    (Nat.mul_le_mul_right _ ((c F).val_le.trans Nat.lt_two_pow_self.le))).le ?_
  grw [hc]; exact le_of_eq (by ring)

theorem all_moves {W : Multiset (Sym2 (Fin p))} {T : (Fin p → X) → ℤ} {d B s₀ : ℕ} (φ : ((Fin p → X) → ℤ) →+ M)
    (hM : ∀ m : M, q • m = 0) (H : UncrossingProperty k q s) (hs : 0 < s)
    (hS : ∀ W N, IsNetworkOnWiring B W N → Deg W d → Flat W → IsSumOfAtMost S s₀ (φ N)) (t : ℕ) (hT : IsNetworkOnWiring b W T) (hW : Deg W d)
    (ht : (W.map len).sum < t * k) (hb : b + t * k ≤ B) : IsSumOfAtMost S (s ^ t * (2 ^ (p ^ 2 * k) * s₀)) (φ T) := by
  induction t generalizing b W T with
  | zero => simp at ht
  | succ t ih =>
  by_cases hflat : Flat (W.filter fun e => k ≤ W.count e)
  · have hc : (W.filter fun e => ¬k ≤ W.count e).card ≤ p ^ 2 * k := by
      rw [← Multiset.sum_count_eq_card (s := univ) (by simp)]
      refine (sum_le_card_nsmul _ _ k fun e _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
      · rw [Multiset.count_filter]; split <;> omega
      · exact (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (by simp [sq])
    rw [← Multiset.filter_add_not (fun e => k ≤ W.count e) W] at hT hW
    refine (hT.remove.bind φ fun N hN => hS _ N (IsNetworkOnWiring.le hN (by omega)) (fun a => le_trans ?_ (hW a)) hflat).le
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hc)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    rw [Multiset.map_add, Multiset.sum_add]; omega
  obtain ⟨e, he, h1, h2⟩ : ∃ e : Fin 4 ↪ Fin p, StrictMono e ∧ k ≤ W.count s(e 0, e 2) ∧ k ≤ W.count s(e 1, e 3) := by
    simp only [Flat, not_forall, not_not, Multiset.mem_filter] at hflat
    obtain ⟨a, b, c, d, h1, h2, h3, h4, h5⟩ := hflat
    have : StrictMono ![a, b, c, d] := by simp [h1, h2, h3]
    exact ⟨⟨_, this.injective⟩, this, h4.2, h5.2⟩
  obtain ⟨W, rfl⟩ : ∃ W', W = W' + (.replicate k s(e 0, e 2) + .replicate k s(e 1, e 3)) := by
    refine le_iff_exists_add'.1 (Multiset.le_iff_count.2 fun c => ?_)
    simp only [Multiset.count_add, Multiset.count_replicate]
    split_ifs with h h' h'
    · simp [← h] at h'
    · exact h ▸ h1
    · simpa [← h']
    · simp
  obtain ⟨Λ, rfl, hΛ⟩ := hT.substitute e
  obtain ⟨R, Z, hR, eq⟩ := H
  rw [eq, map_add, map_add, map_nsmul, map_nsmul, hM, add_zero, pow_succ' s, mul_assoc]
  refine hR.bind (φ.comp Λ) ?_
  rintro F ⟨u, v, huv, hF⟩
  refine ih (hΛ _ F hF) (fun a => le_trans ?_ (hW a)) ?_ (by linarith)
  · by_cases ha : ∃ i, a = e i
    · obtain ⟨i, rfl⟩ := ha
      fin_cases i <;> simp [cycle, huv]
    · simp [cycle, not_exists.1 ha]
  · obtain ⟨l1, l2⟩ := len_lt (@he 0 1 (by decide)) (@he 1 2 (by decide)) (@he 2 3 (by decide))
    simp only [cycle, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      Sym2.map_mk, smul_eq_mul, ← huv] at ht ⊢
    linarith [Nat.mul_le_mul_left u (Nat.add_one_le_iff.2 l1), Nat.mul_le_mul_left v (Nat.add_one_le_iff.2 l2)]

def trees (q n ℓ : ℕ) : Set ({ys // Below (2 ^ n) ℓ ys} → ZMod q) :=
  {T | ∃ N, Plane (2 ^ (20 * n)) ℓ ℓ N ∧ ∀ ys, T ys = N ys.1}

def residues (q p n ℓ : ℕ) : ((Fin p → ℕ) → ℤ) →+ {ys // Below (2 ^ n) ℓ ys} → ZMod q :=
  .mk' (fun T ys => (T fun a => ys.1.getD a 0 : ℤ)) fun _ _ => by ext; simp

lemma eventually_few_trees_of_flat (q : ℕ) [NeZero q] (Q c : ℕ) : ∀ᶠ n in atTop, ∀ ℓ, 1 ≤ ℓ → ℓ ≤ Q → ∀ W N, IsNetworkOnWiring (c * n) W N →
    Deg W (10 * n) → Flat W → IsSumOfAtMost (trees q n ℓ) (2 ^ n * 2 ^ n) (residues q (Q + 2) n ℓ N) := by
  filter_upwards [eventually_poly_le ((Q + 2) * (c + 40)) Q, eventually_ge_atTop q] with n hn hq ℓ hℓ hQ W T hT hW hflat
  have h0 {a : ℕ} (ha : 0 < a) : 2 ^ n ≤ 2 ^ (a * n) := Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ ha)
  obtain ⟨ι, _, ν, N, hι, hN, e⟩ := (hT.isConstraintNetwork_of_network hW).tree (n := 40 * n) hflat Nat.one_le_two_pow (le_of_eq (by ring)) hℓ hQ
  rw [← pow_add, ← add_mul 10] at hN
  have : residues q (Q + 2) n ℓ T = ∑ i, (2 ^ ν i % q) • fun ys => (N i ys.1 : ZMod q) := by
    ext ys
    refine (congrArg Int.cast (e _ (ys.2.mono (h0 (by omega))))).trans ?_
    simp
  rw [this]
  refine (IsSumOfAtMost.sum (s := 2 ^ n) fun i _ =>
    (isSumOfFewTerms_nsmul (S := trees q n ℓ) (.of_mem ⟨N i, (hN i).2, fun _ => rfl⟩) _).le ?_).le
    (Nat.mul_le_mul_right _ (le_trans ?_ hn))
  · have := Nat.mod_lt (2 ^ ν i) (NeZero.pos q)
    have := n.lt_two_pow_self
    omega
  · rw [card_univ, hι, ← add_mul, mul_assoc]; exact Nat.pow_le_pow_right (by omega) hQ

theorem treesClaim [NeZero q] (H : HardFields.CrossingBuilt q) : TreesClaim q := by
  refine ⟨20, by omega, fun Q => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (Q + 2) ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨t, ht⟩ : ∃ t, t = 40 * A * (Q + 2) ^ 3 := ⟨_, rfl⟩
  filter_upwards [eventually_few_trees_of_flat q Q (t + 1), (Nat.tendsto_div_const_atTop hA0.ne').eventually
    ((uncross H t).and (eventually_ge_atTop 1))] with n hn ⟨⟨s, s0, hs, hU⟩, hk⟩ ℓ F hℓ hF
  have k1 : n ≤ 2 * A * (n / A) := by nlinarith only [Nat.lt_mul_div_succ n hA0, hk, hA0]
  have k2 := Nat.mul_div_le n A
  have k3 := Nat.div_le_self n A
  generalize n / A = k at *
  specialize hn ℓ hℓ (by obtain ⟨_, _, _, h, _⟩ := hF; omega)
  obtain ⟨W, T, hT, hW, eT⟩ := isNetworkOnWiring_of_isPatch hF (Nat.le_add_right Q 2)
  have pot : (W.map len).sum ≤ t * k := by
    refine (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 fun e _ => len_le e)).trans ?_
    rw [Multiset.card_map, smul_eq_mul, ht]
    grw [hW.card_le, k1]
    exact le_of_eq (by ring)
  obtain ⟨c, hc, f, hf, ef⟩ := (all_moves _ (fun _ => by ext; simp) hU s0 hn (t + 1) hT hW (by linarith only [pot, hk])
    (by simpa)).exists_fin
  choose N hN eN using hf
  refine ⟨c, N, hc.trans ?_, fun i => (hN i).mono (by omega), fun ys hy => ?_⟩
  · grw [hs, ← hA]; simp only [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  · rw [← ZMod.natCast_eq_natCast_iff]
    simpa [eN] using (congrFun ef ⟨ys, hy⟩).trans (congrArg Int.cast (eT ys hy))

end RamanujanBound.HardFields.Seed

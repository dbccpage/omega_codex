import Gln.GaussianModel.Ramanujan.HardFields.WireCrossingDiagonalArgument.IntegerWeights

open Classical Finset Filter GaussianFoundations.Seed GaussianFoundations.Seed.Round

namespace RamanujanBound.HardFields.Seed

variable {p b r n h w : ℕ} {P : CountedTileSet}

lemma weight_int {c : Counter} (h0 : c 0 = 0) : ∃ z : ℤ, z = weight c := by
  rw [← Subring.mem_bot, weight]
  split_ifs with h
  · simpa [h0] using zpow_mem_bot (neg_mem (one_mem _)) (h 1)
  · exact zero_mem _

lemma modEq_sum {T : Type} {s : Finset T} {f g : T → ℝ} {m : ℝ} (H : ∀ t, f t ≡ g t [PMOD m]) :
    ∑ t ∈ s, f t ≡ ∑ t ∈ s, g t [PMOD m] := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp only [sum_cons]; exact (H a).add ih

lemma modEq_frame {S : Box (ℕ × ℕ)} (hS : ∀ y, (S.diagrams (legWords (numLegs h w) y)).Finite) {F F' : S.Tile → ℕ}
    (hF : ∀ t, F' t ≡ F t [MOD p]) (cnt : S.Tile → Counter) (h0 : ∀ t, cnt t 0 = 0) (c : Counter) (hc : c 0 = 0) (x) :
    eval c (frameSum S h w x fun t => F' t • mono (cnt t)) ≡
      eval c (frameSum S h w x fun t => F t • mono (cnt t)) [PMOD (p : ℝ)] := by
  simp only [frameSum_eq hS, map_sum]
  refine modEq_sum fun y => modEq_sum fun R => ?_
  generalize ∑ i, R i = R
  have e (F : S.Tile → ℕ) : (R.map fun t => F t • mono (cnt t)).prod = (R.map F).prod • mono (R.map cnt).sum := by
    simp [Multiset.prod_map_mul, prod_map_mono]
  obtain ⟨z, hz⟩ := weight_int (c := c + (R.map cnt).sum) (by simp [sum_map_apply, h0, hc])
  obtain ⟨k, hk⟩ := (Nat.ModEq.multisetProd_map (s := R) fun t _ => hF t).dvd
  rw [e, e, map_nsmul, map_nsmul, eval_mono, ← hz]
  refine AddCommGroup.modEq_iff_zsmul.2 ⟨k * z, ?_⟩
  simp only [zsmul_eq_mul, nsmul_eq_mul]
  generalize (R.map F).prod = a, (R.map F').prod = a' at hk
  exact_mod_cast (by linear_combination -z * hk : k * z * p = a * z - a' * z)

lemma exists_sized {V : ℕ} (hP : P.Fits b r n) (hV : P.Size h w V) (hW : Whole P) (hr : V ≤ 2 ^ r) :
    ∃ P' : CountedTileSet, P'.Fits b (r + 4) n ∧ Whole P' ∧ (∀ t, P'.count t 2 = -1) ∧ P'.start 2 = V ∧
      ∀ x, P'.value h w x = P.value h w x := by
  have h1 : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ one_le_two
  have h2 : (V : ℤ) ≤ 2 ^ r := by exact_mod_cast hr
  refine ⟨⟨P.toBox, fun t => push 0 0 (-1) 0 (P.count t), push 0 0 V 0 P.start⟩,
    ⟨(fits_mono hP (Nat.le_add_right r 4) le_rfl).good, hP.tight, hP.deg, hP.card, fun t => ?_, ?_,
      fun t => push_eq_zero (hP.count_zero t), push_eq_zero hP.start_zero⟩,
    ⟨fun t => (add_zero _).trans (hW.count t), (add_zero _).trans hW.start⟩, fun _ => rfl, rfl,
    fun x => finsum_mem_congr rfl fun p hp => ?_⟩
  · apply push_le (hP.count_le t) <;> simp only [abs_zero, abs_neg, abs_one, pow_add] <;> linarith
  · apply push_le hP.start_le <;> simp only [abs_zero, Nat.abs_cast, pow_add] <;> linarith
  · have := hV x p hp
    simp only [CountedTileSet.diagramCounter, sum_map_push, push_add, sum_push] at this ⊢
    generalize ∑ i, (P.start + ((p.2 i).map P.count).sum) = c at this ⊢
    simp only [weight, push_nonneg]
    refine if_congr (and_iff_left_of_imp fun h0 => ⟨by simpa using h0 0, by simpa using h0 1, ?_, by simp⟩)
      (by simp [push]) rfl
    have := this h0
    zify at this
    simpa [sum_add_distrib] using this

lemma core (hT : TreesClaim p) (hCut : CutClaim) (hDraw : DrawClaim) :
    ∃ C : ℕ, ∀ g : ℕ, ∃ K : ℕ, ∀ (h w r n V : ℕ) (P : CountedTileSet), 1 ≤ h → 1 ≤ r → K * r ^ 2 ≤ n →
    C * numLegs h w ≤ V → V ≤ 2 ^ r → P.Fits (numLegs h w) r n → 3 * Fintype.card P.Tile + 2 ≤ 2 ^ n → Whole P →
    (∀ t, P.count t 2 = -1) → P.start 2 = (g * V : ℕ) →
    ∃ P' : CountedTileSet, P'.Fits (numLegs h w) (r + K) (C * n) ∧ P'.Size h w V ∧ Whole P' ∧
      ∀ x, P'.value h w x ≡ P.value h w x [PMOD (p : ℝ)] := by
  obtain ⟨C, hC, H⟩ := hT
  refine ⟨4 * C + 2, fun g => ?_⟩
  obtain ⟨Q, hQ⟩ := hCut (2 * C * (g + 1))
  obtain ⟨n₀, H⟩ := eventually_atTop.1 (H Q)
  obtain ⟨G, hG⟩ : ∃ G, G = n₀ + 5 * Q + C * Q + C * Q * Q := ⟨_, rfl⟩
  refine ⟨G, fun h w r n V P hh hr hrn hbV hVr hP hcard hW h2 hstart => ?_⟩
  have hGn : G ≤ n := (Nat.le_mul_of_pos_right _ (by positivity)).trans hrn
  have hb : 1 ≤ numLegs h w := (Nat.one_le_pow 3 h hh).trans (Nat.le_add_right ..)
  have hbV' : numLegs h w ≤ V := (Nat.le_mul_of_pos_left _ (by omega)).trans hbV
  obtain ⟨S, parts, F, good, tight, cardS, hs, hcut, hval⟩ := hQ P _ _ _ (univ.image P.count) hb hP.good hP.deg
    (fun t => mem_image_of_mem _ (mem_univ t)) hcard
  replace cardS : Fintype.card S.Tile ≤ 2 ^ n := by
    have a1 := card_counts hP
    have a2 : 2 ^ r ≤ 2 ^ ((r + 2) * r) := Nat.pow_le_pow_right two_pos (by nlinarith only)
    calc _ ≤ (2 ^ ((r + 2) * r + 2)) ^ Q := cardS.trans (Nat.pow_le_pow_left (by rw [pow_add]; omega) _)
      _ ≤ _ := by
        rw [← pow_mul]; refine Nat.pow_le_pow_right two_pos (le_trans ?_ hrn)
        grw [show (r + 2) * r + 2 ≤ 5 * r ^ 2 by nlinarith only [hr], ← show 5 * Q ≤ G by omega]; exact le_of_eq (by ring)
  choose s N hns hN eN using fun a => H n (by omega) _ (F a) (hs a).2.2.2.1 (hs a).2.2.2.2
  obtain ⟨P', c, good', tight', card', hc, hdec, hval'⟩ := hDraw S _ _ (2 ^ n) (2 ^ (C * n)) (C * Q) (Σ a, Fin (s a))
    Sigma.fst (fun t => (parts t.1).sum) (fun t => C * (S.ports t.1).length) (fun t => N t.1 t.2) hb (by omega)
    (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ hC)) good tight
    fun t => ⟨Nat.mul_le_mul_left _ (by obtain ⟨q, _, _, h, -⟩ := (hs t.1).2.2.2.2; omega), hN _ _⟩
  clear hQ H hDraw hCut
  have const (j z) (hj : ∀ t, P.count t j = z) (a) : (parts a).sum j = (parts a).card * z := by
    rw [← (parts a).map_id', sum_map_apply, Multiset.card_map, Multiset.map_congr rfl (g := fun _ => z) fun d hd => ?_]; · simp
    obtain ⟨t, -, rfl⟩ := mem_image.1 ((hs a).2.2.1 d hd)
    exact hj t
  have zero (j) (hj : ∀ t, P.count t j = 0) (t) : c t j = 0 := by
    obtain e | ⟨a, e⟩ := (hc t).2 <;> simp [e, const j 0 hj]
  have hpow : G * 2 ^ r ≤ 2 ^ (r + G) := by rw [pow_add, mul_comm]; gcongr; exact Nat.lt_two_pow_self.le
  have hP' := fits_mono hP (Nat.le_add_right r G) le_rfl
  refine ⟨⟨P', c, P.start⟩, ⟨fun x R hR => ⟨(good' x R hR).1.trans (le_trans ?_ hpow), (good' x R hR).2⟩, tight',
    fun t => (hc t).1, card'.trans ?_, fun t j => ?_, hP'.start_le, fun t j hj => zero j (hP'.count_zero · j hj) t,
    hP'.start_zero⟩, fun x y hy h0 => ?_, ⟨zero 0 hW.count, hW.start⟩, fun x => ?_⟩
  · rw [← mul_assoc]; gcongr; omega
  · have : Fintype.card (Σ a, Fin (s a)) ≤ Fintype.card S.Tile * 2 ^ (C * n) :=
      Fintype.card_sigma.trans_le (sum_le_card_nsmul _ _ _ fun a _ => by simpa using hns a)
    grw [this, cardS, show C * Q ≤ 2 ^ n from le_trans (by omega) Nat.lt_two_pow_self.le]; exact le_of_eq (by ring)
  · obtain e | ⟨⟨a, i⟩, e⟩ := (hc t).2 <;> simp only [e]
    · simp
    rw [← (parts a).map_id', sum_map_apply]
    refine Multiset.abs_sum_le_sum_abs.trans ((Multiset.sum_le_card_nsmul _ (2 ^ r) ?_).trans ?_)
    · simp only [Multiset.forall_mem_map_iff]
      intro d hd
      obtain ⟨t, -, rfl⟩ := mem_image.1 ((hs a).2.2.1 d hd)
      exact hP.count_le t j
    · simp only [Multiset.card_map, nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right _ ((hs a).2.1.trans (by omega))).trans hpow
  · have key (i) : (2 * (g + 1) * (y.2 i).card + CountedTileSet.diagramCounter _ (y.2 i) 2 : ℤ) ≤ 2 * (g + 1) * V := by
      obtain ⟨R, hR, e, hk⟩ := hdec _ _ (hy i)
      have c1 := hcut _ hR
      simp only [Multiset.map_map, Function.comp_def] at c1
      have c2 : (R.map fun t => (parts t.1).sum).sum 2 = -((R.map fun t => (parts t.1).card).sum : ℕ) := by
        simp [sum_map_apply, const 2 _ h2]
      change _ + (P.start 2 + ((y.2 i).map c).sum 2) ≤ (_ : ℤ)
      rw [e, c2, hstart]
      rw [Multiset.sum_map_mul_left] at hk
      generalize (R.map fun t => (S.ports t.1).length).sum = X at c1 hk
      generalize (R.map fun t => (parts t.1).card).sum = Y at c1
      have c3 : 2 * C * numLegs h w ≤ V := le_trans (by gcongr; omega) hbV
      zify at c1 c3 hk
      push_cast
      linear_combination c1 + (g + 1 : ℤ) * (2 * hk + c3) + Int.natCast_nonneg V
    have k1 := sum_le_sum fun i (_ : i ∈ univ) => key i
    have k2 := h0 2
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_apply,
      Pi.zero_apply] at k1 k2
    zify
    refine le_of_mul_le_mul_left ?_ (show (0 : ℤ) < 2 * (g + 1) by positivity)
    push_cast at k1
    linear_combination k1 + k2
  · have fin (y) : ((S.expand (2 ^ n)).diagrams (legWords (numLegs h w) y)).Finite :=
      (finite_card_le (Q * 2 ^ r)).subset fun R hR => (Multiset.card_map ..).symm.trans_le (good _ (expand_diagram hR)).1
    have below (t : (S.expand (2 ^ n)).Tile) : Below (2 ^ n) (S.ports t.1).length (t.2.1.map Fin.val) := by simp [Below]
    have := modEq_frame fin (fun t => eN _ _ (below t)) (fun t => (parts t.1).sum)
      (fun t => by simp [const 0 0 hW.count]) (2 ^ h • P.start) (by simp [hW.start]) x
    rw [value_eq hP.good, value_eq (P := ⟨P', c, _⟩) good']
    convert this using 2
    · refine sum_congr rfl fun y _ => prod_congr rfl fun i _ => (hval' _).trans
        (congrArg ((S.expand (2 ^ n)).total _) (funext fun t => ?_))
      dsimp only
      rw [Fintype.sum_sigma, sum_eq_single_of_mem t.1 (mem_univ _) fun a _ ha => by simp [ha]]
      simp only [↓reduceIte, sum_smul]
    · exact sum_congr rfl fun y _ => prod_congr rfl fun i _ => hval _

theorem roundClaim (hT : TreesClaim p) (hCut : CutClaim) (hDraw : DrawClaim) : RoundClaim p := by
  obtain ⟨C, H⟩ := core hT hCut hDraw
  refine ⟨C * 2, fun g => ?_⟩
  obtain ⟨K, H⟩ := H g
  refine ⟨2 * K + g + 4, fun h w r n V P hh hr hrn hb hV hP hs hW => ?_⟩
  have hn : r ≤ n := (Nat.le_self_pow three_ne_zero r).trans hrn
  obtain ⟨P₁, h1, w1, h2, h3, h4⟩ := exists_sized (fits_mono hP (Nat.le_add_left r g) le_rfl) hs hW
    (by rw [pow_add]; gcongr; exact Nat.lt_two_pow_self.le)
  have a1 : 2 ^ (r + 1) ≤ 2 ^ (g + r + 4) := Nat.pow_le_pow_right two_pos (by omega)
  have a2 : 2 ^ (n + 3) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add] at a2
  have a3 := h1.card
  have a4 := n.one_le_two_pow
  obtain ⟨P', hP', hs', hW', hv⟩ := H h w (g + r + 4) (2 * n) V P₁ hh (by omega)
    (by grw [show g + r + 4 ≤ 2 * r by omega, ← hrn]
        nlinarith only [Nat.mul_le_mul_right (r ^ 2) (show 2 * K ≤ r by omega)])
    (le_trans (by gcongr; omega) hb) (by omega) (fits_mono h1 le_rfl (by omega)) (by omega) w1 h2 h3
  exact ⟨P', fits_mono hP' (by omega) (mul_assoc ..).ge, hs', hW', fun x => h4 x ▸ hv x⟩

theorem compress (H : RoundClaim p) (K : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ (h w n : ℕ) (P : CountedTileSet), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h →
    numLegs h w ≤ 2 ^ (K * t) → P.Fits (numLegs h w) (K * t) n → Whole P →
    ∃ P' : CountedTileSet, P'.Fits (numLegs h w) h (2 ^ t * n) ∧ P'.Size h w (h * numLegs h w) ∧ Whole P' ∧
      ∀ x, P'.value h w x ≡ P.value h w x [PMOD (p : ℝ)] := by
  obtain ⟨C, H⟩ := H
  obtain ⟨c, c1, hc⟩ : ∃ c, 0 < c ∧ C ≤ 2 ^ c := ⟨C + 1, by omega, C.le_succ.trans Nat.lt_two_pow_self.le⟩
  obtain ⟨G, H⟩ := H (2 ^ (2 * K * c))
  filter_upwards [eventually_ge_atTop (c + C + G + 1), eventually_le_two_pow (3 * K + 5 + G) 3]
    with t ht h3 h w n P hh hn hnh hb hP hW
  have h16 : h = 2 ^ (4 * t) := by rw [hh, pow_mul]; rfl
  have htn : t ≤ n := Nat.lt_two_pow_self.le.trans hn
  have b1 : 1 ≤ numLegs h w := (Nat.one_le_pow 3 h (by omega)).trans (Nat.le_add_right ..)
  have hV : h ≤ h * numLegs h w := Nat.le_mul_of_pos_right _ b1
  obtain ⟨ρ, ρ1, ρ2⟩ : ∃ ρ, c * ρ ≤ t ∧ t ≤ 2 * c * ρ := by
    refine ⟨t / c, Nat.mul_div_le _ _, ?_⟩
    nlinarith only [Nat.div_pos (show c ≤ t by omega) c1, Nat.lt_mul_div_succ t c1, c1]
  have ρt : ρ ≤ t := (Nat.le_mul_of_pos_left _ c1).trans ρ1
  have key (i : ℕ) : ∀ j, i + j = ρ → ∃ P' : CountedTileSet, P'.Fits (numLegs h w) ((3 * K + 5) * t + G * i) (2 ^ (c * i) * n) ∧
      P'.Size h w ((2 ^ (2 * K * c)) ^ j * (h * numLegs h w)) ∧ Whole P' ∧
      ∀ x, P'.value h w x ≡ P.value h w x [PMOD (p : ℝ)] := by
    induction i with
    | zero =>
      intro j hj
      obtain rfl : j = ρ := by omega
      refine ⟨P, fits_mono hP (by nlinarith only [Nat.zero_le (K * t), Nat.zero_le t]) (by simp),
        size_mono (size_of_fits hP) (le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))), hW, fun x => by simp⟩
      rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by nlinarith only [Nat.mul_le_mul_left K ρ2])
    | succ i ih =>
      intro j hj
      obtain ⟨P₁, f1, s1, w1, v1⟩ := ih (j + 1) (by omega)
      rw [pow_succ', mul_assoc _ (_ ^ j)] at s1
      have n1 : n ≤ 2 ^ (c * i) * n := Nat.le_mul_of_pos_left _ (by positivity)
      have cj : c * j ≤ t := le_trans (by gcongr; omega) ρ1
      obtain ⟨P₂, f2, s2, w2, v2⟩ := H h w _ _ _ P₁ (by omega) (by rw [add_mul]; omega)
        (le_trans (by rw [add_mul _ G]; gcongr; omega) (h3.trans (hn.trans n1)))
        (le_trans (by gcongr; omega) (Nat.le_mul_of_pos_left (h * numLegs h w) (by positivity)))
        (by grw [hb, h16, ← pow_mul, ← pow_add, ← pow_add]
            exact Nat.pow_le_pow_right two_pos (by nlinarith only [Nat.mul_le_mul_left K cj, Nat.zero_le (G * i), Nat.zero_le t]))
        f1 s1 w1
      exact ⟨P₂, fits_mono f2 (le_of_eq (by ring)) (by grw [hc]; exact le_of_eq (by ring)), s2, w2,
        fun x => (v2 x).trans (v1 x)⟩
  obtain ⟨P', f, s, v⟩ := key ρ 0 rfl
  refine ⟨P', fits_mono f ?_ (by gcongr), by simpa using s, v⟩
  grw [ρt, ← add_mul]; exact (Nat.le_self_pow three_ne_zero _).trans (by omega)

end RamanujanBound.HardFields.Seed

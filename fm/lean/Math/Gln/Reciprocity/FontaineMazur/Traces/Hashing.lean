import Gln.Reciprocity.FontaineMazur.Traces.Information

noncomputable section

open Function Finset Real CatZeroCone EuclideanCone
open scoped RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Traces

namespace Hash

open scoped Classical

variable {A B K α β : Type} [Fintype A] [Fintype B] [Fintype K]

def collision (U : B → α) : ℝ := 𝔼 b, 𝔼 b', if U b' = U b then 1 else 0

theorem collision_congr {U : B → α} {V : B → β} (h : ∀ x y, U x = U y ↔ V x = V y) :
    collision U = collision V := by simp only [collision, h]

theorem expect_ite (p : B → Prop) [DecidablePred p] :
    (𝔼 b, if p b then 1 else 0 : ℝ) = Nat.card {b // p b} / Nat.card B := by
  simp [Fintype.expect_eq_sum_div_card, Fintype.card_subtype]

theorem collision_eq (U : B → α) :
    collision U = 𝔼 b, (Nat.card {b' // U b' = U b} / Nat.card B : ℝ) := by
  simp only [collision, expect_ite]

theorem collision_eq_card (U : B → α) :
    collision U = Nat.card {b : B × B // U b.1 = U b.2} / Nat.card B ^ 2 := by
  rw [collision, ← expect_product', univ_product_univ, expect_ite, Nat.card_prod, sq, Nat.cast_mul]
  simp only [eq_comm]

theorem expect_comp (U : B → K) (f : K → ℝ) :
    𝔼 b, f (U b) = ∑ a, Nat.card {b // U b = a} / Nat.card B * f a := by
  simp only [← expect_ite, expect_mul, ← expect_sum_comm]
  simp

variable [Nonempty B] [Nonempty K]

theorem sum_sq (U : B → K) :
    ∑ a, (Nat.card {b // U b = a} / Nat.card B - (Nat.card K : ℝ)⁻¹) ^ 2 =
      collision U - (Nat.card K : ℝ)⁻¹ := by
  have one := expect_comp U fun _ => 1
  simp only [Fintype.expect_const, mul_one] at one
  have : (0 : ℝ) < Nat.card K := mod_cast Nat.card_pos
  rw [collision_eq, expect_comp U fun a => Nat.card {b // U b = a} / Nat.card B]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← one, ← sq, sum_const,
    card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
  field_simp
  ring

theorem inv_card_le (U : B → K) : (Nat.card K : ℝ)⁻¹ ≤ collision U :=
  sub_nonneg.1 (sum_sq U ▸ by positivity)

theorem inv_card_le' (U : B → α) : (Nat.card B : ℝ)⁻¹ ≤ collision U := by
  rw [collision_eq, ← one_div]
  refine le_expect univ_nonempty fun b _ => ?_
  have : Nonempty {b' // U b' = U b} := ⟨⟨b, rfl⟩⟩
  gcongr
  exact mod_cast Nat.card_pos

theorem exists_balanced (U : B → K) {n : ℕ} (card : Nat.card B = Nat.card K * n) {Λ : ℝ}
    (pos : 0 < Λ) : ∃ e : B ≃ K × Fin n,
    1 - Λ / 2 * (Nat.card K * collision U - 1) - Λ⁻¹ / 2 ≤ 𝔼 b, if (e b).1 = U b then 1 else 0 := by
  obtain ⟨e₀⟩ : Nonempty (B ≃ K × Fin n) := Finite.card_eq.1 (by rw [card, Nat.card_prod, Nat.card_fin])
  let T := Σ a : K, Fin (min n (Nat.card {b // U b = a}))
  let i : T ↪ B := (Embedding.sigmaMap (.refl K) fun a => (Fin.castLEEmb (min_le_right ..)).trans
    (Finite.equivFin {b // U b = a}).symm.toEmbedding).trans (Equiv.sigmaFiberEquiv U).toEmbedding
  let j : T ↪ K × Fin n := (Embedding.sigmaMap (β' := fun _ => Fin n) (.refl K) fun _ =>
    Fin.castLEEmb (min_le_left ..)).trans (Equiv.sigmaEquivProd ..).toEmbedding
  have hi (t : T) : U (i t) = (j t).1 := ((Finite.equivFin {b // U b = t.1}).symm _).2
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (e₀ ∘ i) j (e₀.injective.comp i.injective) j.injective
  refine ⟨e₀.trans σ, ?_⟩
  have le : Nat.card T ≤ Nat.card {b // ((e₀.trans σ) b).1 = U b} :=
    Nat.card_le_card_of_injective (fun t => ⟨i t, (congrArg Prod.fst (hσ t)).trans (hi t).symm⟩)
      fun _ _ e => i.injective (congrArg Subtype.val e)
  have hK : (0 : ℝ) < Nat.card K := mod_cast Nat.card_pos
  have hB : (0 : ℝ) < Nat.card B := mod_cast Nat.card_pos
  have share : (n / Nat.card B : ℝ) = (Nat.card K : ℝ)⁻¹ := by
    field_simp
    exact mod_cast (mul_comm ..).trans card.symm
  have term (x : ℝ) : (Nat.card K : ℝ)⁻¹ - Λ / 2 * Nat.card K * (x - (Nat.card K : ℝ)⁻¹) ^ 2 -
      Λ⁻¹ / 2 / Nat.card K ≤ min (Nat.card K : ℝ)⁻¹ x := by
    refine le_min ?_ ?_
    · rw [sub_sub]
      exact sub_le_self _ (by positivity)
    · field_simp
      nlinarith [sq_nonneg (Λ * (Nat.card K * x - 1) + 1)]
  grw [expect_ite, ← le, Nat.card_sigma, Nat.cast_sum, sum_div]
  simp only [Nat.card_fin, Nat.cast_min, ← min_div_div_right hB.le, share]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun a _ => term _)
  simp only [sum_sub_distrib, ← mul_sum, sum_sq, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card]
  field_simp

theorem exists_hash [Nonempty A] [AddCommGroup K] [Fintype α] (Z : A → B → K × α) : ∃ f : α → K,
    (𝔼 a, collision fun b => (Z a b).1 + f (Z a b).2) ≤ 𝔼 a, collision (Z a) + (Nat.card K : ℝ)⁻¹ := by
  have two (x y : K × α) : (𝔼 f : α → K, if x.1 + f x.2 = y.1 + f y.2 then 1 else 0) ≤
      (if x = y then 1 else 0) + (Nat.card K : ℝ)⁻¹ := by
    by_cases e : x.2 = y.2
    · simp only [e, add_left_inj, Fintype.expect_const, Prod.ext_iff, and_true]
      simp
    have shift (c : K) : (𝔼 f : α → K, if c = y.1 + f y.2 - (x.1 + f x.2) then 1 else 0 : ℝ) =
        𝔼 f : α → K, if x.1 + f x.2 = y.1 + f y.2 then 1 else 0 :=
      Fintype.expect_equiv (.addRight (Pi.single x.2 c)) _ _ fun f => by
        simp [Ne.symm e, eq_sub_iff_add_eq', add_assoc]
    have := Fintype.sum_congr _ _ shift
    rw [← expect_sum_comm] at this
    simp only [sum_ite_eq', mem_univ, if_true, Fintype.expect_const, sum_const, card_univ,
      nsmul_eq_mul, Fintype.card_eq_nat_card] at this
    rw [eq_inv_of_mul_eq_one_right this.symm]
    exact le_add_of_nonneg_left (by positivity)
  refine (exists_le_of_expect_le (s := univ) univ_nonempty ?_).imp fun _ => And.right
  simp only [collision, expect_comm (univ : Finset (α → K))]
  refine (expect_le_expect fun a _ => expect_le_expect fun b _ => expect_le_expect fun b' _ =>
    two (Z a b') (Z a b)).trans (le_of_eq ?_)
  simp only [expect_add_distrib, Fintype.expect_const]
  congr!

theorem entropy_le (U : B → K) (a : K) :
    univ.entropy U ≤ log 2 + (1 - 𝔼 b, if U b = a then 1 else 0) * log (Nat.card K) := by
  have hK : (0 : ℝ) < Nat.card K := mod_cast Nat.card_pos
  refine (entropy_le_expect univ_nonempty (t := univ) (by simp)
    (fun x => log 2 + (1 - if x = a then 1 else 0) * log (Nat.card K)) ?_).trans_eq ?_
  · refine (sum_le_sum (g := fun x => (if x = a then 2⁻¹ else 0) + (Nat.card K : ℝ)⁻¹ * 2⁻¹)
      fun x _ => ?_).trans (by norm_num [sum_add_distrib])
    rw [exp_neg, exp_add, exp_log two_pos]
    split_ifs
    · simp
    · rw [sub_zero, one_mul, exp_log hK, zero_add, mul_inv_rev]
  · simp only [expect_add_distrib, ← expect_mul, expect_sub_distrib, Fintype.expect_const]

theorem exists_near (P : Points) [Nonempty A] [AddCommGroup K] {Z : A × B → α} (hZ : IsUniform Z)
    (dvd : Nat.card K ∣ Nat.card (Set.range Z)) (dvd' : Nat.card K ∣ Nat.card B) {Λ : ℝ} (pos : 0 < Λ)
    (rare : Nat.card K * (𝔼 a, collision fun b => Z (a, b)) ≤ Λ⁻¹ ^ 2) :
    ∃ U : A × B → K, IsIndependent Prod.fst U ∧ dist (P.info Z) (P.info U) ^ 2 ≤
      logRange Z - log (Nat.card K) + 4 * (log 2 + Λ⁻¹ * log (Nat.card K)) := by
  obtain ⟨m, hm⟩ := dvd
  obtain ⟨n, hn⟩ := dvd'
  have hK : (0 : ℝ) < Nat.card K := mod_cast Nat.card_pos
  obtain ⟨e⟩ : Nonempty (Set.range Z ≃ K × Fin m) :=
    Finite.card_eq.1 (by rw [hm, Nat.card_prod, Nat.card_fin])
  obtain ⟨Y, onto, same⟩ : ∃ Y : A × B → K × Fin m, Surjective Y ∧ ∀ x y, Z x = Z y ↔ Y x = Y y :=
    ⟨e ∘ Set.rangeFactorization Z, e.surjective.comp Set.rangeFactorization_surjective,
      fun x y => by simp [Set.rangeFactorization]⟩
  obtain ⟨f, hf⟩ := exists_hash fun a b => Y (a, b)
  simp only [← fun a => collision_congr fun b b' => same (a, b) (a, b')] at hf
  let V (x : A × B) : K := (Y x).1 + f (Y x).2
  have frame : IsFrame (fun x : K × Fin m => x.1 + f x.2) Prod.snd :=
    ⟨fun x y => ⟨(x.1 + f x.2 - f y.2, y.2), by simp, rfl⟩,
      fun x y a b => Prod.ext (by simpa [b] using a) b⟩
  have hV : IsUniform V := frame.left.comp (hZ.congr same) onto
  have size : logRange V = log (Nat.card K) := logRange_of_surjective fun k => by
    have r := (Y (Classical.arbitrary _)).2
    exact (onto (k - f r, r)).imp fun x hx => by simp [V, hx]
  choose g hg using fun a => exists_balanced (fun b => V (a, b)) hn pos
  let U (x : A × B) : K := (g x.1 x.2).1
  have indep : IsIndependent Prod.fst U :=
    (isUniform_id.isIndependent isUniform_fst).comp_equiv ((Equiv.refl A).prodShear g)
  have mostly : 1 - (𝔼 x, if U x - V x = 0 then 1 else 0) ≤ Λ⁻¹ := by
    have := expect_le_expect (s := univ) fun a _ => hg a
    simp only [expect_sub_distrib, ← mul_expect, Fintype.expect_const] at this
    have few : Nat.card K * (𝔼 a, collision fun b => V (a, b)) - 1 ≤ Λ⁻¹ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hf hK.le
      rw [mul_add, mul_inv_cancel₀ hK.ne'] at this
      linarith
    rw [← univ_product_univ, expect_product]
    simp only [sub_eq_zero]
    linarith [mul_le_mul_of_nonneg_left few pos.le, show Λ * Λ⁻¹ ^ 2 = Λ⁻¹ by field_simp]
  have near := P.dist_info_sq_le_entropy indep.right hV (fun x => U x - V x)
    fun _ _ => Points.eq_iff_eq_of_sub_eq
  grw [entropy_le _ 0, mostly] at near
  have mono := P.inner_info_mono U hZ (U := V) fun x y e => by simp only [V, (same x y).1 e]
  refine ⟨U, indep, ?_⟩
  rw [dist_sq_eq, P.norm_info_sq hV, size] at near
  rw [dist_comm, dist_sq_eq, P.norm_info_sq hZ]
  linarith

def error (ℓ : ℕ) (t Λ : ℝ) : ℝ := 4 * t / Λ + 2 * Λ + 4 + log ℓ

end Hash

namespace Points

open Hash

variable (P : Points) {Ω A B α β : Type} [Finite Ω] [Nonempty Ω] [Fintype A] [Nonempty A] [Fintype B]
  [Nonempty B] {ℓ i j : ℕ} {c Λ : ℝ}

theorem exists_isIndependent_fst (hℓ : 1 < ℓ) {Z : A × B → α} (hZ : IsUniform Z)
    (values : Nat.card (Set.range Z) = ℓ ^ i) (seeds : Nat.card B = ℓ ^ j) (hΛ : 1 ≤ Λ)
    (rare : (𝔼 a, collision fun b => Z (a, b)) ≤ exp (-c)) :
    ∃ U : A × B → ℕ, IsIndependent Prod.fst U ∧
      dist (P.info Z) (P.info U) ^ 2 ≤ logRange Z - c + error ℓ (logRange Z) Λ := by
  have := Fintype.ofFinite (Set.range Z)
  have pos : 0 < Λ := by linarith
  have hlog := log_le_self pos.le
  have log_eq : log (exp c / Λ ^ 2) = c - 2 * log Λ := by
    rw [log_div (by positivity) (by positivity), log_exp, log_pow, Nat.cast_ofNat]
  rw [error]
  obtain small | large := lt_or_ge (exp c / Λ ^ 2) 1
  · refine ⟨fun _ => 0, isUniform_id.isIndependent (isUniform_const 0), ?_⟩
    rw [info_const, ← EuclideanCone.norm_def, P.norm_info_sq hZ]
    have := logRange_nonneg Z
    linarith [log_neg (by positivity) small, log_natCast_nonneg ℓ,
      show 0 ≤ 4 * logRange Z / Λ by positivity]
  obtain ⟨k, le, lt⟩ := exists_nat_pow_near large (y := (ℓ : ℝ)) (mod_cast hℓ)
  have : NeZero ℓ := ⟨by omega⟩
  have dvd (n : ℕ) (h : ∀ a, ((ℓ ^ n : ℕ) : ℝ)⁻¹ ≤ collision fun b => Z (a, b)) : ℓ ^ k ∣ ℓ ^ n := by
    have := (le_expect univ_nonempty fun a _ => h a).trans rare
    rw [exp_neg, inv_le_inv₀ (by positivity) (exp_pos c)] at this
    exact (Nat.pow_dvd_pow_iff_pow_le_pow (by omega)).2
      (mod_cast (le.trans (div_le_self (exp_pos c).le (one_le_pow₀ hΛ))).trans this)
  have dvd₁ : ℓ ^ k ∣ Nat.card (Set.range Z) := values ▸ dvd i fun a => values ▸
    (inv_card_le fun b => Set.rangeFactorization Z (a, b)).trans_eq
      (collision_congr fun _ _ => Subtype.ext_iff)
  obtain ⟨U, indep, near⟩ := exists_near P (K := ZMod (ℓ ^ k)) hZ (by rwa [Nat.card_zmod])
    (by rw [Nat.card_zmod, seeds]; exact dvd j fun a => seeds ▸ inv_card_le' _) pos
    (by
      grw [rare, Nat.card_zmod, Nat.cast_pow, le, exp_neg]
      exact le_of_eq (by field_simp))
  have same (x y) : U x = U y ↔ (U x).val = (U y).val := (ZMod.val_injective _).eq_iff.symm
  refine ⟨_, indep.congr (fun _ _ => .rfl) same, ?_⟩
  have upper : log (ℓ ^ k : ℕ) ≤ logRange Z :=
    log_le_log (by positivity) (Nat.cast_le.2 (Nat.le_of_dvd Nat.card_pos dvd₁))
  have lower := log_le_log (by positivity) lt.le
  rw [log_eq, pow_succ, log_mul (by positivity) (by positivity), ← Nat.cast_pow] at lower
  rw [Nat.card_zmod] at near
  rw [← P.info_congr same, div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_left upper (inv_pos.2 pos).le, log_two_lt_d9]

theorem exists_isIndependent (hℓ : ℓ.Prime) (card : Nat.card Ω = ℓ ^ i) {Z : Ω → α} {W : Ω → β}
    (hZ : IsUniform Z) (hW : IsUniform W) (hΛ : 1 ≤ Λ)
    (rare : ∀ x, Nat.card {y // W y = W x ∧ Z y = Z x} ≤ exp (-c) * Nat.card {y // W y = W x}) :
    ∃ U : Ω → ℕ, IsIndependent W U ∧
      dist (P.info Z) (P.info U) ^ 2 ≤ logRange Z - c + error ℓ (logRange Z) Λ := by
  have := Fintype.ofFinite (Set.range W)
  obtain ⟨n, e, he⟩ := hW.exists_equiv
  rw [← Nat.card_congr e] at card
  obtain ⟨i', -, values⟩ := (Nat.dvd_prime_pow hℓ).1 (card ▸ (hZ.comp_equiv e).card_range_dvd)
  obtain ⟨j, -, seeds⟩ := (Nat.dvd_prime_pow hℓ).1 (Dvd.intro_left _ ((Nat.card_prod ..).symm.trans card))
  have count (a : Set.range W) (p : Ω → Prop) :
      Nat.card {b // p (e (a, b))} = Nat.card {y // W y = a ∧ p y} := by
    refine Nat.card_eq_of_bijective (fun b => ⟨e (a, b), he _, b.2⟩) ⟨fun b b' h => ?_, ?_⟩
    · exact Subtype.ext (congrArg Prod.snd (e.injective (congrArg Subtype.val h)))
    · rintro ⟨y, h, h'⟩
      obtain ⟨⟨a', b⟩, rfl⟩ := e.surjective y
      obtain rfl : a' = a := Subtype.ext ((he (a', b)).symm.trans h)
      exact ⟨⟨b, h'⟩, rfl⟩
  obtain ⟨U, indep, near⟩ := P.exists_isIndependent_fst (c := c) hℓ.one_lt (hZ.comp_equiv e) values seeds hΛ
    (expect_le univ_nonempty fun a _ => by
      rw [collision_eq]
      refine expect_le univ_nonempty fun b _ => (div_le_iff₀ (mod_cast Nat.card_pos)).2 ?_
      rw [count a (Z · = _), ← Nat.card_subtype_true (α := Fin _), count a fun _ => True]
      simpa only [he, and_true] using rare (e (a, b)))
  refine ⟨_, (indep.comp_equiv e.symm).congr (fun x y => ?_) fun _ _ => .rfl, ?_⟩
  · rw [← Subtype.val_inj, ← he, ← he]
    simp
  · rw [logRange_comp e.surjective, ← P.dist_relabel e] at near
    simpa only [relabel_info, Equiv.apply_symm_apply] using near

theorem noise_inner_infoSubWhole_le_of_isIndependent {γ : Type} {Z : Ω → α} {W : Ω → β} {U : Ω → γ}
    (hZ : IsUniform Z) (h : IsIndependent W U) :
    ⟪P.info Z, P.noise W⟫ ≤ dist (P.info Z) (P.info U) ^ 2 - logRange Z := by
  rw [noise_inner_infoSubWhole_right, dist_sq_eq, P.mass_info hZ, P.norm_info_sq hZ, P.norm_info_sq h.right]
  linarith [P.inner_info_add_inner_info_le Z h, P.inner_info_le U Z,
    EuclideanCone.inner_comm (P.info U) (P.info Z)]

theorem noise_inner_info_infoSubWhole_le (hℓ : ℓ.Prime) (card : Nat.card Ω = ℓ ^ i) {Z : Ω → α} {W : Ω → β}
    (hZ : IsUniform Z) (hW : IsUniform W) (hΛ : 1 ≤ Λ)
    (rare : ∀ x, Nat.card {y // W y = W x ∧ Z y = Z x} ≤ exp (-c) * Nat.card {y // W y = W x}) :
    ⟪P.info Z, P.noise W⟫ ≤ -c + error ℓ (logRange Z) Λ := by
  obtain ⟨U, indep, near⟩ := P.exists_isIndependent hℓ card hZ hW hΛ rare
  linarith [P.noise_inner_infoSubWhole_le_of_isIndependent hZ indep]

end Points

end FontaineMazurTheory.Traces

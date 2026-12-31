import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.Local
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Gluing.Points
open Real Finset NumberField MeasureTheory

variable {m b : ℕ} {Z : Finset (Fin m → Qbar)}

theorem base_zero : (AlgebraicPrime.base 0).p = 0 := AlgebraicPrime.base_p (.inl rfl)

def sz (Z : Finset (Fin m → Qbar)) : ℝ := ∑ z ∈ Z, (1 + lam (.base 0) z)

theorem card_le_sz (Z : Finset (Fin m → Qbar)) : Z.card ≤ sz Z := by
  simpa [sz, sum_add_distrib] using sum_nonneg fun z _ => lam_nonneg _ z

theorem sz_nonneg (Z : Finset (Fin m → Qbar)) : 0 ≤ sz Z := (Nat.cast_nonneg _).trans (card_le_sz Z)

structure Cycle (X : Set (Fin m → Qbar)) (Z : Finset (Fin m → Qbar)) (b : ℕ) : Prop where
  mem : ∀ z ∈ Z, z ∈ X
  stable (σ : GalQ) : ∀ z ∈ Z, σ ∘ z ∈ Z
  den (v : AlgebraicPrime) : v.p.Prime → ∀ z ∈ Z, ∀ k, v.abs (z k) ≤ exp (kap v b)

theorem isIntegral_of_abs_le {x : Qbar} (h : ∀ v : AlgebraicPrime, v.p.Prime → v.abs x ≤ 1) : IsIntegral ℤ x := by
  let J : Ideal (𝓞 Qbar) :=
    { carrier := {c | IsIntegral ℤ (x * c)}
      zero_mem' := by simp [isIntegral_zero]
      add_mem' := fun p q => by simpa [mul_add] using IsIntegral.add p q
      smul_mem' := fun c _ p => by simpa [mul_left_comm x] using c.isIntegral_coe.mul p }
  by_contra n
  obtain ⟨P, max, le⟩ := J.exists_le_maximal (J.ne_top_iff_one.2 (by simpa [J]))
  have : NeZero P := ⟨Ring.ne_bot_of_isMaximal_of_not_isField max fun f => Int.not_isField <|
    isField_of_isIntegral_of_isField (algebraMap ℤ (𝓞 Qbar)).injective_int f⟩
  have pr := Nat.absNorm_under_prime P
  obtain ⟨v, e, mem⟩ := AlgebraicPrime.exists_of_ideal pr P (Int.absNorm_under_mem P)
  obtain ⟨c, int, one, hc⟩ := AlgebraicPrime.exists_mul_isIntegral (e ▸ pr) (h v (e ▸ pr))
  exact ((mem ⟨c, int⟩).1 (le hc)).ne one

theorem abs_den_le {v : AlgebraicPrime} {x : Qbar} (hv : v.p.Prime) (hb : b ≠ 0) (h : v.abs x ≤ exp (kap v b)) : v.abs (b * x) ≤ 1 := by
  have pos := v.abs.pos (x := (b : Qbar)) (by simpa)
  rwa [kap_finite hv, exp_neg, exp_log pos, ← one_div, le_div_iff₀' pos, ← map_mul] at h

@[to_additive] theorem prod_stable {α M : Type} [CommMonoid M] {s : Finset α} {τ : α → α} (inj : τ.Injective)
    (h : ∀ a ∈ s, τ a ∈ s) (f : α → M) : ∏ a ∈ s, f (τ a) = ∏ a ∈ s, f a := by
  conv_rhs => rw [← map_eq_of_subset (f := ⟨τ, inj⟩) (s := s) (by simpa [subset_iff] using h), prod_map]
  rfl

def arch (x : Qbar) : ℝ := ∫ g, log⁺ ((g • AlgebraicPrime.base 0).abs x) ∂haar

theorem arch_conj (σ : GalQ) (x : Qbar) : arch (σ x) = arch x := by
  rw [arch, ← integral_mul_left_eq_self _ σ]
  simp [mul_smul, arch]

theorem sum_arch {α : Type} (s : Finset α) (c : α → Qbar) (τ : GalQ → α → α) (inj : ∀ σ, (τ σ).Injective)
    (h : ∀ σ, ∀ a ∈ s, τ σ a ∈ s) (eq : ∀ σ a, c (τ σ a) = σ (c a)) :
    ∑ a ∈ s, arch (c a) = ∑ a ∈ s, log⁺ ((AlgebraicPrime.base 0).abs (c a)) := by
  unfold arch
  rw [← integral_finsetSum _ fun a _ =>
    (((AlgebraicPrime.locConst_abs (c a)).map posLog).isLocallyConstant _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)]
  simp [← eq, fun σ => sum_stable (inj σ) (h σ) fun a => log⁺ ((AlgebraicPrime.base 0).abs (c a))]

theorem logHeight_le {K : Type} [Field K] [NumberField K] {x : K} (hb : b ≠ 0) (h : IsIntegral ℤ (b * x)) :
    log (Height.mulHeight₁ x) ≤ ∑ φ : K →+* ℂ, (log b + log⁺ ‖φ x‖) := by
  classical
  have le : Height.mulHeight₁ x ≤ ∏ v : InfinitePlace K, (b * max 1 (v x)) ^ v.mult := by
    conv_lhs => rw [← mul_div_cancel_left₀ x (Nat.cast_ne_zero.2 hb : (b : K) ≠ 0)]
    rw [Height.mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq (by simp [hb])]
    refine (mul_le_of_le_one_right (prod_nonneg fun v _ => pow_nonneg (iSup_nonneg fun _ => apply_nonneg v _) _) ?_).trans ?_
    · refine (finprod_induction (· ∈ unitInterval) unitInterval.one_mem (fun _ _ => unitInterval.mul_mem) fun v =>
        ⟨iSup_nonneg fun _ => apply_nonneg v _, ciSup_le fun i => ?_⟩).2
      have : IsIntegral ℤ (![b * x, b] i) := by fin_cases i; exacts [h, isIntegral_natCast b]
      rw [← v.norm_embedding_eq]
      exact FinitePlace.norm_le_one _ v.maximalIdeal ⟨_, this⟩
    · gcongr with v
      · exact fun v _ => pow_nonneg (iSup_nonneg fun _ => apply_nonneg v _) _
      · exact iSup_nonneg fun _ => apply_nonneg v _
      · exact ciSup_le fun i => by fin_cases i <;> simp [Nat.pos_of_ne_zero hb]
  refine (log_le_log (Height.mulHeight₁_pos _) le).trans_eq ?_
  rw [log_prod fun _ _ => by positivity, ← sum_fiberwise univ (InfinitePlace.mk (K := K))]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (g := fun _ => log b + log⁺ (v x)) fun φ m => by rw [← (mem_filter.1 m).2]; rfl, sum_const,
    InfinitePlace.card_filter_mk_eq, log_pow, posLog_eq_log_max_one (apply_nonneg _ _), nsmul_eq_mul,
    log_mul (by simpa) (by positivity)]

open IntermediateField in
theorem absLogHeight_le {x : Qbar} (hb : b ≠ 0) (h : IsIntegral ℤ (b * x)) : absLogHeight₁ x ≤ log b + arch x := by
  have i : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral _
  have := adjoin.finiteDimensional i
  have : NumberField ℚ⟮x⟯ := {}
  obtain ⟨ι, hι⟩ := AlgebraicPrime.exists_complex base_zero
  rw [absLogHeight₁, absMulHeight₁]
  split_ifs
  rw [log_rpow (Height.mulHeight₁_pos _), inv_mul_le_iff₀ (by exact_mod_cast Module.finrank_pos)]
  refine (logHeight_le hb ((isIntegral_algebraMap_iff (B := Qbar)).1 h)).trans_eq ?_
  have key := sum_arch univ (fun φ : ℚ⟮x⟯ →+* Qbar => φ (AdjoinSimple.gen ℚ x)) (fun σ φ => (σ : Qbar →+* Qbar).comp φ)
    (fun σ _ _ e => RingHom.ext fun t => σ.injective congr($e t)) (by simp) fun _ _ => rfl
  have same (φ : ℚ⟮x⟯ →+* Qbar) : arch (φ (AdjoinSimple.gen ℚ x)) = arch x := by
    obtain ⟨σ, h⟩ := exists_gal_comp ι (ComplexEmbedding.lift Qbar (ι.comp φ))
    rw [← arch_conj σ x, ι.injective ((h x).trans (ComplexEmbedding.lift_algebraMap_apply Qbar _ (AdjoinSimple.gen ℚ x)))]
  have bij : Function.Bijective fun φ : ℚ⟮x⟯ →+* Qbar => ι.comp φ := (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun _ _ e => RingHom.ext fun t => ι.injective congr($e t), by simp only [Embeddings.card]⟩
  rw [← bij.sum_comp]
  simp only [RingHom.comp_apply, ← hι, sum_add_distrib, ← key, same, sum_const, card_univ, Embeddings.card, nsmul_eq_mul, mul_add]

theorem Cycle.sum_height {X} (c : Cycle X Z b) (hb : b ≠ 0) : ∑ z ∈ Z, height z ≤ (1 + m * log b) * sz Z := by
  have (k : Fin m) := sum_arch Z (· k) (fun σ z => σ ∘ z) (fun σ => σ.injective.comp_left) c.stable fun _ _ => rfl
  calc _ ≤ ∑ z ∈ Z, (1 + ∑ k, (log b + arch (z k))) := by
        unfold height; gcongr with z hz k
        exact absLogHeight_le hb (isIntegral_of_abs_le fun v hv => abs_den_le hv hb (c.den v hv z hz k))
    _ = sz Z + m * log b * Z.card := by
        simp only [sz, lam, sum_add_distrib]
        simp only [sum_comm (s := Z) (t := (univ : Finset (Fin m)))]
        simp [this]; ring
    _ ≤ _ := by rw [add_mul, one_mul]; gcongr; exact card_le_sz Z

theorem sum_log_primeFactors (hb : b ≠ 0) : ∑ p ∈ b.primeFactors, log p ≤ log b := by
  have pos (p) (h : p ∈ b.primeFactors) : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_mem_primeFactors h
  rw [← log_prod fun p h => (pos p h).ne']
  refine log_le_log (prod_pos pos) ?_
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd b)

theorem Cycle.unramified {X} {ν : ℝ} (c : Cycle X Z b) (hb : b ≠ 0) (lb : log b ≤ ν) (small : sz Z ≤ ν) :
    ∃ S : Finset ℕ, ∑ p ∈ S, log p ≤ ν + ν * (ν * (m * (2 * ν + 1))) ∧ ∀ v : AlgebraicPrime, v.p.Prime → v.p ∉ S → ∀ z ∈ Z,
      (∀ k, v.abs (z k) ≤ 1) ∧ ∀ σ, v.IsInertia σ → σ ∘ z = z := by
  classical
  let d (x y : Qbar) := if x = y then 1 else b * (x - y)
  let δ := ∏ z ∈ Z, ∏ z' ∈ Z, ∏ k, d (z k) (z' k)
  have one (v : AlgebraicPrime) (hv : v.p.Prime) (z) (hz : z ∈ Z) (z') (hz' : z' ∈ Z) (k) : d (z k) (z' k) ∈ v.valuationRingAtPrime hv := by
    simp only [d]; split_ifs
    · simp
    · exact abs_den_le hv hb ((AlgebraicPrime.abs_sub_le_max hv _ _).trans (max_le (c.den v hv z hz k) (c.den v hv z' hz' k)))
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) δ).2 fun σ => by
    have e (x y) : σ (d x y) = d (σ x) (σ y) := by simp [d, apply_ite σ]
    have st := prod_stable (M := Qbar) σ.injective.comp_left (c.stable σ)
    simp only [δ, map_prod, e]
    exact .trans (prod_congr rfl fun z _ => st fun z' => ∏ k, d (σ (z k)) (z' k)) (st fun z => ∏ z' ∈ Z, ∏ k, d (z k) (z' k))
  obtain ⟨N, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (B := Qbar) (x := q)).1 <| hq ▸
    isIntegral_of_abs_le fun v hv => show δ ∈ v.valuationRingAtPrime hv from prod_mem fun z hz => prod_mem fun z' hz' => prod_mem fun k _ => one v hv z hz z' hz' k)
  replace hq : (N : Qbar) = δ := by simpa using hq
  have N0 : N ≠ 0 := Int.cast_ne_zero.1 <| hq.trans_ne <| by
    simp only [δ, prod_ne_zero_iff, d]; intros; split_ifs <;> simp [sub_eq_zero, *]
  have ν0 := (sz_nonneg Z).trans small
  refine ⟨(b * N.natAbs).primeFactors, (sum_log_primeFactors (by positivity)).trans ?_, fun v hv nm z hz => ?_⟩
  · rw [Nat.cast_mul, log_mul (by simpa) (by simpa)]
    refine add_le_add lb ((log_le_iff_le_exp (by simpa)).2 ?_)
    have co (z) (hz : z ∈ Z) (k) : (AlgebraicPrime.base 0).abs (z k) ≤ exp ν := (le_exp_lam _ z k).trans <| exp_le_exp.2 <| by
      linarith [(single_le_sum (f := fun z => 1 + lam (.base 0) z) (fun z _ => by linarith [lam_nonneg (.base 0) z]) hz).trans small]
    calc _ ≤ ∏ z ∈ Z, ∏ z' ∈ Z, ∏ _ : Fin m, exp (2 * ν + 1) := by
          simp only [← abs_int_infinite base_zero, hq, δ, map_prod]
          gcongr with z hz z' hz' k
          simp only [d]; split_ifs
          · simp; linarith
          have h := abs_add_le_two (t := -z' k) (co z hz k) (by simpa using co z' hz' k)
          have h' : (AlgebraicPrime.base 0).abs b ≤ exp ν := by
            simpa using (abs_int_infinite base_zero b).trans_le (le_exp_of_log_le lb)
          rw [map_mul, sub_eq_add_neg]
          refine (mul_le_mul h' h (by positivity) (by positivity)).trans ?_
          rw [← exp_add, ← exp_add, kap_infinite base_zero, exp_le_exp]
          push_cast; linarith [log_two_lt_d9]
      _ ≤ _ := by
          have := (card_le_sz Z).trans small
          simp only [prod_const, ← exp_nat_mul, card_univ, Fintype.card_fin]; gcongr
  · have nd : ¬ v.p ∣ b ∧ ¬ v.p ∣ N.natAbs := by simpa [hv, hv.dvd_mul, hb, N0] using nm
    have int (k) : v.abs (z k) ≤ 1 := by simpa [kap_eq_zero hv nd.1] using c.den v hv z hz k
    refine ⟨int, fun σ hσ => funext fun k => ?_⟩
    by_contra ne
    have e : δ = ∏ x ∈ Z ×ˢ Z ×ˢ univ, d (x.1 x.2.2) (x.2.1 x.2.2) := by simp only [δ, prod_product]
    refine nd.2 (Int.natCast_dvd.1 ((AlgebraicPrime.abs_intCast_lt_iff hv N).1 ?_))
    rw [hq, e, ← prod_erase_mul _ _ (a := (σ ∘ z, z, k)) (by simp [hz, c.stable])]
    refine (abs_mul_le (show _ ∈ v.valuationRingAtPrime hv from prod_mem fun x hx => ?_) le_rfl).trans_lt ?_
    · simp only [mem_erase, mem_product] at hx; exact one v hv _ hx.2.1 _ hx.2.2.1 _
    · simp only [d, ne, ↓reduceIte, map_mul, AlgebraicPrime.abs_natCast_eq_one hv nd.1, one_mul]
      exact hσ.abs_lt (int k)

end ShtukaTheory.Gluing.Points

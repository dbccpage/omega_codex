import Gln.GaussianModel.MaassForms.Descent.Counting.Pigeonhole

noncomputable section
namespace Maass.Descent.Counting
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset Filter Topology Real

variable {Ω Ω' k₀ R : Lin} [World Ω] [World Ω'] [Tensor k₀] [Complete k₀] [Tensor R] {c : SitedFieldEmbedding k₀ R} {ρ : SitedFieldEmbedding R Ω} {ρ' : SitedFieldEmbedding R Ω'}
  {φ : Frobenius R} {N V X Y Z : Sys R} {ν δ η ε T s M : ℝ}

theorem deg_eq_zero (h : IsRealisation c ρ) (h' : IsRealisation c ρ') (z : N.deg ρ = 0) : N.deg ρ' = 0 := by
  obtain ⟨K, k⟩ := h.exists_minimiser N.kernel zero_le_two
  have l := k.le ⟨h.bdl N.kernel, (div_eq_zero_iff.1 z).resolve_right (target_pos.2 (N.is_kernel.map_ne_top ρ)).ne'⟩
  rw [cost_hullFunctional_map, cost_hullFunctional_map, cost, cost, excess_self₃] at l
  have e : c K = N.kernel := dist_le_zero.1 (by rw [dist_eq_two_mul_excess]; linarith)
  rw [Sys.deg, ← e, degree, (h'.neutral K).2, zero_div]

variable [IsRich k₀]

theorem exists_layer (h : IsRealisation c ρ) (y : PigeonholeEntropyBounds ρ δ T V) (hT : 0 < T) (d : 0 < V.deg ρ) (l : N.deg ρ + T ≤ s) (small : η + δ ≤ 1)
    (sharp : (N * V).ent ρ + log s < N.ent ρ + log (V.deg ρ) + η) : ∃ X : Sys R, ∃ ν ≥ 1, Above ν (ρ X.kernel) ∧ X.deg ρ + T ≤ 4 * s ∧
      (X * V).ent ρ + log (X.deg ρ + T) ≤ log ν + log (V.deg ρ) + η := by
  have p : 0 < s := by linarith [h.deg_nonneg N]
  have n := mt (of_tame_layers h (V := V) (b := log (V.deg ρ) - log s + η + 1 - T / s) (inv_pos.2 p).le · N)
    (not_le.2 (by linear_combination sharp + (div_le_one p).2 l))
  push Not at n
  obtain ⟨X, ν, hν, a, n⟩ := n
  have q : 0 < X.deg ρ + T := by linarith [h.deg_nonneg X]
  have u := log_le_sub_one_of_pos (div_pos q p)
  have v := log_le_sub_one_of_pos (half_pos (div_pos q p))
  rw [log_div (div_pos q p).ne' two_ne_zero] at v
  rw [log_div q.ne' p.ne'] at u v
  exact ⟨X, ν, hν, a, (div_le_iff₀ p).1 (by linear_combination 2 * (n + v + y.log_le h hT d hν a + small + log_le_sub_one_of_pos two_pos)),
    by linear_combination n + u⟩

theorem log_add_le {x y : ℝ} (p : 0 < x) (q : 0 ≤ y) (l : y ≤ δ * x) : log (x + y) ≤ log x + δ := by
  rw [log_le_iff_le_exp (by positivity), exp_add, exp_log p]; nlinarith [add_one_le_exp δ]

theorem hasMultiplicity (h : IsRealisation c ρ) (y : PigeonholeEntropyBounds ρ δ T Y) (z : PigeonholeEntropyBounds ρ δ T Z) (hT : 0 < T) (hδ : 0 < δ) (hε : 0 < ε)
    (small : δ ≤ min ε 1 ^ 2 / 200) (hν : 1 ≤ ν) (a : Above ν (ρ X.kernel)) (lo : X.deg ρ + T ≤ δ * Y.deg ρ) (hi : Y.deg ρ ≤ δ * Z.deg ρ)
    (sharp : (X * (Y * Z)).ent ρ + log (X.deg ρ + T) ≤ log ν + log ((Y * Z).deg ρ) + 4 * δ) :
    HasMultiplicity ε (ρ (X * Y).kernel) (ν / (exp δ * (X.deg ρ + T)) * Y.deg ρ) := by
  have q : 0 < X.deg ρ + T := by linarith [h.deg_nonneg X]
  have dY := (mul_pos_iff_of_pos_left hδ).1 (q.trans_le lo)
  have dZ := (mul_pos_iff_of_pos_left hδ).1 (dY.trans_le hi)
  have p := lt_min hε one_pos
  have δ1 : δ ≤ 1 / 200 := by nlinarith [min_le_right ε 1]
  obtain ⟨m0, l, e⟩ := y.mul_harm h hT dY hν a
  have m2 : 2 ≤ ν / (exp δ * (X.deg ρ + T)) * Y.deg ρ := by
    have : exp δ ≤ 2 := (exp_bound_div_one_sub_of_interval hδ.le (by linarith)).trans ((div_le_iff₀ (by linarith)).2 (by linarith))
    field_simp
    linarith [mul_le_mul_of_nonneg_right this q.le, mul_le_mul_of_nonneg_right δ1 dY.le, mul_le_mul_of_nonneg_right hν dY.le]
  generalize ν / (exp δ * (X.deg ρ + T)) * Y.deg ρ = m at *
  have u := z.ent_le h hT dZ (N := X * Y) (s := Y.deg ρ + (X.deg ρ + T)) (by rw [h.deg_mul]; linarith)
  rw [← mul_assoc, h.deg_mul, add_comm (Y.deg ρ)] at sharp
  have v : (X * Y).ent ρ ≤ log m + 8 * δ := by linarith [log_add_le dY q.le lo, log_add_le dZ dY.le hi]
  obtain ⟨i, j⟩ := ((profile_profile (ρ (X * Y).kernel)).jensen (by linarith)).2 _ m2 p (min_le_right ..)
    (by simp only [Sys.ent, Sys.embeddedProfile, entropy] at v l; linarith)
  have t := target_pos.2 ((X * Y).is_kernel.map_ne_top ρ)
  have := min_le_left ε 1
  exact ⟨(le_div_iff₀ t).1 (le_trans (by gcongr) i), (div_le_iff₀ t).1 (j.trans (by gcongr))⟩

variable [Sheaves Ω] [Places Ω] [Sheaves Ω'] [Places Ω']

theorem exists_base (h : IsTame c φ ρ) {S : Set (Sys R)} (f : S.Finite) {Q : Sys R} (m : Q ∈ Submonoid.closure S) (d : 0 < Q.deg ρ)
    (hM : 0 < M) (hε : 0 < ε) : ∃ᶠ i : ℕ in atTop, ∃ X : Sys R, X.deg ρ ≤ ε * φ.q ^ i ∧ ∃ u > 0,
      ∀ Y ∈ Submonoid.closure S, ∀ Z ∈ Submonoid.closure S, ∀ n : ℕ, Y * Z = Q ^ n → n ≤ M * φ.q ^ i → φ.q ^ i ≤ M * Y.deg ρ →
        HasMultiplicity ε (ρ (X * Y).kernel) (u * Y.deg ρ) := by
  have r := realises h
  have q0 := one_pos.trans φ.one_lt
  obtain ⟨δ, hδ, small⟩ := exists_between (show 0 < min ε 1 ^ 2 / 200 by positivity)
  have δ1 : δ ≤ 1 / 200 := by nlinarith [min_le_right ε 1, lt_min hε one_pos]
  obtain ⟨T, hT, y⟩ := exists_pigeonholeEntropyBounds r f hδ
  obtain ⟨C, hC, H⟩ := pigeonhole h h Q
  have big {x : ℝ} (p : 0 < x) (y : ℝ) : ∀ᶠ n : ℕ in atTop, y ≤ x * n := (tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop y
  obtain ⟨K, K0, K1, K2⟩ := ((eventually_gt_atTop 0).and ((big hδ (8 * Q.deg ρ * M)).and (big hε (8 * Q.deg ρ)))).exists
  obtain ⟨L, hL⟩ := exists_nat_ge (M * φ.q * K)
  obtain ⟨L', L0, L1⟩ := ((eventually_gt_atTop 0).and (big hδ (L + 1))).exists
  refine frequently_atTop.2 fun i₀ => ?_
  obtain ⟨a, ⟨N, dN, -, sharp⟩, a0, a1, a2⟩ := ((H δ hδ (L + L')).and_eventually
    ((eventually_gt_atTop 0).and ((big (mul_pos hδ d) (C + T)).and (big (Nat.cast_pos.2 K0) (φ.q ^ i₀))))).exists
  obtain ⟨i, lo, hi⟩ := exists_nat_pow_near (x := (K * a : ℝ)) (mod_cast Nat.mul_pos K0 a0) φ.one_lt
  have ad : 0 < a * Q.deg ρ := by positivity
  obtain ⟨X, ν, hν, ab, dX, sharp⟩ := exists_layer r (y _ (pow_mem m ((L + L') * a))) hT (by rw [r.deg_pow]; positivity) (N := N)
    (s := a * Q.deg ρ + (C + T)) (η := 4 * δ) (by linarith) (by linarith) (by
      rw [r.deg_pow, Nat.cast_mul, mul_assoc, log_mul (by positivity) ad.ne']
      linarith [log_add_le (δ := δ) ad (add_nonneg hC hT.le) (by linarith), log_add_le (δ := δ) (x := (L + L' : ℕ)) (by positivity) zero_le_one
        (by push_cast; linarith [mul_nonneg hδ.le L.cast_nonneg, L.cast_nonneg (α := ℝ)])])
  have dX : X.deg ρ + T ≤ 8 * (a * Q.deg ρ) := by linarith [mul_le_mul_of_nonneg_right δ1 ad.le]
  have := r.deg_nonneg X
  refine ⟨i + 1, (pow_le_pow_iff_right₀ φ.one_lt).1 (a2.trans hi.le), X,
    by linarith [mul_le_mul_of_nonneg_right K2 a.cast_nonneg, mul_lt_mul_of_pos_left hi hε], ν / (exp δ * (X.deg ρ + T)), by positivity,
    fun Y mY Z mZ n e hn hY => ?_⟩
  have le : (n : ℝ) ≤ L * a := by
    rw [pow_succ] at hn; linarith [mul_le_mul_of_nonneg_left lo (mul_pos hM q0).le, mul_le_mul_of_nonneg_right hL a.cast_nonneg]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show n ≤ L * a from mod_cast le)
  refine hasMultiplicity r (y Y mY) (y _ (mul_mem (mul_mem mZ (pow_mem m k)) (pow_mem m (L' * a)))) hT hδ hε small.le hν ab ?_ ?_ ?_
  · exact dX.trans (le_of_mul_le_mul_left
      (by linarith [mul_le_mul_of_nonneg_right K1 a.cast_nonneg, mul_lt_mul_of_pos_left (hi.trans_le hY) hδ]) hM)
  · have e := congr(Sys.deg ρ $e)
    rw [r.deg_mul, r.deg_pow] at e ⊢; push_cast
    linarith [r.deg_nonneg Z, mul_nonneg hδ.le (r.deg_nonneg (Z * Q ^ k)), mul_le_mul_of_nonneg_right le d.le, mul_le_mul_of_nonneg_right L1 ad.le]
  · rwa [← mul_assoc Y, ← mul_assoc Y, e, ← pow_add, ← pow_add, ← hk, ← add_mul]

theorem deg_cross (h : IsTame c φ ρ) (h' : IsTame c φ ρ') (Y Z : Sys R) : Y.deg ρ * Z.deg ρ' ≤ Z.deg ρ * Y.deg ρ' := by
  have r := realises h
  have r' := realises h'
  have y' := r'.deg_nonneg Y
  have d := r.deg_nonneg (Y * Z)
  suffices Y.deg ρ * (Y * Z).deg ρ' ≤ (Y * Z).deg ρ * Y.deg ρ' by rw [r.deg_mul, r'.deg_mul] at this; linarith
  rcases (r.deg_nonneg Y).eq_or_lt' with e | y
  · rw [e, zero_mul]; positivity
  rcases (r'.deg_nonneg (Y * Z)).eq_or_lt' with e | d'
  · rw [e, mul_zero]; positivity
  have lim := (show Continuous fun δ => exp δ ^ 3 * (1 + δ + δ ^ 2) * ((Y * Z).deg ρ + δ) * (Y.deg ρ' + δ * ((Y * Z).deg ρ' + δ)) by
    fun_prop).tendsto' 0 ((Y * Z).deg ρ * Y.deg ρ') (by simp)
  refine ge_of_tendsto (lim.comp tendsto_inv_atTop_nhds_zero_nat) ((eventually_gt_atTop 0).mono fun K K0 => ?_)
  have hδ : 0 < (K : ℝ)⁻¹ := by positivity
  obtain ⟨C, -, H⟩ := pigeonhole h h' (Y * Z)
  obtain ⟨T, hT, u⟩ := exists_pigeonholeEntropyBounds r (Set.toFinite {Y, Z}) hδ
  obtain ⟨T', hT', v⟩ := exists_pigeonholeEntropyBounds r' (Set.toFinite {Y, Z}) hδ
  obtain ⟨a, ⟨X, x, x', sharp⟩, a0, a1⟩ := ((H _ hδ (K + K ^ 2)).and_eventually
    ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_ge_atTop (C + T + T')))).exists
  have mY : Y ∈ Submonoid.closure {Y, Z} := Submonoid.subset_closure (by simp)
  have mZ : Z ∈ Submonoid.closure {Y, Z} := Submonoid.subset_closure (by simp)
  have p : 0 < (K ^ 2 * a : ℕ) * (Y * Z).deg ρ' := by positivity
  have l : (K ^ 2 * a : ℕ) * (Y * Z).deg ρ' ≤ (Z ^ (K * a) * (Y * Z) ^ (K ^ 2 * a)).deg ρ' := by
    rw [r'.deg_mul (Z ^ _), r'.deg_pow (Y * Z)]; exact le_add_of_nonneg_left (r'.deg_nonneg _)
  have u := (u _ (pow_mem mY (K * a))).ent_le r hT (by rw [r.deg_pow]; positivity) (N := X) (s := a * ((Y * Z).deg ρ + (K : ℝ)⁻¹)) (by linarith)
  have v := (v _ (mul_mem (pow_mem mZ _) (pow_mem (mul_mem mY mZ) _))).ent_le r' hT' (p.trans_le l) (N := X * Y ^ (K * a))
    (s := a * ((Y * Z).deg ρ' + (K : ℝ)⁻¹ + K * Y.deg ρ')) (by rw [r'.deg_mul X, r'.deg_pow]; push_cast; linarith)
  rw [mul_assoc X, ← mul_assoc (Y ^ _), ← mul_pow, ← pow_add, ← add_mul, r'.ent_eq r, r'.ent_eq r] at v
  rw [r.deg_pow] at u
  have w : (K * a : ℕ) * Y.deg ρ * ((K ^ 2 * a : ℕ) * (Y * Z).deg ρ') ≤
      exp (K : ℝ)⁻¹ ^ 3 * ((K + K ^ 2 : ℕ) + 1) * (a * ((Y * Z).deg ρ + (K : ℝ)⁻¹)) * (a * ((Y * Z).deg ρ' + (K : ℝ)⁻¹ + K * Y.deg ρ')) := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) p.ne']
    conv_rhs => rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
    rw [log_pow, log_exp, Nat.cast_ofNat]; linarith [log_le_log p l]
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < K ^ 3 * a ^ 2 by positivity)
  rw [Function.comp]
  generalize exp (K : ℝ)⁻¹ = E at w ⊢
  convert w using 1 <;> push_cast <;> field_simp; ring

theorem exists_scale (h : IsTame c φ ρ) (h' : IsTame c φ ρ') : ∃ l > 0, ∀ N : Sys R, N.deg ρ' = l * N.deg ρ := by
  have r := realises h
  have r' := realises h'
  by_cases! n : ∀ N : Sys R, N.deg ρ = 0
  · exact ⟨1, one_pos, fun N => by rw [deg_eq_zero r r' (n N), n, mul_zero]⟩
  obtain ⟨Y, n⟩ := n
  refine ⟨_, div_pos ((r'.deg_nonneg Y).lt_of_ne' (mt (deg_eq_zero r' r) n)) ((r.deg_nonneg Y).lt_of_ne' n), fun N => ?_⟩
  field_simp; linarith [deg_cross h h' Y N, deg_cross h h' N Y]

instance counting : Counting where
  base {Ω k₀ R} _ _ _ _ _ _ _ {c φ ρ} Y {M ε} h top hM hε := by
    classical
    have r := realises h
    let S := Y.attach.image fun A => Sys.of A.1 (ne_of_mem_of_not_mem A.2 top)
    have mon {α : Type} [Fintype α] {B : α → R.Sub Unit} (copy : ∀ a, ∃ g, ∃ A ∈ Y, B a = perm g A) (i : Pairwise fun a b => Indep (B a) (B b)) :
        ∃ V ∈ Submonoid.closure (S : Set (Sys R)), ∃ Z ∈ Submonoid.closure (S : Set (Sys R)), V * Z = (∏ N ∈ S, N) ^ Fintype.card α ∧
          V.Is (univ.sup B) ∧ V.deg ρ = ∑ a, degree (ρ (B a)) := by
      have H (a) : ∃ N ∈ S, N.Is (B a) := let ⟨g, A, m, e⟩ := copy a; ⟨_, mem_image_of_mem _ (mem_attach Y ⟨A, m⟩), g, e⟩
      choose N m b using H
      exact ⟨∏ a, N a, prod_mem fun a _ => Submonoid.subset_closure (m a), ∏ a, ∏ N ∈ S.erase (N a), N,
        prod_mem fun a _ => prod_mem fun N m => Submonoid.subset_closure (mem_of_mem_erase m),
        by simp [← prod_mul_distrib, mul_prod_erase S (fun N => N) (m _)], Sys.is_prod _ b i, by simp [r.deg_prod, r.deg_eq (b _)]⟩
    rcases (r.deg_nonneg (∏ N ∈ S, N)).eq_or_lt' with z | d
    · refine .of_forall fun i => ?_
      have q := pow_pos (one_pos.trans φ.one_lt) i
      refine ⟨⊥, Sys.is_one.ne_top, by simp [degree]; positivity, 1, one_pos, fun α _ B copy _ i _ l => ?_⟩
      obtain ⟨V, -, Z, -, e, -, d⟩ := mon copy i
      have e := congr(Sys.deg ρ $e)
      rw [r.deg_mul, r.deg_pow, z, d] at e
      exfalso; nlinarith [r.deg_nonneg Z]
    refine (exists_base h S.finite_toSet (prod_mem fun N m => Submonoid.subset_closure m) d hM hε).mono ?_
    rintro i ⟨X, x, u, p, H⟩
    refine ⟨X.kernel, X.is_kernel.ne_top, x, u, p, fun α _ B copy iX i hn l => ?_⟩
    obtain ⟨V, v, Z, z, e, b, d⟩ := mon copy i
    rw [← d] at l ⊢
    exact (X * V).is_kernel.transfer (P := (HasMultiplicity ε · _))
      (X.is_kernel.mul b (Indep.symm ((Apart X.kernel).finsetSup fun a _ => (iX a).symm))) HasMultiplicity.perm (H V v Z z _ e hn l)
  scale {Ω Ω' k₀ R} _ _ _ _ _ _ _ _ _ _ {c φ ρ ρ'} h h' := by
    have r := realises h
    have r' := realises h'
    obtain ⟨l, p, H⟩ := exists_scale h h'
    have one (A : R.Sub Unit) : ht (ρ' A) = l * ht (ρ A) := by
      rcases eq_or_ne A ⊤ with rfl | n
      · simp
      have := H (.of A n)
      rwa [r.deg_eq (Sys.is_of n), r'.deg_eq (Sys.is_of n), degree, degree, ρ.rk_eq, ρ'.rk_eq, mul_div, div_left_inj' (target_pos.2 n).ne'] at this
    refine ⟨l, p, fun ι _ A => ?_⟩
    cases isEmpty_or_nonempty ι
    · simp [show A = ⊥ from le_bot_iff.1 fun x _ => Lin.Sub.mem_bot.2 (Subsingleton.elim ..)]
    obtain ⟨Φ, k, -⟩ := (rich_top (Ω := k₀)).packings ι
    obtain ⟨g, i⟩ := exists_indep A (c Φ)
    rw [← c.map_perm] at i
    have k := (k.hom (perm g).toHom).hom c.toHom
    have := one (pack (c (perm g Φ)) A)
    rwa [Hom.map_pack, Hom.map_pack, (k.hom ρ.toHom).ht_pack (r.neutral _) (r.bdl A) (i.imp fun _ o => ⟨ρ.on o.1, ρ.on o.2⟩),
      (k.hom ρ'.toHom).ht_pack (r'.neutral _) (r'.bdl A) (i.imp fun _ o => ⟨ρ'.on o.1, ρ'.on o.2⟩), mul_div,
      div_left_inj' (Nat.cast_ne_zero.2 Nat.card_pos.ne')] at this

end Maass.Descent.Counting

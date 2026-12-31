import Gln.GaussianModel.RankTwo.GenericSurface.Bases.ProductComparison

noncomputable section
namespace RankTwoForms.Bases
open GaussianFoundations GaussianFoundations.Galois Maass Finset

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X B : Sys Ω} {q Λ Λ' : ℝ} {N A A' : Ω.Sub Unit} {J K : ℕ → Ω.Sub Unit} {S : Set Site} {m : ℕ}

theorem exists_stair (z : 0 ≤ Λ) (z' : 0 ≤ Λ') (a : On S A) (a' : On Sᶜ A') (hK : ∀ l, k (K l) ∧ On S (K l) ∧ K (l + 1) ≤ K l)
    (hJ : ∀ l, k (J l) ∧ On Sᶜ (J l) ∧ J l ≤ J (l + 1) ∧ J l ≤ N) (last : K m ≤ A) : ∃ Z, k Z ∧ K 0 ⊓ J 0 ≤ Z ∧ Z ≤ K 0 ⊓ N ∧
      ∑ l ∈ range m, (rawHull k Λ' (K l ⊓ J l) (A ⊔ K (l + 1) ⊔ A') - Λ * exc (K l ⊓ J l) (A ⊔ K (l + 1) ⊔ A')) ≤
        rawHull k Λ' Z (A ⊔ A') - Λ * exc Z (A ⊔ A') := by
  induction m generalizing K J with
  | zero => exact ⟨_, k.inf (hK 0).1 (hJ 0).1, le_rfl, inf_le_inf_left _ (hJ 0).2.2.2, by
      simpa [exc, sup_of_le_right (show K 0 ⊓ J 0 ≤ A ⊔ A' by order)] using unnormalisedHull_nonneg z'⟩
  | succ m ih =>
  obtain ⟨Z, c, lo, hi, s⟩ := ih (fun l => hK (l + 1)) (fun l => hJ (l + 1)) last
  obtain ⟨ck, ok, lk⟩ := hK 0
  obtain ⟨cj, oj, lj, ln⟩ := hJ 0
  refine ⟨K 0 ⊓ J 0 ⊔ Z, Class.sup _ (k.inf ck cj) c, le_sup_left, by order, ?_⟩
  have h := (add_le_add le_rfl (unnormalisedHull_mono (N := K 0 ⊓ J 0) (A := A ⊔ K (0 + 1) ⊔ A') z' le_rfl le_sup_left (by order))).trans
    (unnormalisedHull_add_quot c z' le_sup_right (A ⊔ A'))
  have r := excess_mono₃ (le_refl (K 0 ⊓ J 0)) (show A ⊔ A' ⊔ K (0 + 1) ⊓ J 0 ≤ A ⊔ A' ⊔ Z by order)
  rw [Hulls.exc_sup_eq_sub_of_le (inf_le_inf_right _ lk), excess_inf_sup_of_on_compl₂ ok a oj a', excess_inf_sup_of_on_compl₂ (hK _).2.1 a oj a'] at r
  rw [sum_range_succ', Hulls.excess_sup_eq_add₅, excess_inf_sup_of_on_compl₂ ok (Class.sup _ a (hK _).2.1) oj a', Hulls.exc_sup_eq_sub_of_le lk]
  linear_combination s + h + Λ * r

theorem Below.rank_mul {ε p p'} (b : Below k ε p p') (n : k N) (z : 0 ≤ Λ) :
    exc N A * padHull k p (sys N A) Λ ≤ exc N A * (padHull k p' (sys N A) Λ + ε * Λ) :=
  (exc_nonneg N A).eq_or_lt.elim (fun e => by simp [← e]) fun r => mul_le_mul_of_nonneg_left (b _ (by simp [n, r]) Λ z) r.le

variable [Complete Ω]

theorem Chain.sum_piece_le_slice_unnormalizedHull_sub (L : Chain k F X q) (n : k N) (z : 0 ≤ Λ) (le : Λ ≤ Λ') (hJ : ∀ l, k (J l) ∧ J l ≤ J (l + 1) ∧ J l ≤ N) :
    ∑ l ∈ range m, ((L.piece l * sys (J l) A).raw k Λ' - Λ * (L.piece l * sys (J l) A).rank) ≤
      (L.slice 0 m * sys N A).raw k Λ' - (L.slice 0 m * sys N A).raw k Λ := by
  obtain ⟨-, -, S, s, o, -⟩ := X.exists_apart (Option.elim · X.kernel L.step)
  obtain ⟨-, -, T, t, o', -⟩ := X.exists_apart (Sum.elim J ![N, A])
  obtain ⟨g, d⟩ := Site.exists_disjoint t s
  replace o' (i) := On.compl (On.image (o' i) g) d
  have e (a b i) := sys_mul (o (some a)) (Class.sup _ (o none) (o (some b))) (o' i) (o' (.inr 1))
  simp only [sys_perm] at e
  obtain ⟨Z, c, -, hi, h⟩ := exists_stair (K := L.step) (J := fun l => perm g (J l)) (N := perm g N) (A := X.kernel ⊔ L.step m) (A' := perm g A) z (z.trans le)
    (Class.sup _ (o none) (o (some m))) (o' (.inr 1)) (fun l => ⟨L.step_mem l, o (some l), L.step_anti l.le_succ⟩)
    (fun l => ⟨k.perm_mem g (hJ l).1, o' (.inl l), by simpa using (hJ l).2⟩) le_sup_right
  have b := unnormalisedHull_sub_le_of_le c (k.inf (L.step_mem 0) (k.perm_mem g n)) z le hi (X.kernel ⊔ L.step m ⊔ perm g A)
  grw [unnormalisedHull_le_mul c z, ← h] at b
  rw [show L.slice 0 m * sys N A = _ from e 0 m (.inr 0), Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull]
  refine (sum_congr rfl fun l a => ?_).trans_le b
  rw [show L.piece l * sys (J l) A = _ from e l (l + 1) (.inl l), sup_assoc X.kernel (L.step m), sup_of_le_right (L.step_anti (mem_range.1 a))]
  simp

theorem Chain.stair (L : Chain k F X q) (b : B.Over k F) (n : k N) (z : 0 ≤ Λ) (le : Λ ≤ Λ') (hJ : ∀ l, k (J l) ∧ J l ≤ J (l + 1) ∧ J l ≤ N) (m A) :
    ∑ l ∈ range m, L.w l * (exc (J l) A * ((L.piece l * B * sys (J l) A).hull k Λ' - Λ)) ≤
      (∑ l ∈ range m, L.w l) * (exc N A * ((L.slice 0 m * B * sys N A).hull k Λ' - (L.slice 0 m * B * sys N A).hull k Λ)) := by
  obtain ⟨P, Q, S, -, o, p, q, e⟩ := B.exists_apart (Sum.elim J ![N, A])
  have kp := (Sys.over_sys.1 (e ▸ b)).1
  have h := L.sum_piece_le_slice_unnormalizedHull_sub (m := m) (A := A ⊔ Q) (J := (J · ⊓ P)) (k.inf n kp) z le fun l =>
    ⟨k.inf (hJ l).1 kp, inf_le_inf_right _ (hJ l).2.1, inf_le_inf_right _ (hJ l).2.2⟩
  have f {C} (c : On S C) : sys (C ⊓ P) (A ⊔ Q) = B * sys C A := by rw [mul_comm, ← e, sys_mul (A := A) c (o (.inr 1)) p q]
  have r {C Λ} (c : k C) (z : 0 ≤ Λ) (i j) := Sys.rank_mul_hull (X := L.slice i j * B * sys C A)
    (Sys.source_mem_mul (Sys.source_mem_mul (L.slice_in ..).1 b.1) (by simpa)) z
  simp only [@f N (o (.inr 0)), fun l => @f (J l) (o (.inl l)), ← mul_assoc, ← r n z, ← r n (z.trans le), ← r (hJ _).1 (z.trans le), Sys.rank_mul, Sys.rank_sys] at h
  have x0 := L.over.pos; have b0 := b.pos
  convert div_le_div_of_nonneg_right h (mul_pos x0 b0).le using 1
  · rw [sum_div]; exact sum_congr rfl fun l _ => by unfold w; field
  · rw [range_eq_Ico, L.sum_w m.zero_le]; field

theorem Spanning.Between.hull_le {h : Fin 2 → Height k F} {C} {A : Spanning h C} {ε η P d a κ R e : ℝ} {p p' : Sys Ω × ℝ} {W : Sys Ω} (β : A.Between ε η P q d a p)
    (op : p.1.Over k F) (op' : p'.1.Over k F) (p0 : 0 < p.2) (p1 : 0 < p'.2)
    (low : ∀ l ∈ β.good, Below k ε p' (β.L.piece l * A.prod β.s', q ^ l / d ^ 2)) (o : W.Over k F) (ε0 : 0 ≤ ε) (e0 : 0 ≤ e) (d0 : 0 < d) (k0 : 0 < κ) (R0 : 0 ≤ R)
    (P0 : 0 < P) (z : 0 ≤ Λ) (le : Λ ≤ R * (q ^ m / d ^ 2)) (mn : m ≤ β.L.n + 1) (big : q ^ m ≤ P * ∑ l ∈ range m, β.L.w l * q ^ l)
    (up : ∀ K : Sys Ω, K.IsSub k W → padHull k p W (P * R) ≤ K.rank / W.rank * padHull k p K (P * R) + (W.size - K.size) / W.rank / κ + e)
    (lo : ∀ K : Sys Ω, K.IsSub k W → W.hull k (R * κ) / κ ≤ K.rank / W.rank * padHull k p' K R + (W.size - K.size) / W.rank / κ + e) :
    (A.prod (β.s + β.s') * W).hull k Λ + ∑ l ∈ range m, β.L.w l * (q ^ l / d ^ 2 * (min (Λ / (q ^ l / d ^ 2)) R - W.hull k (min (Λ / (q ^ l / d ^ 2)) R * κ) / κ)) ≤
      Λ + q ^ m / d ^ 2 * (2 * e + ε * R * (P + 2)) := by
  have mean := β.mean m mn big; have sub := β.sub; have most := β.most; have b := (A.alg β.s').1; have x := (A.alg β.s).1
  rw [A.prod_add]
  generalize β.L = L, A.prod β.s' = B at *
  have q0 := L.pos; have q1 := L.ratio.le
  obtain ⟨N, Y, rfl⟩ := W.exists_rep
  obtain ⟨n, -, r⟩ := Sys.over_sys.1 o
  obtain ⟨K, J, mK, mJ, KJ, JJ⟩ : ∃ K, ∃ J : ℕ → _, IsMinimiser k (R * κ) N Y K ∧ (∀ l, IsMinimiser k (min (Λ / (q ^ l / d ^ 2)) R * κ) N Y (J l)) ∧
      (∀ l, K ≤ J l) ∧ ∀ l, J l ≤ J (l + 1) := ⟨_, _, isMinimiser n (by positivity) Y, fun l => isMinimiser n (by positivity) Y,
    fun l => minimiser_mono n n (by positivity) (by gcongr; simp) le_rfl le_rfl, fun l => minimiser_mono n n (by positivity) (by gcongr; simp) le_rfl le_rfl⟩
  have norm {C c p Λ} (kc : k C) (l : C ≤ N) (h : ∀ K : Sys Ω, K.IsSub k (sys N Y) → c ≤ K.rank / (sys N Y).rank * padHull k p K Λ +
      ((sys N Y).size - K.size) / (sys N Y).rank / κ + e) : exc N Y * c ≤ exc C Y * padHull k p (sys C Y) Λ + exc N C / κ + e * exc N Y := by
    grw [h _ (Sys.isSub_sys kc l Y), excess_of_ge₂ l]; simp only [Sys.rank_sys, Sys.size_sys]; exact le_of_eq (by field)
  have ua : exc N (Y ⊔ K) * padHull k p (sys N (Y ⊔ K)) (P * R) ≤ exc N K / κ + e * exc N Y := by
    have := norm mK.mem mK.le up
    simp only [padHull, mul_comm p.1] at this ⊢
    linear_combination this + Sys.hull_mul_add_quot (Λ := P * R * p.2) mK.mem n op (by positivity) mK.le Y / p.2
  have lb (l) : exc N K / κ - exc N (J l) / κ - e * exc N Y ≤ exc (J l) (Y ⊔ K) * padHull k p' (sys (J l) (Y ⊔ K)) R := by
    have a := norm (mJ l).mem (mJ l).le lo
    have b := Sys.deficit_mul_quot (Λ := R * p'.2) (mJ l).mem op' (by positivity) (le_sup_left (a := Y) (b := K))
    rw [← mul_div_assoc, Sys.hull_sys, mul_div_cancel₀ _ r.ne', mK.eq] at a
    simp only [padHull, mul_comm p'.1, Hulls.exc_sup_eq_sub_of_le (KJ l)] at a b ⊢
    linear_combination a + b / p'.2 + R * exc K Y * (div_self p1.ne' - div_self k0.ne')
  have ql {l} (a : l ∈ range m) := pow_le_pow_right₀ q1 (mem_range.1 a).le
  have good := L.sum_good (f := fun l => q ^ l / d ^ 2 * (exc N K / κ - exc N (J l) / κ) - exc (J l) (Y ⊔ K) * (L.piece l * B * sys (J l) (Y ⊔ K)).hull k (R * (q ^ m / d ^ 2)))
    (u := q ^ m / d ^ 2 * ((e + ε * R) * exc N Y)) (v := q ^ m / d ^ 2 * (R * exc N Y)) sub most (range_mono mn) (by positivity) (by positivity) (fun l a g => by
      have b := (lb l).trans ((low l g).rank_mul (mJ l).mem R0)
      have := exc_nonneg (J l) (Y ⊔ K)
      have u : 0 < q ^ l / d ^ 2 := by positivity
      grw [← ql a]; dsimp only [padHull] at b
      generalize q ^ l / d ^ 2 = v at u b
      linear_combination v * (b + ε * R * excess_mono₃ (mJ l).le (le_sup_left (a := Y) (b := K))) +
        exc (J l) (Y ⊔ K) * mul_div_cancel₀ ((L.piece l * B * sys (J l) (Y ⊔ K)).hull k (R * v)) u.ne') fun l a => by
      have c : exc N K / κ ≤ R * exc N Y := by grw [div_le_iff₀ k0, mK.corank_le, ← exc_nonneg K Y]; linarith
      grw [← mul_nonneg (exc_nonneg (J l) _) (Sys.hull_nonneg (by positivity)), c, ← exc_nonneg N (J l), ← ql a]; simp
  have st := L.stair b n z le (fun l => ⟨(mJ l).mem, JJ l, (mJ l).le⟩) m (Y ⊔ K)
  have s := add_le_add good st
  simp only [← sum_add_distrib, ← mul_add (L.w _)] at s
  grw [← L.mean_le (f := fun l => q ^ l / d ^ 2 * (min (Λ / (q ^ l / d ^ 2)) R - (sys N Y).hull k (min (Λ / (q ^ l / d ^ 2)) R * κ) / κ) * exc N Y +
    q ^ l * (exc N K / κ / d ^ 2) - Λ * exc N (Y ⊔ K)) fun l _ _ => by
      have c := (le_div_iff₀ (by positivity)).1 (min_le_left (Λ / (q ^ l / d ^ 2)) R)
      have e := (mJ l).eq
      rw [← Sys.raw_sys_eq_unnormalisedHull, o.raw_eq_rank_mul_hull, Sys.rank_sys] at e
      rw [Hulls.exc_sup_eq_sub_of_le (KJ l), Hulls.exc_sup_eq_sub_of_le mK.le]
      have := sub_nonneg.2 (excess_mono₃ (mJ l).le (le_refl Y))
      linear_combination (exc N Y - exc (J l) Y) * c - e / κ * (q ^ l / d ^ 2) - q ^ l / d ^ 2 * min (Λ / (q ^ l / d ^ 2)) R * exc (J l) Y * div_self k0.ne'] at s
  simp only [mul_sub (L.w _), mul_add (L.w _), sum_sub_distrib, sum_add_distrib, ← mul_assoc (L.w _), ← sum_mul] at s ⊢
  have sw := L.sum_w m.zero_le
  have μσ := L.mean_le (s := range m) fun _ a _ => ql a
  rw [← range_eq_Ico] at sw
  rw [← sum_mul] at μσ
  generalize ∑ l ∈ range m, L.w l * q ^ l = μ at *
  generalize ∑ l ∈ range m, L.w l = σ at *
  have qm : 0 < q ^ m := by positivity
  have μ0 : 0 < μ := by nlinarith only [qm, big, P0]
  have σ0 : 0 < σ := by nlinarith only [qm, μ0, μσ]
  have σ1 : σ ≤ 1 := by grw [sw, L.rank_slice m.zero_le, div_le_one x.pos, ← exc_nonneg (L.step m)]; simp [Sys.rank]
  have := exc_nonneg N (Y ⊔ K)
  have U : σ * (exc N (Y ⊔ K) * (L.slice 0 m * B * sys N (Y ⊔ K)).hull k (R * (q ^ m / d ^ 2))) ≤ μ / d ^ 2 * (exc N K / κ + e * exc N Y + exc N Y * (ε * (P * R))) := by
    have b := mean.rank_mul (A := Y ⊔ K) (Λ := P * R) n (by positivity)
    nth_grw 2 [← excess_mono₃ (le_refl N) (le_sup_left (a := Y) (b := K))]
    grw [← ua, ← mul_add, ← b, padHull, Sys.hull_mono (Λ := R * (q ^ m / d ^ 2)) (Λ' := P * R * (μ / σ / d ^ 2)) (by positivity)
      (by linear_combination R / d ^ 2 * (big + P * le_div_self μ0.le σ0 σ1))]
    exact le_of_eq (by dsimp only; field)
  have d₁ := Sys.deficit_mul_quot n (Sys.Over.mul (X := L.slice 0 m) ⟨(L.slice_in ..).1, (L.slice_in ..).2, (div_pos_iff_of_pos_right x.pos).1 (sw ▸ σ0)⟩ b) z (le_sup_left (a := Y) (b := K))
  have d₂ : σ * (Λ - (L.slice 0 m * B * sys N Y).hull k Λ) ≤ Λ - (A.prod β.s * B * sys N Y).hull k Λ := by
    rw [sw, div_mul_eq_mul_div, div_le_iff₀' x.pos, Chain.slice, Sys.rank_sys, L.step_zero, mul_assoc, mul_assoc]
    simpa [Sys.rank] using Sys.deficit_mul_quot x.1 (b.mul o) z (le_sup_left (a := (A.prod β.s).kernel) (b := L.step m))
  simp only [mul_comm (sys N _)] at d₁
  refine le_of_mul_le_mul_left ?_ r
  linear_combination s + U + σ * d₁ + exc N Y * d₂ + (e + ε * P * R) * exc N Y / d ^ 2 * (μσ + q ^ m * σ1)

end RankTwoForms.Bases

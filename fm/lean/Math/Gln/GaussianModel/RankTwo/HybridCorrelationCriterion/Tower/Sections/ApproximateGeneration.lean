import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Vanishing
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Existence.PaddingProducts
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.Lemmas
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.Lemmas

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Nagata Stair Finset SubsystemClass
variable {A : Multi} {n : ℕ} [NeZero n] {α : Type} {u : ℕ → ℕ}

noncomputable def outer (X : Fin n → ℕ → Sys (Fun A.k)) : ℕ → Sys (MultiSurfaceFunctions n A.k) := ∏ j, fun i => (Fun.value A.k j).sysMap (X j i)

omit [NeZero n] in
theorem outer_apply (X : Fin n → ℕ → Sys (Fun A.k)) (i) : outer X i = ∏ j, (Fun.value A.k j).sysMap (X j i) := prod_apply ..

omit [NeZero n] in
theorem isOver_value {j : Fin n} {X : Sys (Fun A.k)} (x : X.Over (A.S j).V.const (A.S j).V.field) : ((Fun.value A.k j).sysMap X).Over (A.var n).const (A.var n).field := by
  obtain ⟨N, D, rfl⟩ := X.exists_rep
  rw [Sys.over_sys] at x
  rw [SitedFieldEmbedding.sysMap_sys, Sys.over_sys, A.var_field]; exact ⟨A.const_value x.1, Multi.field_value x.2.1, by simpa using x.2.2⟩

theorem cls_outer {X : Fin n → ℕ → Sys (Fun A.k)} (x : ∀ j : Fin n, (fam (A.ground j) u).Rational (X j)) :
    (A.scaled u n).Rational (outer X) ∧ NS.cls (A.scaled u n) (outer X) = ∑ j, A.lift u j ((fam (A.ground j) u).cls (X j)) := by
  unfold outer
  induction (univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => exact ⟨.one, by simp [NS.cls]⟩
  | cons j s _ h =>
    have r := (A.pull u j).rational (x j)
    rw [prod_cons, sum_cons, NS.cls_mul r h.1, h.2, Multi.lift_cls (x j)]; exact ⟨r.mul h.1, rfl⟩

theorem cls_outer_le {X : Fin n → ℕ → Sys (Fun A.k)} {t : ℝ} (x : ∀ j : Fin n, (fam (A.ground j) u).Rational (X j)) (h : ∀ (j : Fin n) i, (fam (A.ground j) u).deg (X j) i ≤ t) :
    NS.cls (A.scaled u n) (outer X) ≤ (2 * t) • NS.H _ := by
  rw [(cls_outer x).2, NS.H_eq, Fintype.sum_prod_type, smul_sum]
  refine sum_le_sum fun j _ => sub_nonneg.1 ?_
  have t0 := (Varieties.deg_nonneg _ 0).trans (h j 0)
  have sq := Varieties.Nef.dot_nonneg (𝓕 := fam (A.ground j) u) (.cls (X j)) (.cls (X j))
  have deg := Varieties.dot_rulings_cls (x j)
  have le := add_le_add (h j 0) (h j 1)
  refine (Multi.lift_nonneg (j := j) (ξ := (2 * t) • (fam (A.ground j) u).rulings - (fam (A.ground j) u).cls (X j)) ?_ ?_).trans_eq ?_
  · simp [deg]; linarith
  · simp [Varieties.dot_comm ((fam (A.ground j) u).cls (X j)), deg]; nlinarith
  · simp only [map_sub, map_smul, Varieties.rulings, map_sum]
    exact congr(_ • $(sum_congr rfl fun i _ => Multi.lift_ruling (A := A) (u := u) j i) - _)

theorem share_numbers {P σ x w δ : ℝ} {q : ℕ} (big : 16 ≤ P) (hn : n ≤ P) (hq : q ≤ P) (w0 : 0 ≤ w) (hw : w ≤ P) (d0 : 0 ≤ δ) (hd : δ ≤ 2 / P ^ 6) (hx : 1 / P ≤ x) (s0 : 0 ≤ σ) (s1 : σ ≤ 1)
    (h : x - (q + 1) * (n * δ * w) ≤ σ * ((1 + 1 / P ^ 3) ^ (n * 2) * x) + 1 / P ^ 4 * w) : 1 - 9 / P ^ 2 ≤ σ := by
  have p : 0 < P := by linarith
  have x0 : 0 < x := hx.trans_lt' (by positivity)
  have a : (1 + 1 / P ^ 3) ^ (n * 2) ≤ 1 + 4 / P ^ 2 := by
    have : |2 / P ^ 2| ≤ 1 := by rw [abs_of_pos (by positivity), div_le_one (by positivity)]; nlinarith
    replace := le_of_abs_le (Real.abs_exp_sub_one_le this)
    rw [abs_of_pos (by positivity)] at this
    calc _ ≤ Real.exp (1 / P ^ 3) ^ (n * 2) := by gcongr; linarith [Real.add_one_le_exp (1 / P ^ 3)]
      _ ≤ Real.exp (P * 2 * (1 / P ^ 3)) := by rw [← Real.exp_nat_mul]; push_cast; gcongr
      _ = Real.exp (2 / P ^ 2) := by congr 1; field_simp
      _ ≤ _ := by linear_combination this
  have b : (q + 1) * (n * δ * w) + 1 / P ^ 4 * w ≤ 5 / P ^ 2 * x := by
    calc _ ≤ (P + P) * (P * (2 / P ^ 6) * P) + 1 / P ^ 4 * P := by gcongr; linarith
      _ = 5 / P ^ 2 * (1 / P) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  grw [a] at h
  refine le_of_mul_le_mul_right ?_ x0
  linear_combination h + b + mul_le_of_le_one_left (b := 4 / P ^ 2 * x) (by positivity) s1

namespace Factor
variable {K : Fin n → Ground} {O : ∀ j, Origin (K j)} {z : ∀ j, α → Centre (K j) (A.ground j)} {B : Ball} {l : α → ℕ} {R C k m q : ℕ}
  {lam : ∀ j : Fin n, (A.S j).SystemClass₂} {M v W P : ℝ} {S : Fin n → Set Site} (Φ : ∀ j, Factor (O j) (z j) B l R u (lam j) M C k m (S j))

variable (O B l R C k m q lam M v W P) in
structure Sizes : Prop where
  big : 16 ≤ P
  n_le : n ≤ P
  q_le : q ≤ P
  C_pos : 0 < C
  C_le : C ≤ P
  le_W : 16 ≤ W
  W_le : W ^ n ≤ P
  R_eq : R + 1 = P ^ 7
  le_k : P ^ (40 * n) ≤ k
  le_m : k ≤ m
  M_pos : 0 < M
  thin (a) : l a ≤ M
  nef (j) : Surf.Nef (lam j)
  degree (j i) : (lam j).1 i ≤ 2
  vol (j) : Surf.dot (lam j) (lam j) / 2 = v
  v_mem : v ∈ Set.Icc (1 / 2) 4
  mono (j) : MonotoneOn (weights (O j) B R) (.Iio (R + 1))
  weight (j) : ∀ t ≤ R + 1, weights (O j) B R t + 1 ≤ W

theorem cls_power (pos : ∀ i, 0 < u i) (top : Tendsto u 𝒩 atTop) (m0 : 0 < m) (nef : ∀ j, Surf.Nef (lam j)) (M0 : 0 < M) :
    NS.cls (A.scaled u n) (outer fun j => (Φ j).G ^ m) = M • ∑ j, A.pullback u j (lam j) := by
  rw [(cls_outer fun j => (Φ j).norm.1.pow m).2, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Varieties.cls_pow (Φ j).norm.1, map_smul, Multi.lift_of_hasTerms pos top (Φ j).terms ((nef j).smul (by positivity)), map_smul, smul_smul, mul_div_cancel₀ _ (by positivity)]

variable (d : Pairwise fun i j => Disjoint (S i) (S j))
include d

omit [NeZero n] in
theorem source_eq : (fun i => sys (source Φ i) (kernel Φ i)) = (outer fun j => (Φ j).G ^ m) * outer fun j => (Φ j).U := funext fun i => by
  simp only [sys_source Φ d, before, Pi.mul_apply, outer_apply, map_mul, prod_mul_distrib, Pi.pow_apply]

omit [NeZero n] in
theorem jets_eq : (fun i => sys (infFactorValues Φ i ⊓ source Φ i) (jets Φ i)) = (outer fun j => (Φ j).G ^ m) * outer fun j => (Φ j).U' := funext fun i => by
  simp only [sys_jets Φ d, after, Pi.mul_apply, outer_apply, map_mul, prod_mul_distrib, Pi.pow_apply]

variable (h : Sizes O B l R C k m q lam M v W P) (e : Fin q → α) (s : Fin q → Finset (Fin n))

omit d in
include h in
theorem Sizes.pow_le : P ^ 40 ≤ k := (pow_le_pow_right₀ (by linarith [h.big]) (by have := NeZero.pos n; omega)).trans h.le_k

theorem isPart_before : IsPart (A.scaled u n) fun i => subsystemClassMk (vanishing Φ e s i) (source Φ i) (kernel Φ i) :=
  isPart_of_le (source_eq Φ d ▸ (cls_outer fun j => (Φ j).norm.1.pow m).1.mul (cls_outer fun j => (Φ j).rational).1) (const_vanishing Φ e s) fun _ => inf_le_left

include h

theorem le_hull : (M ^ 2 * v) ^ n - ∑ a, (M ^ 2 * v) ^ #(s a)ᶜ * (l (e a) ^ 2) ^ #(s a) * low (fun j => weights (O j) B R) (s a) (R + 1) -
    (M ^ 2) ^ n * ((q + 1) * (n * (2 / P ^ 6) * W ^ n)) ≤
      limShare (A.scaled u n) (fun i => subsystemClassMk (vanishing Φ e s i) (source Φ i) (kernel Φ i)) *
        (A.scaled u n).hull (fun i => sys (vanishing Φ e s i) (kernel Φ i)) ((M ^ 2 * v) ^ n) := by
  have p : 1 ≤ P := by linarith [h.big]
  have ⟨v0, v4⟩ := h.v_mem
  have w := h.le_W
  have M0 := h.M_pos
  have k6 : 1 / (k : ℝ) ≤ 1 / P ^ 6 := one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ p (by omega)).trans h.pow_le)
  have δ : C / (R + 1) + 1 / (k : ℝ) ≤ 2 / P ^ 6 := by grw [h.R_eq, h.C_le, k6]; apply le_of_eq; field_simp; norm_num
  have half : 2 / P ^ 6 ≤ 1 / 2 := by grw [← h.big]; norm_num
  have k2 : 1 / (k : ℝ) ≤ 2 / P ^ 6 := (le_add_of_nonneg_left (by positivity)).trans δ
  have x := isPart_before Φ d e s
  have o : (A.scaled u n).Over fun i => ∏ j, (Fun.value A.k j).sysMap ((Φ j).X i) :=
    ((eventually_all (l := 𝒩)).2 fun j : Fin n => show ∀ᶠ i in 𝒩, ((Φ j).X i).Over _ _ from (Φ j).isOver).mono fun _ o => .prod fun j _ => isOver_value (o j)
  have lo := (Multi.isPad_prod (A := A) (u := u) (fun j => (Φ j).pad) fun j => (Φ j).swallows.soaks (Φ j).pad.box.even.over (Φ j).pad.unit_pos).hull_le_sub (K := fun i => sys (vanishing Φ e s i) (kernel Φ i))
    (c := ∑ a, ((M ^ 2 * v) ^ #(s a)ᶜ * (l (e a) ^ 2) ^ #(s a) * low (fun j => weights (O j) B R) (s a) (R + 1) + (M ^ 2) ^ n * (n * (C / (R + 1) + 1 / k) * W ^ n)))
    (σ := limShare (A.scaled u n) fun i => subsystemClassMk (vanishing Φ e s i) (source Φ i) (kernel Φ i)) (Λ := (M ^ 2 * v) ^ n) o (by positivity)
  simp only [Pi.mul_apply, MultiSurfaceFunctions.prod, ← prod_mul_distrib, ← map_mul, ← padded, ← sys_source Φ d] at lo
  replace lo := lo (by
    filter_upwards [const_vanishing Φ e s, eventually_all.2 fun a => eventually_corank Φ d (e a) (s a) M0 (h.thin _) h.vol (by linarith) (show 1 ≤ W by linarith) h.mono
      (by linarith) fun j t le => by linarith [h.weight j t (by omega)]] with i c few
    refine ⟨Sys.isSub_sys c inf_le_left _, ?_⟩
    rw [Sys.size_sys, Sys.size_sys, Sys.rank_sys, vanishing, ← excess_eq_rank_sub_rank_inf₂, sum_mul, sum_mul]
    exact (Values.excess_univ_inf_le_sum ..).trans (sum_le_sum fun a _ => few a)) (by simpa using x.tendsto)
  have full := Multi.prod_stable_le (A := A) (u := u) (L := fun _ => M ^ 2 * v) (fun j => (Φ j).isOver) fun _ => by positivity
  have pos : 0 ≤ v - 1 / k := by linarith
  replace full := (prod_le_prod₀ (f := fun _ => M ^ 2 * (v - 1 / k)) (fun _ _ => by positivity) fun j _ => by
    simpa only [mul_div_assoc, h.vol, mul_sub, mul_one_div] using (Φ j).full).trans full
  have diff : v ^ n - (v - 1 / k) ^ n ≤ n * (2 / P ^ 6) * W ^ n := by
    grw [le_abs_self (_ - _), abs_pow_sub_pow_le, sub_sub_cancel, abs_of_nonneg pos, abs_of_nonneg (a := v) (by linarith), abs_of_nonneg (a := 1 / (k : ℝ)) (by positivity),
      max_eq_left (sub_le_self _ (by positivity)), mul_comm _ (n : ℝ)]
    gcongr n * ?_ * ?_
    exact (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (n.sub_le 1))
  simp only [MultiSurfaceFunctions.prod, prod_const, card_univ, Fintype.card_fin, sum_add_distrib, sum_const, nsmul_eq_mul] at full lo
  grw [δ] at lo
  rw [mul_pow] at full
  nth_rw 1 [mul_pow]
  linear_combination full + lo + mul_le_mul_of_nonneg_left diff (by positivity : 0 ≤ (M ^ 2) ^ n)

theorem le_share {I} {ν : NS (A.scaled u n)} (pos : ∀ i, 0 < u i) (top : Tendsto u 𝒩 atTop) (ideal : IsIdeal (A.scaled u n) I) (nef : ν.Nef) (le : ν ≤ (4 * M) • NS.H _)
    (eq : M • ∑ j, A.pullback u j (lam j) - divisor (A.scaled u n) I = ν) (lo : (M ^ 2) ^ n / P ≤ ν.vol)
    (hi : ν.vol ≤ (M ^ 2 * v) ^ n - ∑ a, (M ^ 2 * v) ^ #(s a)ᶜ * (l (e a) ^ 2) ^ #(s a) * low (fun j => weights (O j) B R) (s a) (R + 1))
    (zero : localShare (A.scaled u n) I (fun i => subsystemClassMk (vanishing Φ e s i) (source Φ i) (kernel Φ i)) ≤ 0) :
    1 - 9 / P ^ 2 ≤ limShare (A.scaled u n) fun i => subsystemClassMk (vanishing Φ e s i) (source Φ i) (kernel Φ i) := by
  have big := h.big
  have p : 1 ≤ P := by linarith
  have ⟨v0, v4⟩ := h.v_mem
  have w := h.le_W
  have M0 := h.M_pos
  have C0 := h.C_pos
  have pm : P ^ 40 ≤ m := h.pow_le.trans (mod_cast h.le_m)
  have m0 : (0 : ℝ) < m := pm.trans_lt' (by positivity)
  have x := isPart_before Φ d e s
  have G := (cls_outer fun j => (Φ j).norm.1.pow m).1
  have U := (cls_outer fun j => (Φ j).rational).1
  have flat : Flat _ ((outer fun j => (Φ j).G ^ m) * _) (NS.cls _ (outer fun j => (Φ j).G ^ m)) _ :=
    (A.flat_prod u (t := 1 / P ^ 12) (m := m) (fun j => (Φ j).norm) (by positivity) (by positivity) (div_le_one_of_le₀ (one_le_pow₀ p) (by positivity))
      (by calc (100 * n : ℝ) ≤ P ^ 3 * P := mul_le_mul (by grw [← big]; norm_num) h.n_le n.cast_nonneg (by positivity)
            _ = (1 / P ^ 12) ^ 3 * P ^ 40 := by field_simp
            _ ≤ _ := by gcongr)).mul_right U.over
  rw [← source_eq Φ d] at flat
  have up := Flat.hull_le (X := fun i => subsystemClassMk (vanishing Φ e s i) (source Φ i) (kernel Φ i)) (by simpa only [whole_subsystemClassMk] using flat)
    (smul_nonneg (by positivity) NS.H_nonneg) ideal x nef (by rw [cls_power Φ pos top (mod_cast m0) h.nef M0, eq]) (ρ := (12 * M / P ^ 11) • NS.H _) (θ := 1 / P ^ 4) (ε := 1 / P ^ 3)
    (Λ := (M ^ 2 * v) ^ n) (smul_nonneg (by positivity) NS.H_nonneg) (by
      simp only [whole_subsystemClassMk]
      grw [source_eq Φ d, NS.cls_mul G U, add_sub_cancel_left, zero, add_zero, cls_outer_le (fun j => (Φ j).rational) fun j => (Φ j).thin, ← add_smul]
      refine smul_le_smul_of_nonneg_right ?_ NS.H_nonneg
      grw [← (pow_le_pow_right₀ p (by omega : 11 ≤ 40)).trans h.pow_le, h.C_le]; apply le_of_eq; field_simp; norm_num) (by positivity) (by positivity) (by positivity) (by
      have vol (ξ : NS (A.scaled u n)) : Cyc.deg _ ((ξ : Cyc (A.scaled u n)) ^ (n * 2)) = ξ.vol * (n * 2).factorial := by simp [NS.vol, Nat.factorial_ne_zero]
      simp only [Fintype.card_prod, Fintype.card_fin]
      have succ : n * 2 - 1 + 1 = n * 2 := by have := NeZero.pos n; omega
      grw [Cyc.deg_pow_mul_mono nef (NS.nef_H.smul (by positivity)) le _ (.of (NS.nef_H.smul (by positivity))), vol, ← lo]
      rw [NS.coe_smul, NS.coe_smul, smul_pow, smul_mul_smul, ← pow_succ, succ, map_smul, vol, NS.vol_H, one_mul, smul_eq_mul, ← mul_assoc]
      gcongr ?_ * _
      calc _ = (4 * M) ^ (n * 2 - 1 + 1) * (3 / P ^ 11) := by ring
        _ = 16 ^ n * (M ^ 2) ^ n * (3 / P ^ 11) := by rw [succ, pow_mul', ← mul_pow]; ring
        _ ≤ P * (M ^ 2) ^ n * (3 / P ^ 11) := by gcongr; grw [w, h.W_le]
        _ < P * (M ^ 2) ^ n * (P ^ 2 / P ^ 11) := by gcongr; nlinarith
        _ = _ := by field_simp)
  simp only [sub_subsystemClassMk, Fintype.card_prod, Fintype.card_fin] at up
  have M2 : 0 < (M ^ 2) ^ n := by positivity
  obtain ⟨y, hy⟩ : ∃ y, ν.vol = (M ^ 2) ^ n * y := ⟨_, (mul_div_cancel₀ _ M2.ne').symm⟩
  have Λ : 1 / P ^ 4 * (M ^ 2 * v) ^ n ≤ 1 / P ^ 4 * ((M ^ 2) ^ n * W ^ n) := by rw [mul_pow]; gcongr; linarith
  rw [hy] at lo hi up
  refine share_numbers (x := y) big h.n_le h.q_le (by positivity) h.W_le (by positivity) le_rfl (le_of_mul_le_mul_left (by linear_combination lo) M2) x.share_mem.1
    x.share_mem.2 (le_of_mul_le_mul_left ?_ M2)
  linear_combination hi + up + le_hull Φ d h e s + Λ

end Factor
end RankTwoForms.Hybrid

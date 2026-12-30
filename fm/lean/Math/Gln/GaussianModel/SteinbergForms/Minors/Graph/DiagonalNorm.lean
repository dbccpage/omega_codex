import Gln.GaussianModel.SteinbergForms.Minors.Graph.GrothendieckRelation
import Mathlib.RingTheory.Polynomial.Vieta

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half Finset Polynomial Filter
open scoped NNReal

variable [Datum] {ι N : Type} [Fintype ι] [Fintype N] {M : Mesh (ι × Fin 2) (Fin (m + 1))}

theorem exists_side_le (y z : Hs m) : ∃ a ≠ 0, side y z false a ≤ side y z true a := by
  obtain ⟨R, r⟩ := pow_unbounded_of_one_lt (height y ⊔ height z) one_lt_ell
  obtain ⟨S, n, max⟩ := exists_ratio_eq m R
  obtain ⟨a, s, u⟩ := max y (mem_region_iff_height.2 (le_sup_left.trans r.le)) z (mem_region_iff_height.2 (le_sup_right.trans r.le))
  replace n := ne_of_mem_of_not_mem s n
  refine ⟨a, n, ?_⟩
  rw [side, side, Bool.cond_false, Bool.cond_true, le_div_comm₀ (size_pos z n) (capped_pos y z), capped]; exact inf_le_of_left_le u

theorem logGap_le_iff_of_near {y z : Hs m} (near : spread y z = 1) {K} : logGap y z ≤ K ↔ ∀ a, ‖y.form a - z.form a‖₊ ≤ K * ‖z.form a‖₊ := by
  refine (lt_or_ge K 1).elim logGap_le_iff fun l => iff_of_true ((logGap_le_one y z).trans l) fun a => ?_
  grw [← l, sub_eq_add_neg, IsUltrametricDist.nnnorm_add_le_max, nnnorm_neg, SteinbergForms.Lam.spread_eq_one.1 near, max_self, one_mul]

theorem one_le_of_far {y z : Hs m} {Y Z K : ℝ≥0} (far : spread y z ≠ 1) (h : Y ≤ Z) {a} (n : a ≠ 0) (u : ‖z.form a‖₊ * Z ≤ ‖y.form a‖₊ * Y)
    (l : ∀ a, ‖y.form a - z.form a‖₊ ≤ K * (‖y.form a‖₊ * Y ⊔ ‖z.form a‖₊ * Z)) : 1 ≤ K * Y := not_lt.1 fun lt => by
  have k {r s : Cl} (n : r ≠ 0) (q : ‖r - s‖₊ ≤ K * (‖r‖₊ * Y ⊔ ‖s‖₊ * Y)) : ‖r‖₊ = ‖s‖₊ := by
    contrapose! q
    rw [sub_eq_add_neg, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm (by rwa [nnnorm_neg]), nnnorm_neg, ← max_mul, mul_left_comm]
    exact mul_lt_of_lt_one_right (by simp [n]) lt
  rw [k (mt y.form_eq_zero.1 n) (s := z.form a) (by grw [l a, u, max_self, ← le_sup_left])] at u
  obtain rfl := h.antisymm (le_of_mul_le_mul_left u (by simpa))
  exact far (SteinbergForms.Lam.spread_eq_one.2 fun b => (eq_or_ne b 0).elim (by simp +contextual) fun n => k (mt y.form_eq_zero.1 n) (l b))

theorem side_true (y z : Hs m) (a) : side y z true a = ‖y.form a‖₊ * side y z true lastRow := by
  rw [side, side, Bool.cond_true, Bool.cond_true, size, size, form_lastRow, nnnorm_one, one_mul, mul_div_assoc]

theorem side_false (y z : Hs m) (a) : side y z false a = ‖z.form a‖₊ * size z lastRow := by
  rw [side, Bool.cond_false, size, size, form_lastRow, nnnorm_one, one_mul]

theorem logGap_le_iff_joint {y z : Hs m} {Y Z K : ℝ≥0} (e : ∀ a, side y z true a = ‖y.form a‖₊ * Y) (d : ∀ a, side y z false a = ‖z.form a‖₊ * Z) (h : Y ≤ Z) :
    logGap y z ≤ K * Y ↔ ∀ a, ‖y.form a - z.form a‖₊ ≤ K * (‖y.form a‖₊ * Y ⊔ ‖z.form a‖₊ * Z) := by
  by_cases near : spread y z = 1
  · have : side y z true lastRow = side y z false lastRow := by rw [side_congr (size_congr near) rfl, side_self, side_self]
    rw [e, d, form_lastRow, form_lastRow, nnnorm_one, one_mul, one_mul] at this
    exact (logGap_le_iff_of_near near).trans (forall_congr' fun a => by rw [SteinbergForms.Lam.spread_eq_one.1 near, this, max_self, mul_assoc, mul_comm Z])
  obtain ⟨a, n, u⟩ := exists_side_le y z
  rw [logGap_of_far near]; rw [e, d] at u
  exact ⟨fun l a => by grw [sub_eq_add_neg, IsUltrametricDist.nnnorm_add_le_max, nnnorm_neg, ← h, ← max_mul, mul_left_comm, ← l, mul_one], one_le_of_far near h n u⟩

theorem hasNorm_zero {N : Row m → ℝ≥0} {s t : Row m →ₗ[ℚ_[ℓ]] Cl} {μ} (h : ∀ K, μ ≤ K ↔ ∀ a, ‖s a - t a‖₊ ≤ K * N a) : HasNorm N (s - t) 0 μ := by
  simpa [HasNorm] using h

theorem hasNorm_sub {y z : Hs m} (h : joint y z lastRow = size z lastRow) : HasNorm (joint y z) (y.form - z.form) 0 (logGap y z / side y z true lastRow) :=
  hasNorm_zero fun K => by
    rw [joint] at h
    rw [div_le_iff₀ (side_pos y z true lastRow_ne_zero), logGap_le_iff_joint (side_true y z) (side_false y z) (le_sup_left.trans_eq h)]
    exact forall_congr' fun a => by rw [joint, side_true y z a, side_false y z a]

theorem exists_of_linear {φ} (h : φ ∈ M.linear) : ∃ t ∈ verticalIdeal ι, ∀ o : Germ ι, (fun _ => φ, o.res t) ∈ o.deg M 1 := by
  choose t v l using fun x : M.V => exists_hat x .univ
  refine ⟨∑ x, φ (M.pt x) • t x, sum_mem fun x _ => Submodule.smul_of_tower_mem _ _ (v x), fun o => ?_⟩
  obtain ⟨g, l⟩ := (eventually_all.2 (l · o)).exists
  have e (S) : sweep (ι := ι) S .univ = .univ := Set.eq_univ_of_forall fun _ => ⟨1, by simp⟩
  convert sum_mem (t := univ) fun x _ => (o.deg M 1).smul_mem (φ (M.pt x)) (o.lin_le (l x)) using 1
  ext _ p
  exacts [by simp [Prod.fst_sum, e, h p, mul_comm], by simp [Prod.snd_sum]]

theorem Germ.prod_roots {o : Germ ι} {x y : N → _} (a : ∀ i, x i ∈ o.deg M 1) (b : ∀ i, y i ∈ o.deg M 1)
    (same : ∀ γ p, ∃ π : Equiv.Perm N, ∀ i, ∃ k : ℤ, k = (x i).1 γ p - (y (π i)).1 γ p) : ∏ i, (X + C (x i).2) = ∏ i, (X + C (y i).2) := by
  classical
  suffices ∀ k, ∑ t ∈ powersetCard k univ, ∏ i ∈ t, (x i).2 = ∑ t ∈ powersetCard k univ, ∏ i ∈ t, (y i).2 by
    have e (c : N → o.R) := (univ.1.map c).prod_X_add_C_eq_sum_esymm
    simp only [Multiset.map_map, prod_map_val, Function.comp, esymm_map_val, Multiset.card_map] at e
    simp only [e, this]
  rintro (_ | k)
  · simp
  have mem {x : N → _} (a : ∀ i, x i ∈ o.deg M 1) : ∑ t ∈ powersetCard (k + 1) univ, ∏ i ∈ t, x i ∈ o.deg M (k + 1) :=
    sum_mem fun t e => by simpa [deg, mem_powersetCard_univ.1 e] using prod_mem_pow (s := t) fun i _ => a i
  refine sub_eq_zero.1 (.trans (by simp [Prod.snd_sum, Prod.snd_prod]) (deg_eq_zero (sub_mem (mem a) (mem b)) fun γ => M.poly_of_local fun p => ?_))
  have lin {x} (h : x ∈ o.deg M 1) : x.1 γ ∈ M.linear := by
    rw [deg, pow_one] at h
    exact Submodule.span_induction (fun _ h => (h.1 γ).2) (zero_mem _) (fun _ _ _ _ => add_mem) (fun c _ _ => Submodule.smul_mem _ c) h
  obtain ⟨q, near, gen⟩ := M.exists_generic (Set.finite_range fun i : N × N => (x i.1).1 γ - (y i.2).1 γ)
    (Set.range_subset_iff.2 fun _ => sub_mem (lin (a _)) (lin (b _))) p
  obtain ⟨π, int⟩ := same γ q
  have low (t : Finset N) : ∏ i ∈ t, (x i).1 γ ∈ M.poly ℝ #t ∧ ∏ i ∈ t, (x i).1 γ - ∏ i ∈ t, (y (π i)).1 γ ∈ M.polyAt ℝ q (#t - 1) := by
    induction t using Finset.cons_induction with
    | empty => exact ⟨M.const_mem 1, by simp⟩
    | cons i t _ h =>
      simp only [prod_cons, card_cons]
      refine ⟨M.poly_mono (M.mul_mem (M.linear_mem (lin (a i))) h.1), ?_⟩
      have c : (x i).1 γ - (y (π i)).1 γ ∈ M.polyAt ℝ q 0 := ⟨_, M.const_mem _, fun r k => gen _ ⟨(i, π i), rfl⟩ (int i) r (.inl k)⟩
      convert add_mem (M.polyAt_mono (b := (#t + 1 : ℕ) - 1) (M.polyAt_map₂ (.mul ℝ ℝ) c (M.poly_le h.1)))
        (M.polyAt_mono (M.polyAt_map₂ (.mul ℝ ℝ) (M.poly_le (M.linear_mem (lin (b (π i))))) h.2)) using 1
      ext; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, LinearMap.mul_apply']; ring
  refine Exists.imp (fun _ => .imp_right fun e q n => e q (near.trans n)) (?_ : _ ∈ M.polyAt _ q _)
  convert sum_mem (t := powersetCard (k + 1) univ) fun t e => M.polyAt_mono (b := k) (low t).2 (by simp [mem_powersetCard_univ.1 e]) using 1
  simp only [Prod.fst_sub, Prod.fst_sum, Prod.fst_prod, Pi.sub_apply, Finset.sum_apply, Finset.prod_apply, sum_sub_distrib]
  exact congrArg _ (sum_equiv π.finsetCongr (by simp) (by simp)).symm

end SteinbergForms.Minors

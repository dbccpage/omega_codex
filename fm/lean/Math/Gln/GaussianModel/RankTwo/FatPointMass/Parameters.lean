import Gln.GaussianModel.RankTwo.FatPointMass.ClusterSections
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.WeightedSize

noncomputable section
namespace RankTwoForms.Mass
open GaussianFoundations GaussianFoundations.Galois Maass Finset Real

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {C ρ : ℕ} {α : Type} {m : α → Member} {K Q W τ : ℝ}

def Mild (K W b : ℝ) (s : Multiset Member) : Prop :=
  s.card ≤ K ∧ ∀ m ∈ s, Lattices.size m.g ≤ K ∧ (∀ i, b ≤ K * m.scale i) ∧ m.scale 1 ≤ W * b

theorem Clusters.sum_two_mul_dev_le (h : Clusters S C ρ (1 / Q ^ 2)) (K0 : 0 < K) (KQ : K ^ 2 ≤ Q) (CQ : C * (K ^ 4) ^ C ≤ Q) {u : Finset α} {b d : ℝ}
    (mild : Mild K W b (u.val.map m)) (p : 0 < d) (l : d * Q * K ≤ b) (r : W * Q * K ≤ ρ) : ∑ a ∈ u, 2 * h.dev d (m a) ≤ 2 / K ^ 3 := by
  have Q0 : 0 < Q := KQ.trans_lt' (by positivity)
  have b0 : 0 < b := l.trans_lt' (by positivity)
  have this (a) (k : a ∈ u) : 2 * h.dev d (m a) ≤ 2 * (1 / K ^ 4) := by
    obtain ⟨g, lo, hi⟩ := mild.2 _ (Multiset.mem_map_of_mem m k)
    have := Lattices.size_pos (m a).g
    have e : h.dev d (m a) ^ C ≤ C * Q⁻¹ := h.near (m a) p (fun i => by rw [le_inv_mul_iff₀ Q0]; nlinarith [lo i])
      (by rw [mul_assoc, le_inv_mul_iff₀ Q0]; refine le_of_mul_le_mul_left ?_ K0; grw [mul_left_comm K ρ, ← lo, hi, ← r]; linarith)
      (by grw [g, KQ]; exact le_of_eq (by field_simp))
    gcongr
    refine le_of_pow_le_pow_left₀ (n := C) (by rintro rfl; norm_num at e) (by positivity) (e.trans ?_)
    rwa [one_div_pow, ← div_eq_mul_inv, div_le_div_iff₀ Q0 (by positivity), one_mul]
  grw [sum_le_card_nsmul _ _ _ this, nsmul_eq_mul, show (#u : ℝ) ≤ K by simpa using mild.1]
  exact le_of_eq (by field_simp)

theorem weight_tower {N : Multiset Member} {D : ℝ} (D0 : 0 < D) (K1 : 1 ≤ K) (Kτ : K ≤ τ) (lg : 1 + log τ ≤ K) (card : N.card ≤ K)
    (h : ∀ m ∈ N, m.g = 1 ∧ m.scale 0 = D ∧ m.scale 1 ∈ Set.Icc (D / K) (D * τ)) : Member.weight N ≤ 4 * K ^ 2 * (D * τ) ∧ Member.degree N 0 ≤ K * D := by
  have τ1 := K1.trans Kτ
  have le {f : Member → ℝ} {c} (p : 0 ≤ c) (h : ∀ m ∈ N, f m ≤ c) : (N.map f).sum ≤ K * c :=
    (Multiset.sum_le_card_nsmul _ c (by simpa using h)).trans (by rw [Multiset.card_map, nsmul_eq_mul]; gcongr)
  refine ⟨(le (c := (D * τ + D * τ) * K * 2) (by positivity) fun m k => ?_).trans_eq (by ring), le D0.le fun m k => (h m k).2.1.le⟩
  obtain ⟨g, e, lo, hi⟩ := h m k
  have p := m.pos 1; have := m.skew_nonneg
  have : m.skew ≤ log τ := by
    rw [Member.skew, e, abs_le', ← log_inv, inv_div]
    exact ⟨log_le_log (by positivity) (((div_le_comm₀ p (by positivity)).2 lo).trans Kτ), log_le_log (by positivity) ((div_le_iff₀' D0).2 hi)⟩
  rw [g, Lattices.size_one, Member.size, e]
  gcongr; exacts [le_mul_of_one_le_right D0.le τ1, by linarith]

set_option maxHeartbeats 800000 in
theorem Clusters.numbers (h : Clusters S C ρ (1 / Q ^ 2)) [Fintype α] (P : Layout S.sites α) (hhundredLe : 100 ≤ K) (KC : 4 * C ≤ K) (KQ : K ^ 2 ≤ Q)
    (CQ : C * (K ^ 4) ^ C ≤ Q) (W1 : 1 ≤ W) (hτ : τ = W ^ 3 * (Q ^ 2) ^ C * Q ^ 8) (hρ : ρ = W * τ * Q ^ 5) (lg : 1 + log ρ ≤ K)
    {n r : ℕ} (n0 : 0 < n) (nr : n ≤ K * r) {t N : Finset α} {u : Option (Fin n) → Finset α} (d : Pairwise fun i j => Disjoint (u i) (u j))
    (sub : ∀ i, u i ⊆ t) (dj : Disjoint t N) (wt : Member.weight (t.val.map m) ≤ W * n) (hE : ∀ i, Mild K W 1 ((u (some i)).val.map m))
    (hE' : Mild K W n ((u none).val.map m)) (card : (N.val.map m).card ≤ K)
    (hN : ∀ x ∈ N.val.map m, x.g = 1 ∧ x.scale 0 = W * n ∧ x.scale 1 ∈ Set.Icc (W * n / K) (W * n * τ)) {ν Λ : ℝ} (ν1 : 1 ≤ ν) (hΛ : Λ ∈ Set.Icc ν (W * ν))
    (lo : 8 / 10 ≤ (S.prod (t.val.map m + N.val.map m)).hull S.const (ν * τ / K) / (ν * τ / K)) (hi : (S.prod (t.val.map m)).hull S.const Λ ≤ Λ / 10) :
    (h.ν fun c => c.w fun y => c.w.hull Λ (ballIdeal r fun i => c.ker P m (u i) y) (c.ker P m t)) ≤
      (1 / 2) ^ #t * ((S.prod (t.val.map m)).hull S.const Λ - ν / (W ^ 2 * (Q ^ 2) ^ C * Q ^ 9) / K) := by
  classical
  have K1 : 1 ≤ K := by linarith
  have KQ' : K ≤ Q := by nlinarith
  have Obj29 := hhundredLe.trans KQ'
  have Q1 := K1.trans KQ'
  have Λ1 := ν1.trans hΛ.1
  have r0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp [n0.ne'] at nr)
  have Kτ : K ≤ τ := by grw [hτ, ← W1, ← one_le_pow₀ (n := 2) Q1, ← le_self_pow₀ Q1 (by simp)]; simpa
  have τ1 := K1.trans Kτ
  have big : W * τ * Q * K ≤ ρ := by grw [hρ, KQ', mul_assoc, ← sq]; gcongr; simp
  have big' : W * Q * K ≤ ρ := by grw [← big, ← τ1, mul_one]
  have τρ : τ ≤ ρ := by grw [← big, ← W1, ← Q1, ← K1]; simp
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = n / Q ^ 2 := ⟨_, rfl⟩
  generalize hM : ν / (W ^ 2 * (Q ^ 2) ^ C * Q ^ 9) = M
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have M0 : 0 < M := by rw [← hM]; positivity
  have θn : θ * Q * K * K ≤ n := by grw [mul_assoc, ← sq, KQ, hθ]; exact le_of_eq (by field_simp)
  have θn' : θ * Q * K ≤ n := θn.trans' (le_mul_of_one_le_right (by positivity) K1)
  obtain ⟨wN, dN⟩ := weight_tower (by positivity) K1 Kτ (by grw [τρ, lg]) card hN
  have un : (t ∪ N).val.map m = t.val.map m + N.val.map m := by rw [← disjUnion_eq_union _ _ dj, disjUnion_val, Multiset.map_add]
  have ℓ : 4 * (C * log ρ / (ρ * θ)) ≤ 1 / (W * τ * Q ^ 2 * n) := by
    grw [← mul_div_assoc, ← mul_assoc, KC, show log ρ ≤ K by linarith, ← sq, KQ, hρ, hθ]; exact le_of_eq (by field_simp)
  have a := h.le_hull P m (Λ := ν * τ / K) (D := Q * (W * n)) dj θ0 (by grw [← ν1, ← Kτ]; exact le_of_eq (by field_simp)) M0
    (by grw [hθ, ← W1, ← Q1]; simp) (by
      have := (Member.degree_le_total _ 0).trans ((Member.total_le_weight _).trans wt)
      calc _ = Member.degree ((t ∪ N).val.map m) 0 := by rw [Member.degree, Multiset.map_map]; rfl
        _ ≤ _ := by grw [un, Member.degree_add, this, dN, ← one_add_mul]; gcongr; nlinarith)
    (calc _ = C * K / Q * ((1 / Q ^ 2) ^ C * θ * (ν * τ / K)) := by rw [hρ, ← hM, hθ, one_div_pow]; field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by nlinarith) (by positivity)))
  have b := h.drop P m d sub θ0 r0 Λ1 M0.le
  have small : 2 / K ^ 3 ≤ 1 / 100 := by grw [← hhundredLe]; norm_num
  have e1 : 4 * (C * log ρ / (ρ * θ)) * Member.weight (t.val.map m + N.val.map m) ≤ 1 / 20 := by
    grw [Member.weight_add, wt, wN, ℓ, KQ]
    calc _ = 1 / (τ * Q ^ 2) + 4 / Q := by field_simp
      _ ≤ _ := by grw [← τ1, ← Obj29]; norm_num
  have e2 : 1 / Q ^ 2 ≤ 1 / 100 := by grw [← Obj29]; norm_num
  have e3 := h.sum_two_mul_dev_le (by positivity) KQ CQ ⟨card, fun x k => by
    obtain ⟨g, e, lo, hi⟩ := hN x k
    exact ⟨by rw [g, Lattices.size_one]; linarith, Fin.forall_fin_two.2 ⟨by grw [e, ← K1, ← W1]; simp,
      by grw [← lo, ← W1]; exact le_of_eq (by field_simp)⟩, by linarith⟩⟩ θ0 θn' big
  have e4 := h.sum_two_mul_dev_le (by positivity) KQ CQ hE' θ0 θn' big'
  have e5 : (∑ i, ∑ a ∈ u (some i), 2 * h.dev (θ / r) (m a)) / r ≤ 1 / 100 := by
    have : θ / r * Q * K ≤ 1 := by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one (by positivity)]; exact le_of_mul_le_mul_right (a := K) (by linarith) (by positivity)
    grw [sum_le_card_nsmul _ _ _ fun i _ => h.sum_two_mul_dev_le (by positivity) KQ CQ (hE i) (by positivity) this big', card_fin, nsmul_eq_mul, nr]
    calc _ = 2 / K ^ 2 := by field_simp
      _ ≤ _ := by grw [← hhundredLe]; norm_num
  have e6 : Λ * (4 * (C * log ρ / (ρ * θ)) * Member.weight (t.val.map m)) ≤ M / 100 := by
    grw [wt, ℓ, hΛ.2]
    calc _ = M / Q := by rw [hτ, ← hM]; field_simp
      _ ≤ _ := by gcongr
  have e7 : (S.prod (t.val.map m)).hull S.const (Λ + M) ≤ (S.prod (t.val.map m)).hull S.const Λ + M / 10 := by
    rw [show Λ + M = (1 + M / Λ) * Λ by field_simp]
    refine (Sys.hull_mul_le (by positivity) (le_add_of_nonneg_right (by positivity))).trans ?_
    rw [one_add_mul]; gcongr _ + ?_; grw [hi]; exact le_of_eq (by field_simp)
  rw [un] at a
  grw [← lo, e1, e3, small] at a
  grw [e4, small, e5, e6, e7] at b
  have p : 0 ≤ (1 / 2) ^ #t * M := by positivity
  have e8 : 1 / K ≤ 1 / 100 := by gcongr
  linear_combination a + b + mul_le_mul_of_nonneg_left e2 p + mul_le_mul_of_nonneg_left e8 p + 59 / 100 * p

end RankTwoForms.Mass

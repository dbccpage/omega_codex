import Gln.GaussianModel.RankTwo.Points.RandomPoints.Means
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

noncomputable section
namespace RankTwoForms.Weight
open Filter Finset Function
variable {P : Type} {n : ℕ} {N M δ c : ℝ} {F : (Fin n → P) → ℝ}

def Settled (N δ : ℝ) (F : (Fin n → P) → ℝ) : Prop := ∀ z i, ∃ T : Finset P, #T ≤ N ∧ ∃ t, ∀ y ∉ T, |F (update z i y) - t| ≤ δ

theorem Settled.cons {F : (Fin (n + 1) → P) → ℝ} (h : Settled N δ F) (x) : Settled N δ fun z => F (Fin.cons x z) :=
  fun z i => by simpa only [Fin.cons_update] using h (Fin.cons x z) i.succ

theorem Settled.abs_sub (h : Settled N δ F) (a) : Settled N δ fun z => |F z - a| := fun z i =>
  let ⟨T, c, t, h⟩ := h z i
  ⟨T, c, |t - a|, fun y m => (abs_abs_sub_abs_le ..).trans (by simpa using h y m)⟩

theorem prob_finset_le {σ : Weight P} (h : ∀ z, σ.prob {z} ≤ c) (T : Finset P) : σ.prob T ≤ #T * c := by
  rw [← nsmul_eq_mul, ← T.set_biUnion_coe _ |>.symm.trans (Set.biUnion_of_singleton _)]
  exact (σ.prob_biUnion_le ..).trans (sum_le_card_nsmul _ _ _ fun z _ => h z)

variable [Infinite P] {σ u : Weight P} [σ.IsMean] [u.IsMean]

theorem Settled.finite [u.IsFinite] (p : 0 ≤ c) (a : ∀ z, σ.prob {z} ≤ c) (b : ∀ z, u.prob {z} ≤ c) (h : Settled N δ F) (m : ∀ z, |F z| ≤ M) :
    σ.pow n F ≤ u.pow n F + n * (2 * (δ + N * c * (2 * M))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have B : Bdd F := ⟨M, m⟩
    have key y : (σ fun z => F (Fin.cons z y)) ≤ (u fun z => F (Fin.cons z y)) + 2 * (δ + N * c * (2 * M)) := by
      obtain ⟨T, l, t, h⟩ := h (Fin.cons (Classical.arbitrary _) y) 0
      simp only [Fin.update_cons_zero] at h
      obtain ⟨x, o⟩ := T.exists_notMem
      have := (abs_nonneg _).trans (m (Fin.cons x y))
      have k (σ : Weight P) [σ.IsMean] (a : ∀ z, σ.prob {z} ≤ c) : |(σ fun z => F (Fin.cons z y)) - t| ≤ δ + N * c * (2 * M) := by
        grw [← l, ← prob_finset_le a]
        simpa using (σ.abs_sub_le (f := fun z => F (Fin.cons z y)) (g := fun _ => t) (B.comp _)).trans (σ.le_add_prob T h (c := 2 * M)
          (fun z _ => by have := h x o; have := m (Fin.cons x y); have := m (Fin.cons z y); grind) (by fun_prop))
      linarith [le_of_abs_le (k σ a), neg_le_of_abs_le (k u b)]
    have x := σ.mono' (bdd_apply _ (B.comp _)) (by fun_prop) fun z => ih (h.cons z) fun _ => m _
    have y := IsFinite.mono (u.pow n) key
    simp [IsFinite.comm (u.pow n) σ] at x y
    simp only [pow_succ_apply, IsFinite.comm (u.pow n) u, Nat.cast_succ]
    linarith

omit [σ.IsMean] [u.IsMean] in
theorem exists_thin (p : 0 < c) : ∃ u : Weight P, u.IsMean ∧ u.IsFinite ∧ ∀ z, u.prob {z} ≤ c := by
  classical
  obtain ⟨k, l⟩ := exists_nat_one_div_lt p
  let e := (Fin.valEmbedding (n := k + 1)).trans (Infinite.natEmbedding P)
  refine ⟨(uniform _).map e, inferInstance, inferInstance, fun z => ?_⟩
  grw [prob_map, show e ⁻¹' {z} = {i | e i = z} from rfl, uniform, prob_ofFinset, sum_const, nsmul_eq_mul,
    card_le_one.2 fun i a j b => e.injective (by grind)]
  simpa using l.le

theorem exists_settled (P : Type) [Infinite P] (n : ℕ) (M : ℝ) {ε : ℝ} (e : 0 < ε) : ∃ δ > 0, ∀ C > 0, ∃ c > 0, ∀ {r : ℝ} {F : (Fin n → P) → ℝ}, 0 < r →
    Settled (C / r) δ F → (∀ z, |F z| ≤ M) → ∀ (σ σ' : Weight P) [σ.IsMean] [σ'.IsMean], (∀ z, σ.prob {z} ≤ c * r) → (∀ z, σ'.prob {z} ≤ c * r) →
      σ.pow n F ≤ σ'.pow n F + ε := by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (8 * n)
  refine ⟨δ, d, fun C _ => (exists_pos_mul_lt d (C * (2 * M))).imp fun c ⟨p, k⟩ => ⟨p, fun {r F} q h m σ σ' _ _ a b => ?_⟩⟩
  obtain ⟨u, _, _, t⟩ := exists_thin (P := P) (mul_pos p q)
  have x := h.finite (by positivity) a t m
  have y := Settled.finite (F := -F) (N := C / r) (δ := δ) (M := M) (by positivity) b t
    (fun z i => let ⟨T, c, t, h⟩ := h z i; ⟨T, c, -t, by simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm t]⟩) (by simpa)
  grw [show C / r * (c * r) * (2 * M) = C * (2 * M) * c by field, k.le] at x y
  simp [Pi.neg_def] at y
  linarith

end RankTwoForms.Weight

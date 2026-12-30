import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThinJets.BinomialJets
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThinJets.SplitInjection
import Gln.GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.DiscMatrices

noncomputable section

namespace SteinbergRankThree.Coordinates.Thin
open Filter Topology GaussianFoundations Maass RankTwoForms Half Real Matrix Many Theta
open scoped NNReal

variable [Datum] {σ : Scale} {J α : Type} {𝕜 : Coef} {z : Hs} {Z Z' : Hs → Hs} {w w' η δ c B : ℝ} {r : ℝ≥0} {n : ℕ} {A A' : J → Addr → ℝ}

def Exceeds (δ : ℝ) (A A' : J → Addr → ℝ) : Prop := ∀ a u, 0 < A' a u → A' a u + δ ≤ A a u

theorem Exceeds.lt (h : Exceeds δ A A') {m N a p} (j : p ∈ jetsOf m N (A' a)) : p.2.degree < (A a (addr p.1) - δ) * N := by
  grw [← h a _ (pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt j.2) N.cast_nonneg), add_sub_cancel_right]; exact j.2

theorem norm_jetMul_le_disc {f : Hs → Cl} (a : IsFn 𝕜 f) (p : 0 < r) (l : r * height z < 1) (b : ∀ x ∈ disc z r, ‖f x‖ ≤ exp B) (d e) :
    ‖jetMul n z f d e‖ ≤ exp (B + |log r| * n) := by
  rw [jetMul_apply a]
  split_ifs
  swap; · rw [norm_zero]; positivity
  have k : ‖(taylor z f).coeff (d.1 - e.1)‖ * r ^ (d.1 - e.1).degree ≤ exp B := (a.cauchy (B := ⟨_, exp_nonneg _⟩) l).1 b (d.1 - e.1)
  rw [← le_div_iff₀ (by positivity), ← rpow_natCast, rpow_def_of_pos (NNReal.coe_pos.2 p), ← exp_sub, sub_eq_add_neg, ← neg_mul] at k
  refine k.trans ?_
  gcongr
  exacts [neg_le_abs _, (Finsupp.degree_mono tsub_le_self).trans d.2.le]

theorem jetMul_sum_mul (s : Finset α) {f g : α → Hs → Cl} (a : ∀ k, IsFn 𝕜 (f k)) (b : ∀ k, IsFn 𝕜 (g k)) (d e) :
    jetMul n z (fun y => ∑ k ∈ s, f k y * g k y) d e = ∑ k ∈ s, ∑ v, jetMul n z (f k) d v * jetMul n z (g k) v e := by
  rw [jetMul_sum fun k _ => (a k).mul (b k)]; simp only [Matrix.sum_apply, jetMul_mul (a _) (b _), Matrix.mul_apply]

theorem sum_jetMul_cube (t : ℕ) {f g : (Fin 3 → ℕ) → Hs → Cl} (a : ∀ k, IsFn 𝕜 (f k)) (b : ∀ k, IsFn 𝕜 (g k)) (d e) :
    ∑ v : Jet Hs n × (Fin 3 → Fin t), jetMul n z (f (v.2 ·)) d v.1 * jetMul n z (g (v.2 ·)) v.1 e =
      jetMul n z (fun y => ∑ k ∈ cube t, f k y * g k y) d e := by
  rw [jetMul_sum_mul _ a b, Fintype.sum_prod_type_right]
  exact Finset.sum_bij' (fun k _ => (k ·)) (fun k m j => ⟨k j, mem_cube.1 m j⟩) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem jetMul_eq_of_sub {f g : Hs → Cl} (h : ZeroJet 𝕜 z n fun x => f x - g x) (b : IsFn 𝕜 g) (d e) : jetMul n z f d e = jetMul n z g d e := by
  simpa [h.jetMul_eq] using congrFun₂ (jetMul_add (n := n) (z := z) h.1 b) d e

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Finite J] (Y : J → K.Sub Unit)

theorem exists_move (f : IsFn 𝕜 Z) (f' : IsFn 𝕜 Z') (k : 𝕜.Has z) (r₀ : 0 < r) (r₁ : r * height z < 1) (c₀ : 0 ≤ c)
    (S : ∀ m, Nonempty (Substitution (J := Unit) 𝕜 z r c m Z Z' (fun _ _ => 0) fun _ _ => 0))
    (e : 0 < η) (l : η < δ) (p : 0 < w) (deg : w + δ ≤ w') (h : Exceeds δ A A') : ∃ C, ∀ M ≥ 0, ∀ m,
      w' ^ 3 * length Y M (jetTestsAlong σ z η Z' m w' A') ≤ w ^ 3 * length Y M (jetTestsAlong σ z η Z m w A) + (w' ^ 3 - w ^ 3) * M + C := by
  have q : 0 < w' := by linarith
  obtain ⟨ρ, ρz⟩ := exists_region z
  obtain ⟨B, -, most⟩ := exists_atMost_jetTestsAlong σ f' ρ
  obtain ⟨C, C₀, C₁, C₂⟩ := ((eventually_ge_atTop 0).and <| (eventually_ge_atTop (B * (w' + η))).and <|
    eventually_ge_atTop (c * (2 * w') + |log r| * δ)).exists
  refine ⟨(w ^ 3 + w' ^ 3) * C, fun M M₀ m => ?_⟩
  obtain ⟨S⟩ := S m
  have s {w} (p : 0 < w) := (HasSize.self (poly_card_thin η) (nonempty_thin e)).prod (hasSize_idx (σ := σ) (m := fun _ => m) (.const _) p.le)
  simp only [one_mul] at s
  refine length_le_of_split Y (over_jetTestsAlong f k e p m A) (over_jetTestsAlong f' k e q m A') (s p) (s q) (by positivity) (by positivity)
    ((most z ρz η e w' q m A').mono fun i h a r u => by grw [h, C₁]) C₀ M₀ ?_
  filter_upwards [eventually_exists_cube q m, Lam.eventually_exponent_lt_mul (e.trans l) l] with i ⟨d, d₁, d₂⟩ thin
  have room : ⌈w * unitDeg (fun _ => m) i⌉₊ + Lam.expo η i * ℓ ^ (3 * m) ≤ ⌈w' * unitDeg (fun _ => m) i⌉₊ := by
    rw [← Nat.ceil_add_natCast (by positivity)]; gcongr
    grw [← deg, add_mul, Nat.cast_mul (Lam.expo η i), thin, mul_assoc δ, ← Nat.cast_mul]; rfl
  have big (u : Idx (fun _ => m) w' i) : (fun j => (u j).1) ∈ cube (d * ℓ ^ (3 * m)) := mem_cube.2 fun j => by omega
  have small (u : Idx (fun _ => m) w i) : (fun j => (u j).1) ∈ cube (d * ℓ ^ (3 * m)) := mem_cube.2 fun j => by omega
  have cauchy {f} (a : IsFn 𝕜 f) (b : ∀ x ∈ disc z r, ‖f x‖ ≤ exp (c * (m + d))) : Entries 𝕜 (exp (C * σ.N i)) (jetMul (Lam.expo η i) z f) :=
    fun u v => ⟨jetMul_mem a k u v, by grw [norm_jetMul_le_disc a r₀ r₁ b, d₁, thin, ← C₂, exp_le_exp]; linarith⟩
  refine ⟨.of fun u v => jetMul _ z (S.map · (u.2 ·) (v.2 ·)) u.1 v.1, .of fun u v => jetMul _ z (S.inv (Lam.expo η i) · (u.2 ·) (v.2 ·)) u.1 v.1,
    fun u v => cauchy (S.isFn_map _ _) (fun x t => S.map_le d x t _ (big _) _ (small _)) _ _,
    fun u v => cauchy (S.isFn_inv _ _ _) (fun x t => S.inv_le _ d x t _ (small _) _ (big _)) _ _, Matrix.ext fun u v => ?_, fun a x _ le u => ?_⟩
  · refine (sum_jetMul_cube _ (S.isFn_inv _ _) (S.isFn_map · _) _ _).trans <|
      (jetMul_eq_of_sub (S.inv_map room _ _ (by simp)) (by rw [Matrix.one_apply]; split; exacts [isFn_one, isFn_zero]) _ _).trans ?_
    simp [Matrix.one_apply, Prod.ext_iff, funext_iff, Fin.val_inj, ite_and]
  by_cases j : u.2 ∈ jetsOf m (σ.N i) (A' a)
  swap; · simpa [mulVec, dotProduct, jetTestsAlong_apply, j] using exp_nonneg _
  let t := (Finsupp.finite_of_degree_lt (σ := Fin 3) (u.2.2.degree + Lam.expo η i)).toFinset
  refine le_of_eq_of_le (b := ‖(∑ β ∈ t, ∑ v, jetMul _ z (S.change () (matL u.2.1) · u.2.2 β) u.1 v • jetTestsAlong σ z η Z m w A a i (v, u.2.1, β)) ⬝ᵥ x‖) ?_ ?_
  · rw [mulVec_mulVec, mulVec]; congr 2; ext v
    simp only [Matrix.mul_apply, jetTestsAlong_apply, j, ite_true, of_apply, Finset.sum_apply, Pi.smul_apply]
    have g (β) := isFn_jetsAt f isFn_origin m (matL u.2.1) β (v.2 ·)
    rw [sum_jetMul_cube _ (isFn_jetsAt f' isFn_origin _ _ _) (S.isFn_map · _),
      jetMul_eq_of_sub (S.comm () _ room (s := t) (by simp [t]) _ (by simp)) (.sum fun β _ => (S.isFn_change _ _ _ _).mul (g β)),
      jetMul_sum_mul _ (S.isFn_change _ _ _) g]
    refine Finset.sum_congr rfl fun β b => ?_
    have b : (β.degree : ℝ) < u.2.2.degree + Lam.expo η i := by norm_cast; simpa [t] using b
    simp [show (u.2.1, β) ∈ jetsOf m (σ.N i) (A a) from ⟨j.1, by linarith [h.lt j]⟩]
  simp only [sum_dotProduct, smul_dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_nonneg _) fun β _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_nonneg _) fun v _ => ?_
  refine (norm_mul_le_of_le (cauchy (S.isFn_change _ _ _ _) (fun x t => (S.change_le _ _ _ _ j.1 x t).trans (one_le_exp (by positivity))) _ _).2
    (le _)).trans_eq ?_
  rw [← exp_add]; ring_nf

end SteinbergRankThree.Coordinates.Thin

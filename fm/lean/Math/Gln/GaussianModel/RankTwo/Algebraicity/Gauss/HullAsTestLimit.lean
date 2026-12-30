import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.PolynomialNodes
import Mathlib.Algebra.Order.BigOperators.Expect

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations Lin.Sub Finset Function
open scoped BigOperators

variable {L : Lin} [Ranked L] {ι κ μ α : Type} [Finite ι] [Finite μ] [Fintype κ] [Fintype α] [Nonempty α] {H Λ s ε : ℝ} {m n : ℕ}

theorem excess_map_mat (f : Mat ι μ) (V : L.Sub ι) (A) : exc (V.map f) A = exc V (A.comap f) := by
  have := rk_exact f (V ⊓ A.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at this
  linarith [excess_eq_rank_sub_rank_inf₂ (V.map f) A, excess_eq_rank_sub_rank_inf₂ V (A.comap f), rk_exact f V]

theorem walk {f : ℕ → ℕ → ℝ} {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (h : 0 ≤ H) (s0 : 0 ≤ s) (z : ∀ J, 0 ≤ f 0 J) (z' : ∀ m ≤ n, 0 ≤ f m 0)
    (step : ∀ m, ∀ J < n, p * H + p * f m J + (1 - p) * f (m + 1) J ≤ f (m + 1) (J + 1)) :
    ∀ J ≤ n, ∀ m ≤ n, H * (4 * s * p * J - (p * J - m + s) ^ 2 - J) ≤ 4 * s * f m J
  | 0, _, m, l => by have := z' m l; exact (mul_nonpos_of_nonneg_of_nonpos h (by simp [sq_nonneg])).trans (by positivity)
  | J + 1, _, 0, _ => by
    have := z (J + 1)
    exact (mul_nonpos_of_nonneg_of_nonpos h (by push_cast; nlinarith [sq_nonneg (p * (J + 1) - s), J.cast_nonneg (α := ℝ)])).trans (by positivity)
  | J + 1, l, m + 1, k => by
    have a := walk p0 p1 h s0 z z' step J (by omega)
    have q := sub_nonneg.2 p1
    have b := a (m + 1) k
    have : 0 ≤ H * (1 - p + p ^ 2) := by positivity
    push_cast at b ⊢
    linear_combination p * a m (by omega) + (1 - p) * b + 4 * s * step m J l + this

theorem expect_update [DecidableEq κ] (F : (κ → α) → ℝ) (c) : 𝔼 z, 𝔼 a, F (update z c a) = 𝔼 z, F z := by
  have i : Involutive fun p : (κ → α) × α => (update p.1 c p.2, p.1 c) := fun p => by simp
  rw [← expect_product', univ_product_univ, Fintype.expect_bijective _ i.bijective _ (fun p => F p.1) fun _ => rfl, ← univ_product_univ, expect_product]
  simp

section
variable {N : L.Sub μ}

theorem Nodes.excess_map_coord_le {X : κ → Mat μ μ} {B : κ → L.Sub μ} {c} (h : Nodes X N) (b : ∀ j, Nodes X (B j)) (t : B c = ⊤) :
    exc N ((poly X N (m + 1) ⊓ .pi B).map (coord c)) ≤ rk N - rk (poly X N (m + 1) ⊓ .pi B) + rk (poly X N m ⊓ .pi B) := by
  rw [excess_of_ge₂ (map_le_iff.2 (inf_le_left.trans fun p u => h.coord_mem u c)), ← rk_exact (coord c) (poly X N (m + 1) ⊓ _)]
  suffices l : poly X N (m + 1) ⊓ .pi B ⊓ ker (coord c) ≤ (poly X N m ⊓ .pi B).map (blocks X - blocks fun _ => X c) by
    linarith [(rk_mono l).trans (rk_map_le ..)]
  rintro p ⟨⟨u, v⟩, (z : (coord c).app p = 0)⟩
  obtain ⟨q, u, e⟩ := h.exists_div u c
  refine ⟨q, ⟨u, mem_pi_coord.2 fun j => ?_⟩, ext_coord.2 fun j => by simp [e j, z]⟩
  obtain rfl | k := eq_or_ne j c
  · simp [t]
  · exact (b j).inv k (by simpa [e j, z] using mem_pi_coord.1 v j)

theorem Nodes.rankModulo_poly_le {X : κ → Mat μ μ} {K : L.Sub μ} (h : Nodes X N) (k : Nodes X K) (b : Nodes X (⊥ : L.Sub μ)) (l : K ≤ N) (c : m ≤ Fintype.card κ) (B : κ → L.Sub μ) :
    exc (poly X N m) (.pi B) ≤ m * exc N K + ∑ j, exc K (B j) := by
  refine (excess_triangle₄ _ (poly X K m) _).trans (add_le_add ?_ ?_)
  · rw [excess_of_ge₂ (poly_mono l), excess_of_ge₂ l, h.rk_poly b c, k.rk_poly b c, mul_sub]
  refine (excess_mono₃ (c := .pi fun _ => K) (fun p u => mem_pi_coord.2 (k.coord_mem u)) le_rfl).trans ?_
  simp [excess_eq_rank_sub_rank_inf₂, show (Lin.Sub.pi fun _ => K) ⊓ .pi B = .pi fun j => K ⊓ B j by ext; simp [forall_and]]

theorem Nodes.le_expect_rankModulo_poly {X : Fin n → Mat μ μ} {A : α → L.Sub μ} (h : Nodes X N) (b : Nodes X (⊥ : L.Sub μ)) (a : ∀ a, Nodes X (A a)) (o : 1 ≤ Λ) (h0 : 0 ≤ H) (s0 : 0 ≤ s)
    (le : ∀ K, H ≤ exc N K + Λ * 𝔼 a, exc K (A a)) (c : m ≤ n) :
    H * (4 * s * Λ⁻¹ * n - (Λ⁻¹ * n - m + s) ^ 2 - n) ≤ 4 * s * 𝔼 z : Fin n → α, exc (poly X N m) (.pi fun j => A (z j)) := by
  let B (J : ℕ) (z : Fin n → α) (j : Fin n) := if j < J then A (z j) else ⊤
  convert walk (n := n) (f := fun m J => m * rk N - 𝔼 z, rk (poly X N m ⊓ .pi (B J z))) (by positivity) (inv_le_one_of_one_le₀ o) h0 s0 (by simp) (fun m l => ?_) (fun m J l => ?_) n le_rfl m c
  · simp [excess_eq_rank_sub_rank_inf₂, B, expect_sub_distrib, h.rk_poly b (m := m) (by simpa)]
  · exact sub_nonneg.2 (expect_le univ_nonempty fun z _ => (rk_mono inf_le_left).trans (h.rk_poly b (by simpa)).le)
  let c : Fin n := ⟨J, l⟩
  have e (z a) : poly X N (m + 1) ⊓ .pi (B J z) ⊓ (A a).comap (coord c) = poly X N (m + 1) ⊓ .pi (B (J + 1) (update z c a)) := by
    rw [inf_assoc]; congr 1; ext p
    simp only [Lin.Sub.mem_inf, mem_pi_coord, mem_comap, B, update_apply, c]
    grind [Lin.Sub.mem_top]
  have k (z) := (le _).trans (add_le_add_left (h.excess_map_coord_le (m := m) (B := B J z) (c := c)
    (fun j => by unfold B; split; exacts [a _, ⟨h.comm, by simp, by simp⟩]) (by simp [B, c])) _)
  have := expect_le_expect (s := univ) fun z _ => k z
  simp only [excess_map_mat] at this
  simp only [excess_eq_rank_sub_rank_inf₂, e, expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect,
    expect_update fun z => rk (poly X N (m + 1) ⊓ .pi (B (J + 1) z))] at this
  push_cast; field_simp; linarith

end

theorem le_hull_right {N : L.Sub ι} {A : α → L.Sub ι} (l : 0 ≤ Λ) (h : ∀ K ≤ N, H ≤ exc N K + Λ * 𝔼 a, exc K (A a)) (K : L.Sub (κ × ι)) :
    Fintype.card κ * H ≤ exc (N.right κ) K + Λ * 𝔼 a, exc K ((A a).right κ) := by
  classical
  suffices ∀ (t : Finset κ), ∀ K ≤ N.right κ, (∀ j ∉ t, K ≤ ker (coord j)) → #t * H ≤ #t * rk N - rk K + Λ * 𝔼 a, exc K ((A a).right κ) by
    refine (this univ (N.right κ ⊓ K) inf_le_left (by simp)).trans (add_le_add (by simp [excess_eq_rank_sub_rank_inf₂]) ?_)
    gcongr; exact inf_le_right
  intro t
  induction t using Finset.induction with
  | empty => intro K _ z; simp [exc, show K = ⊥ from le_bot_iff.1 fun p u => mem_bot.2 (ext_coord.2 fun j => by simpa using z j (by simp) u)]
  | insert c t i ih =>
    intro K n z
    have a := ih (K ⊓ ker (coord c)) (inf_le_left.trans n) fun j k => if e : j = c then e ▸ inf_le_right else inf_le_left.trans (z j (by simp [e, k]))
    have n' : K.map (coord c) ≤ N := map_le_iff.2 fun p u => mem_pi_coord.1 (n u) c
    have b := h _ n'
    have d (a) : exc (K ⊓ ker (coord c)) ((A a).right κ) + exc (K.map (coord c)) (A a) ≤ exc K ((A a).right κ) := by
      have u := rk_exact (coord c) (K ⊓ (A a).right κ)
      have v : (K ⊓ (A a).right κ).map (coord c) ≤ K.map (coord c) ⊓ A a := le_inf (map_mono _ inf_le_left) (map_le_iff.2 fun p u => mem_pi_coord.1 u.2 c)
      rw [inf_right_comm] at u
      simp only [excess_eq_rank_sub_rank_inf₂]; linarith [rk_mono v, rk_exact (coord c) K]
    have := expect_le_expect (s := univ) fun a _ => d a
    rw [expect_add_distrib] at this
    rw [excess_of_ge₂ n'] at b
    rw [card_insert_of_notMem i]; push_cast
    linear_combination a + b + Λ * this - rk_exact (coord c) K

def meanHull (Λ : ℝ) (N : L.Sub ι) (A : α → L.Sub ι) : ℝ := ⨅ K : Set.Iic N, exc N K.1 + Λ * 𝔼 a, exc K.1 (A a)

omit [Nonempty α] in
theorem meanHull_le {N K : L.Sub ι} (A : α → L.Sub ι) (l : 0 ≤ Λ) (k : K ≤ N) : meanHull Λ N A ≤ exc N K + Λ * 𝔼 a, exc K (A a) :=
  ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun _ => add_nonneg (exc_nonneg ..) (mul_nonneg l (expect_nonneg fun _ _ => exc_nonneg ..))⟩ ⟨K, k⟩ le_rfl

omit [Nonempty α] in
theorem le_meanHull {N : L.Sub ι} {A : α → L.Sub ι} (h : ∀ K ≤ N, H ≤ exc N K + Λ * 𝔼 a, exc K (A a)) : H ≤ meanHull Λ N A := le_ciInf fun K => h K K.2

variable (ι) in
theorem exists_poly (o : 1 ≤ Λ) (e : 0 < ε) : ∃ (n m : ℕ) (D : Type) (_ : Fintype D) (_ : Nonempty D) (X : Fin n → Mat (D × ι) (D × ι)),
    (∀ {L : Lin} (A : L.Sub ι), Nodes X (A.right D)) ∧ 0 < m ∧ n ≤ Λ * m ∧ (Λ - ε) * m ≤ n ∧ ∀ {L : Lin} [Ranked L] (N : L.Sub ι) (A : α → L.Sub ι),
      𝔼 z : Fin n → α, exc (poly X (N.right D) m) (.pi fun j => (A (z j)).right D) ∈ Set.Icc ((1 - ε) * m * Fintype.card D * meanHull Λ N A) (m * Fintype.card D * meanHull Λ N A) := by
  obtain ⟨m, big⟩ := exists_nat_gt (max (2 / ε) ((1 + Λ) / ε ^ 2))
  rw [max_lt_iff, div_lt_iff₀ e, div_lt_iff₀ (by positivity)] at big
  have m0 : (0 : ℝ) < m := by nlinarith [big.1]
  have m1 : (1 : ℝ) ≤ m := by norm_cast at m0 ⊢
  have l : 0 < Λ := by linarith
  obtain ⟨n, lo, hi, c⟩ : ∃ n : ℕ, n ≤ Λ * m ∧ Λ * m < n + 1 ∧ m ≤ n := ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _, Nat.le_floor (by nlinarith)⟩
  obtain ⟨D, _, _, X, x⟩ := exists_nodes ι n
  refine ⟨n, m, D, ‹_›, ‹_›, X, x, mod_cast m0, lo, by linarith [big.1], fun N A => ⟨?_, ?_⟩⟩
  · have h : 0 ≤ meanHull Λ N A := le_meanHull fun _ _ => add_nonneg (exc_nonneg ..) (mul_nonneg l.le (expect_nonneg fun _ _ => exc_nonneg ..))
    have := (x N).le_expect_rankModulo_poly (s := ε * m) (by convert x ⊥; ext; simp [funext_iff]) (fun a => x (A a)) o (by positivity) (by positivity)
      (le_hull_right l.le fun K => meanHull_le A l.le) c
    have a : Λ⁻¹ * n ≤ m := by rwa [inv_mul_le_iff₀ l]
    have b : m - 1 ≤ Λ⁻¹ * n := by rw [le_inv_mul_iff₀ l]; linarith
    have q : (Λ⁻¹ * n - m + ε * m) ^ 2 ≤ (ε * m) ^ 2 := by gcongr ?_ ^ 2 <;> linarith [big.1]
    have k : 4 * (ε * m) * ((1 - ε) * m) ≤ 4 * (ε * m) * Λ⁻¹ * n - (Λ⁻¹ * n - m + ε * m) ^ 2 - n := by
      linear_combination q + 4 * ε * m * b + lo + (m : ℝ) * big.2.le + 2 * ε * m * big.1.le + m0.le
    refine le_of_mul_le_mul_left (le_trans ?_ this) (by positivity)
    linear_combination Fintype.card D * meanHull Λ N A * k
  · rw [← div_le_iff₀' (by positivity)]
    refine le_meanHull fun K k => (div_le_iff₀' (by positivity)).2 ?_
    have r (U V : _) : exc (U.right D) (Lin.Sub.right D V) = Fintype.card D * exc (α := type_of% N) U V := by
      simp [excess_eq_rank_sub_rank_inf₂, mul_sub, show U.right D ⊓ V.right D = (U ⊓ V).right D by ext; simp [forall_and]]
    refine (expect_le_expect fun z _ => (x N).rankModulo_poly_le (x K) (by convert x ⊥; ext; simp [funext_iff]) (fun p u => mem_right.2 fun d => k (mem_right.1 u d)) (by simpa) _).trans ?_
    have t (j : Fin n) : 𝔼 z : Fin n → α, exc K (A (z j)) = 𝔼 a, exc K (A a) := by rw [← expect_update _ j]; simp
    have p : 0 ≤ 𝔼 a, exc K (A a) := expect_nonneg fun _ _ => exc_nonneg ..
    simp only [r, expect_add_distrib, Fintype.expect_const, expect_sum_comm, ← mul_expect, t, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination Fintype.card D * (𝔼 a, exc K (A a)) * lo

end RankTwoForms.Algebraicity₂.Gauss

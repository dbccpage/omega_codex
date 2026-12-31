import Gln.GaussianModel.Foundations.Moduli.Germ.Defs

noncomputable section
namespace GaussianFoundations.Moduli.Germ.Tree
open Set Filter Topology
variable {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {Y B B' : α} {N R a b c : ℝ} {lies : Set (Fin 4) → α → Prop}
  {x : Fin 4 → ℝ → α} {u : Fin 4 → Fin 4 → ℝ → α} {i j k l : Fin 4} {S T : Set (Fin 4)}

theorem latticeCorank_anti (h : B ≤ B') : latticeCorank B' ≤ latticeCorank B := sub_le_sub_left (rk_mono h) _
theorem corank_modular₂ (B B' : α) : latticeCorank (B ⊔ B') + latticeCorank (B ⊓ B') = latticeCorank B + latticeCorank B' := by unfold latticeCorank; linarith [rk_sup_add_inf B B']

theorem latticeCorank_sup (h : IsLegs lies) (y : lies S Y) (b : lies Sᶜ B) : latticeCorank (Y ⊔ B) = latticeCorank Y * latticeCorank B := by
  unfold latticeCorank; linarith [rk_sup_add_inf Y B, h.indep y b disjoint_compl_right]

theorem lies_x (h : IsCube R lies x u) (m : i ∈ S) : lies S (x i a) := h.mono (h.on_x i a) (by simpa)
theorem lies_u (h : IsCube R lies x u) (n : i ≠ j) (m : i ∈ S) (m' : j ∈ S) : lies S (u i j a) := h.mono (h.on_u n a) (pair_subset m m')
theorem x_zero (h : IsCube R lies x u) (p : 0 ≤ R) (i) : x i 0 = ⊤ :=
  eq_of_le_of_rk_le le_top (by have := h.corank_x_eq i le_rfl p; rw [latticeCorank, zero_div] at this; linarith [h.rk_top])

theorem corank_le_of_below {x y u : ℝ → α} (h : IsLegs lies) (on_x : ∀ a, lies S (x a)) (o' : ∀ b, lies Sᶜ (y b)) (anti : Antitone y) (zero : y 0 = ⊤)
    (corank_x_eq : ∀ a, 0 ≤ a → a ≤ R → latticeCorank (x a) = a / R) (below : Below R x u y) (hb : 0 ≤ b) (hc : 0 ≤ c) (l : b + c ≤ R) (o : lies Sᶜ B) :
    latticeCorank (u c ⊔ (B ⊔ y b)) ≤ c / R * latticeCorank (B ⊔ y b) := by
  have key {η : ℝ} (p : 0 ≤ η) (m : ℕ) (l : m * η + c ≤ R) : latticeCorank (u c ⊔ (B ⊔ y (m * η))) ≤ (c + η) / R * latticeCorank (B ⊔ y (m * η)) := by
    induction m with
    | zero => simp [zero, latticeCorank, h.rk_top]
    | succ m ih =>
      have q : 0 ≤ m * η := by positivity
      rw [Nat.cast_succ, add_one_mul] at l ⊢
      have below := below (add_nonneg hc p) q hc (add_nonneg q p) (by ring) (by linarith)
      have anti := anti (le_add_of_nonneg_right p : m * η ≤ _)
      specialize ih (by linarith)
      rw [← corank_x_eq _ (add_nonneg hc p) (by linarith)] at ih ⊢
      have a := h.indep (on_x (c + η)) (o' (m * η)) disjoint_compl_right
      have b := h.indep (on_x (c + η)) ((h.lat _).inf (o' (m * η)) ((h.lat _).sup o (o' (m * η + η)))) disjoint_compl_right
      generalize x (c + η) = X, y (m * η) = Y, y (m * η + η) = Y', u c = U at *
      have e := excess_mono₃ (le_refl Y) (show X ⊓ Y ⊔ (B ⊔ Y') ≤ U ⊔ (B ⊔ Y') by order)
      have f := rk_sup_add_inf (X ⊓ Y) (B ⊔ Y')
      have g := rk_sup_add_inf Y (B ⊔ Y')
      rw [exc, exc, show Y ⊔ (U ⊔ (B ⊔ Y')) = U ⊔ (B ⊔ Y) by order, show Y ⊔ (X ⊓ Y ⊔ (B ⊔ Y')) = B ⊔ Y by order] at e
      rw [show Y ⊔ (B ⊔ Y') = B ⊔ Y by order] at g; rw [inf_assoc, a, b] at f
      unfold latticeCorank at ih ⊢; linear_combination ih + e - f + rk X * g
  have t := (((tendsto_const_div_atTop_nhds_zero_nat b).const_add c).div_const R).mul_const (latticeCorank (B ⊔ y b))
  rw [add_zero] at t
  refine ge_of_tendsto t ((eventually_gt_atTop 0).mono fun m p => ?_)
  have e : m * (b / m) = b := by field_simp
  simpa only [e] using key (η := b / m) (by positivity) m (by rwa [e])

theorem corank_sup_le_div_mul (h : IsCube R lies x u) (n : i ≠ j) (hb : 0 ≤ b) (hc : 0 ≤ c) (l : b + c ≤ R) (o : lies {i}ᶜ B) :
    latticeCorank (u i j c ⊔ (B ⊔ x j b)) ≤ c / R * latticeCorank (B ⊔ x j b) :=
  corank_le_of_below h.1 (h.on_x i) (fun _ => lies_x h n.symm) (h.anti_x j) (x_zero h (by linarith) j) (fun _ => h.corank_x_eq i) (h.x_below n) hb hc l o

variable (N lies x u i j) in
structure Stable (B : α) : Prop where
  off : lies {i}ᶜ B
  le : ∀ c ∈ Icc 0 N, c / (8 * N) * latticeCorank (B ⊔ x j (4 * N)) ≤ latticeCorank (u i j c ⊔ (B ⊔ x j (4 * N)))

variable (h : IsCube (8 * N) lies x u) (p : 0 < N) (n : i ≠ j)
include h p n

theorem Stable.eq (s : Stable N lies x u i j B) (m : c ∈ Icc 0 N) : latticeCorank (u i j c ⊔ (B ⊔ x j (4 * N))) = c / (8 * N) * latticeCorank (B ⊔ x j (4 * N)) :=
  (corank_sup_le_div_mul h n (by positivity) m.1 (by linarith [m.2]) s.off).antisymm (s.le c m)

theorem Stable.lattice (s : Stable N lies x u i j B) (s' : Stable N lies x u i j B') :
    Stable N lies x u i j (B ⊔ B') ∧ Stable N lies x u i j ((B ⊔ x j (4 * N)) ⊓ (B' ⊔ x j (4 * N))) := by
  have f : lies {i}ᶜ (x j (4 * N)) := lies_x h n.symm
  have o := (h.lat _).sup s.off s'.off
  have o' := (h.lat _).inf ((h.lat _).sup s.off f) ((h.lat _).sup s'.off f)
  refine ⟨⟨o, ?_⟩, o', ?_⟩ <;> intro c m
  all_goals
    have a := corank_sup_le_div_mul (b := 4 * N) h n (by positivity) m.1 (by linarith [m.2]) o
    have b := corank_sup_le_div_mul (b := 4 * N) h n (by positivity) m.1 (by linarith [m.2]) o'
    have d := s.le c m; have d' := s'.le c m
    generalize x j (4 * N) = F, u i j c = U, c / (8 * N) = r at *
    have e : (B ⊔ F) ⊓ (B' ⊔ F) ⊔ F = (B ⊔ F) ⊓ (B' ⊔ F) := by order
    simp only [e, sup_sup_distrib_right B B' F] at a b ⊢
    have g := corank_modular₂ (U ⊔ (B ⊔ F)) (U ⊔ (B' ⊔ F))
    rw [← sup_sup_distrib_left] at g
    linarith [latticeCorank_anti (sup_inf_le (a := U) (b := B ⊔ F) (c := B' ⊔ F)), congrArg (r * ·) (corank_modular₂ (B ⊔ F) (B' ⊔ F))]

theorem stable_other (o : lies {i, j}ᶜ B) : Stable N lies x u i j B := by
  refine ⟨h.mono o (by simp), fun c m => le_of_eq ?_⟩
  have f : lies {i, j} (x j (4 * N)) := lies_x h (by simp)
  rw [sup_comm B, ← sup_assoc, latticeCorank_sup h.1 f o, latticeCorank_sup h.1 ((h.lat _).sup (h.on_u n c) f) o,
    h.corank_u_eq n (by positivity) m.1 (by linarith [m.2]), h.corank_x_eq j (by positivity) (by linarith)]
  ring

theorem stable_x (n' : k ≠ i) (hb : 0 ≤ b) (l : b ≤ 4 * N) : Stable N lies x u i j (x k b) := by
  obtain rfl | e := eq_or_ne k j
  · refine ⟨lies_x h n', fun c m => le_of_eq ?_⟩
    rw [sup_eq_left.2 (h.anti_x k l), h.corank_u_eq n hb m.1 (by linarith [m.2]), h.corank_x_eq k hb (by linarith)]; ring
  · exact stable_other h p n (lies_x h (by simp [n', e]))

theorem stable_u (hk : k ≠ i) (hl : l ≠ i) (n' : k ≠ l) (m' : b ∈ Icc 0 N) : Stable N lies x u i j (u k l b) := by
  have key {k} (hk : k ≠ i) (n' : k ≠ j) : Stable N lies x u i j (u k j b) := by
    refine ⟨lies_u h n' hk n.symm, fun c m => ?_⟩
    rw [← sup_assoc, h.corank_u_eq n' (by positivity) m'.1 (by linarith [m'.2])]
    exact le_trans (le_of_eq (by ring)) (h.pair n n' hk.symm (by positivity) m.1 m'.1 (by linarith [m.2, m'.2]))
  obtain rfl | e := eq_or_ne l j
  · exact key hk n'
  obtain rfl | e' := eq_or_ne k j
  · exact h.symm l k ▸ key hl e
  · exact stable_other h p n (lies_u h n' (by simp [hk, e']) (by simp [hl, e]))

end GaussianFoundations.Moduli.Germ.Tree

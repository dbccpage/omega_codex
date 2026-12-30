import Gln.GaussianModel.RankTwo.Planes.LegScaling

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices Finset Lin.Sub
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α β κ J : Type} [Fintype α] [Fintype β] [Finite κ] {ω H η h c : ℝ}
  {t f : (α → Problem) → ℝ} {Φ : (α → Problem) → L.Sub κ}

variable (W) in
structure Moduli (S : Finset J) (V : J → L.Div) : Prop where
  modulus : ∀ j ∈ S, Modulus W (V j)
  disjoint : (S : Set J).Pairwise fun j k => V j ⊓ V k = 0

theorem moduli_power (S) {θ : RayPrime → ℝ} (k : ∀ p, 0 < θ p) : Moduli W S fun p => power W p (θ p) :=
  ⟨fun p _ => modulus_power (k p), fun p _ q _ => power_inf (k p).le (k q).le⟩

variable (W) in
def IsCongruenceLipschitz (h H : ℝ) (f : (α → Problem) → ℝ) : Prop :=
  ∀ ⦃J : Type⦄ {S : Finset J} {V} {P : α → Problem} (Q : J → α → Problem) (T : Finset α) {l : α → ℝ}, Moduli W S V → (∀ a, (P a).Size (h * l a)) →
    (∀ j ∈ S, ∀ a ∈ T, Congruent W (V j) h (P a) (Q j a)) → (∀ j, ∀ a ∉ T, Q j a = P a) → ∑ j ∈ S, ddeg (V j) * (f (Q j) - f P - #T) ≤ H + ∑ a, l a

theorem IsCongruenceLipschitz.exists_le (s : IsCongruenceLipschitz W h H f) {S : Finset J} {V} {P : α → Problem} (Q : J → α → Problem) (T : Finset α) {l : α → ℝ} (m : Moduli W S V)
    (n : S.Nonempty) (z : ∀ a, (P a).Size (h * l a)) (ample : H + ∑ a, l a ≤ c * ∑ j ∈ S, ddeg (V j))
    (k : ∀ j ∈ S, ∀ a ∈ T, Congruent W (V j) h (P a) (Q j a)) (e : ∀ j, ∀ a ∉ T, Q j a = P a := by simp) : ∃ j ∈ S, f (Q j) ≤ f P + (#T + c) :=
  have p j i := (m.1 j i).pos
  (exists_le_of_sum p (sum_pos p n) ((s Q T m z k e).trans ample)).imp fun _ h => ⟨h.1, by linarith [h.2]⟩

namespace Rules
variable (Y : Rules W)

structure Weighted (ω : ℝ) (Φ : (α → Problem) → L.Sub κ) : Prop where
  pos : 0 < ω
  bdl (P) : Bdl (Φ P)
  rk_eq (P Q) : rk (Φ P) = rk (Φ Q)
  ht_le (P) : ht (Φ P) ≤ ω * ∑ a, ht (Y.val (P a))
  distAt_le {V} (P Q) : PosDiv V → distAt V (Φ P) (Φ Q) ≤ ω * ∑ a, distAt V (Y.val (P a)) (Y.val (Q a))

structure IsTest (ω H : ℝ) (t : (α → Problem) → ℝ) : Prop where
  pos : 0 < ω
  nonneg (P) : 0 ≤ t P
  bounded : ∃ M, ∀ P, t P ≤ M
  transfer {J : Type} {S : Finset J} {V} (P) (Q : J → α → Problem) : Moduli W S V →
    ∑ j ∈ S, ddeg (V j) * (t (Q j) - t P - ω * ∑ a, distAt (V j) (Y.val (P a)) (Y.val (Q j a))) ≤ H + ω * ∑ a, ht (Y.val (P a))

def score (ω η : ℝ) (t : (α → Problem) → ℝ) (P : α → Problem) : ℝ := t P / (ω * η) + (∑ a, Y.ex (P a)) / (2 * η ^ 2)

theorem weighted_block (p : α → Equiv.Perm Site) : Y.Weighted 1 fun P => sigma fun a => perm (p a) (Y.val (P a)) where
  pos := one_pos
  bdl _ := Bdl.sigma (by simp [Y.bdl])
  rk_eq _ _ := by simp [rk_sigma, Y.rk_val]
  ht_le _ := by simp [ht_sigma, ht_perm, Y.bdl]
  distAt_le _ _ v := by simp [distAt_sigma v]

variable {Y}

theorem Weighted.pi (w : Y.Weighted ω Φ) : Y.Weighted ω fun P : β × α → Problem => .pi fun b => Φ fun a => P (b, a) where
  pos := w.pos
  bdl _ := Bdl.pi fun _ => w.bdl _
  rk_eq _ _ := by simpa only [rk_pi] using sum_congr rfl fun _ _ => w.rk_eq ..
  ht_le _ := by rw [ht_pi fun _ => w.bdl _, Fintype.sum_prod_type, mul_sum]; exact sum_le_sum fun _ _ => w.ht_le _
  distAt_le _ _ v := by rw [distAt_pi v, Fintype.sum_prod_type, mul_sum]; exact sum_le_sum fun _ _ => w.distAt_le _ _ v

theorem Weighted.isTest (w : Y.Weighted ω Φ) {K} (b : Bdl K) : Y.IsTest ω (ht K) fun P => rk (Φ P ⊓ K) where
  pos := w.pos
  nonneg _ := rk_nonneg _
  bounded := ⟨_, fun _ => rk_mono inf_le_right⟩
  transfer {J S V} P Q m := by
    have := sum_distAt_liouville (fun j i => (m.1 j i).nonneg) m.2 (w.bdl P) b
    refine le_trans (b := (∑ j ∈ S, ddeg (V j) * (dist (Φ P) K - distAt (V j) (Φ P) K)) / 2) ?_ (by linarith [w.ht_le P])
    simp only [sum_div, mul_div_assoc]
    refine sum_le_sum fun j i => mul_le_mul_of_nonneg_left ?_ (m.1 j i).pos.le
    have v := (m.1 j i).1
    linarith [rk_inf_eq_dist (Φ P) K, rk_inf_eq_dist (Φ (Q j)) K, w.rk_eq P (Q j), w.distAt_le P (Q j) v, distAt_nonneg v (Φ P) (Φ (Q j)),
      distAt_triangle v (Φ P) (Φ (Q j)) K, distAt_le_dist v (Φ (Q j)) K]

theorem Weighted.neutral (w : Y.Weighted ω Φ) {K} (n : Neutral K) : Y.IsTest ω 0 fun P => rk (Φ P ⊓ K) := n.2 ▸ w.isTest n.1

theorem IsTest.isCongruenceLipschitz_score (i : Y.IsTest ω H t) (e : 0 < η) (o : η ≤ 1) : IsCongruenceLipschitz W (η ^ 2 / (2 * Y.C)) (H / (ω * η)) (Y.score ω η t) := by
  classical
  intro J S V P Q T l m z c fix
  have := Y.C_pos
  have := i.pos
  have k x : Y.C * (η ^ 2 / (2 * Y.C) * x) = η ^ 2 / 2 * x := by field
  have key j (s : j ∈ S) a : 2 * η * distAt (V j) (Y.val (P a)) (Y.val (Q j a)) + Y.ex (Q j a) ≤
      Y.ex (P a) + 2 * Y.defect (V j) (P a) + if a ∈ T then 2 * η ^ 2 else 0 := by
    split_ifs with h
    · linarith [Y.dist_congruent (m.1 j s) (c j s a h), Y.local_le (m.1 j s) (c j s a h), k 1, sq_nonneg (distAt (V j) (Y.val (P a)) (Y.val (Q j a)) - η)]
    · simp [fix j a h, distAt_self (m.1 j s).1, Y.defect_nonneg]
  calc _ ≤ (∑ j ∈ S, ddeg (V j) * (t (Q j) - t P - ω * ∑ a, distAt (V j) (Y.val (P a)) (Y.val (Q j a)))) / (ω * η) +
        (∑ j ∈ S, ∑ a, ddeg (V j) * Y.defect (V j) (P a)) / η ^ 2 := by
        rw [sum_div, sum_div, ← sum_add_distrib]
        refine sum_le_sum fun j s => ?_
        have h := sum_le_sum (s := univ) fun a _ => key j s a
        simp only [sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, score] at h ⊢
        have := (m.1 j s).pos
        linear_combination (norm := (apply le_of_eq; field)) ddeg (V j) / (2 * η ^ 2) * h
    _ ≤ (H + ω * ∑ a, η / 2 * l a) / (ω * η) + (∑ a, η ^ 2 / 2 * l a) / η ^ 2 := by
        grw [i.transfer P Q m]
        rw [sum_comm]
        gcongr with a _ a
        · exact (Y.ht_le (z a)).trans ((k _).trans_le (mul_le_mul_of_nonneg_right (by nlinarith) (pos_of_mul_pos_right (z a).pos (by positivity)).le))
        · exact (Y.sum_defect S V (z a) m.1 m.2).trans_eq (k _)
    _ = _ := by simp only [← mul_sum]; field

end Rules
end RankTwoForms.Planes

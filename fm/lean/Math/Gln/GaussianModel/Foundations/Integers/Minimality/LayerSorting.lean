import Gln.GaussianModel.Foundations.Sites.Main
import Gln.GaussianModel.Foundations.Classes.Main

namespace GaussianFoundations.Integers.Minimal
open Lin.Sub Finset Filter

theorem eventually_sum_var {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p, 0 ≤ p → p ≤ 1 → ∑ j ∈ range n, binTail p n (j + 1) * (1 - binTail p n (j + 1)) ≤ n * ε := by
  filter_upwards [eventually_sum_min_binTail (ε := ε / 3) (by positivity)] with n k p a b
  have l (q : ℝ) : q * (1 - q) + q ≤ min 1 (2 * q) := le_min (by nlinarith [sq_nonneg (1 - q)]) (by nlinarith [sq_nonneg q])
  have := (sum_le_sum fun j _ => l (binTail p n (j + 1))).trans (k p 1 2 a b zero_le_one zero_le_two)
  rw [sum_add_distrib, sum_binTail] at this
  linarith

variable {L : Lin} [Tensor L] {R T : Set Site} {g : ℕ → Equiv.Perm Site} {X S : L.Sub Unit} {m M : ℝ}

theorem sort_unit {K E V : L.Sub Unit} (c : Copies R T g) (x : On R X) (s : On R S) (k : On T K) (e : On T E) (l : K ≤ E) (hM : 0 ≤ M)
    (h : ∀ n j, m ≤ exc (sorted (fun i => perm (g i) V) n j) S + M * exc X (sorted (fun i => perm (g i) V) n j)) :
    m * (rk E - rk K) ≤ exc V (S ⊔ K) + M * exc (X ⊓ E) V := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, rfl⟩ : ∃ η > 0, ε = (1 + M) * η := ⟨ε / (1 + M), by positivity, by field_simp⟩
  obtain ⟨n, var, pos⟩ := ((eventually_sum_var hη).and (eventually_gt_atTop 0)).exists
  let U (Y : L.Sub Unit) (j) := sorted (fun i => perm (g i) Y) n (j + 1)
  have sum Y Y' : ∑ j ∈ range n, exc (U Y j) (U Y' j) ≤ n * exc Y Y' := (sum_excess_sorted_le₂ ..).trans (by simp)
  have key : ∀ j ∈ range n, m * (rk (U E j) - rk (U K j)) ≤ exc (U V j) (U (S ⊔ K) j) + rk (U K j) * (1 - rk (U K j)) +
      M * (exc (U (X ⊓ E) j) (U V j) + rk (U E j) * (1 - rk (U E j))) := fun j hj => by
    have a : U (S ⊔ K) j = S ⊔ U K j := by
      simpa [U, fun i => On.fixed s (c.fix i)] using sorted_sup_pow (fun i _ => c.indep_shared s k i) (mem_range.1 hj)
    have b : U (X ⊓ E) j = X ⊓ U E j := by
      simpa [U, fun i => On.fixed x (c.fix i)] using sorted_inf_pow (j := n) (fun i _ => c.indep_shared x e i) j.succ_pos
    have a' : exc (S ⊔ U K j) S ≤ rk (U K j) := (excess_sup_le₂ ..).trans (by simp [excess_le_rk₂])
    have b' : exc X (X ⊓ U E j) ≤ 1 - rk (U E j) := (excess_inf_le₂ ..).trans (by simpa [exc] using rk_le_one _)
    have i : m ≤ exc (U V j) (S ⊔ U K j) + rk (U K j) + M * (exc (X ⊓ U E j) (U V j) + (1 - rk (U E j))) := by
      refine (h n (j + 1)).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hM))
      · linarith [excess_triangle₄ (U V j) (S ⊔ U K j) S]
      · linarith [excess_triangle₄ X (X ⊓ U E j) (U V j)]
    have le : rk (U K j) ≤ rk (U E j) := rk_mono (sorted_mono (by simp [l]) _)
    have k0 := rk_nonneg (U K j); have e1 := rk_le_one (U E j)
    have d : 0 ≤ 1 - (rk (U E j) - rk (U K j)) := by linarith
    rw [a, b]
    linarith [mul_le_mul_of_nonneg_right i (sub_nonneg.2 le), mul_nonneg d (exc_nonneg (U V j) (S ⊔ U K j)),
      mul_nonneg hM (mul_nonneg d (exc_nonneg (X ⊓ U E j) (U V j))), mul_nonneg k0 (sub_nonneg.2 e1), mul_nonneg hM (mul_nonneg k0 (sub_nonneg.2 e1))]
  have := sum_le_sum key
  have r {Y} (o : On T Y) j : rk (U Y j) = binTail (rk Y) n (j + 1) := c.rk_sorted o ..
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, r k, r e, sum_binTail] at this
  grw [sum, sum, var _ (rk_nonneg K) (rk_le_one K), var _ (rk_nonneg E) (rk_le_one E)] at this
  exact le_of_mul_le_mul_left (a := (n : ℝ)) (by linarith) (by positivity)

theorem sort_layer {κ : Type} [Finite κ] {K E V : L.Sub κ} {Φ} {A : Set Site} (c : Copies R T g) (p : IsPacking Φ) (φ : On T Φ) (φ' : On Aᶜ Φ)
    (x : On R X) (s : On R S) (k : On (T ∩ A) K) (e : On (T ∩ A) E) (v : On A V) (l : K ≤ E) (hM : 0 ≤ M)
    (h : ∀ n j, m ≤ exc (sorted (fun i => perm (g i) (pack Φ V)) n j) S + M * exc X (sorted (fun i => perm (g i) (pack Φ V)) n j)) :
    m * (rk E - rk K) ≤ exc V (S.pow κ ⊔ K) + M * exc (X.pow κ ⊓ E) V := by
  have := p.nonempty
  have key := sort_unit c x s (Class.pack _ φ (On.mono k Set.inter_subset_left)) (Class.pack _ φ (On.mono e Set.inter_subset_left)) (pack_mono l) hM h
  have ix := On.indep x φ c.disjoint; have is := On.indep s φ c.disjoint; have iv := On.indep_compl v φ'
  have ik := On.indep_compl (On.mono k Set.inter_subset_right) φ'; have ie := On.indep_compl (On.mono e Set.inter_subset_right) φ'
  have a : S ⊔ pack Φ K = pack Φ (S.pow κ ⊔ K) := by
    rw [p.packs.pack_sup (Indep.base (by indep)) ik.base, p.packs.pack_pow is.symm]; simp
  have b : X ⊓ pack Φ E = pack Φ (X.pow κ ⊓ E) := by rw [p.packs.pack_inf, p.packs.pack_pow ix.symm]; simp
  rw [a, b, p.rk_pack ik, p.rk_pack ie, p.excess_pack_eq_div_card iv (by indep), p.excess_pack_eq_div_card (by indep) iv] at key
  refine (div_le_div_iff_of_pos_right (Nat.cast_pos.2 (Nat.card_pos (α := κ)))).1 ?_
  convert key using 1 <;> ring

end GaussianFoundations.Integers.Minimal

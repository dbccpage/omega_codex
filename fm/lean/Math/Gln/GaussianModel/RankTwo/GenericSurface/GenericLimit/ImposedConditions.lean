import Gln.GaussianModel.MaassForms.Factor.Basic
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.Foundations.Sites.Words

noncomputable section
namespace RankTwoForms.Limit
open GaussianFoundations Maass Lin.Sub Finset Equiv
variable {L : Lin} [Tensor L] {κ J : Type} [Finite κ] [Fintype J] {T : Set Site} {g : ℕ → Perm Site} {ε : ℝ} {N : ℕ}

def Spans (ε : ℝ) (X : J → L.Sub κ) (Z : L.Sub κ) : Prop := ∀ K, ∃ j, rk (X j ⊓ K) ≤ rk (Z ⊓ K) + ε

def powerKernel (g : ℕ → Perm Site) (N : ℕ) (X : L.Sub Unit) : L.Sub Unit := (range N).sup fun i => perm (g i) X

theorem rankModulo_sorted_powerKernel {K X : L.Sub Unit} (c : Copies ∅ T g) (k : On T K) (x : On T X) (q : rk X < 1) (N r) :
    exc (sorted (fun i => perm (g i) K) N r) (powerKernel g N X) = (1 - rk X) ^ N * binTail (exc K X / (1 - rk X)) N r := by
  have top N : exc ⊤ (powerKernel g N X) = (1 - rk X) ^ N := by simp [exc, powerKernel, rk_finsetSup_indep ((c.indep x x).set_pairwise _)]
  induction N generalizing r with
  | zero => cases r <;> simp [top]
  | succ N ih =>
    obtain _ | r := r
    · simp [top]
    have a {Z : L.Sub Unit} (z : On T Z) r : Indep (sorted (fun i => perm (g i) K) N r) (perm (g N) Z) := .sorted fun _ l => c.indep k z l.ne
    have b {Z : L.Sub Unit} (z : On T Z) : Indep (powerKernel g N X) (perm (g N) Z) := .finsetSup fun _ l => c.indep x z (mem_range.1 l).ne
    have chain (A B C : L.Sub Unit) : exc (A ⊔ B) C = exc A C + exc B (A ⊔ C) := by simp [exc, sup_assoc, sup_left_comm]
    have A := Factor.excess_inf_sup_eq_mul₃ ⟨a (On T).top (r + 1), a x (r + 1), b (On T).top, b x⟩
    have B := Factor.excess_inf_sup_eq_mul₃ ⟨a k r, a x r, (a k (r + 1)).sup_left (b k), (a x (r + 1)).sup_left (b x)⟩
    have C := chain (sorted (fun i => perm (g i) K) N (r + 1)) (sorted (fun i => perm (g i) K) N r) (powerKernel g N X)
    rw [sup_of_le_right (sorted_antitone _ _ r.le_succ), ih, ih] at C
    rw [inf_of_le_left (by simp)] at A
    rw [sorted_succ, powerKernel, range_add_one, sup_insert, sup_comm (perm _ X), ← powerKernel, chain, ← sup_assoc, A, B, ih, eq_sub_of_add_eq' C.symm,
      binTail_succ, (perm _).excess_hom_eq, excess_of_ge₂ le_top]
    have := sub_pos.2 q
    simp; field

theorem spans_of_rankModulo_powerKernel_le {X : J → L.Sub Unit} {Z : L.Sub Unit} (c : Copies ∅ T g) (t : T.Countable) (x : ∀ j, On T (X j)) (z : On T Z) (r : ∀ j, rk (X j) = rk Z)
    (q : rk Z < 1) (e : 0 ≤ ε) (few : (Fintype.card J + 1) * Real.exp (-2 * ε ^ 2 * N) < 1 / 2)
    (h : exc (univ.inf fun j => powerKernel g N (X j)) (powerKernel g N Z) ≤ (1 - rk Z) ^ N / 2) : Spans (2 * ε) X Z := fun K => by
  obtain ⟨S, s, k⟩ := exists_on K
  obtain ⟨f, d, -⟩ := exists_copies ℕ Set.countable_empty (t.union s) s (by simp)
  obtain ⟨σ, -, eq⟩ := c.exists_perm (d.mono le_rfl Set.subset_union_left) Set.countable_empty t
  replace h : exc (univ.inf fun j => powerKernel f N (X j)) (powerKernel f N Z) ≤ (1 - rk Z) ^ N / 2 := by
    rw [← (perm σ).excess_hom_eq] at h
    simpa [powerKernel, eq, x, z] using h
  by_contra! big
  have pos := sub_pos.2 q
  have le (X : L.Sub Unit) (r : rk X = rk Z) : exc K X / (1 - rk Z) ≤ 1 := (div_le_one pos).2 (by simpa [exc, r] using excess_mono₃ (le_top (a := K)) (le_refl X))
  have nn (X : L.Sub Unit) := div_nonneg (exc_nonneg K X) pos.le
  let m := ⌈(exc K Z / (1 - rk Z) - ε) * N⌉₊
  have val {X : L.Sub Unit} (x : On T X) (r : rk X = rk Z) := r ▸ rankModulo_sorted_powerKernel d (On.mono k Set.subset_union_right) (On.mono x Set.subset_union_left) (r ▸ q) N m
  have lo : 1 - binTail (exc K Z / (1 - rk Z)) N m ≤ Real.exp (-2 * ε ^ 2 * N) := by
    obtain l | l := le_total ((exc K Z / (1 - rk Z) - ε) * N) 0
    · simp [m, Nat.ceil_eq_zero.2 l, Real.exp_nonneg]
    · exact one_sub_binTail_hoeffding (nn Z) (le Z rfl) e (Nat.ceil_lt_add_one l).le
  have hi j : binTail (exc K (X j) / (1 - rk Z)) N m ≤ Real.exp (-2 * ε ^ 2 * N) := by
    refine binTail_hoeffding (nn _) (le _ (r j)) e (le_trans ?_ (Nat.le_ceil _))
    have : 2 * ε ≤ (exc K Z - exc K (X j)) / (1 - rk Z) :=
      (le_div_iff₀ pos).2 (by simp only [excess_eq_rank_sub_rank_inf₂, inf_comm K]; linarith [big j, mul_nonneg e (rk_nonneg Z)])
    gcongr; grind
  have sum := (Factor.excess_finset_inf_le (sorted (fun i => perm (f i) K) N m) univ _).trans
    (sum_le_sum fun j _ => (val (x j) (r j)).trans_le (mul_le_mul_of_nonneg_left (hi j) (pow_pos pos N).le))
  have := (excess_triangle₄ ..).trans (add_le_add sum h)
  rw [val z rfl, sum_const, card_univ, nsmul_eq_mul] at this
  nlinarith [pow_pos pos N]

omit [Fintype J] in
theorem Spans.of_pack [Nonempty κ] {X : J → L.Sub κ} {Z : L.Sub κ} {Θ} (p : IsPacking Θ) (o : On Tᶜ Θ) (t : T.Countable) (x : ∀ j, On T (X j)) (z : On T Z)
    (h : Spans (ε / Nat.card κ) (fun j => pack Θ (X j)) (pack Θ Z)) : Spans ε X Z := fun K => by
  obtain ⟨A, a, c, o⟩ := On.exists_countable o
  obtain ⟨σ, S, f, -, -, d, k⟩ := exists_perm_fresh t c K
  have e {X : L.Sub κ} (x : On T X) : rk (pack Θ X ⊓ pack Θ (perm σ K)) = rk (X ⊓ K) / Nat.card κ := by
    rw [← p.packs.pack_inf, p.rk_pack (by sites), ← (perm σ).rk_eq (X ⊓ K), Hom.map_inf, On.fixed x f]
  refine (h (pack Θ (perm σ K))).imp fun j l => ?_
  rwa [e z, e (x j), ← add_div, div_le_div_iff_of_pos_right (Nat.cast_pos.2 Nat.card_pos)] at l

end RankTwoForms.Limit

import Gln.GaussianModel.FormsAsCovers.RankModules.Ultraproducts.Main

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

namespace Steps
open Stable
open Maass (FieldUltraproduct ulim tendsto_rk_ultralimit tendsto_exc_ultralimit tendsto_dist_ultralimit)
local notation "𝒰" => hyperfilter ℕ

section
open Finset
variable {k : Lin} [Tensor k] [Complete k] [Products k] {M : Mod k} {p q : Op k} {r ε : ℝ} {X Y : k.Sub Unit} {S T : Set Site}

theorem exists_shrunk (h : ∀ x ∈ M.ring, ‖q * x * p‖ ≤ r) (pos : 0 < ε) :
    ∃ B C : k.Sub Unit, (∀ x ∈ M.ring, img (q * x * p) B ≤ C) ∧ 1 + rk C - rk B ≤ r + ε := by
  choose B C u w using exists_finite_shrunk h (half_pos pos)
  obtain ⟨𝒱, l⟩ := Ultrafilter.exists_le (atTop : Filter (Finset M.ring))
  obtain ⟨n, b⟩ := exists_nat_gt (8 / ε)
  have p : 0 < n := Nat.cast_pos.1 (lt_trans (by positivity) b)
  let φ X (s : ℕ) := level (.univ : Set (Op k)) 𝒱 X ((s : ℝ) / n)
  obtain ⟨F, H⟩ := ((sum_level (.univ : Set (Op k)) 𝒱 B p).and (sum_level (.univ : Set (Op k)) 𝒱 C p)).exists
  obtain ⟨s, -, le⟩ : ∃ s ∈ range n, 1 + rk (φ C s) - rk (φ B s) ≤ r + ε := by
    refine exists_le_of_sum_le ⟨0, by simpa⟩ ?_
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, φ, abs_lt] at H ⊢
    linear_combination (n : ℝ) * w F + ((div_lt_iff₀ pos).1 b).le / 2 + H.1.1.le + H.2.2.le
  exact ⟨φ B s, φ C s, fun a k => img_level _ (Set.mem_univ _) <|
    Eventually.filter_mono l ((eventually_ge_atTop {⟨a, k⟩}).mono fun F b => u F ⟨a, k⟩ (b (mem_singleton_self _))), le⟩

theorem exists_core (A : Subring (Op k)) (Y : k.Sub Unit) : ∃ Z ≤ Y, (∀ a ∈ A, Keeps a Z) ∧ ∀ X, (∀ a ∈ A, img a X ≤ Y) → X ≤ Z := by
  have s : Maass.Supermodular (fun X => ∀ a ∈ A, X ≤ pre a Y) rk :=
    ⟨⟨⊥, by simp⟩, fun x y a m => sup_le (x a m) (y a m), fun x _ a m => inf_le_left.trans (x a m), fun _ _ => (rk_sup_add_inf ..).ge,
      fun c => IsClosed.and (by simp only [Set.ofPred_forall]; exact isClosed_biInter fun _ _ => isClosed_Iic)
        (isClosed_le continuous_const continuous_rk), 1, fun _ _ => rk_le_one _⟩
  obtain ⟨Z, z⟩ := s.exists_isMaximiser
  have le X (h : ∀ a ∈ A, img a X ≤ Y) : X ≤ Z :=
    right_eq_sup.1 (eq_of_le_of_rk_le le_sup_right (z.le (s.sup (fun a m => img_le_iff.1 (h a m)) z.mem)))
  have b a (m : a ∈ A) := img_le_iff.2 (z.mem a m)
  exact ⟨Z, img_one.ge.trans (b 1 (one_mem _)), fun a m => le _ fun _ n => img_mul.ge.trans (b _ (mul_mem n m)), le⟩

theorem exists_invariant (M : Mod k) (X : k.Sub Unit) (pos : 0 < ε) :
    ∃ a ∈ M.ring, ∃ Z, (∀ b ∈ M.ring, Keeps b Z) ∧ dist Z X ≤ exc (img a X) X + ε := by
  obtain ⟨p, i, rfl⟩ := exists_idem X
  have k : (1 - p).ker = p.range := by rw [← Op.range_one_sub (IsIdempotentElem.one_sub i), sub_sub_cancel]
  let φ (a : M.ring) := ‖(1 - p) * a * p‖
  obtain ⟨a, best⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ a, φ a) (half_pos pos))
  obtain ⟨B, C, u, w⟩ := exists_shrunk (M := M) (fun x m => le_ciSup (f := φ) ⟨1, Set.forall_mem_range.2 fun _ => rank_le_one _⟩ ⟨x, m⟩) (half_pos pos)
  obtain ⟨Z, hi, keeps, lo⟩ := exists_core M.ring (pre (1 - p) C)
  have x := rk_mono (img_le_iff.2 hi)
  have y := (excess_mono₃ le_rfl (lo (img p B) fun x m => by rw [← img_le_iff, ← img_mul, ← img_mul]; exact u x m)).trans (exc_img_img_le p ⊤ B)
  have e : φ a = exc (img a.1 p.range) p.range := by simp only [φ]; rw [← Op.rk_range, ← img_range, img_mul, Stable.rk_img, k, excess_eq_rank_sub_rank_inf₂]
  rw [Stable.rk_img, k, ← excess_eq_rank_sub_rank_inf₂] at x
  rw [img_top, excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one] at y
  exact ⟨a, a.2, Z, keeps, by rw [dist_eq_excess_add_excess]; linarith⟩

theorem on_of_keeps (c : T.Countable) (h : ∀ a ∈ off M.ring T, Keeps a X) : On (M.sites ∪ T) X := ⟨_, le_rfl, M.countable.union c, fun g f => by
  obtain ⟨p, -, rfl⟩ := exists_idem X
  obtain ⟨θ, u, l, e⟩ := OpField.swaps g _ (fun _ => p) (M.countable.union c) f
  have := h θ ⟨M.mem_of_lies (l.mono (by grind)), l.mono (by grind)⟩
  rw [Keeps, img_range, e 0, ← img_range, Op.range_eq_top.2 (Op.isUnit_iff_bijective.1 u).2, img_top, Op.range_smul] at this
  exact eq_of_le_of_rk_le this (by simp)⟩

theorem exists_smaller (c : S.Countable) (o : On Sᶜ X) (p : 0 ≤ r) (l : r ≤ rk X) : ∃ Y ≤ X, On Sᶜ Y ∧ rk Y = r := by
  obtain ⟨T, -, t, f⟩ := id o
  obtain ⟨e, -, le, ne⟩ := exists_fraction k (div_nonneg p (rk_nonneg X)) (div_le_one_of_le₀ l (rk_nonneg X)) (c.union t)
  refine ⟨X ⊓ e.range, inf_le_left, Class.inf _ o (on_range (le.mono (by grind))), ?_⟩
  rw [Indep.rk_inf ⟨T, ⟨T, le_rfl, t, f⟩, on_range (le.mono (by grind))⟩, Op.rk_range, ne, mul_div_cancel_of_imp' fun z => by linarith]

end

variable {k : ℕ → Lin} [∀ n, Tensor (k n)] [∀ n, Complete (k n)] [∀ n, Products (k n)] {ι : Type} {M : KroneckerSequence k ι} {T : Set Site}
  {X Y : (FieldUltraproduct 𝒰 k).Sub Unit}

theorem exists_invariant_terms (c : T.Countable) (h : ∀ a ∈ off M.lim.ring T, Keeps a X) :
    ∃ Z : ∀ n, (k n).Sub Unit, (∀ n, ∀ a ∈ off (M.term n).ring T, Keeps a (Z n)) ∧ ulim 𝒰 Z = X := by
  obtain ⟨X, -, rfl⟩ := Maass.exists_ultralimit_eq X
  choose a m Z keeps near using fun n => exists_invariant ⟨_, (M.term n).countable.union c, (M.term n).ring ⊓ lying _ Tᶜ,
    fun l => ⟨(M.term n).mem_of_lies (l.mono (by grind)), l.mono (by grind)⟩⟩ (X n) (Nat.one_div_pos_of_nat (n := n))
  have e := excess_eq_zero₂.2 (h _ ⟨KroneckerSequence.mem_ring.2 ⟨a, (m · |>.1), rfl⟩, lies_ultralimitOperator (m · |>.2)⟩)
  rw [img_ultralimitOperator] at e
  exact ⟨Z, keeps, dist_le_zero.1 ((le_of_tendsto_of_tendsto' (tendsto_dist_ultralimit 𝒰 _ _) ((tendsto_exc_ultralimit 𝒰 _ _).add tendsto_one_div_add_one_ultrafilter) near).trans
    (by rw [e, add_zero]))⟩

theorem exists_spectator_terms (c : T.Countable) (x : On Tᶜ X) (y : On Tᶜ Y) (e : rk Y = rk X) : ∃ A B : ∀ n, (k n).Sub Unit,
    (∀ n, On Tᶜ (A n) ∧ On Tᶜ (B n) ∧ rk (B n) = rk (A n)) ∧ ulim 𝒰 A = X ∧ ulim 𝒰 B = Y := by
  have terms {X : (FieldUltraproduct 𝒰 k).Sub Unit} (x : On Tᶜ X) : ∃ A : ∀ n, (k n).Sub Unit, (∀ n, On Tᶜ (A n)) ∧ ulim 𝒰 A = X := by
    obtain ⟨p, -, rfl, l⟩ := exists_idem_off c x
    obtain ⟨p, o, rfl⟩ := exists_ultralimitOperator_off l c
    exact ⟨_, fun n => on_range (o n), (range_ultralimitOperator p).symm⟩
  obtain ⟨X, u, rfl⟩ := terms x
  obtain ⟨Y, v, rfl⟩ := terms y
  choose A la oa ra using fun n => exists_smaller c (u n) (le_min (rk_nonneg (X n)) (rk_nonneg (Y n))) inf_le_left
  choose B lb ob rb using fun n => exists_smaller c (v n) (le_min (rk_nonneg (X n)) (rk_nonneg (Y n))) inf_le_right
  have t := (tendsto_rk_ultralimit 𝒰 X).min (tendsto_rk_ultralimit 𝒰 Y)
  rw [e, min_self] at t
  exact ⟨A, B, fun n => ⟨oa n, ob n, (rb n).trans (ra n).symm⟩,
    eq_of_le_of_rk_le (Maass.ultralimit_mono₄ (.of_forall la)) (Maass.rk_ultralimit_eq (t.congr (ra · |>.symm))).ge,
    eq_of_le_of_rk_le (Maass.ultralimit_mono₄ (.of_forall lb)) (e.trans_le (Maass.rk_ultralimit_eq (t.congr (rb · |>.symm))).ge)⟩

end Steps
end FormsAsCovers.Labels

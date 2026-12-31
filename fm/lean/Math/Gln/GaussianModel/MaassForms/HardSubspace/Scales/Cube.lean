import Gln.GaussianModel.MaassForms.HardSubspace.Scales.CubeCorners
import Gln.GaussianModel.MaassForms.HardSubspace.Scales.BlockSwaps

noncomputable section
namespace Maass.HardSubspace₂.Scales
open GaussianFoundations Set Filter Function
open scoped symmDiff
variable {L : Lin} [World L] {M m n : ℕ} {c d δ : ℝ}

def blocks (m : ℕ) (I : Finset ℕ) : Set (Fin M) := {p | p / m ∈ I}

theorem blocks_singleton (p : 0 < m) (a) : blocks (M := M) m {a} = block (a * m) m := by
  ext; simp only [blocks, Finset.mem_singleton, mem_ofPred_eq, Nat.div_eq_iff p, mem_block]; omega

theorem blocks_range (p : 0 < m) : blocks (M := M) m (.range n) = block 0 (n * m) := by ext; simp [blocks, Nat.div_lt_iff_lt_mul p]

def grid (h : n * m ≤ M) : Fin n × Fin m ↪ Fin M := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)

theorem rows_grid (h : n * m ≤ M) (p : 0 < m) (I) : ↑(rows (grid h) I) = blocks (M := M) m (I.map Fin.valEmbedding) := by
  ext q; simp only [rows, blocks, Finset.mem_coe, Finset.mem_map, mem_ofPred_eq, Finset.mem_product, Finset.mem_univ, and_true]; constructor
  · rintro ⟨a, k, rfl⟩; exact ⟨_, k, congr($(finProdFinEquiv.symm_apply_apply a).1.1).symm⟩
  rintro ⟨a, k, e : a.1 = _⟩; exact ⟨(a, ⟨_, q.1.mod_lt p⟩), k, Fin.ext (by simp [grid, e, Nat.mod_add_div])⟩

theorem abs_blocks_sub {y : SubspaceFlag₂ L (Bits M)} (p : 0 ≤ δ) (one : ∀ a < n, exchangeDisplacement y (blocks m {a}) ^ 2 / d ^ 2 ≤ 1 + δ)
    (all : n * (1 - δ) ≤ exchangeDisplacement y (blocks m (.range n)) ^ 2 / d ^ 2) {I} (s : I ⊆ .range n) : |exchangeDisplacement y (blocks m I) ^ 2 / d ^ 2 - I.card| ≤ 2 * n * δ := by
  have add {I J} (h : Disjoint I J) : exchangeDisplacement y (blocks m (I ∪ J)) ^ 2 / d ^ 2 ≤ exchangeDisplacement y (blocks m I) ^ 2 / d ^ 2 + exchangeDisplacement y (blocks m J) ^ 2 / d ^ 2 := by
    grw [← add_div, ← disp_symmDiff_sq_le, ← Finset.symmDiff_eq_union h]
    exact le_of_eq (by congr 3; ext; simp [blocks, mem_symmDiff, Finset.mem_symmDiff])
  have up {I} (s : I ⊆ .range n) : exchangeDisplacement y (blocks m I) ^ 2 / d ^ 2 ≤ I.card * (1 + δ) := by
    induction I using Finset.induction with
    | empty => simp [blocks, disp_empty_eq_zero]
    | insert a I o k => grw [Finset.card_insert_of_notMem o, Finset.insert_eq, add (by simpa), k (by grind), one a (by grind)]; push_cast; linarith
  have e := Finset.card_sdiff_add_card_eq_card s; rw [Finset.card_range] at e; rify at e
  grw [← Finset.union_sdiff_of_subset s, add Finset.disjoint_sdiff, up Finset.sdiff_subset] at all
  have a := mul_nonneg I.card.cast_nonneg p; have b := mul_nonneg (Finset.range n \ I).card.cast_nonneg p
  rw [← e] at all ⊢; exact abs_le.2 ⟨by linarith, by linarith [up s]⟩

theorem exists_flat {f : ℕ → ℝ} (h : f 0 - f n < n * δ) : ∃ k < n, f k - δ ≤ f (k + 1) := by
  obtain ⟨k, m, l⟩ := Finset.exists_lt_of_sum_lt (s := .range n) (f := fun k => f k - f (k + 1)) (g := fun _ => δ) (by rw [Finset.sum_range_sub']; simpa)
  exact ⟨k, Finset.mem_range.1 m, by linarith⟩

theorem exists_cube (p : 0 < c) (n : ℕ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ J : ℕ in atTop, ∃ g, ∀ (L : Lin) [World L] (y : SubspaceFlag₂ L (Bits (2 ^ J))),
    Long c g y → Nonempty (NearCube (Neutral : Class L) n ((218736 / c) ^ 5) ε) := by
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, 2 * (2 ^ n : ℕ) * δ = ε := ⟨ε / (2 * (2 ^ n : ℕ)), by positivity, by field_simp⟩
  obtain ⟨θ, θ0, θε, hθ⟩ : ∃ θ > 0, θ ≤ ε ∧ (1 + 2 * θ) ^ 2 ≤ 1 + δ := ((eventually_le_nhds e).and
    ((Continuous.tendsto (f := fun θ : ℝ => (1 + 2 * θ) ^ 2) (by fun_prop) 0).eventually_le_const (by simpa))).exists_gt
  obtain ⟨N, hN⟩ := exists_lt_nsmul (by positivity : 0 < δ * (c / 2) ^ 2) (279 ^ 2)
  let F := Equiv.Perm (Bits n) ⊕ Fin (2 ^ n)
  obtain ⟨i₀, big⟩ := eventually_atTop.1 <| (eventually_le_root 540 p).and <|
    (eventually_le_root (Nat.card F * 9) one_pos).and (eventually_le_root (Nat.card F * 9) (c := θ * (c / 2)) (by positivity))
  filter_upwards [eventually_ge_atTop (i₀ + N * n)] with J hJ
  obtain ⟨g, hg⟩ := exists_interleave (F := F) (X := Mat (Bits (2 ^ J)) (Bits (2 ^ J))) fun i => Sum.elim
    (fun g => if h : n * 2 ^ i ≤ 2 ^ J then .pull (parallel (grid h) g).symm else 0) fun a => .pull (· ∘ blockSwap (a * 2 ^ i) (2 ^ i))
  refine ⟨g, fun L _ y h => ?_⟩
  let f i := (exchangeDisplacement y (block 0 (2 ^ i)) / √2 ^ i) ^ 2
  obtain ⟨i, lo, hi, flat⟩ : ∃ i ≥ i₀, i + n ≤ J ∧ f i - δ * (c / 2) ^ 2 ≤ f (i + n) := by
    have a : f i₀ ≤ 279 ^ 2 := pow_le_pow_left₀ (div_nonneg (measureRootMeanSquare_nonneg _) (by positivity)) ((div_le_iff₀ (by positivity)).2 (h.upper (by omega))) _
    obtain ⟨k, o, l⟩ := exists_flat (f := fun k => f (i₀ + k * n)) (n := N) (δ := δ * (c / 2) ^ 2)
      (by rw [zero_mul, add_zero, ← nsmul_eq_mul (α := ℝ)]; linarith [show 0 ≤ f (i₀ + N * n) from sq_nonneg _])
    exact ⟨i₀ + k * n, by omega, by nlinarith, by rwa [add_one_mul, ← add_assoc] at l⟩
  obtain ⟨b₁, b₂, b₃⟩ := big i lo
  have R : 0 < √2 ^ i := by positivity
  have far : c / 2 * √2 ^ i ≤ exchangeDisplacement y (block 0 (2 ^ i)) := by linarith [h.lower (i := i) (by omega)]
  have d : 0 < exchangeDisplacement y (block 0 (2 ^ i)) := far.trans_lt' (by positivity)
  grw [mul_assoc θ, far] at b₃
  choose j o eq using hg i
  have k a := eq a ▸ (h.lowers (j a)).mono (m := (i + 1) * (Nat.card F * 9)) (by linarith [o a])
  have room {a} (o : a ≤ 2 ^ n) : a * 2 ^ i ≤ 2 ^ J := by grw [o, ← hi, pow_add, mul_comm]
  have two := n.lt_two_pow_self
  refine nearCube (grid (room two.le)) h.neutral h.bounded d (fun I => ?_) (fun a b q => ?_) fun g => ?_
  · rw [rows_grid _ i.two_pow_pos, ← hδ, ← I.card_map Fin.valEmbedding]
    refine abs_blocks_sub δ0.le (fun a o => ?_) ?_ fun a m => ?_
    · have := (k (.inr ⟨a, o⟩)).close.exchangeDisplacement_le_add (block 0 (2 ^ i))
      grw [blocks_singleton i.two_pow_pos, ← div_pow, ← hθ, exchangeDisplacement, ex_block y (room o)]
      exact pow_le_pow_left₀ (div_nonneg (measureRootMeanSquare_nonneg _) d.le) ((div_le_iff₀ d).2 (by linarith)) _
    · grw [(le_div_iff₀ R).2 far] at flat
      simp only [f, div_pow, sq_root] at flat
      rw [blocks_range i.two_pow_pos, ← pow_add, add_comm, le_div_iff₀ (by positivity)]
      exact le_trans (le_of_eq (by push_cast; rw [pow_add]; field_simp)) ((le_div_iff₀ (by positivity)).1 flat)
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 m; exact Finset.mem_range.2 (a.2.trans two)
  · rw [rows_grid _ i.two_pow_pos, Finset.map_singleton, blocks_singleton i.two_pow_pos]
    refine (h.thin (by omega) (room (a.2.trans two)) (k (.inr ⟨a, a.2.trans two⟩)).close (by linarith) b q).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    grw [← far]; exact le_of_eq (by field_simp; norm_num)
  simpa [Lowers, room two.le] using (k (.inl g)).mono (b₃.trans (mul_le_mul_of_nonneg_right θε d.le))

end Maass.HardSubspace₂.Scales

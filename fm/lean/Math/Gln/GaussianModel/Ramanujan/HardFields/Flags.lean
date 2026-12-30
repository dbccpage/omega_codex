import Gln.GaussianModel.Ramanujan.HardFields.Separating
import Gln.GaussianModel.Ramanujan.HardFields.LargeWidth
import Gln.GaussianModel.Ramanujan.Pigeonhole.Basic
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Mixing.LowerBound
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Mixing.PermutationCode

noncomputable section

namespace RamanujanBound.HardFields

open GaussianFoundations Filter Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open Maass.HardSubspace₂ (Bits Unimodular displacement repeats)
open scoped BigOperators

theorem nonempty_hardFlag {L : Lin} [Ranked L] {α σ : Type} [Fintype α] [Nonempty α] [Fintype σ] [DecidableEq σ] {n : ℕ} [NeZero n] {K : ℝ}
    {π : α → Equiv.Perm σ} {F : GaussianFoundations.Flag (L.Sub α)} (s : F.LawSupportedIn (.Icc (-1) 1)) (still : displacement F (unimodular_permute π) ≤ K / √n)
    (wide : K⁻¹ ≤ 𝔼 y : σ × Fin n → Bool, 𝔼 x : σ × Fin n → Bool, mix F (part (Fin n) π .univ (sgn ∘ x) (sgn ∘ y))) : Nonempty (HardFlag L K n) := by
  obtain ⟨y, -, wide⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty wide
  have b := Flag.lawSupportedIn_Icc_iff.1 s
  refine ⟨{ σ, α, π, ν := F, word := y.curry, bdd := ⟨2, top_unique (b.1.ge.trans (F.antitone (by simp))), b.2 _ one_lt_two⟩, norm_le := ?_, still := ?_, wide := ?_ }⟩
  · simpa [normalisedDist, d] using d_zero_le s
  · rw [← normalisedDist_map _ _ (isEmb (unimodular_permute π)), normalisedDist_comm]
    refine le_trans (le_of_eq (congrArg (normalisedDist · _) (GaussianFoundations.Flag.ext fun t => ?_))) still
    exact le_antisymm (Lin.Sub.map_le_iff.2 le_rfl) ((unimodular_permute π _).2.forall.2 fun x m => ⟨x, m, rfl⟩)
  · grw [div_eq_mul_inv, wide, Finset.mul_expect]
    refine (Fintype.expect_equiv (.curry ..) _ _ fun x => ?_).le
    rw [← abs_of_nonneg (Real.sqrt_nonneg n), ← mix_smul, wid, Nat.card_eq_fintype_card, neg_add']
    simp only [show ∀ f : α → ℝ, obs (L := L) f = ofFun f from fun _ => by ext; simp]
    refine congrArg (mix F) (funext fun a => ?_)
    have (a b : Bool) : sgn a * sgn b = if a = b then 1 else -1 := by cases a <;> cases b <;> simp [sgn]
    have p := NeZero.pos n
    simp only [Pi.smul_apply, part_apply, matchSum, Function.comp_apply, this, Real.sqrt_mul (Nat.cast_nonneg _), smul_eq_mul, Fintype.card_fin]; field_simp; rfl

theorem exists_constant (L : Lin) [Ranked L] {c : ℝ} (c0 : 0 < c) (C : ℝ) : ∃ K ≥ (1 : ℝ), ∀ {α : Type} [Fintype α] [Nonempty α] {n : ℕ} [NeZero n]
    {π : α → Equiv.Perm (Fin 1 × Bits (4 * n))} {F : GaussianFoundations.Flag (L.Sub α)} {S}, (Pairwise fun a b => Fintype.card (Fin 1 × Bits (4 * n)) < 2 * hammingDist (π a ·) (π b ·)) →
    F.LawSupportedIn (.Icc (-1) 1) → c ≤ mixSet F S → displacement F (unimodular_permute π) ≤ C / √n → Nonempty (HardFlag L K n) := by
  have m0 := Maass.HardSubspace₂.Permutations.meanPos_pos
  obtain ⟨γ, γ0, eγ⟩ : ∃ γ > 0, 3 * γ = Maass.HardSubspace₂.Permutations.meanPos / 24576 * c := ⟨_, by positivity, mul_div_cancel₀ _ three_ne_zero⟩
  obtain ⟨T, T0, signs⟩ := exists_signs (L := L) γ0
  refine ⟨max 1 (max C (T / γ)), le_max_left .., fun {α _ _ n _ π F S} apart s wide still => nonempty_hardFlag s (still.trans (by gcongr; simp)) ?_⟩
  have := (mix_large F (fun _ _ => Subsingleton.elim ..) apart S).trans (signs π .univ s)
  grw [← wide, ← eγ] at this
  grw [← le_max_right, ← le_max_right, inv_div, div_le_iff₀ T0]; linarith

theorem question_le {N n : ℕ} (size : 2 ^ N = n * 2 ^ (4 * n)) (l : N < 5 * n) (big : 3 ≤ n) : (√(2 ^ (4 * n)) + (N + 1)) / √2 ^ N ≤ 2 / √n := by
  have : (N + 1 : ℝ) ≤ √(2 ^ (4 * n)) := Real.le_sqrt_of_sq_le <| by
    rw [show 4 * n = n * 2 * 2 by ring, pow_mul, pow_mul]; gcongr; norm_cast; clear size; nlinarith [n.lt_two_pow_self]
  have root : √2 ^ N = √n * √(2 ^ (4 * n)) := (sq_eq_sq₀ (by positivity) (by positivity)).1 <| by
    rw [Maass.HardSubspace₂.Scales.sq_root, mul_pow, Real.sq_sqrt (by simp), Real.sq_sqrt (by simp)]; exact mod_cast size
  grw [this, root, ← two_mul, mul_div_mul_right _ _ (by positivity)]

theorem Witnesses.exists_isHard {p : ℕ} (H : Witnesses p) : ∃ F : Fld p, IsHard F.L := by
  have grow : StrictMono fun m => m + 4 * 2 ^ m := strictMono_nat_of_lt_succ fun _ => by omega
  obtain ⟨n, en⟩ : ∃ n : ℕ → ℕ, ∀ m, n (m + 4 * 2 ^ m) = 2 ^ m := ⟨_, grow.injective.extend_apply (2 ^ ·) 0⟩
  choose! π _ apart using fun N (l : 3 ≤ n N) (size : 2 ^ N = n N * 2 ^ (4 * n N)) =>
    exists_perms (α := Bits (2 ^ N)) (Λ := Bits (4 * n N)) (r := 1) l (by simp) (by simp [size])
  let B N (j : Option Bool) : Type := Option.rec (Fin 1 × Bits (4 * n N)) (fun _ => Empty) j
  have fin : ∀ N j, Finite (B N j) := fun N => Option.rec (inferInstanceAs (Finite (Fin 1 × Bits (4 * n N)))) fun _ => inferInstanceAs (Finite Empty)
  obtain ⟨F, c, c0, C, C0, h⟩ := @exists_separating _ p H _ (by simp) B fin
    (fun N => Option.rec (permute (π N)) fun b => Maass.HardSubspace₂.Copies.inside (Empty → Bool) (shears _ b 1))
    fun N => Option.rec (unimodular_permute _) (unimodular_shears (Empty → Bool) _)
  obtain ⟨K, K1, hard⟩ := exists_constant F.L (c := c ^ 2 / 320) (by positivity) (C * 2)
  refine ⟨F, K, K1, (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).frequently (Eventually.frequently ?_)⟩
  filter_upwards [grow.tendsto_atTop.eventually (h.and (Maass.HardSubspace₂.Scales.eventually_le_root C (c := c ^ 2 / 80) (by positivity))), eventually_ge_atTop 2] with m h lo
  have two := m.lt_two_pow_self
  replace en := en m
  generalize eN : m + 4 * 2 ^ m = N at h en
  obtain ⟨⟨y, s, far, low⟩, small⟩ := h
  have size : 2 ^ N = n N * 2 ^ (4 * n N) := by rw [en, ← pow_add, eN]
  rw [← en] at two eN ⊢
  have big : 3 ≤ n N := by omega
  have : NeZero (n N) := ⟨by omega⟩
  have slots : Nat.card (B N none) = 2 ^ (4 * n N) := by simp [B]
  have empty b : Nat.card (B N (some b)) = 0 := by simp [B]
  obtain ⟨S, wide⟩ := exists_wide (κ := Empty → Bool) s (ε := c ^ 2 / 80) fun b => (low (some b) (by simp [empty])).trans <| by
    rw [div_le_iff₀ (by positivity)]; simpa [empty, mul_comm] using small
  refine hard (S := S) (apart N big size) s (by linarith only [wide, pow_le_pow_left₀ c0.le far 2])
    ((low none (by rw [slots, size]; exact Nat.le_mul_of_pos_left _ (NeZero.pos _))).trans ?_)
  rw [slots, mul_div_assoc, mul_div_assoc, Nat.cast_pow]; exact mul_le_mul_of_nonneg_left (question_le size (by omega) big) C0.le

end RamanujanBound.HardFields

import Gln.GaussianModel.MaassForms.TwoLegs.Flow.ReducedSolutions
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.BlockComparison
import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.FiniteStackApproximation
import Gln.GaussianModel.Foundations.Motives.NumberFields.MarkedLine.SectionCount

noncomputable section
namespace Maass.Legs.Flowing
open GaussianFoundations Finset Filter Topology Blocks.Flowing
open Ideles (Place pnorm)
open Motives.Fields (Fermat eventually_fermat isFrob_pnorm)
open scoped Classical

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓦 : Wide τ F L} {X : Marked F L} {s s' β β' D D' : ℝ} {q : ℕ}

variable (F) in
theorem exists_prime_near {δ : ℝ} (d : 0 < δ) : ∀ᶠ x : ℝ in atTop, ∃ 𝔭 : Place F, (pnorm 𝔭).Prime ∧ pnorm 𝔭 ≤ x ∧ x ≤ pnorm 𝔭 * (1 + δ) := by
  have l : 0 < Real.log (1 + δ) := Real.log_pos (by simpa)
  obtain ⟨η, e0, le⟩ := exists_pos_mul_lt l (Real.log (1 + δ) + 1)
  filter_upwards [(tendsto_atTop_add_const_right _ (-Real.log (1 + δ)) Real.tendsto_log_atTop).eventually (PrimeFacts.mertens (K := F) η e0),
    eventually_gt_atTop 0] with x mass x0
  obtain ⟨⟨v, prime⟩, lo, hi⟩ : {v : Ideles.DegOne F | Real.log (pnorm v.1) ∈ Set.Ioc (Real.log x + -Real.log (1 + δ)) (Real.log x)}.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun z => by
      have := (abs_le.1 (mass (Real.log x) (by linarith))).1
      rw [z, primeMass, finsum_mem_empty] at this; linarith
  have p0 := Ideles.pnorm_pos v
  refine ⟨v, prime, (Real.log_le_log_iff p0 x0).1 hi, (Real.log_le_log_iff x0 (by positivity)).1 ?_⟩
  rw [Real.log_mul p0.ne' (by positivity)]; linarith

variable (F) in
theorem exists_primes {Q : ℕ → Prop} (h : ∀ᶠ p in atTop, Q p) {B : ℝ} (b : 0 ≤ B) :
    ∃ S : Finset (Place F), (∀ 𝔭 ∈ S, (pnorm 𝔭).Prime ∧ Q (pnorm 𝔭)) ∧ B < ∑ 𝔭 ∈ S, Real.log (pnorm 𝔭) / pnorm 𝔭 := by
  obtain ⟨p₀, h⟩ := eventually_atTop.1 h
  obtain ⟨t, mass, big⟩ := ((PrimeFacts.mertens (K := F) _ one_half_pos).and (Real.tendsto_exp_atTop.eventually_ge_atTop (p₀ : ℝ))).exists
  have fin : {v : Ideles.DegOne F | Real.log (pnorm v.1) ∈ Set.Ioc t (t + 2 * B + 2)}.Finite := (finite_log_le F _).subset fun _ m => m.2
  have := (abs_le.1 (mass (t + 2 * B + 2) (by linarith))).1
  rw [primeMass, finsum_mem_eq_finite_toFinset_sum _ fin] at this
  refine ⟨fin.toFinset.map (.subtype _), forall_mem_map.2 fun v m => ⟨v.2, h _ ?_⟩, by rw [sum_map]; exact lt_of_lt_of_le (by linarith) (le_sub_iff_add_le.1 this)⟩
  exact_mod_cast big.trans ((Real.le_log_iff_exp_le (Ideles.pnorm_pos _)).1 (fin.mem_toFinset.1 m).1.le)

theorem eventually_split (X : Marked F L) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭 : Place F, pnorm 𝔭 = p → ∀ b ∈ X.support, Fermat p 𝔭 b b :=
  (X.support.eventually_all.2 fun b _ => eventually_fermat b).mono fun _ h prime 𝔭 e b m => h b m prime 𝔭 1 (e ▸ isFrob_pnorm 𝔭)

variable (𝓦) in
theorem exists_blocks [HasBlocks] (X : Marked F L) (b : 0 < β) : ∃ 𝓑 : Blocks F L, 𝓑.HasSize 𝓦 β ∧ ∀ b, On 𝓑.sitesᶜ (X b) := by
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨S, c, o⟩ := exists_on_family X.toFun
  obtain ⟨𝓑, d, h⟩ := HasBlocks.out 𝓦 b c
  exact ⟨𝓑, h, fun b => On.mono (o b) d.subset_compl_right⟩

variable (𝓦 X) in
def blockCount (q a : ℕ) (β : ℝ) : ℝ := count 𝓦.toMatrices X (q * β) (a * β) / β

variable (H : ExactLine 𝓦.toMatrices)
include H

theorem count_le_add (p : 0 < s) (l : s ≤ s') {y : ℝ} (y0 : 0 ≤ y) (d : D' ≤ D + y) : count 𝓦.toMatrices X s' D' ≤ count 𝓦.toMatrices X s D + y := by
  have := (abs_le.1 (Box.abs_count_sub (X := X) (D := D) (D' := D + y) H p)).2
  rw [add_sub_cancel_left, abs_of_nonneg y0] at this
  linarith [(H.count_sub X D' p l).1, Box.count_mono (X := X) H p d]

variable (q0 : 0 < q) (a : ℕ)
include q0

theorem blockCount_le (b : 0 < β) : blockCount 𝓦 X q a β ≤ blockCount 𝓦 X (q + 1) a β + #X.support := by
  have := (H.count_sub X (s := q * β) (s' := (q + 1 : ℕ) * β) (a * β) (by positivity) (by gcongr; simp)).2
  rw [blockCount, blockCount, div_add' _ _ _ b.ne']; gcongr; push_cast at *; linarith

variable [HasBlocks]

theorem blockCount_mul : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭 : Place F, pnorm 𝔭 = p → ∀ β > 0,
    blockCount 𝓦 X q a (p * β) ≤ blockCount 𝓦 X q a β + 1 + #X.support := by
  obtain ⟨C, -, low⟩ := exists_ht_jetMat L X.support
  filter_upwards [eventually_split X, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (C * (a : ℝ) ^ 2)]
    with p fermat big prime 𝔭 e β b
  obtain ⟨𝓑, h, off⟩ := exists_blocks 𝓦 X b
  have p0 := prime.pos
  have s0 := 𝓑.scale_pos
  have lp : 0 < Real.log p := Real.log_pos (mod_cast prime.one_lt)
  let Y := X.line 𝓑 off _ subset_rfl
  have := rk_upper (X := Y) (X' := Y) (k := 1) (fun c m => ⟨c, rfl, fermat prime 𝔭 e c m⟩) p0 lp (by rw [e]; simp) q a
  grw [show ht (Blocks.plot 𝓑 (jetMat Y.pts q a)) ≤ 𝓑.scale * Real.log p from (low ..).trans (by grw [big, mul_comm]; rfl), div_self_le_one] at this
  have k := h.rk_sections (X := X) (Y := Y) (m := p * (q + 1)) (p * a) rfl (by positivity)
  grw [blockCount_le H q0 a (by positivity)]
  rw [add_le_add_iff_right, blockCount, blockCount, ← h.rk_sections (Y := Y) a rfl q0, mul_div_cancel_left₀ _ b.ne', div_le_iff₀ (by positivity)]
  refine le_of_eq_of_le (.trans (by congr 1 <;> push_cast <;> ring) k.symm) (by linear_combination β * this)

theorem blockCount_div (b : 0 < β) : ∃ᶠ p : ℕ in atTop, blockCount 𝓦 X q a (β / p) ≤ blockCount 𝓦 X q a β + 1 + #X.support := fun no => by
  obtain ⟨C, C0, low⟩ := exists_ht_jetMat L X.support
  obtain ⟨S, hS, big⟩ := exists_primes F ((eventually_split X).and no) (B := C * (a : ℝ) ^ 2) (by positivity)
  obtain ⟨N, N0, dvd⟩ : ∃ N > 0, ∀ 𝔭 ∈ S, pnorm 𝔭 ∣ N := ⟨_, prod_pos fun 𝔭 m => (hS 𝔭 m).1.pos, fun _ => dvd_prod_of_mem _⟩
  obtain ⟨𝓑, h, off⟩ := exists_blocks 𝓦 X (β := β / N) (by positivity)
  let Y := X.line 𝓑 off _ subset_rfl
  let Δ (𝔭 : Place F) : ℝ := N * (Real.log (pnorm 𝔭) / pnorm 𝔭)
  have pos 𝔭 : 0 < Δ 𝔭 := mul_pos (by positivity) (div_pos (Real.log_pos (Ideles.one_lt_pnorm' 𝔭)) (Ideles.pnorm_pos 𝔭))
  obtain ⟨𝔭, m, small⟩ : ∃ 𝔭 ∈ S, Δ 𝔭 * surplus Y (N * q) (N * a) (Δ 𝔭 • 𝓑.div 𝔭) < Δ 𝔭 * N := exists_lt_of_sum_lt <| by
    refine ((sum_surplus Y _ _ S fun 𝔭 => (pos 𝔭).le).trans ((div_le_iff₀ 𝓑.scale_pos).2 (low ..))).trans_lt ?_
    rw [← sum_mul, ← mul_sum]; push_cast; linear_combination (N : ℝ) ^ 2 * big
  obtain ⟨prime, fermat, no⟩ := hS 𝔭 m
  obtain ⟨k, e⟩ := dvd 𝔭 m
  have p0 := prime.pos
  have k0 : 0 < k := Nat.pos_of_mul_pos_left (e ▸ N0)
  have := rk_lower (X := Y) (X' := Y) (k := k) (fun c m => ⟨c, rfl, fermat prime 𝔭 rfl c m⟩) p0 (pos 𝔭)
    (le_of_eq (by simp only [Δ, e, Nat.cast_mul]; field)) (k * q) (k * a)
  grw [← mul_assoc, ← mul_assoc, ← e, (lt_of_mul_lt_mul_left small (pos 𝔭).le).le] at this
  have l := h.rk_sections (X := X) (Y := Y) (m := k * q + k) (k * a) rfl (by positivity)
  have u := h.rk_sections (X := X) (Y := Y) (m := N * q) (N * a) rfl (by positivity)
  refine no ((blockCount_le H q0 a (by positivity)).trans ?_)
  rw [add_le_add_iff_right, blockCount, blockCount, Eq.trans (a := count _ X ((q + 1 : ℕ) * _) _) (by congr 1 <;> push_cast [e] <;> field) l.symm,
    Eq.trans (a := count _ X (q * β) _) (by congr 1 <;> push_cast <;> field) u.symm]
  field_simp; linarith

theorem blockCount_le_add (b : 0 < β) (b' : 0 < β') : blockCount 𝓦 X q a β' ≤ blockCount 𝓦 X q a β + (2 * #X.support + 3) := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt one_pos (a : ℝ)
  obtain ⟨p₀, mul⟩ := eventually_atTop.1 (blockCount_mul (X := X) H q0 a)
  obtain ⟨p, div, p0, ⟨𝔭, prime, lo, hi⟩, big⟩ := ((blockCount_div (X := X) H q0 a b).and_eventually ((eventually_gt_atTop 0).and
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos b' b)).eventually ((exists_prime_near F d).and (eventually_ge_atTop (p₀ * (1 + δ))))))).exists
  replace mul := mul _ (Nat.cast_le.1 (le_of_mul_le_mul_right (big.trans hi) (by positivity))) prime 𝔭 rfl (β / p) (by positivity)
  have := prime.pos
  have c : 0 < pnorm 𝔭 * (β / p) := by positivity
  replace lo : pnorm 𝔭 * (β / p) ≤ β' := by grw [lo]; apply le_of_eq; field
  replace hi : β' ≤ pnorm 𝔭 * (β / p) * (1 + δ) := by grw [mul_right_comm, ← hi]; apply le_of_eq; field
  generalize pnorm 𝔭 * (β / p) = γ at *
  have : blockCount 𝓦 X q a β' ≤ blockCount 𝓦 X q a γ + 1 := by
    rw [blockCount, blockCount, div_add_one c.ne']
    refine div_le_div₀ (add_nonneg (Box.count_nonneg H (by positivity)) c.le) (count_le_add H (by positivity) (by gcongr) c.le ?_) c lo
    linear_combination (a : ℝ) * hi + γ * small.le
  linarith

omit q0

theorem count_div_le (p : 0 < s) (p' : 0 < s') (d : 0 ≤ D) : count 𝓦.toMatrices X s' (s' * D) / s' ≤ count 𝓦.toMatrices X s (s * D) / s := by
  refine sub_nonpos.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (2 * #X.support + 4 : ℝ)) ((eventually_gt_atTop 0).mono fun q q0 => ?_))
  have := blockCount_le_add (X := X) (β := s / q) (β' := s' / q) H q0 ⌊q * D⌋₊ (by positivity) (by positivity)
  rw [blockCount, blockCount, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)] at this
  grw [count_le_add (X := X) (D' := s' * D) (D := ⌊q * D⌋₊ * (s' / q)) (y := s' / q) H p' le_rfl (by positivity)
    (by grw [← add_one_mul, ← Nat.lt_floor_add_one]; apply le_of_eq; field),
    ← Box.count_mono (X := X) (D' := s * D) (D := ⌊q * D⌋₊ * (s / q)) H p (by grw [Nat.floor_le (by positivity)]; apply le_of_eq; field)]
  rw [le_div_iff₀ (by positivity)]
  linear_combination (norm := skip) this
  apply le_of_eq; field

theorem count_mul (X : Marked F L) (D) (p : 0 < s) : count 𝓦.toMatrices X s (s * D) = s * count 𝓦.toMatrices X 1 D := by
  obtain d | d := le_total D 0
  · rw [Box.count_of_nonpos H one_pos d, Box.count_of_nonpos H p (mul_nonpos_of_nonneg_of_nonpos p.le d), mul_zero]
  have := (count_div_le (X := X) H one_pos p d).antisymm (count_div_le H p one_pos d)
  rwa [div_one, one_mul, div_eq_iff p.ne', mul_comm _ s] at this

instance [ExactLines] : Scales := ⟨fun 𝓦 X _ D _ => count_mul (ExactLines.out 𝓦) X D⟩

end Maass.Legs.Flowing

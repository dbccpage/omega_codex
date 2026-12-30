import Gln.Reciprocity.FontaineMazur.FineMarks.Descent.RemovingSmallMark

noncomputable section

open Set Function CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal

namespace FontaineMazurTheory.Fine.Descent

variable {P : Points} {Θ H S : Type} [AddCommGroup Θ] {π : Θ →+ Θ} {Z : ℕ → Set Θ} {g T T' L : ℕ}

theorem Balls.mono (h : Balls π Z) : Monotone Z :=
  monotone_nat_of_le_succ fun b x hx => by simpa using h.add hx (h.zero b)

theorem Balls.iterate (h : Balls π Z) {b : ℕ} {x : Θ} (hx : x ∈ Z b) (k : ℕ) : π^[k] x ∈ Z (b + k) := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [iterate_succ_apply']; exact h.map ih

theorem tiny_nonneg (T : ℕ) : 0 ≤ tiny T := by unfold tiny; positivity

theorem exists_margin (large : 100 ≤ T) : ∃ ε : ℝ, Margin (T + T) ε ∧ 17 * T * ε + ε ≤ 1 / T ∧
    ∀ T' ≥ T, tiny T' * (T' + 1) ≤ ε ^ 108 := by
  have h : (100 : ℝ) ≤ T := mod_cast large
  refine ⟨((T : ℝ) ^ 6)⁻¹, ⟨by push_cast; linarith, by positivity, ?_⟩, ?_, fun T' le => ?_⟩
  · push_cast; field_simp; nlinarith
  · have : (T : ℝ) ^ 2 ≤ T ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    field_simp; nlinarith
  have le : (T : ℝ) ≤ T' := mod_cast le
  have pos : (0 : ℝ) < T' := by linarith
  rw [tiny, inv_pow, ← pow_mul, inv_mul_le_iff₀ (by positivity), le_mul_inv_iff₀ (by positivity)]
  calc _ ≤ (T' : ℝ) ^ 2 * T' ^ (6 * 108) := by gcongr; nlinarith
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by norm_num)

theorem tiny_add_tiny_le (large : 100 ≤ T) : tiny T + tiny T ≤ tiny T * (T + 1) := by
  have h : (100 : ℝ) ≤ T := mod_cast large
  nlinarith [tiny_nonneg T]

variable [Finite Θ] [AddCommGroup H] [Finite H] [Finite S] [Nonempty S] {β : P.Pairing} [β.IsLocal]
  {Y Y' X X' : Box P Θ} {ι : H →+ Θ}

def IsLevel {B : Type} [Finite B] [Nonempty B] (Y : Box P Θ) (T : ℕ) (ζ : B → Θ) : Prop :=
  Invariant univ ζ ∨ ∃ T' ≥ T, ∃ K, Real.log (Nat.card B) ≤ T' ^ 2 ∧ Y.Reads K T (tiny T') ∧ Invariant K ζ

theorem disagreement_sq_le_add_one_div {B : Type} [Finite B] [Nonempty B] {ζ : B → Θ} (large : 100 ≤ T)
    (card : Real.log (Nat.card H) ≤ T ^ 2) (seed : Real.log (Nat.card S) ≤ T ^ 2) (y : Y.Tame β ι T)
    (x : X.Tame β ι T) (hy : IsLevel Y T ζ) (hx : IsLevel X T ζ) (inv : Invariant (range ι) ζ) (d d' : S → Θ) :
    β.dis (Y.pt (displace ι d)) (X.pt (displace ι d')) ^ 2 ≤
      β.dis (Y.pt (displace ζ d)) (X.pt (displace ζ d')) ^ 2 + 1 / T := by
  obtain ⟨ε, margin, error, small⟩ := exists_margin large
  have pos := margin.pos
  have blind {Y : Box P Θ} (y : Y.Tame β ι T) : Y.BlindTopDigitInvariant β (T + T) (ε ^ 108) ι :=
    y.blindTopDigitInvariant_of_tame.mono le_self_add (by linarith [small T le_rfl, tiny_add_tiny_le large, tiny_nonneg T])
  have rounds {Y : Box P Θ} (y : Y.Tame β ι T) (h : IsLevel Y T ζ) : Y.Rounds (T + T) (ε ^ 108) ζ := by
    obtain h | ⟨T', le, K, card, r, inv⟩ := h
    · exact (blind y).rounds h (by positivity)
    refine ⟨K, _, r.mono le_rfl le_self_add le_rfl, inv, tiny_nonneg T', le_trans ?_ (small T' le)⟩
    gcongr
    exacts [tiny_nonneg T', norm_neg_le (Λ := T') card]
  have := (blind y).disagreement_sq_le_lower_level (blind x) margin (margin.pow_le 108 36)
    (by rw [log_card_prod]; push_cast; linarith [sq_nonneg (T : ℝ)]) (rounds y hy) (rounds x hx) inv d d'
  linarith [(by positivity : 0 ≤ T * ε)]

theorem exists_large (balls : Balls π Z) (large : 100 ≤ T) (pos : 0 < g) (room : T ≤ L)
    (stable : MapsTo π (range ι) (range ι)) (card : Real.log (Nat.card H) ≤ T ^ 2)
    (first : Stage β P.innerPairing Y Y' ι π (Z (L - 2 * g)) g T) (second : Stage β β X X' ι π (Z (L - 2 * g)) g T)
    (seed : Real.log (Nat.card S) ≤ g ^ 2) {σ : S → Θ} (bounded : ∀ z, σ z ∈ Z (2 * g)) (j : ℕ)
    (fits : 4 * (j * g) + g ≤ T) :
    ∃ (S' : Type) (_ : Finite S') (_ : Nonempty S') (σ' : S' → Θ), (∀ z, σ' z ∈ Z (4 * (j * g) + 3 * g)) ∧
      Real.log (Nat.card S') ≤ (j * g : ℕ) * T ∧
      j * (β.dis (Y.pt (displace ι (π^[L - g] ∘ σ))) (X.pt (displace ι (π^[L - g] ∘ σ))) ^ 2 -
          β.dis (Y.pt ι) (X.pt ι) ^ 2 - 1 / T) ≤
        β.dis (Y'.pt (displace ι (π^[L - T] ∘ σ'))) (X'.pt (displace ι (π^[L - T] ∘ σ'))) ^ 2 := by
  induction j with
  | zero => exact ⟨Unit, inferInstance, inferInstance, 0, fun _ => balls.zero _, by simp, by simp [sq_nonneg]⟩
  | succ j ih =>
    rw [Nat.succ_mul j] at fits ⊢
    generalize j * g = n at *
    obtain ⟨S', _, _, σ', mem, card', le⟩ := ih (by omega)
    have seed : Real.log (Nat.card S) ≤ g * T := seed.trans (by rw [sq]; gcongr; omega)
    refine ⟨S' × S, inferInstance, inferInstance, displace σ' (π^[4 * (n + g)] ∘ σ), fun z => ?_,
      by rw [log_card_prod]; push_cast; linarith, ?_⟩
    · exact balls.mono (by omega) (balls.add (balls.mono (by omega) (mem z.1)) (balls.iterate (bounded z.2) _))
    obtain ⟨ε, margin, error, small⟩ := exists_margin large
    obtain ⟨k, hk⟩ := exists_add_of_le fits
    obtain ⟨θ, hθ⟩ : ∃ θ : Θ →+ Θ, θ = π^[k] := ⟨.mk' π^[k] (iterate_map_add π k), rfl⟩
    have total : ((n + g : ℕ) : ℝ) * T ≤ T * T := by gcongr; omega
    have h := peel (θ := θ) margin (tiny_nonneg T) ((tiny_add_tiny_le large).trans (small T le_rfl))
      (by simp only [log_card_prod]; push_cast at total ⊢; linarith [sq_nonneg (T : ℝ)]) (hθ ▸ stable.iterate k)
      first.small.blindTopDigitInvariant_of_tame first.large.blindTopDigitInvariant_of_tame second.small.blindTopDigitInvariant_of_tame second.large.blindTopDigitInvariant_of_tame (hθ ▸ first.shears k (by omega))
      (hθ ▸ second.shears k (by omega)) first.short second.short (π^[L - T] ∘ π^[4 * (n + g)] ∘ σ)
      (d' := π^[L - T] ∘ σ') fun z => by
        rw [hθ]; exact balls.mono (by omega) (balls.iterate (balls.iterate (mem z) _) _)
    have e1 : θ ∘ π^[L - T] ∘ π^[4 * (n + g)] ∘ σ = π^[L - g] ∘ σ := by
      ext z; simp only [hθ, comp_apply, ← iterate_add_apply]; congr 1; omega
    have e2 : displace (π^[L - T] ∘ σ') (π^[L - T] ∘ π^[4 * (n + g)] ∘ σ) =
        π^[L - T] ∘ displace σ' (π^[4 * (n + g)] ∘ σ) := by ext z; simp
    rw [e1, e2] at h
    push_cast at h ⊢
    linarith

end FontaineMazurTheory.Fine.Descent

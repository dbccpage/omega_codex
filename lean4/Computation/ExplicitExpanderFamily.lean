import Computation.CountDerivLowerBounds

/-!
# Explicit Infinite Bounded-Degree Expander Family (`G_t`) via Pure-`ℤ` Zig-Zag Products

Slice 13 of the Witnessed-Difference Erasure campaign (`OWE-51`).
Lifts the finite 10-vertex Petersen reversal witness (`DER-44984`, `≥ 5` simultaneous defects) and
the balanced-vertex-cut `ContractionDeriv` barrier (`DER-44988`) to an explicit infinite
constant-degree expander family `expanderG t` (`N_t = 37^{6 + 8t}`, fixed degree
`expanderD = 37⁴ = 1,874,161`, uniform vertex edge-incidence `≤ 3,748,322` independent of `t`),
mechanized 100% over `Int` with zero reals, zero square roots, zero Mathlib, and zero
`Classical.choice`:

1. **Pure-`ℤ` Spectral Algebra (`RotGraph`, `adjOp`, `SpectralBound`):**
   - Regular rotation-map graphs with involutive half-edge bijection `rot`, integer Cauchy–Schwarz
     (`cauchy_schwarz`), adjacency symmetry and contraction (`adjOp_symm`, `adjOp_contraction`),
     and cleared-denominator spectral bound `SpectralBound G p q`:
     `q² ‖A_G f‖² ≤ p² D² ‖f‖²` for every zero-sum `f : Fin N → Int`.
   - **Pure-`ℤ` Cheeger Edge-Expansion Theorem (`cheeger_cutSize_ge`):**
     `q * N * cutSize (edgesOfRot G) S ≥ 2 * (q - p) * D * k * (N - k)`.
2. **Pure-`ℤ` Squaring, Cubing & Operator-Norm Zig-Zag Theorems:**
   - `spectralBound_sq`: `SpectralBound G p q → SpectralBound (rotSq G) (p²) (q²)`.
   - `spectralBound_cube`: `SpectralBound G p q → SpectralBound (rotCube G) (p³) (q³)`.
   - `spectralBound_zigzag`: `SpectralBound G p₁ q₁` and `SpectralBound H p₂ q₂` yield
     `‖M_{G ⓩ H} f‖² ≤ ((p₁/q₁)² + 2 (p₂/q₂)²) ‖f‖²` (cleared of denominators in `ℤ`, using
     orthogonal cloud decomposition and weighted integer Cauchy–Schwarz).
3. **Finite-Field Base Expander `affineFieldGraph` (`H(F)`):**
   - Over any finite field `F` of size `Q`, the `Q`-regular rotation graph on `F × F` with
     `Rot((x, y), a) = ((a, a*x - y), x)` satisfies `‖A f‖² ≤ Q ‖f‖²` for zero-sum `f`
     (`affineFieldGraph_spectralBound`, pure-`ℤ` proof via linear bijection `(x, y) ↦ (ax - y, bx - y)`).
   - Concrete prime instantiation `𝔽_37` (`baseH2`, `|V| = 37²`, `deg = 37`, `λ ≤ 1/6`) and quadratic
     extension `𝔽_37[√2]` (`baseH1`, `|V| = 37⁴`, `deg = 37²`, `λ ≤ 1/36`), giving
     `baseB = baseH1 ⓩ baseH2` (`|V| = 37⁶`, `deg = 37²`, `λ ≤ 6/25`) and
     `baseH4 = baseB ⓩ baseH2` (`|V| = 37⁸ = expanderD²`, `deg = 37²`, `λ ≤ 101/300`).
4. **Infinite Constant-Degree Family `expanderG t` (`SpectralBound (expanderG t) 3 5`):**
   - `expanderG 0 = rotSq baseB`, `expanderG (t + 1) = rotZigZag (rotSq (expanderG t)) baseH4Cast`:
     `N_t = 37^{6 + 8t}`, fixed degree `expanderD = 37⁴ = 1,874,161`, uniform
     `SpectralBound (expanderG t) 3 5` for all `t`.
   - **`infinite_bounded_degree_expander_reversal_barrier`:** for EVERY `t : Nat`, uniform vertex
     incidence `≤ 3,748,322` and EVERY single-port reversal walk suffers `≥ 370,000 * N_t` (`Ω(N_t)`)
     simultaneously violated reports (vs. `≤ 2` on the `t`-block chain of `DER-44984`).
   - **`expander_contraction_lower_bound`:** for EVERY `t : Nat`, EVERY complete read-once
     `ContractionDeriv` on `graphAssemblyNat (edgesOfRot (expanderG t))` requires
     `peakArity ≥ N_t / 43` (`Ω(N_t)`) and `totalEntries ≥ 2 ^ (N_t / 43)` (`2 ^ Ω(N_t)`),
     contrasting with `chain_countDeriv_bounded_arity` (`peakArity ≤ 9`, `DER-44988`).

Core-only Lean 4.33.0, axioms within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`.
-/

set_option autoImplicit false

namespace OmegaCodex.Computation.ExplicitExpanderFamily

open OmegaCodex.Computation.WitnessedDifferenceErasure
open OmegaCodex.Computation.LocalReplacementObstructions
open OmegaCodex.Computation.ReplacementCostAndReversalBarrier
open OmegaCodex.Computation.CountDerivLowerBounds

/-! ## Part 1. Pure-`ℤ` Finite-Sum & Inner-Product Algebra -/

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg h' h'

private theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by omega

private theorem int_mul4_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c, ← Int.mul_assoc]

private def skipFin {m : Nat} (j₀ : Fin (m + 1)) (k : Fin m) : Fin (m + 1) :=
  if h : k.val < j₀.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

private def unskipFin {m : Nat} (j₀ x : Fin (m + 1)) (hne : x ≠ j₀) : Fin m :=
  if h : x.val < j₀.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have hlt := x.isLt
    have hne' : x.val ≠ j₀.val := fun hv => hne (Fin.ext hv)
    omega⟩

private theorem skipFin_unskipFin {m : Nat} (j₀ x : Fin (m + 1)) (hne : x ≠ j₀) :
    skipFin j₀ (unskipFin j₀ x hne) = x := by
  unfold skipFin unskipFin
  by_cases h : x.val < j₀.val
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h]
    have hne' : x.val ≠ j₀.val := fun hv => hne (Fin.ext hv)
    have hnot : ¬ (x.val - 1 < j₀.val) := by omega
    rw [dif_neg hnot]
    exact Fin.ext (by dsimp only; omega)

private theorem unskipFin_skipFin {m : Nat} (j₀ : Fin (m + 1)) (k : Fin m)
    (hne : skipFin j₀ k ≠ j₀) : unskipFin j₀ (skipFin j₀ k) hne = k := by
  apply Fin.ext
  unfold unskipFin
  by_cases h : k.val < j₀.val
  · have hsk : (skipFin j₀ k).val = k.val := by unfold skipFin; rw [dif_pos h]
    have hlt : (skipFin j₀ k).val < j₀.val := hsk ▸ h
    rw [dif_pos hlt]
    exact hsk
  · have hsk : (skipFin j₀ k).val = k.val + 1 := by unfold skipFin; rw [dif_neg h]
    have hnot : ¬ (skipFin j₀ k).val < j₀.val := by omega
    rw [dif_neg hnot]
    dsimp only; omega

private theorem skipFin_ne {m : Nat} (j₀ : Fin (m + 1)) (k : Fin m) : skipFin j₀ k ≠ j₀ := by
  unfold skipFin
  by_cases h : k.val < j₀.val
  · rw [dif_pos h]; intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  · rw [dif_neg h]; intro heq; have := congrArg Fin.val heq; dsimp only at this; omega

private theorem div_lt_of_lt_mul_right {a b c : Nat} (h : a < b * c) : a / c < b := by
  have hdm := Nat.div_add_mod a c
  by_cases hge : b ≤ a / c
  · have hm : c * b ≤ c * (a / c) := Nat.mul_le_mul_left c hge
    rw [Nat.mul_comm c b] at hm
    omega
  · exact Nat.lt_of_not_ge hge

private theorem finSum_extract_idx {m : Nat} (j₀ : Fin (m + 1)) (f : Fin (m + 1) → Int) :
    finSum f = f j₀ + finSum (fun k : Fin m => f (skipFin j₀ k)) := by
  induction m with
  | zero =>
    have hj : j₀ = Fin.last 0 := Fin.ext (by have := j₀.isLt; simp only [Fin.val_last]; omega)
    subst hj
    simp only [finSum]; omega
  | succ m ih =>
    by_cases hlast : j₀ = Fin.last (m + 1)
    · subst hlast
      change finSum (fun i : Fin (m + 1) => f i.castSucc) + f (Fin.last (m + 1)) =
        f (Fin.last (m + 1)) + finSum (fun k : Fin (m + 1) => f (skipFin (Fin.last (m + 1)) k))
      have hsk : ∀ k : Fin (m + 1), skipFin (Fin.last (m + 1)) k = k.castSucc := by
        intro k; unfold skipFin
        rw [dif_pos (by simp only [Fin.val_last]; exact k.isLt)]; rfl
      have hcongr : finSum (fun k : Fin (m + 1) => f (skipFin (Fin.last (m + 1)) k)) =
          finSum (fun k : Fin (m + 1) => f k.castSucc) :=
        finSum_congr fun k => by rw [hsk k]
      rw [hcongr, Int.add_comm]
    · have hjlt : j₀.val < m + 1 := by
        have := j₀.isLt
        have hne : j₀.val ≠ m + 1 := fun hv => hlast (Fin.ext hv)
        omega
      let j₀' : Fin (m + 1) := ⟨j₀.val, hjlt⟩
      have hjeq : j₀ = j₀'.castSucc := Fin.ext rfl
      have hrec := ih j₀' (fun i : Fin (m + 1) => f i.castSucc)
      change finSum (fun i : Fin (m + 1) => f i.castSucc) + f (Fin.last (m + 1)) =
        f j₀ + (finSum (fun k : Fin m => f (skipFin j₀ k.castSucc)) + f (skipFin j₀ (Fin.last m)))
      have hsk_last : skipFin j₀ (Fin.last m) = Fin.last (m + 1) := by
        unfold skipFin
        have hnot : ¬ (Fin.last m).val < j₀.val := by simp only [Fin.val_last]; omega
        rw [dif_neg hnot]; exact Fin.ext (by simp)
      have hsk_cast : ∀ k : Fin m, skipFin j₀ k.castSucc = (skipFin j₀' k).castSucc := by
        intro k
        unfold skipFin
        by_cases h : k.val < j₀'.val
        · have h' : k.castSucc.val < j₀.val := h
          rw [dif_pos h', dif_pos h]; rfl
        · have h' : ¬ k.castSucc.val < j₀.val := h
          rw [dif_neg h', dif_neg h]; rfl
      have hcongr : finSum (fun k : Fin m => f (skipFin j₀ k.castSucc)) =
          finSum (fun k : Fin m => f (skipFin j₀' k).castSucc) :=
        finSum_congr fun k => by rw [hsk_cast k]
      rw [hsk_last, hcongr, hrec, hjeq]
      omega

/-- Exact invariance of `finSum` under any explicit bijection `(σ, τ)` on `Fin n`. -/
theorem finSum_bijection :
    ∀ {n : Nat} (σ τ : Fin n → Fin n),
      (∀ i, τ (σ i) = i) → (∀ j, σ (τ j) = j) →
      ∀ (f : Fin n → Int), finSum (fun i => f (σ i)) = finSum f := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ m ih =>
    intro σ τ hL hR f
    let y₀ := σ (Fin.last m)
    have hσ_ne : ∀ i : Fin m, σ i.castSucc ≠ y₀ := by
      intro i heq
      have := congrArg τ heq
      rw [hL, hL] at this
      have hv := congrArg Fin.val this
      simp only [Fin.val_castSucc, Fin.val_last] at hv
      omega
    have hτ_ne : ∀ k : Fin m, τ (skipFin y₀ k) ≠ Fin.last m := by
      intro k heq
      have := congrArg σ heq
      rw [hR] at this
      exact skipFin_ne y₀ k this
    let σ' : Fin m → Fin m := fun i => unskipFin y₀ (σ i.castSucc) (hσ_ne i)
    let τ' : Fin m → Fin m := fun k =>
      ⟨(τ (skipFin y₀ k)).val, by
        have hlt := (τ (skipFin y₀ k)).isLt
        have hne : (τ (skipFin y₀ k)).val ≠ m := fun hv => hτ_ne k (Fin.ext hv)
        omega⟩
    have hL' : ∀ i : Fin m, τ' (σ' i) = i := by
      intro i
      apply Fin.ext
      change (τ (skipFin y₀ (unskipFin y₀ (σ i.castSucc) (hσ_ne i)))).val = i.val
      rw [skipFin_unskipFin, hL]; rfl
    have hR' : ∀ k : Fin m, σ' (τ' k) = k := by
      intro k
      have hcast : (τ' k).castSucc = τ (skipFin y₀ k) := Fin.ext rfl
      change unskipFin y₀ (σ (τ' k).castSucc) (hσ_ne (τ' k)) = k
      have h1 : σ (τ' k).castSucc = skipFin y₀ k := by rw [hcast, hR]
      have h2 : unskipFin y₀ (σ (τ' k).castSucc) (hσ_ne (τ' k)) =
          unskipFin y₀ (skipFin y₀ k) (skipFin_ne y₀ k) := by
        apply Fin.ext
        unfold unskipFin
        have hv : (σ (τ' k).castSucc).val = (skipFin y₀ k).val := congrArg Fin.val h1
        by_cases hlt : (skipFin y₀ k).val < y₀.val
        · rw [dif_pos (hv ▸ hlt), dif_pos hlt]; exact hv
        · rw [dif_neg (hv ▸ hlt), dif_neg hlt]; dsimp only; rw [hv]
      rw [h2, unskipFin_skipFin]
    rw [finSum_extract_idx y₀ f]
    simp only [finSum]
    have hsub : finSum (fun i : Fin m => f (σ i.castSucc)) =
        finSum (fun i : Fin m => f (skipFin y₀ (σ' i))) :=
      finSum_congr fun i => by
        change f (σ i.castSucc) = f (skipFin y₀ (unskipFin y₀ (σ i.castSucc) (hσ_ne i)))
        rw [skipFin_unskipFin]
    rw [hsub, ih σ' τ' hL' hR' (fun k => f (skipFin y₀ k)), Int.add_comm]

theorem finSum_const (n : Nat) (c : Int) : finSum (n := n) (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    have hnat : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hnat, Int.add_mul, Int.one_mul]

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem finSum_le_finSum {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem finSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i)
    (hz : finSum f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [finSum] at hz
    have h1 : 0 ≤ finSum (fun i : Fin n => f i.castSucc) := finSum_nonneg (fun i => h i.castSucc)
    have h2 : 0 ≤ f (Fin.last n) := h (Fin.last n)
    have hz1 : finSum (fun i : Fin n => f i.castSucc) = 0 := by omega
    have hz2 : f (Fin.last n) = 0 := by omega
    intro i
    by_cases hl : i = Fin.last n
    · subst hl; exact hz2
    · have hilt : i.val < n := by
        have := i.isLt
        have hne : i.val ≠ n := fun hv => hl (Fin.ext hv)
        omega
      exact ih (fun j => h j.castSucc) hz1 ⟨i.val, hilt⟩

/-- Exact product-index flattening for `finSum`. -/
theorem finSum_prod_pair {m n : Nat} (hn : 0 < n) (F : Fin m → Fin n → Int) :
    finSum (fun k : Fin (m * n) =>
      F ⟨k.val / n, div_lt_of_lt_mul_right k.isLt⟩
        ⟨k.val % n, Nat.mod_lt _ hn⟩) =
    finSum (fun i : Fin m => finSum (fun j : Fin n => F i j)) := by
  induction m with
  | zero =>
    have hzero : ∀ (k : Nat) (h : k = 0) (g : Fin k → Int), finSum g = 0 := by
      intro k h; subst h; intro _; rfl
    exact hzero (0 * n) (Nat.zero_mul n) _
  | succ m ih =>
    have hsplit : ∀ (a b : Nat) (G : Fin (a + b) → Int),
        finSum G = finSum (fun i : Fin a => G ⟨i.val, by omega⟩) +
                   finSum (fun j : Fin b => G ⟨a + j.val, by omega⟩) := by
      intro a b
      induction b with
      | zero =>
        intro G
        change finSum G = finSum (fun i : Fin a => G ⟨i.val, by omega⟩) + 0
        rw [Int.add_zero]
        exact finSum_congr fun _ => rfl
      | succ b ihb =>
        intro G
        change finSum (fun i : Fin (a + b) => G i.castSucc) + G (Fin.last (a + b)) =
          finSum (fun i : Fin a => G ⟨i.val, by omega⟩) +
            (finSum (fun j : Fin b => G ⟨a + j.val, by omega⟩) + G ⟨a + b, by omega⟩)
        rw [ihb (fun i => G i.castSucc), Int.add_assoc]; rfl
    have hreindex : ∀ (a b : Nat) (heq : a = b) (G₁ : Fin a → Int) (G₂ : Fin b → Int),
        (∀ i : Fin a, G₁ i = G₂ ⟨i.val, heq ▸ i.isLt⟩) → finSum G₁ = finSum G₂ := by
      intro a b heq; subst heq; intro G₁ G₂ h; exact finSum_congr h
    have hmul : (m + 1) * n = m * n + n := Nat.succ_mul m n
    rw [hreindex _ _ hmul _ (fun k : Fin (m * n + n) =>
      F ⟨k.val / n, div_lt_of_lt_mul_right (by have hlt := k.isLt; rw [hmul]; exact hlt)⟩
        ⟨k.val % n, Nat.mod_lt _ hn⟩) (fun _ => rfl)]
    rw [hsplit (m * n) n]
    have hL : finSum (fun i : Fin (m * n) =>
        F ⟨i.val / n, div_lt_of_lt_mul_right (by have := i.isLt; rw [hmul]; omega)⟩
          ⟨i.val % n, Nat.mod_lt _ hn⟩) =
        finSum (fun i : Fin m => finSum (fun j : Fin n => F i.castSucc j)) := by
      rw [← ih (fun i j => F i.castSucc j)]
      exact finSum_congr fun _ => rfl
    have hR : finSum (fun j : Fin n =>
        F ⟨(m * n + j.val) / n, div_lt_of_lt_mul_right (by have := j.isLt; rw [hmul]; omega)⟩
          ⟨(m * n + j.val) % n, Nat.mod_lt _ hn⟩) =
        finSum (fun j : Fin n => F (Fin.last m) j) := by
      apply finSum_congr
      intro j
      have hdiv : (m * n + j.val) / n = m := by
        rw [Nat.mul_comm m n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (m * n + j.val) % n = j.val := by
        rw [Nat.mul_comm m n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hf1 : (⟨(m * n + j.val) / n, div_lt_of_lt_mul_right (by have := j.isLt; rw [hmul]; omega)⟩ : Fin (m + 1)) =
          Fin.last m := Fin.ext hdiv
      have hf2 : (⟨(m * n + j.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hmod
      rw [hf1, hf2]
    rw [hL, hR]
    rfl

/-- Bijection invariance for double sums over `Fin m × Fin n`. -/
theorem finSum_pair_bijection {m n : Nat} (hn : 0 < n)
    (σ τ : Fin m → Fin n → Fin m × Fin n)
    (hL : ∀ i j, let r := σ i j; τ r.1 r.2 = (i, j))
    (hR : ∀ i j, let r := τ i j; σ r.1 r.2 = (i, j))
    (F : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => F (σ i j).1 (σ i j).2)) =
    finSum (fun i => finSum (fun j => F i j)) := by
  let enc (p : Fin m × Fin n) : Fin (m * n) :=
    ⟨p.1.val * n + p.2.val, by
      have h1 : p.1.val + 1 ≤ m := p.1.isLt
      have h2 : p.1.val * n + n ≤ m * n := by
        have := Nat.mul_le_mul_right n h1; rw [Nat.succ_mul] at this; exact this
      have := p.2.isLt
      omega⟩
  let dec (k : Fin (m * n)) : Fin m × Fin n :=
    (⟨k.val / n, div_lt_of_lt_mul_right k.isLt⟩,
     ⟨k.val % n, Nat.mod_lt _ hn⟩)
  have hdec_enc : ∀ p : Fin m × Fin n, dec (enc p) = p := by
    intro ⟨a, b⟩
    apply Prod.ext
    · apply Fin.ext; dsimp only [dec, enc]
      rw [Nat.mul_comm a.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    · apply Fin.ext; dsimp only [dec, enc]
      rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  have henc_dec : ∀ k : Fin (m * n), enc (dec k) = k := by
    intro k
    apply Fin.ext; dsimp only [enc, dec]
    have := Nat.div_add_mod k.val n
    rw [Nat.mul_comm]; omega
  let σ' : Fin (m * n) → Fin (m * n) := fun k => let p := dec k; enc (σ p.1 p.2)
  let τ' : Fin (m * n) → Fin (m * n) := fun k => let p := dec k; enc (τ p.1 p.2)
  have hL' : ∀ k, τ' (σ' k) = k := by
    intro k; dsimp only [τ', σ']; rw [hdec_enc, hL, henc_dec]
  have hR' : ∀ k, σ' (τ' k) = k := by
    intro k; dsimp only [τ', σ']; rw [hdec_enc, hR, henc_dec]
  let G : Fin (m * n) → Int := fun k => let p := dec k; F p.1 p.2
  rw [← finSum_prod_pair hn (fun i j => F (σ i j).1 (σ i j).2), ← finSum_prod_pair hn F]
  have h1 : finSum (fun k : Fin (m * n) => F (σ (dec k).1 (dec k).2).1 (σ (dec k).1 (dec k).2).2) =
      finSum (fun k : Fin (m * n) => G (σ' k)) :=
    finSum_congr fun k => by dsimp only [G, σ']; rw [hdec_enc]
  rw [h1]
  exact finSum_bijection σ' τ' hL' hR' G

/-- Exact `Int` inner product and squared Euclidean norm on `Fin N → Int`. -/
def inner {N : Nat} (f g : Fin N → Int) : Int :=
  finSum (fun v => f v * g v)

def normSq {N : Nat} (f : Fin N → Int) : Int :=
  inner f f

theorem normSq_nonneg {N : Nat} (f : Fin N → Int) : 0 ≤ normSq f :=
  finSum_nonneg fun v => sq_nonneg (f v)

theorem inner_comm {N : Nat} (f g : Fin N → Int) : inner f g = inner g f :=
  finSum_congr fun v => Int.mul_comm (f v) (g v)

theorem inner_add_left {N : Nat} (f₁ f₂ g : Fin N → Int) :
    inner (fun v => f₁ v + f₂ v) g = inner f₁ g + inner f₂ g := by
  unfold inner
  rw [← finSum_add]
  exact finSum_congr fun v => Int.add_mul (f₁ v) (f₂ v) (g v)

theorem inner_add_right {N : Nat} (f g₁ g₂ : Fin N → Int) :
    inner f (fun v => g₁ v + g₂ v) = inner f g₁ + inner f g₂ := by
  rw [inner_comm, inner_add_left, inner_comm g₁ f, inner_comm g₂ f]

theorem inner_sub_left {N : Nat} (f₁ f₂ g : Fin N → Int) :
    inner (fun v => f₁ v - f₂ v) g = inner f₁ g - inner f₂ g := by
  unfold inner
  rw [← finSum_sub]
  exact finSum_congr fun v => Int.sub_mul (f₁ v) (f₂ v) (g v)

theorem inner_mul_left {N : Nat} (c : Int) (f g : Fin N → Int) :
    inner (fun v => c * f v) g = c * inner f g := by
  unfold inner
  rw [← finSum_mul_left]
  exact finSum_congr fun v => Int.mul_assoc c (f v) (g v)

theorem inner_mul_right {N : Nat} (c : Int) (f g : Fin N → Int) :
    inner f (fun v => c * g v) = c * inner f g := by
  rw [inner_comm, inner_mul_left, inner_comm]

theorem normSq_scale {N : Nat} (c : Int) (f : Fin N → Int) :
    normSq (fun v => c * f v) = (c * c) * normSq f := by
  unfold normSq
  rw [inner_mul_left, inner_mul_right, Int.mul_assoc]

theorem normSq_add {N : Nat} (f g : Fin N → Int) :
    normSq (fun v => f v + g v) = normSq f + 2 * inner f g + normSq g := by
  unfold normSq
  rw [inner_add_left, inner_add_right, inner_add_right, inner_comm g f]
  omega

theorem normSq_sub {N : Nat} (f g : Fin N → Int) :
    normSq (fun v => f v - g v) = normSq f - 2 * inner f g + normSq g := by
  unfold normSq
  have h1 : inner (fun v => f v - g v) (fun v => f v - g v) =
      inner f (fun v => f v - g v) - inner g (fun v => f v - g v) := inner_sub_left f g _
  have h2 : inner f (fun v => f v - g v) = inner f f - inner f g := by
    rw [inner_comm, inner_sub_left, inner_comm g f]
  have h3 : inner g (fun v => f v - g v) = inner f g - inner g g := by
    rw [inner_comm, inner_sub_left]
  omega

/-- Pure-`ℤ` Cauchy–Schwarz inequality: `⟨f, g⟩² ≤ ‖f‖² ‖g‖²`. -/
theorem cauchy_schwarz {N : Nat} (f g : Fin N → Int) :
    inner f g * inner f g ≤ normSq f * normSq g := by
  by_cases hz : normSq f = 0
  · have h0 : ∀ v, f v * f v = 0 :=
      finSum_eq_zero_of_nonneg (fun v => sq_nonneg (f v)) hz
    have hf0 : ∀ v, f v = 0 := fun v => by
      rcases Int.mul_eq_zero.mp (h0 v) with h | h <;> exact h
    have hig : inner f g = 0 := by
      unfold inner
      rw [finSum_congr (fun v => by rw [hf0 v, Int.zero_mul]), finSum_zero]
    rw [hig, hz]; simp
  · have hpos : 0 < normSq f := by have := normSq_nonneg f; omega
    have hnn : 0 ≤ normSq (fun v => normSq f * g v - inner f g * f v) := normSq_nonneg _
    rw [normSq_sub, normSq_scale, normSq_scale, inner_mul_left, inner_mul_right, inner_comm g f] at hnn
    have hfac : (normSq f * normSq f) * normSq g -
        2 * (normSq f * (inner f g * inner f g)) +
        (inner f g * inner f g) * normSq f =
        normSq f * (normSq f * normSq g - inner f g * inner f g) := by
      rw [Int.mul_sub, Int.mul_assoc (normSq f) (normSq f) (normSq g),
          Int.mul_comm (inner f g * inner f g) (normSq f)]
      omega
    rw [hfac] at hnn
    have hdiff : 0 ≤ normSq f * normSq g - inner f g * inner f g := by
      by_cases hd : 0 ≤ normSq f * normSq g - inner f g * inner f g
      · exact hd
      · exfalso
        have hneg : normSq f * normSq g - inner f g * inner f g < 0 := by omega
        have hprod_neg : normSq f * (normSq f * normSq g - inner f g * inner f g) < 0 := by
          have h1 : 0 < normSq f * (-(normSq f * normSq g - inner f g * inner f g)) :=
            Int.mul_pos hpos (by omega)
          rw [Int.mul_neg] at h1; omega
        omega
    omega

/-- Sum-of-squares Cauchy–Schwarz: `(∑_v f v)² ≤ N * ‖f‖²`. -/
theorem sq_finSum_le {N : Nat} (f : Fin N → Int) :
    finSum f * finSum f ≤ (N : Int) * normSq f := by
  have hcs := cauchy_schwarz f (fun _ => 1)
  have h1 : inner f (fun _ => 1) = finSum f := finSum_congr fun v => Int.mul_one (f v)
  have h2 : normSq (fun _ : Fin N => (1 : Int)) = (N : Int) := by
    unfold normSq inner
    rw [finSum_congr (fun _ => Int.mul_one 1), finSum_const, Int.mul_one]
  rw [h1, h2, Int.mul_comm (normSq f)] at hcs
  exact hcs

/-- Weighted Cauchy–Schwarz on sums: for `A, B > 0`,
    `A * B * ‖X + Y‖² ≤ (A + B) * (B * ‖X‖² + A * ‖Y‖²)`. -/
theorem weighted_sum_normSq_le {N : Nat} (A B : Int) (X Y : Fin N → Int) :
    A * B * normSq (fun v => X v + Y v) ≤ (A + B) * (B * normSq X + A * normSq Y) := by
  have hnn : 0 ≤ normSq (fun v => B * X v - A * Y v) := normSq_nonneg _
  rw [normSq_sub, normSq_scale, normSq_scale, inner_mul_left, inner_mul_right] at hnn
  rw [normSq_add]
  have h1 : A * B * (normSq X + 2 * inner X Y + normSq Y) =
      A * B * normSq X + 2 * (B * (A * inner X Y)) + A * B * normSq Y := by
    rw [Int.mul_add, Int.mul_add]
    have hm : A * B * (2 * inner X Y) = 2 * (B * (A * inner X Y)) := by
      rw [Int.mul_left_comm (A * B) 2, Int.mul_comm A B, Int.mul_assoc B A]
    rw [hm]
  have h2 : (A + B) * (B * normSq X + A * normSq Y) =
      A * B * normSq X + (B * B) * normSq X + (A * A) * normSq Y + A * B * normSq Y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    rw [← Int.mul_assoc A B (normSq X), ← Int.mul_assoc B B (normSq X),
        ← Int.mul_assoc A A (normSq Y), ← Int.mul_assoc B A (normSq Y), Int.mul_comm B A]
    omega
  rw [h1, h2]
  omega

/-! ## Part 2. `RotGraph`, Pure-`ℤ` `SpectralBound`, and Cheeger Edge-Expansion -/

/-- A `D`-regular rotation-map graph on `Fin N` with involutive half-edge map `rot`. -/
structure RotGraph (N D : Nat) where
  rot : Fin N → Fin D → Fin N × Fin D
  invol : ∀ v i, let r := rot v i; rot r.1 r.2 = (v, i)

theorem rot_double_sum_inv {N D : Nat} (hD : 0 < D) (G : RotGraph N D)
    (F : Fin N → Fin D → Int) :
    finSum (fun v => finSum (fun i => F (G.rot v i).1 (G.rot v i).2)) =
    finSum (fun v => finSum (fun i => F v i)) :=
  finSum_pair_bijection hD G.rot G.rot G.invol G.invol F

/-- Adjacency operator `(A_G f) v = ∑_{i < D} f (rot v i).1`. -/
def adjOp {N D : Nat} (G : RotGraph N D) (f : Fin N → Int) : Fin N → Int :=
  fun v => finSum (fun i : Fin D => f (G.rot v i).1)

theorem adjOp_sum {N D : Nat} (hD : 0 < D) (G : RotGraph N D) (f : Fin N → Int) :
    finSum (adjOp G f) = (D : Int) * finSum f := by
  unfold adjOp
  rw [rot_double_sum_inv hD G (fun v _ => f v)]
  rw [finSum_congr (fun v => finSum_const D (f v)), finSum_mul_left]

theorem adjOp_symm {N D : Nat} (hD : 0 < D) (G : RotGraph N D) (f g : Fin N → Int) :
    inner f (adjOp G g) = inner (adjOp G f) g := by
  unfold inner adjOp
  have h1 : finSum (fun v => f v * finSum (fun i => g (G.rot v i).1)) =
      finSum (fun v => finSum (fun i => f v * g (G.rot v i).1)) :=
    finSum_congr fun v => (finSum_mul_left (f v) _).symm
  have h2 : finSum (fun v => finSum (fun i => f (G.rot v i).1) * g v) =
      finSum (fun v => finSum (fun i => f (G.rot v i).1 * g v)) :=
    finSum_congr fun v => (finSum_mul_right _ (g v)).symm
  rw [h1, h2]
  rw [← rot_double_sum_inv hD G (fun v i => f (G.rot v i).1 * g v)]
  apply finSum_congr; intro v; apply finSum_congr; intro i
  have hinv := G.invol v i
  dsimp only at hinv ⊢
  rw [hinv]

theorem adjOp_contraction {N D : Nat} (hD : 0 < D) (G : RotGraph N D) (f : Fin N → Int) :
    normSq (adjOp G f) ≤ (D : Int) * (D : Int) * normSq f := by
  unfold normSq inner adjOp
  have hpt : ∀ v : Fin N,
      finSum (fun i : Fin D => f (G.rot v i).1) * finSum (fun i : Fin D => f (G.rot v i).1) ≤
      (D : Int) * finSum (fun i : Fin D => f (G.rot v i).1 * f (G.rot v i).1) :=
    fun v => sq_finSum_le (fun i => f (G.rot v i).1)
  have hle := finSum_le_finSum hpt
  rw [finSum_mul_left] at hle
  rw [rot_double_sum_inv hD G (fun v _ => f v * f v)] at hle
  rw [finSum_congr (fun v => finSum_const D (f v * f v)), finSum_mul_left, ← Int.mul_assoc] at hle
  exact hle

/-- Cleared-denominator spectral expansion predicate (`‖M_G f‖² ≤ (p / q)² ‖f‖²` on `1^⊥`). -/
def SpectralBound {N D : Nat} (G : RotGraph N D) (p q : Nat) : Prop :=
  0 < q ∧ ∀ f : Fin N → Int, finSum f = 0 →
    (q : Int) * (q : Int) * normSq (adjOp G f) ≤
    (p : Int) * (p : Int) * ((D : Int) * (D : Int)) * normSq f

theorem spectralBound_mono {N D p₁ q₁ p₂ q₂ : Nat} {G : RotGraph N D}
    (hG : SpectralBound G p₁ q₁) (hq₂ : 0 < q₂)
    (hle : p₁ * q₂ ≤ p₂ * q₁) : SpectralBound G p₂ q₂ := by
  refine ⟨hq₂, fun f hf => ?_⟩
  have h1 := hG.2 f hf
  have hq1_pos : (0 : Int) < (q₁ : Int) * (q₁ : Int) :=
    Int.mul_pos (int_ofNat_pos hG.1) (int_ofNat_pos hG.1)
  have hq2_nn : (0 : Int) ≤ (q₂ : Int) * (q₂ : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg q₂) (Int.natCast_nonneg q₂)
  have hmul1 : ((q₂ : Int) * (q₂ : Int)) * ((q₁ : Int) * (q₁ : Int) * normSq (adjOp G f)) ≤
      ((q₂ : Int) * (q₂ : Int)) * ((p₁ : Int) * (p₁ : Int) * ((D : Int) * (D : Int)) * normSq f) :=
    Int.mul_le_mul_of_nonneg_left h1 hq2_nn
  have hsq_le : (p₁ : Int) * (q₂ : Int) * ((p₁ : Int) * (q₂ : Int)) ≤
      (p₂ : Int) * (q₁ : Int) * ((p₂ : Int) * (q₁ : Int)) := by
    have hle' : (p₁ : Int) * (q₂ : Int) ≤ (p₂ : Int) * (q₁ : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_mul]
      exact Int.ofNat_le.mpr hle
    have hnn : (0 : Int) ≤ (p₁ : Int) * (q₂ : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg p₁) (Int.natCast_nonneg q₂)
    exact Int.mul_le_mul hle' hle' hnn (Int.le_trans hnn hle')
  have hDn : (0 : Int) ≤ ((D : Int) * (D : Int)) * normSq f :=
    Int.mul_nonneg (sq_nonneg _) (normSq_nonneg f)
  have hmul2 := Int.mul_le_mul_of_nonneg_right hsq_le hDn
  have hL : ((q₂ : Int) * (q₂ : Int)) * ((q₁ : Int) * (q₁ : Int) * normSq (adjOp G f)) =
      ((q₁ : Int) * (q₁ : Int)) * ((q₂ : Int) * (q₂ : Int) * normSq (adjOp G f)) := by
    rw [Int.mul_left_comm]
  have hM : ((q₂ : Int) * (q₂ : Int)) * ((p₁ : Int) * (p₁ : Int) * ((D : Int) * (D : Int)) * normSq f) =
      ((p₁ : Int) * (q₂ : Int) * ((p₁ : Int) * (q₂ : Int))) * (((D : Int) * (D : Int)) * normSq f) := by
    have h1 : (q₂ : Int) * (q₂ : Int) * ((p₁ : Int) * (p₁ : Int)) =
        (p₁ : Int) * (q₂ : Int) * ((p₁ : Int) * (q₂ : Int)) := by
      rw [Int.mul_comm ((q₂ : Int) * (q₂ : Int)), int_mul4_swap]
    rw [Int.mul_assoc ((p₁ : Int) * (p₁ : Int)), ← Int.mul_assoc ((q₂ : Int) * (q₂ : Int)), h1]
  have hR : ((p₂ : Int) * (q₁ : Int) * ((p₂ : Int) * (q₁ : Int))) * (((D : Int) * (D : Int)) * normSq f) =
      ((q₁ : Int) * (q₁ : Int)) * ((p₂ : Int) * (p₂ : Int) * ((D : Int) * (D : Int)) * normSq f) := by
    have h1 : (p₂ : Int) * (q₁ : Int) * ((p₂ : Int) * (q₁ : Int)) =
        (q₁ : Int) * (q₁ : Int) * ((p₂ : Int) * (p₂ : Int)) := by
      rw [int_mul4_swap, Int.mul_comm ((p₂ : Int) * (p₂ : Int))]
    rw [h1, Int.mul_assoc ((q₁ : Int) * (q₁ : Int)), ← Int.mul_assoc ((p₂ : Int) * (p₂ : Int))]
  rw [hL, hM] at hmul1
  rw [hR] at hmul2
  exact Int.le_of_mul_le_mul_left (Int.le_trans hmul1 hmul2) hq1_pos

/-- Directed edge list of a `RotGraph N D` (`N * D` edges, every vertex incident to `≤ 2 * D`). -/
def edgesOfRot {N D : Nat} (G : RotGraph N D) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun v => (List.finRange D).map fun i => (v, (G.rot v i).1)

theorem edgesOfRot_length {N D : Nat} (G : RotGraph N D) :
    (edgesOfRot G).length = N * D := by
  unfold edgesOfRot
  have hfm : ∀ vs : List (Fin N),
      (vs.flatMap fun v => (List.finRange D).map fun i => (v, (G.rot v i).1)).length = vs.length * D := by
    intro vs
    induction vs with
    | nil => simp
    | cons v vs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_finRange,
          List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [hfm, List.length_finRange]

/-- Every vertex appears in at most `2 * D` edges of `edgesOfRot G` (`D` outgoing + `D` incoming). -/
theorem edgesOfRot_degree_le {N D : Nat} (hD : 0 < D) (G : RotGraph N D) (v : Fin N) :
    ((edgesOfRot G).filter fun uv => decide (uv.1 = v ∨ uv.2 = v)).length ≤ 2 * D := by
  have hsplit : ∀ (es : List (Fin N × Fin N)),
      (es.filter fun uv => decide (uv.1 = v ∨ uv.2 = v)).length ≤
      (es.filter fun uv => decide (uv.1 = v)).length +
      (es.filter fun uv => decide (uv.2 = v)).length := by
    intro es
    induction es with
    | nil => exact Nat.le_refl 0
    | cons uv es ih =>
      rw [List.filter_cons, List.filter_cons, List.filter_cons]
      by_cases h1 : uv.1 = v <;> by_cases h2 : uv.2 = v
      · simp only [h1, h2, or_true, decide_true, if_true, List.length_cons]; omega
      · simp only [h1, h2, or_false, decide_true, decide_false, Bool.false_eq_true, if_true, if_false, List.length_cons]; omega
      · simp only [h1, h2, false_or, decide_true, decide_false, Bool.false_eq_true, if_true, if_false, List.length_cons]; omega
      · simp only [h1, h2, or_self, decide_false, Bool.false_eq_true, if_false]; omega
  have hfilter_zero : ∀ {α : Type} (xs : List α) (p : α → Bool),
      (∀ x ∈ xs, p x = false) → (xs.filter p).length = 0 := by
    intro α xs p h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filter_cons, h x (List.mem_cons_self ..)]
      exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)
  have h1 : ((edgesOfRot G).filter fun uv => decide (uv.1 = v)).length ≤ D := by
    unfold edgesOfRot
    have hgen : ∀ (vs : List (Fin N)), vs.Nodup →
        ((vs.flatMap fun u => (List.finRange D).map fun i => (u, (G.rot u i).1)).filter
          fun uv => decide (uv.1 = v)).length ≤ D := by
      intro vs
      induction vs with
      | nil => intro _; exact Nat.zero_le D
      | cons u us ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.filter_append, List.length_append]
        by_cases huv : u = v
        · subst huv
          have htail : ((us.flatMap fun w => (List.finRange D).map fun i => (w, (G.rot w i).1)).filter
              fun uv => decide (uv.1 = u)).length = 0 := by
            apply hfilter_zero
            intro uv huv_mem
            obtain ⟨w, hw, hm⟩ := List.mem_flatMap.mp huv_mem
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
            have hne : w ≠ u := fun h => hnd.1 (h ▸ hw)
            exact decide_eq_false hne
          rw [htail, Nat.add_zero]
          exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_map, List.length_finRange]; exact Nat.le_refl D)
        · have hhead : (((List.finRange D).map fun i => (u, (G.rot u i).1)).filter
              fun uv => decide (uv.1 = v)).length = 0 := by
            apply hfilter_zero
            intro uv huv_mem
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp huv_mem
            exact decide_eq_false huv
          rw [hhead, Nat.zero_add]
          exact ih hnd.2
    exact hgen (List.finRange N) (List.nodup_finRange N)
  have h2 : ((edgesOfRot G).filter fun uv => decide (uv.2 = v)).length = D := by
    have hsum_filter : ∀ (es : List (Fin N × Fin N)),
        ((es.filter fun uv => decide (uv.2 = v)).length : Int) =
        (es.map fun uv => if uv.2 = v then (1 : Int) else 0).foldl (· + ·) 0 := by
      intro es
      have hfold : ∀ (xs : List (Fin N × Fin N)) (acc : Int),
          (xs.map fun uv => if uv.2 = v then (1 : Int) else 0).foldl (· + ·) acc =
          acc + ((xs.filter fun uv => decide (uv.2 = v)).length : Int) := by
        intro xs
        induction xs with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc
          rw [List.map_cons, List.foldl_cons, List.filter_cons]
          by_cases h : x.2 = v
          · simp only [h, decide_true, ↓reduceIte, List.length_cons, ih]
            omega
          · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
            omega
      simpa using (hfold es 0).symm
    have hfin_eq : ∀ (n : Nat) (f : Fin n → Int),
        ((List.finRange n).map f).foldl (· + ·) 0 = finSum f := by
      intro n f
      have hacc : ∀ (k : Nat) (g : Fin k → Int) (a : Int),
          ((List.finRange k).map g).foldl (· + ·) a = a + finSum g := by
        intro k
        induction k with
        | zero => intro _ a; simp [finSum]
        | succ k ih =>
          intro g a
          rw [List.finRange_succ_last, List.map_append, List.map_map, List.foldl_append]
          simp only [List.map_singleton, List.foldl_cons, List.foldl_nil, finSum]
          have hrec := ih (fun i : Fin k => g i.castSucc) a
          change ((List.finRange k).map (fun i : Fin k => g i.castSucc)).foldl (· + ·) a + g (Fin.last k) = _
          rw [hrec]; omega
      simpa using hacc n f 0
    have hfm_fold : ∀ (vs : List (Fin N)) (acc : Int),
        ((vs.flatMap fun u => (List.finRange D).map fun i => (u, (G.rot u i).1)).map
          fun uv => if uv.2 = v then (1 : Int) else 0).foldl (· + ·) acc =
        (vs.map fun u => finSum (fun i : Fin D => if (G.rot u i).1 = v then (1 : Int) else 0)).foldl (· + ·) acc := by
      intro vs
      induction vs with
      | nil => intro acc; rfl
      | cons u us ih =>
        intro acc
        rw [List.flatMap_cons, List.map_append, List.foldl_append, List.map_cons, List.foldl_cons]
        have hinner : (((List.finRange D).map fun i => (u, (G.rot u i).1)).map
            fun uv => if uv.2 = v then (1 : Int) else 0).foldl (· + ·) acc =
            acc + finSum (fun i : Fin D => if (G.rot u i).1 = v then (1 : Int) else 0) := by
          rw [List.map_map]
          have hacc : ∀ (xs : List Int) (a : Int), xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
            intro xs; induction xs with
            | nil => intro a; simp
            | cons x xs ihx => intro a; simp only [List.foldl_cons]; rw [ihx (a + x), ihx (0 + x)]; omega
          rw [hacc]
          change acc + ((List.finRange D).map fun i : Fin D => if (G.rot u i).1 = v then (1 : Int) else 0).foldl (· + ·) 0 = _
          rw [hfin_eq D]
        rw [hinner, ih]
    have hcast : (((edgesOfRot G).filter fun uv => decide (uv.2 = v)).length : Int) = (D : Int) := by
      rw [hsum_filter, edgesOfRot, hfm_fold, hfin_eq N]
      rw [rot_double_sum_inv hD G (fun u _ => if u = v then (1 : Int) else 0)]
      have hc : finSum (fun u : Fin N => finSum (fun _ : Fin D => if u = v then (1 : Int) else 0)) =
          finSum (fun u : Fin N => if u = v then (D : Int) else 0) := by
        apply finSum_congr; intro u
        rw [finSum_const]
        split <;> simp
      rw [hc, finSum_delta v (D : Int)]
    exact Int.ofNat.inj hcast
  have hle := hsplit (edgesOfRot G)
  omega

/-- Helper: integer-sum expression for `vertexCount S` and `cutSize (edgesOfRot G) S`. -/
private theorem vertexCount_eq_finSum {N : Nat} (S : Fin N → Bool) :
    (vertexCount S : Int) = finSum (fun v : Fin N => if S v then (1 : Int) else 0) := by
  have hacc : ∀ (k : Nat) (g : Fin k → Bool),
      (((List.finRange k).filter g).length : Int) =
      finSum (fun i : Fin k => if g i then (1 : Int) else 0) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro g
      rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_map]
      simp only [List.length_map, finSum]
      have hrec := ih (fun i : Fin k => g i.castSucc)
      change (((List.finRange k).filter (fun i : Fin k => g i.castSucc)).length : Int) +
        (([Fin.last k].filter g).length : Int) = _
      rw [hrec]
      cases h : g (Fin.last k) <;> simp [h]
  exact hacc N S

private theorem cutSize_edgesOfRot_eq_finSum {N D : Nat} (G : RotGraph N D) (S : Fin N → Bool) :
    (cutSize (edgesOfRot G) S : Int) =
    finSum (fun v : Fin N => finSum (fun i : Fin D => if S v != S (G.rot v i).1 then (1 : Int) else 0)) := by
  unfold cutSize edgesOfRot
  have hfold : ∀ (vs : List (Fin N)),
      (((vs.flatMap fun v => (List.finRange D).map fun i => (v, (G.rot v i).1)).filter
        fun uv => S uv.1 != S uv.2).length : Int) =
      (vs.map fun v => finSum (fun i : Fin D => if S v != S (G.rot v i).1 then (1 : Int) else 0)).foldl (· + ·) 0 := by
    intro vs
    have hacc : ∀ (ws : List (Fin N)) (a : Int),
        a + (((ws.flatMap fun v => (List.finRange D).map fun i => (v, (G.rot v i).1)).filter
          fun uv => S uv.1 != S uv.2).length : Int) =
        (ws.map fun v => finSum (fun i : Fin D => if S v != S (G.rot v i).1 then (1 : Int) else 0)).foldl (· + ·) a := by
      intro ws
      induction ws with
      | nil => intro a; simp
      | cons v ws ih =>
        intro a
        rw [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.foldl_cons]
        have hinner : ((((List.finRange D).map fun i => (v, (G.rot v i).1)).filter
            fun uv => S uv.1 != S uv.2).length : Int) =
            finSum (fun i : Fin D => if S v != S (G.rot v i).1 then (1 : Int) else 0) := by
          rw [List.filter_map, List.length_map]
          have hf := vertexCount_eq_finSum (N := D) (fun i => S v != S (G.rot v i).1)
          exact hf
        have hstep : a + ((((List.finRange D).map fun i => (v, (G.rot v i).1)).filter
            fun uv => S uv.1 != S uv.2).length +
            ((ws.flatMap fun v => (List.finRange D).map fun i => (v, (G.rot v i).1)).filter
              fun uv => S uv.1 != S uv.2).length : Nat) =
            (a + finSum (fun i : Fin D => if S v != S (G.rot v i).1 then (1 : Int) else 0)) +
            (((ws.flatMap fun v => (List.finRange D).map fun i => (v, (G.rot v i).1)).filter
              fun uv => S uv.1 != S uv.2).length : Int) := by
          rw [← hinner]; omega
        rw [hstep, ih]
    simpa using hacc vs 0
  rw [hfold]
  have hfin_eq : ∀ (k : Nat) (g : Fin k → Int) (a : Int),
      ((List.finRange k).map g).foldl (· + ·) a = a + finSum g := by
    intro k
    induction k with
    | zero => intro _ a; simp [finSum]
    | succ k ih =>
      intro g a
      rw [List.finRange_succ_last, List.map_append, List.map_map, List.foldl_append]
      simp only [List.map_singleton, List.foldl_cons, List.foldl_nil, finSum]
      have hrec := ih (fun i : Fin k => g i.castSucc) a
      change ((List.finRange k).map (fun i : Fin k => g i.castSucc)).foldl (· + ·) a + g (Fin.last k) = _
      rw [hrec]; omega
  simpa using hfin_eq N _ 0

/-- **Pure-`ℤ` Cheeger Edge-Expansion Theorem:**
    If `SpectralBound G p q` (`p ≤ q`), `0 < N`, `0 < D`, then for every cut `S : Fin N → Bool`
    with `k = vertexCount S`,
    `q * N * cutSize (edgesOfRot G) S ≥ 2 * (q - p) * D * k * (N - k)`. -/
theorem cheeger_cutSize_ge {N D p q : Nat} (hN : 0 < N) (hD : 0 < D)
    (G : RotGraph N D) (hG : SpectralBound G p q) (hpq : p ≤ q) (S : Fin N → Bool) :
    2 * (q - p) * D * vertexCount S * (N - vertexCount S) ≤
    q * N * cutSize (edgesOfRot G) S := by
  let k := vertexCount S
  have hk_le : k ≤ N := by
    unfold k vertexCount
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]; exact Nat.le_refl N)
  let f : Fin N → Int := fun v => if S v then ((N - k : Nat) : Int) else -((k : Nat) : Int)
  have hsum_S : finSum (fun v : Fin N => if S v then (1 : Int) else 0) = (k : Int) :=
    (vertexCount_eq_finSum S).symm
  have hsum_f : finSum f = 0 := by
    have hrewrite : ∀ v : Fin N, f v = (N : Int) * (if S v then (1 : Int) else 0) - (k : Int) := by
      intro v; unfold f; cases S v <;> simp <;> omega
    rw [finSum_congr hrewrite, finSum_sub, finSum_mul_left, hsum_S, finSum_const]
    rw [Int.mul_comm (N : Int) (k : Int)]
    omega
  have hnorm_f : normSq f = (N : Int) * (k : Int) * ((N - k : Nat) : Int) := by
    have hpt : ∀ v : Fin N, f v * f v =
        (((N - k : Nat) : Int) * ((N - k : Nat) : Int) - (k : Int) * (k : Int)) *
          (if S v then (1 : Int) else 0) + (k : Int) * (k : Int) := by
      intro v; unfold f
      cases S v with
      | true => simp
      | false => simp [Int.neg_mul_neg]
    unfold normSq inner
    rw [finSum_congr hpt, finSum_add, finSum_mul_left, hsum_S, finSum_const]
    have hNk : ((N - k : Nat) : Int) = (N : Int) - (k : Int) := by omega
    rw [hNk]
    have h1 : (((N : Int) - (k : Int)) * ((N : Int) - (k : Int)) - (k : Int) * (k : Int)) * (k : Int) +
        (N : Int) * ((k : Int) * (k : Int)) = (N : Int) * (k : Int) * ((N : Int) - (k : Int)) := by
      have ha : ((N : Int) - (k : Int)) * ((N : Int) - (k : Int)) =
          (N : Int) * (N : Int) - 2 * ((N : Int) * (k : Int)) + (k : Int) * (k : Int) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (k : Int) (N : Int)]; omega
      rw [ha]
      have hb : (N : Int) * (N : Int) - 2 * ((N : Int) * (k : Int)) + (k : Int) * (k : Int) - (k : Int) * (k : Int) =
          (N : Int) * (N : Int) - 2 * ((N : Int) * (k : Int)) := by omega
      rw [hb, Int.sub_mul, Int.mul_sub]
      have hc1 : (N : Int) * (N : Int) * (k : Int) = (N : Int) * (k : Int) * (N : Int) :=
        Int.mul_right_comm (N : Int) (N : Int) (k : Int)
      have hc2 : 2 * ((N : Int) * (k : Int)) * (k : Int) = 2 * ((N : Int) * (k : Int) * (k : Int)) :=
        Int.mul_assoc 2 ((N : Int) * (k : Int)) (k : Int)
      have hc3 : (N : Int) * ((k : Int) * (k : Int)) = (N : Int) * (k : Int) * (k : Int) :=
        (Int.mul_assoc (N : Int) (k : Int) (k : Int)).symm
      rw [hc1, hc2, hc3]
      omega
    exact h1
  -- Cut identity: `N² * cutSize = 2 * D * normSq f - 2 * inner f (adjOp G f)`.
  have hcut_id : ((N : Int) * (N : Int)) * (cutSize (edgesOfRot G) S : Int) =
      2 * (D : Int) * normSq f - 2 * inner f (adjOp G f) := by
    rw [cutSize_edgesOfRot_eq_finSum]
    have hdiff : finSum (fun v : Fin N => finSum (fun i : Fin D =>
        (f v - f (G.rot v i).1) * (f v - f (G.rot v i).1))) =
        ((N : Int) * (N : Int)) *
          finSum (fun v : Fin N => finSum (fun i : Fin D => if S v != S (G.rot v i).1 then (1 : Int) else 0)) := by
      rw [← finSum_mul_left]
      apply finSum_congr; intro v
      rw [← finSum_mul_left]
      apply finSum_congr; intro i
      unfold f
      cases h1 : S v <;> cases h2 : S (G.rot v i).1 <;> simp
      · have hsum : -((k : Int)) - ((N - k : Nat) : Int) = -(N : Int) := by omega
        rw [hsum, Int.neg_mul_neg]
      · have hsum : ((N - k : Nat) : Int) + (k : Int) = (N : Int) := by omega
        rw [hsum]
    rw [← hdiff]
    have hexp : finSum (fun v : Fin N => finSum (fun i : Fin D =>
        (f v - f (G.rot v i).1) * (f v - f (G.rot v i).1))) =
        finSum (fun v : Fin N => finSum (fun _ : Fin D => f v * f v)) -
        2 * finSum (fun v : Fin N => finSum (fun i : Fin D => f v * f (G.rot v i).1)) +
        finSum (fun v : Fin N => finSum (fun i : Fin D => f (G.rot v i).1 * f (G.rot v i).1)) := by
      have hsq : ∀ v i, (f v - f (G.rot v i).1) * (f v - f (G.rot v i).1) =
          f v * f v - 2 * (f v * f (G.rot v i).1) + f (G.rot v i).1 * f (G.rot v i).1 := by
        intro v i
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (f (G.rot v i).1) (f v)]
        omega
      rw [finSum_congr (fun v => finSum_congr (fun i => hsq v i))]
      rw [finSum_congr (fun v => by rw [finSum_add, finSum_sub, finSum_mul_left 2])]
      rw [finSum_add, finSum_sub, finSum_mul_left 2]
    rw [hexp, rot_double_sum_inv hD G (fun v _ => f v * f v)]
    have hdiag : finSum (fun v : Fin N => finSum (fun _ : Fin D => f v * f v)) = (D : Int) * normSq f := by
      rw [finSum_congr (fun v => finSum_const D (f v * f v)), finSum_mul_left]; rfl
    have hcross : finSum (fun v : Fin N => finSum (fun i : Fin D => f v * f (G.rot v i).1)) =
        inner f (adjOp G f) := by
      unfold inner adjOp
      exact finSum_congr fun v => finSum_mul_left (f v) _
    rw [hdiag, hcross, Int.mul_assoc 2 (D : Int)]
    omega
  -- Rayleigh upper bound: `q * inner f (adjOp G f) ≤ p * D * normSq f`.
  have hray : (q : Int) * inner f (adjOp G f) ≤ (p : Int) * (D : Int) * normSq f := by
    by_cases hneg : inner f (adjOp G f) ≤ 0
    · have hL : (q : Int) * inner f (adjOp G f) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg q) hneg
      have hR : 0 ≤ (p : Int) * (D : Int) * normSq f :=
        Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg D)) (normSq_nonneg f)
      omega
    · have hpos : 0 ≤ inner f (adjOp G f) := by omega
      have hcs := cauchy_schwarz f (adjOp G f)
      have hsp := hG.2 f hsum_f
      have hsq : ((q : Int) * inner f (adjOp G f)) * ((q : Int) * inner f (adjOp G f)) ≤
          ((p : Int) * (D : Int) * normSq f) * ((p : Int) * (D : Int) * normSq f) := by
        have h1 : ((q : Int) * inner f (adjOp G f)) * ((q : Int) * inner f (adjOp G f)) =
            ((q : Int) * (q : Int)) * (inner f (adjOp G f) * inner f (adjOp G f)) := by
          rw [int_mul4_swap]
        have h2 : ((q : Int) * (q : Int)) * (inner f (adjOp G f) * inner f (adjOp G f)) ≤
            ((q : Int) * (q : Int)) * (normSq f * normSq (adjOp G f)) :=
          Int.mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        have h3 : ((q : Int) * (q : Int)) * (normSq f * normSq (adjOp G f)) =
            normSq f * (((q : Int) * (q : Int)) * normSq (adjOp G f)) := by
          rw [Int.mul_left_comm]
        have h4 : normSq f * (((q : Int) * (q : Int)) * normSq (adjOp G f)) ≤
            normSq f * ((p : Int) * (p : Int) * ((D : Int) * (D : Int)) * normSq f) :=
          Int.mul_le_mul_of_nonneg_left hsp (normSq_nonneg f)
        have h5 : normSq f * ((p : Int) * (p : Int) * ((D : Int) * (D : Int)) * normSq f) =
            ((p : Int) * (D : Int) * normSq f) * ((p : Int) * (D : Int) * normSq f) := by
          have hpD : (p : Int) * (p : Int) * ((D : Int) * (D : Int)) =
              ((p : Int) * (D : Int)) * ((p : Int) * (D : Int)) := int_mul4_swap ..
          rw [hpD, Int.mul_comm (normSq f), Int.mul_assoc (((p : Int) * (D : Int)) * ((p : Int) * (D : Int))),
              int_mul4_swap]
        omega
      by_cases hok : (q : Int) * inner f (adjOp G f) ≤ (p : Int) * (D : Int) * normSq f
      · exact hok
      · exfalso
        have hgt : (p : Int) * (D : Int) * normSq f < (q : Int) * inner f (adjOp G f) := by omega
        have hnn : 0 ≤ (p : Int) * (D : Int) * normSq f :=
          Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg D)) (normSq_nonneg f)
        have hsq_gt : ((p : Int) * (D : Int) * normSq f) * ((p : Int) * (D : Int) * normSq f) <
            ((q : Int) * inner f (adjOp G f)) * ((q : Int) * inner f (adjOp G f)) :=
          Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hgt) hnn)
            (Int.mul_lt_mul_of_pos_right hgt (by omega))
        omega
  -- Combine `hcut_id` and `hray` in `Int`, then cancel `N > 0` and cast back to `Nat`.
  have hcomb : (N : Int) * (2 * ((q - p : Nat) : Int) * (D : Int) * (k : Int) * ((N - k : Nat) : Int)) ≤
      (N : Int) * ((q : Int) * (N : Int) * (cutSize (edgesOfRot G) S : Int)) := by
    have hL : (N : Int) * (2 * ((q - p : Nat) : Int) * (D : Int) * (k : Int) * ((N - k : Nat) : Int)) =
        2 * ((q : Int) - (p : Int)) * (D : Int) * normSq f := by
      rw [hnorm_f]
      have hqp : ((q - p : Nat) : Int) = (q : Int) - (p : Int) := by omega
      rw [hqp]
      have hcomm : (N : Int) * (2 * ((q : Int) - (p : Int)) * (D : Int) * (k : Int) * ((N - k : Nat) : Int)) =
          2 * ((q : Int) - (p : Int)) * (D : Int) * ((N : Int) * (k : Int) * ((N - k : Nat) : Int)) := by
        rw [← Int.mul_assoc (N : Int), ← Int.mul_assoc (N : Int), Int.mul_comm (N : Int) (2 * ((q : Int) - (p : Int)) * (D : Int)),
            Int.mul_assoc (2 * ((q : Int) - (p : Int)) * (D : Int)), Int.mul_assoc (2 * ((q : Int) - (p : Int)) * (D : Int))]
      exact hcomm
    have hR : (N : Int) * ((q : Int) * (N : Int) * (cutSize (edgesOfRot G) S : Int)) =
        (q : Int) * (((N : Int) * (N : Int)) * (cutSize (edgesOfRot G) S : Int)) := by
      rw [← Int.mul_assoc (N : Int), Int.mul_left_comm (N : Int) (q : Int),
          ← Int.mul_assoc (q : Int), Int.mul_assoc (q : Int), Int.mul_assoc (q : Int)]
    have h1 : (q : Int) * (2 * (D : Int) * normSq f) = 2 * (q : Int) * (D : Int) * normSq f := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (q : Int) 2]
    have h2 : (q : Int) * (2 * inner f (adjOp G f)) = 2 * ((q : Int) * inner f (adjOp G f)) := by
      rw [← Int.mul_assoc, Int.mul_comm (q : Int) 2, Int.mul_assoc]
    have h3 : 2 * ((q : Int) - (p : Int)) * (D : Int) * normSq f =
        2 * (q : Int) * (D : Int) * normSq f - 2 * ((p : Int) * (D : Int) * normSq f) := by
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_assoc 2 (p : Int), Int.mul_assoc 2 ((p : Int) * (D : Int))]
    rw [hL, hR, hcut_id, Int.mul_sub (q : Int), h1, h2, h3]
    omega
  have hcancel := Int.le_of_mul_le_mul_left hcomb (int_ofNat_pos hN)
  have hcast : ((2 * (q - p) * D * k * (N - k) : Nat) : Int) ≤
      ((q * N * cutSize (edgesOfRot G) S : Nat) : Int) := by
    simp only [Int.natCast_mul]
    exact hcancel
  exact Int.ofNat_le.mp hcast

/-! ## Part 3. Pure-`ℤ` Graph Cubing (`rotCube`) & Zig-Zag Product (`rotZigZag`) -/

private def enc3 {D : Nat} (a b c : Fin D) : Fin (D * D * D) :=
  ⟨(a.val * D + b.val) * D + c.val, by
    have ha : a.val + 1 ≤ D := a.isLt
    have hb : b.val + 1 ≤ D := b.isLt
    have hc : c.val < D := c.isLt
    have h1 : a.val * D + b.val + 1 ≤ D * D := by
      have := Nat.mul_le_mul_right D ha; rw [Nat.succ_mul] at this; omega
    have h2 : (a.val * D + b.val) * D + D ≤ D * D * D := by
      have := Nat.mul_le_mul_right D h1; rw [Nat.succ_mul] at this; exact this
    omega⟩

private def dec3 {D : Nat} (hD : 0 < D) (idx : Fin (D * D * D)) : Fin D × Fin D × Fin D :=
  let q := idx.val / D
  let c := idx.val % D
  have hq : q < D * D := div_lt_of_lt_mul_right idx.isLt
  (⟨q / D, div_lt_of_lt_mul_right hq⟩,
   ⟨q % D, Nat.mod_lt _ hD⟩,
   ⟨c, Nat.mod_lt _ hD⟩)

private theorem dec3_enc3 {D : Nat} (hD : 0 < D) (a b c : Fin D) :
    dec3 hD (enc3 a b c) = (a, b, c) := by
  unfold dec3 enc3
  dsimp only
  have hq : ((a.val * D + b.val) * D + c.val) / D = a.val * D + b.val := by
    rw [Nat.mul_comm (a.val * D + b.val) D, Nat.mul_add_div hD, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hc : ((a.val * D + b.val) * D + c.val) % D = c.val := by
    rw [Nat.mul_comm (a.val * D + b.val) D, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  have ha : (a.val * D + b.val) / D = a.val := by
    rw [Nat.mul_comm a.val D, Nat.mul_add_div hD, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hb : (a.val * D + b.val) % D = b.val := by
    rw [Nat.mul_comm a.val D, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  apply Prod.ext
  · apply Fin.ext
    change ((a.val * D + b.val) * D + c.val) / D / D = a.val
    rw [hq, ha]
  · apply Prod.ext
    · apply Fin.ext
      change ((a.val * D + b.val) * D + c.val) / D % D = b.val
      rw [hq, hb]
    · exact Fin.ext hc

/-- Cubed rotation graph `G^3` on `Fin N` with degree `D^3` and reversed-step involution. -/
def rotCube {N D : Nat} (hD : 0 < D) (G : RotGraph N D) : RotGraph N (D * D * D) where
  rot v idx :=
    let (i₁, i₂, i₃) := dec3 hD idx
    let (v₁, j₁) := G.rot v i₁
    let (v₂, j₂) := G.rot v₁ i₂
    let (v₃, j₃) := G.rot v₂ i₃
    (v₃, enc3 j₃ j₂ j₁)
  invol v idx := by
    change let (i₁, i₂, i₃) := dec3 hD (enc3 (G.rot (G.rot (G.rot v (dec3 hD idx).1).1 (dec3 hD idx).2.1).1 (dec3 hD idx).2.2).2
      (G.rot (G.rot v (dec3 hD idx).1).1 (dec3 hD idx).2.1).2 (G.rot v (dec3 hD idx).1).2)
      let p1 := G.rot (G.rot (G.rot (G.rot v (dec3 hD idx).1).1 (dec3 hD idx).2.1).1 (dec3 hD idx).2.2).1 i₁
      let p2 := G.rot p1.1 i₂
      let p3 := G.rot p2.1 i₃
      (p3.1, enc3 p3.2 p2.2 p1.2) = (v, idx)
    rw [dec3_enc3 hD]
    dsimp only
    rw [G.invol, G.invol, G.invol]
    dsimp only
    refine Prod.ext rfl ?_
    apply Fin.ext
    unfold enc3 dec3
    dsimp only
    have hdiv1 := Nat.div_add_mod (idx.val / D) D
    have hdiv2 := Nat.div_add_mod idx.val D
    rw [Nat.mul_comm ((idx.val / D) / D) D, hdiv1, Nat.mul_comm (idx.val / D) D, hdiv2]

theorem adjOp_rotCube {N D : Nat} (hD : 0 < D) (G : RotGraph N D) (f : Fin N → Int) :
    adjOp (rotCube hD G) f = adjOp G (adjOp G (adjOp G f)) := by
  funext v
  unfold adjOp rotCube
  dsimp only
  have h1 := finSum_prod_pair (m := D * D) (n := D) hD
    (fun ab c => f (G.rot (G.rot (G.rot v ⟨ab.val / D, div_lt_of_lt_mul_right ab.isLt⟩).1
      ⟨ab.val % D, Nat.mod_lt _ hD⟩).1 c).1)
  have hmatch : finSum (fun idx : Fin (D * D * D) =>
      f (G.rot (G.rot (G.rot v (dec3 hD idx).1).1 (dec3 hD idx).2.1).1 (dec3 hD idx).2.2).1) =
      finSum (fun idx : Fin (D * D * D) =>
        f (G.rot (G.rot (G.rot v ⟨(idx.val / D) / D, div_lt_of_lt_mul_right (div_lt_of_lt_mul_right idx.isLt)⟩).1
          ⟨(idx.val / D) % D, Nat.mod_lt _ hD⟩).1 ⟨idx.val % D, Nat.mod_lt _ hD⟩).1) :=
    finSum_congr fun _ => rfl
  rw [hmatch, h1]
  exact finSum_prod_pair (m := D) (n := D) hD
    (fun a b => finSum fun c => f (G.rot (G.rot (G.rot v a).1 b).1 c).1)

/-- Pure-`ℤ` cubing spectral theorem: `SpectralBound G p q → SpectralBound (rotCube G) (p³) (q³)`. -/
theorem spectralBound_cube {N D p q : Nat} (hD : 0 < D) {G : RotGraph N D}
    (hG : SpectralBound G p q) :
    SpectralBound (rotCube hD G) (p * p * p) (q * q * q) := by
  refine ⟨Nat.mul_pos (Nat.mul_pos hG.1 hG.1) hG.1, fun f hf => ?_⟩
  rw [adjOp_rotCube hD G f]
  have hf1 : finSum (adjOp G f) = 0 := by rw [adjOp_sum hD G f, hf, Int.mul_zero]
  have hf2 : finSum (adjOp G (adjOp G f)) = 0 := by rw [adjOp_sum hD G _, hf1, Int.mul_zero]
  have h1 := hG.2 f hf
  have h2 := hG.2 (adjOp G f) hf1
  have h3 := hG.2 (adjOp G (adjOp G f)) hf2
  have hq2 : (0 : Int) ≤ (q : Int) * (q : Int) := sq_nonneg _
  have hpD2 : (0 : Int) ≤ (p : Int) * (p : Int) * ((D : Int) * (D : Int)) :=
    Int.mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have ha := Int.mul_le_mul_of_nonneg_left h3 (Int.mul_nonneg hq2 hq2)
  have hb := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left h2 hq2) hpD2
  have hc := Int.mul_le_mul_of_nonneg_left h1 (Int.mul_nonneg hpD2 hpD2)
  have hL : (((q * q * q : Nat) : Int) * ((q * q * q : Nat) : Int)) * normSq (adjOp G (adjOp G (adjOp G f))) =
      ((q : Int) * (q : Int) * ((q : Int) * (q : Int))) * ((q : Int) * (q : Int) * normSq (adjOp G (adjOp G (adjOp G f)))) := by
    simp only [Int.natCast_mul, Int.mul_assoc]
  have hM1 : ((q : Int) * (q : Int) * ((q : Int) * (q : Int))) *
      ((p : Int) * (p : Int) * ((D : Int) * (D : Int)) * normSq (adjOp G (adjOp G f))) =
      ((p : Int) * (p : Int) * ((D : Int) * (D : Int))) *
      ((q : Int) * (q : Int) * ((q : Int) * (q : Int) * normSq (adjOp G (adjOp G f)))) := by
    rw [Int.mul_left_comm ((q : Int) * (q : Int) * ((q : Int) * (q : Int))), Int.mul_assoc ((q : Int) * (q : Int))]
  have hM2 : ((p : Int) * (p : Int) * ((D : Int) * (D : Int))) *
      ((q : Int) * (q : Int) * ((p : Int) * (p : Int) * ((D : Int) * (D : Int)) * normSq (adjOp G f))) =
      (((p : Int) * (p : Int) * ((D : Int) * (D : Int))) * ((p : Int) * (p : Int) * ((D : Int) * (D : Int)))) *
      ((q : Int) * (q : Int) * normSq (adjOp G f)) := by
    rw [Int.mul_left_comm ((q : Int) * (q : Int)), ← Int.mul_assoc]
  have hR : (((p : Int) * (p : Int) * ((D : Int) * (D : Int))) * ((p : Int) * (p : Int) * ((D : Int) * (D : Int)))) *
      ((p : Int) * (p : Int) * ((D : Int) * (D : Int)) * normSq f) =
      (((p * p * p : Nat) : Int) * ((p * p * p : Nat) : Int)) *
      (((D * D * D : Nat) : Int) * ((D * D * D : Nat) : Int)) * normSq f := by
    have hcomm : ∀ (x y : Int), (x * x * (y * y)) * (x * x * (y * y)) * (x * x * (y * y)) =
        (x * x * x * (x * x * x)) * (y * y * y * (y * y * y)) := by
      intro x y
      have h1 : x * x * (y * y) * (x * x * (y * y)) = (x * x * (x * x)) * (y * y * (y * y)) :=
        int_mul4_swap (x * x) (y * y) (x * x) (y * y)
      have h2 : (x * x * (x * x)) * (y * y * (y * y)) * (x * x * (y * y)) =
          (x * x * (x * x) * (x * x)) * (y * y * (y * y) * (y * y)) :=
        int_mul4_swap (x * x * (x * x)) (y * y * (y * y)) (x * x) (y * y)
      have hx : x * x * (x * x) * (x * x) = x * x * x * (x * x * x) := by
        simp only [Int.mul_assoc]
      have hy : y * y * (y * y) * (y * y) = y * y * y * (y * y * y) := by
        simp only [Int.mul_assoc]
      rw [h1, h2, hx, hy]
    simp only [Int.natCast_mul]
    rw [← Int.mul_assoc, hcomm (p : Int) (D : Int)]
  rw [hL]
  exact Int.le_trans ha (by rw [hM1]; exact Int.le_trans hb (by rw [hM2]; exact Int.le_trans hc (by rw [hR]; exact Int.le_refl _)))

private def enc2 {m n : Nat} (a : Fin m) (b : Fin n) : Fin (m * n) :=
  ⟨a.val * n + b.val, by
    have h1 : a.val + 1 ≤ m := a.isLt
    have h2 : a.val * n + n ≤ m * n := by
      have := Nat.mul_le_mul_right n h1; rw [Nat.succ_mul] at this; exact this
    have := b.isLt; omega⟩

private def dec2 {m n : Nat} (hn : 0 < n) (k : Fin (m * n)) : Fin m × Fin n :=
  (⟨k.val / n, div_lt_of_lt_mul_right k.isLt⟩,
   ⟨k.val % n, Nat.mod_lt _ hn⟩)

private theorem dec2_enc2 {m n : Nat} (hn : 0 < n) (a : Fin m) (b : Fin n) :
    dec2 hn (enc2 a b) = (a, b) := by
  unfold dec2 enc2; dsimp only
  apply Prod.ext
  · apply Fin.ext
    change (a.val * n + b.val) / n = a.val
    rw [Nat.mul_comm a.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  · apply Fin.ext
    change (a.val * n + b.val) % n = b.val
    rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]

private theorem enc2_dec2 {m n : Nat} (hn : 0 < n) (k : Fin (m * n)) :
    enc2 (dec2 hn k).1 (dec2 hn k).2 = k := by
  apply Fin.ext; unfold enc2 dec2; dsimp only
  rw [Nat.mul_comm (k.val / n) n, Nat.div_add_mod]

private theorem finSum_dec2 {m n : Nat} (hn : 0 < n) (F : Fin m → Fin n → Int) :
    finSum (fun k : Fin (m * n) => F (dec2 hn k).1 (dec2 hn k).2) =
    finSum (fun i : Fin m => finSum (fun j : Fin n => F i j)) :=
  finSum_prod_pair hn F

/-- Zig-zag product rotation graph `G ⓩ H` on `Fin (N * D)` with degree `d * d`. -/
def rotZigZag {N D d : Nat} (hD : 0 < D) (hd : 0 < d)
    (G : RotGraph N D) (H : RotGraph D d) : RotGraph (N * D) (d * d) where
  rot vx ab :=
    let (v, x) := dec2 hD vx
    let (a, b) := dec2 hd ab
    let (x', a') := H.rot x a
    let (w, y') := G.rot v x'
    let (y, b') := H.rot y' b
    (enc2 w y, enc2 b' a')
  invol vx ab := by
    change let (w, y) := dec2 hD (enc2 (G.rot (dec2 hD vx).1 (H.rot (dec2 hD vx).2 (dec2 hd ab).1).1).1
        (H.rot (G.rot (dec2 hD vx).1 (H.rot (dec2 hD vx).2 (dec2 hd ab).1).1).2 (dec2 hd ab).2).1)
      let (b', a') := dec2 hd (enc2 (H.rot (G.rot (dec2 hD vx).1 (H.rot (dec2 hD vx).2 (dec2 hd ab).1).1).2 (dec2 hd ab).2).2
        (H.rot (dec2 hD vx).2 (dec2 hd ab).1).2)
      let p1 := H.rot y b'
      let p2 := G.rot w p1.1
      let p3 := H.rot p2.2 a'
      (enc2 p2.1 p3.1, enc2 p3.2 p1.2) = (vx, ab)
    rw [dec2_enc2 hD, dec2_enc2 hd]
    dsimp only
    rw [H.invol, G.invol, H.invol]
    exact Prod.ext (enc2_dec2 hD vx) (enc2_dec2 hd ab)

/-- **Pure-`ℤ` Operator-Norm Zig-Zag Spectral Theorem (`spectralBound_zigzag`):**
    If `SpectralBound G p₁ q₁` and `SpectralBound H p₂ q₂` (`0 < p₂`), then
    `‖M_{G ⓩ H} f‖² ≤ ((p₁/q₁)² + 2 (p₂/q₂)²) ‖f‖²` on `1^⊥`, giving `SpectralBound (G ⓩ H) p' q'`
    for every `(p', q')` satisfying the cleared-denominator inequality
    `q'² (p₁² q₂² + 2 q₁² p₂²) ≤ p'² q₁² q₂²`. -/
theorem spectralBound_zigzag {N D d p₁ q₁ p₂ q₂ p' q' : Nat}
    (hD : 0 < D) (hd : 0 < d) (hp₂ : 0 < p₂) (hq' : 0 < q')
    {G : RotGraph N D} {H : RotGraph D d}
    (hG : SpectralBound G p₁ q₁) (hH : SpectralBound H p₂ q₂)
    (hbound : q' * q' * (p₁ * p₁ * q₂ * q₂ + 2 * q₁ * q₁ * p₂ * p₂) ≤
              p' * p' * q₁ * q₁ * q₂ * q₂) :
    SpectralBound (rotZigZag hD hd G H) p' q' := by
  refine ⟨hq', fun f hf => ?_⟩
  let fp : Fin N → Fin D → Int := fun v x => f (enc2 v x)
  have hsum_fp : finSum (fun v => finSum (fun x => fp v x)) = 0 := by
    rw [← finSum_dec2 hD fp]
    have heq : (fun k : Fin (N * D) => fp (dec2 hD k).1 (dec2 hD k).2) = f := by
      funext k; dsimp only [fp]; rw [enc2_dec2]
    rw [heq]; exact hf
  have hnorm_f : normSq f = finSum (fun v => normSq (fp v)) := by
    unfold normSq inner
    rw [← finSum_dec2 hD (fun v x => fp v x * fp v x)]
    exact finSum_congr fun k => by dsimp only [fp]; rw [enc2_dec2]
  -- Define cloud operators on `Fin N → Fin D → Int`:
  let cloudH (g : Fin N → Fin D → Int) : Fin N → Fin D → Int := fun v => adjOp H (g v)
  let permG (g : Fin N → Fin D → Int) : Fin N → Fin D → Int := fun v x =>
    let r := G.rot v x; g r.1 r.2
  let Z (g : Fin N → Fin D → Int) : Fin N → Fin D → Int := cloudH (permG (cloudH g))
  have hZ_eq : ∀ v x, adjOp (rotZigZag hD hd G H) f (enc2 v x) = Z fp v x := by
    intro v x
    unfold adjOp rotZigZag
    dsimp only
    rw [dec2_enc2 hD]
    exact finSum_dec2 hd (fun a b =>
      f (enc2 (G.rot v (H.rot x a).1).1 (H.rot (G.rot v (H.rot x a).1).2 b).1))
  have hnorm_Z : normSq (adjOp (rotZigZag hD hd G H) f) = finSum (fun v => normSq (Z fp v)) := by
    unfold normSq inner
    rw [← finSum_dec2 hD (fun v x => Z fp v x * Z fp v x)]
    exact finSum_congr fun k => by
      have hk := enc2_dec2 hD k
      have hz := hZ_eq (dec2 hD k).1 (dec2 hD k).2
      rw [hk] at hz
      rw [hz]
  -- Decompose `D * fp = fPar + fPerp` per cloud `v`:
  let S : Fin N → Int := fun v => finSum (fp v)
  let fPar : Fin N → Fin D → Int := fun v _ => S v
  let fPerp : Fin N → Fin D → Int := fun v x => (D : Int) * fp v x - S v
  have hS_sum : finSum S = 0 := hsum_fp
  have hPerp_sum : ∀ v, finSum (fPerp v) = 0 := by
    intro v; unfold fPerp
    rw [finSum_sub, finSum_mul_left, finSum_const]
    dsimp only [S]; omega
  have horth_f : finSum (fun v => normSq (fPar v)) + finSum (fun v => normSq (fPerp v)) =
      ((D : Int) * (D : Int)) * normSq f := by
    rw [hnorm_f, ← finSum_mul_left, ← finSum_add]
    apply finSum_congr; intro v
    have hsplit : (fun x => (D : Int) * fp v x) = (fun x => fPar v x + fPerp v x) := by
      funext x; unfold fPar fPerp; omega
    have hns := normSq_scale (D : Int) (fp v)
    rw [hsplit, normSq_add] at hns
    have hi0 : inner (fPar v) (fPerp v) = 0 := by
      unfold inner fPar
      rw [finSum_mul_left, hPerp_sum v, Int.mul_zero]
    rw [hi0, Int.mul_zero, Int.add_zero] at hns
    exact hns
  -- Linearity of `Z`: `D * Z fp = d * cloudH (permG fPar) + Z fPerp`.
  have hZ_decomp : ∀ v x, (D : Int) * Z fp v x = (d : Int) * cloudH (permG fPar) v x + Z fPerp v x := by
    intro v x
    unfold Z cloudH permG adjOp
    dsimp only
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
    apply finSum_congr; intro a
    rw [← finSum_mul_left]
    have hconst : (d : Int) * fPar (G.rot v (H.rot x a).1).1 (G.rot v (H.rot x a).1).2 =
        finSum (fun _ : Fin d => fPar (G.rot v (H.rot x a).1).1 (G.rot v (H.rot x a).1).2) :=
      (finSum_const d _).symm
    rw [hconst, ← finSum_add]
    apply finSum_congr; intro b
    unfold fPar fPerp; omega
  -- Bound Term 1: `X v x := d * cloudH (permG fPar) v x`.
  let u : Fin N → Fin D → Int := permG fPar
  let uPar : Fin N → Fin D → Int := fun v _ => adjOp G S v
  let uPerp : Fin N → Fin D → Int := fun v x => (D : Int) * u v x - adjOp G S v
  have hu_sum : ∀ v, finSum (u v) = adjOp G S v := by
    intro v; unfold u permG fPar adjOp; exact finSum_congr fun _ => rfl
  have huPerp_sum : ∀ v, finSum (uPerp v) = 0 := by
    intro v; unfold uPerp
    rw [finSum_sub, finSum_mul_left, hu_sum v, finSum_const]; omega
  have hu_norm : finSum (fun v => normSq (u v)) = finSum (fun v => normSq (fPar v)) := by
    unfold u permG normSq inner
    exact rot_double_sum_inv hD G (fun v x => fPar v x * fPar v x)
  have hu_orth : finSum (fun v => normSq (uPar v)) + finSum (fun v => normSq (uPerp v)) =
      ((D : Int) * (D : Int)) * finSum (fun v => normSq (fPar v)) := by
    rw [← hu_norm, ← finSum_mul_left, ← finSum_add]
    apply finSum_congr; intro v
    have hsplit : (fun x => (D : Int) * u v x) = (fun x => uPar v x + uPerp v x) := by
      funext x; unfold uPar uPerp; omega
    have hns := normSq_scale (D : Int) (u v)
    rw [hsplit, normSq_add] at hns
    have hi0 : inner (uPar v) (uPerp v) = 0 := by
      unfold inner uPar
      rw [finSum_mul_left, huPerp_sum v, Int.mul_zero]
    rw [hi0, Int.mul_zero, Int.add_zero] at hns
    exact hns
  have huPerp_le : finSum (fun v => normSq (uPerp v)) ≤
      ((D : Int) * (D : Int)) * finSum (fun v => normSq (fPar v)) := by
    have hnn : 0 ≤ finSum (fun v => normSq (uPar v)) := finSum_nonneg fun v => normSq_nonneg _
    omega
  have hcloudH_u_orth : ∀ v,
      ((D : Int) * (D : Int)) * normSq (cloudH u v) =
      ((d : Int) * (d : Int)) * normSq (uPar v) + normSq (cloudH uPerp v) := by
    intro v
    have hlin : (fun x => (D : Int) * cloudH u v x) =
        (fun x => (d : Int) * uPar v x + cloudH uPerp v x) := by
      funext x; unfold cloudH adjOp uPar uPerp
      rw [← finSum_mul_left, ← finSum_const d (adjOp G S v), ← finSum_add]
      apply finSum_congr; intro a; omega
    have hns := normSq_scale (D : Int) (cloudH u v)
    rw [hlin, normSq_add, normSq_scale] at hns
    have hi0 : inner (fun x => (d : Int) * uPar v x) (cloudH uPerp v) = 0 := by
      unfold inner uPar
      rw [finSum_congr (fun x => Int.mul_assoc (d : Int) (adjOp G S v) (cloudH uPerp v x)),
          finSum_mul_left, finSum_mul_left]
      have hz : finSum (cloudH uPerp v) = 0 := by
        unfold cloudH; rw [adjOp_sum hd H, huPerp_sum v, Int.mul_zero]
      rw [hz, Int.mul_zero, Int.mul_zero]
    rw [hi0, Int.mul_zero, Int.add_zero] at hns
    exact hns.symm
  have huPar_bound : ((q₁ : Int) * (q₁ : Int)) * finSum (fun v => normSq (uPar v)) ≤
      ((p₁ : Int) * (p₁ : Int)) * ((D : Int) * (D : Int)) * finSum (fun v => normSq (fPar v)) := by
    have hpar_norm : finSum (fun v => normSq (fPar v)) = (D : Int) * normSq S := by
      unfold normSq inner fPar
      rw [finSum_congr (fun v => finSum_const D (S v * S v)), finSum_mul_left]
    have hupar_norm : finSum (fun v => normSq (uPar v)) = (D : Int) * normSq (adjOp G S) := by
      unfold normSq inner uPar
      rw [finSum_congr (fun v => finSum_const D (adjOp G S v * adjOp G S v)), finSum_mul_left]
    rw [hpar_norm, hupar_norm]
    have hsp := hG.2 S hS_sum
    have hmul := Int.mul_le_mul_of_nonneg_left hsp (Int.natCast_nonneg D)
    have hL : (D : Int) * ((q₁ : Int) * (q₁ : Int) * normSq (adjOp G S)) =
        ((q₁ : Int) * (q₁ : Int)) * ((D : Int) * normSq (adjOp G S)) := by
      rw [Int.mul_left_comm]
    have hR : (D : Int) * ((p₁ : Int) * (p₁ : Int) * ((D : Int) * (D : Int)) * normSq S) =
        ((p₁ : Int) * (p₁ : Int)) * ((D : Int) * (D : Int)) * ((D : Int) * normSq S) := by
      rw [Int.mul_left_comm (D : Int) ((p₁ : Int) * (p₁ : Int) * ((D : Int) * (D : Int)))]
    rw [hL, hR] at hmul
    exact hmul
  have huPerp_bound : ((q₂ : Int) * (q₂ : Int)) * finSum (fun v => normSq (cloudH uPerp v)) ≤
      ((p₂ : Int) * (p₂ : Int)) * ((d : Int) * (d : Int)) *
        (((D : Int) * (D : Int)) * finSum (fun v => normSq (fPar v))) := by
    have hpt : ∀ v, ((q₂ : Int) * (q₂ : Int)) * normSq (cloudH uPerp v) ≤
        ((p₂ : Int) * (p₂ : Int)) * ((d : Int) * (d : Int)) * normSq (uPerp v) :=
      fun v => hH.2 (uPerp v) (huPerp_sum v)
    have hsum := finSum_le_finSum hpt
    rw [finSum_mul_left, finSum_mul_left] at hsum
    have hnn : (0 : Int) ≤ ((p₂ : Int) * (p₂ : Int)) * ((d : Int) * (d : Int)) :=
      Int.mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact Int.le_trans hsum (Int.mul_le_mul_of_nonneg_left huPerp_le hnn)
  -- Combine `huPar_bound` and `huPerp_bound`, canceling `D² > 0`!
  let nPar := finSum (fun v => normSq (fPar v))
  let nPerp := finSum (fun v => normSq (fPerp v))
  let X : Fin (N * D) → Int := fun k => let vx := dec2 hD k; (d : Int) * cloudH u vx.1 vx.2
  let Y : Fin (N * D) → Int := fun k => let vx := dec2 hD k; Z fPerp vx.1 vx.2
  have hnorm_X : normSq X = ((d : Int) * (d : Int)) * finSum (fun v => normSq (cloudH u v)) := by
    unfold normSq inner X
    dsimp only
    rw [finSum_dec2 hD (fun v x => ((d : Int) * cloudH u v x) * ((d : Int) * cloudH u v x))]
    rw [← finSum_mul_left]
    apply finSum_congr; intro v
    exact normSq_scale (d : Int) (cloudH u v)
  have hnorm_Y : normSq Y = finSum (fun v => normSq (Z fPerp v)) := by
    unfold normSq inner Y
    dsimp only
    exact finSum_dec2 hD (fun v x => Z fPerp v x * Z fPerp v x)
  have hXY_eq : normSq (fun k => X k + Y k) = ((D : Int) * (D : Int)) * normSq (adjOp (rotZigZag hD hd G H) f) := by
    rw [hnorm_Z, ← finSum_mul_left]
    unfold normSq inner X Y
    dsimp only
    rw [finSum_dec2 hD (fun v x => ((d : Int) * cloudH u v x + Z fPerp v x) *
      ((d : Int) * cloudH u v x + Z fPerp v x))]
    apply finSum_congr; intro v
    have hpt : (fun x => (d : Int) * cloudH u v x + Z fPerp v x) = (fun x => (D : Int) * Z fp v x) :=
      funext fun x => (hZ_decomp v x).symm
    change normSq (fun x => (d : Int) * cloudH u v x + Z fPerp v x) = _
    rw [hpt, normSq_scale]
    rfl
  -- Bound `q₁² * q₂² * normSq X ≤ (p₁² q₂² + q₁² p₂²) * d⁴ * nPar`.
  let d4 : Int := ((d : Int) * (d : Int)) * ((d : Int) * (d : Int))
  let q1sq : Int := (q₁ : Int) * (q₁ : Int)
  let q2sq : Int := (q₂ : Int) * (q₂ : Int)
  let p1sq : Int := (p₁ : Int) * (p₁ : Int)
  let p2sq : Int := (p₂ : Int) * (p₂ : Int)
  have hDsq_pos : (0 : Int) < (D : Int) * (D : Int) :=
    Int.mul_pos (int_ofNat_pos hD) (int_ofNat_pos hD)
  have hX_bound : (q1sq * q2sq) * normSq X ≤ (p1sq * q2sq + q1sq * p2sq) * d4 * nPar := by
    have hsum_orth : ((D : Int) * (D : Int)) * finSum (fun v => normSq (cloudH u v)) =
        ((d : Int) * (d : Int)) * finSum (fun v => normSq (uPar v)) +
        finSum (fun v => normSq (cloudH uPerp v)) := by
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      exact finSum_congr hcloudH_u_orth
    have hmul_D : ((D : Int) * (D : Int)) * ((q1sq * q2sq) * normSq X) ≤
        ((D : Int) * (D : Int)) * ((p1sq * q2sq + q1sq * p2sq) * d4 * nPar) := by
      rw [hnorm_X]
      have hL : ((D : Int) * (D : Int)) * ((q1sq * q2sq) * (((d : Int) * (d : Int)) * finSum (fun v => normSq (cloudH u v)))) =
          (q1sq * q2sq) * ((d : Int) * (d : Int)) * (((D : Int) * (D : Int)) * finSum (fun v => normSq (cloudH u v))) := by
        rw [← Int.mul_assoc (q1sq * q2sq), Int.mul_left_comm ((D : Int) * (D : Int))]
      rw [hL, hsum_orth, Int.mul_add]
      have ht1 : (q1sq * q2sq) * ((d : Int) * (d : Int)) * (((d : Int) * (d : Int)) * finSum (fun v => normSq (uPar v))) ≤
          ((D : Int) * (D : Int)) * (p1sq * q2sq * d4 * nPar) := by
        have h1 := Int.mul_le_mul_of_nonneg_left huPar_bound (Int.mul_nonneg (sq_nonneg (q₂ : Int)) (sq_nonneg ((d : Int) * (d : Int))))
        have hEqL : (q2sq * d4) * (q1sq * finSum (fun v => normSq (uPar v))) =
            (q1sq * q2sq) * ((d : Int) * (d : Int)) * (((d : Int) * (d : Int)) * finSum (fun v => normSq (uPar v))) := by
          dsimp only [d4]
          rw [int_mul4_swap q2sq (((d : Int) * (d : Int)) * ((d : Int) * (d : Int))) q1sq _,
              Int.mul_comm q2sq q1sq,
              Int.mul_assoc ((d : Int) * (d : Int)) ((d : Int) * (d : Int)),
              ← Int.mul_assoc (q1sq * q2sq) ((d : Int) * (d : Int))]
        have hEqR : (q2sq * d4) * (p1sq * ((D : Int) * (D : Int)) * nPar) =
            ((D : Int) * (D : Int)) * (p1sq * q2sq * d4 * nPar) := by
          rw [Int.mul_assoc p1sq ((D : Int) * (D : Int)), Int.mul_left_comm p1sq ((D : Int) * (D : Int)),
              Int.mul_left_comm (q2sq * d4) ((D : Int) * (D : Int)),
              ← Int.mul_assoc (q2sq * d4) p1sq, Int.mul_comm (q2sq * d4) p1sq, ← Int.mul_assoc p1sq q2sq]
        rw [← hEqL, ← hEqR]
        exact h1
      have ht2 : (q1sq * q2sq) * ((d : Int) * (d : Int)) * finSum (fun v => normSq (cloudH uPerp v)) ≤
          ((D : Int) * (D : Int)) * (q1sq * p2sq * d4 * nPar) := by
        have h1 := Int.mul_le_mul_of_nonneg_left huPerp_bound
          (Int.mul_nonneg (sq_nonneg (q₁ : Int)) (sq_nonneg (d : Int)))
        have hEqL : (q1sq * ((d : Int) * (d : Int))) * (q2sq * finSum (fun v => normSq (cloudH uPerp v))) =
            (q1sq * q2sq) * ((d : Int) * (d : Int)) * finSum (fun v => normSq (cloudH uPerp v)) := by
          rw [int_mul4_swap, Int.mul_assoc (q1sq * q2sq)]
        have hEqR : (q1sq * ((d : Int) * (d : Int))) * (p2sq * ((d : Int) * (d : Int)) * (((D : Int) * (D : Int)) * nPar)) =
            ((D : Int) * (D : Int)) * (q1sq * p2sq * d4 * nPar) := by
          dsimp only [d4]
          rw [← Int.mul_assoc (q1sq * ((d : Int) * (d : Int))) (p2sq * ((d : Int) * (d : Int))),
              int_mul4_swap q1sq ((d : Int) * (d : Int)) p2sq ((d : Int) * (d : Int)),
              Int.mul_left_comm (q1sq * p2sq * (((d : Int) * (d : Int)) * ((d : Int) * (d : Int)))) ((D : Int) * (D : Int))]
        rw [← hEqL, ← hEqR]; exact h1
      have hR_split : ((D : Int) * (D : Int)) * ((p1sq * q2sq + q1sq * p2sq) * d4 * nPar) =
          ((D : Int) * (D : Int)) * (p1sq * q2sq * d4 * nPar) +
          ((D : Int) * (D : Int)) * (q1sq * p2sq * d4 * nPar) := by
        rw [Int.add_mul, Int.add_mul, Int.mul_add]
      rw [hR_split]
      omega
    exact Int.le_of_mul_le_mul_left hmul_D hDsq_pos
  -- Bound Term 2: `q1sq * q2sq * normSq Y ≤ (q1sq * p2sq) * d4 * nPerp`.
  have hY_bound : (q1sq * q2sq) * normSq Y ≤ (q1sq * p2sq) * d4 * nPerp := by
    rw [hnorm_Y]
    have hstep1 : finSum (fun v => normSq (Z fPerp v)) ≤
        ((d : Int) * (d : Int)) * finSum (fun v => normSq (cloudH fPerp v)) := by
      have h1 : finSum (fun v => normSq (Z fPerp v)) ≤
          ((d : Int) * (d : Int)) * finSum (fun v => normSq (permG (cloudH fPerp) v)) := by
        rw [← finSum_mul_left]
        exact finSum_le_finSum fun v => adjOp_contraction hd H (permG (cloudH fPerp) v)
      have h2 : finSum (fun v => normSq (permG (cloudH fPerp) v)) =
          finSum (fun v => normSq (cloudH fPerp v)) := by
        unfold normSq inner permG
        exact rot_double_sum_inv hD G (fun v x => cloudH fPerp v x * cloudH fPerp v x)
      rw [h2] at h1; exact h1
    have hstep2 : q2sq * finSum (fun v => normSq (cloudH fPerp v)) ≤
        p2sq * ((d : Int) * (d : Int)) * nPerp := by
      rw [← finSum_mul_left, ← finSum_mul_left]
      exact finSum_le_finSum fun v => hH.2 (fPerp v) (hPerp_sum v)
    have hm1 := Int.mul_le_mul_of_nonneg_left hstep1
      (Int.mul_nonneg (sq_nonneg (q₁ : Int)) (sq_nonneg (q₂ : Int)))
    have hm2 := Int.mul_le_mul_of_nonneg_left hstep2
      (Int.mul_nonneg (sq_nonneg (q₁ : Int)) (sq_nonneg (d : Int)))
    have hEqM : (q1sq * q2sq) * (((d : Int) * (d : Int)) * finSum (fun v => normSq (cloudH fPerp v))) =
        (q1sq * ((d : Int) * (d : Int))) * (q2sq * finSum (fun v => normSq (cloudH fPerp v))) := by
      rw [int_mul4_swap]
    have hEqR : (q1sq * ((d : Int) * (d : Int))) * (p2sq * ((d : Int) * (d : Int)) * nPerp) =
        (q1sq * p2sq) * d4 * nPerp := by
      dsimp only [d4]; rw [← Int.mul_assoc, int_mul4_swap]
    exact Int.le_trans hm1 (by rw [hEqM]; exact Int.le_trans hm2 (by rw [hEqR]; exact Int.le_refl _))
  -- Combine `hX_bound` and `hY_bound` with `weighted_sum_normSq_le`:
  let A : Int := p1sq * q2sq + q1sq * p2sq
  let B : Int := q1sq * p2sq
  have hB_pos : 0 < B :=
    Int.mul_pos (Int.mul_pos (int_ofNat_pos hG.1) (int_ofNat_pos hG.1))
      (Int.mul_pos (int_ofNat_pos hp₂) (int_ofNat_pos hp₂))
  have hA_pos : 0 < A := by
    have h1 : 0 ≤ p1sq * q2sq := Int.mul_nonneg (sq_nonneg _) (sq_nonneg _)
    omega
  have hAB_pos : 0 < A * B := Int.mul_pos hA_pos hB_pos
  have hcs := weighted_sum_normSq_le A B X Y
  rw [hXY_eq] at hcs
  have hq12_nn : 0 ≤ q1sq * q2sq := Int.mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcomb1 := Int.mul_le_mul_of_nonneg_left hcs hq12_nn
  have hcomb2 : (q1sq * q2sq) * (B * normSq X + A * normSq Y) ≤
      (A * B) * d4 * (((D : Int) * (D : Int)) * normSq f) := by
    rw [Int.mul_add]
    have h1 := Int.mul_le_mul_of_nonneg_left hX_bound (Int.le_of_lt hB_pos)
    have h2 := Int.mul_le_mul_of_nonneg_left hY_bound (Int.le_of_lt hA_pos)
    have hL1 : (q1sq * q2sq) * (B * normSq X) = B * ((q1sq * q2sq) * normSq X) := by
      rw [Int.mul_left_comm]
    have hL2 : (q1sq * q2sq) * (A * normSq Y) = A * ((q1sq * q2sq) * normSq Y) := by
      rw [Int.mul_left_comm]
    have hR1 : B * (A * d4 * nPar) = (A * B) * d4 * nPar := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm B A]
    have hR2 : A * (B * d4 * nPerp) = (A * B) * d4 * nPerp := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
    have horth' : nPar + nPerp = ((D : Int) * (D : Int)) * normSq f := horth_f
    rw [hL1, hL2, ← horth', Int.mul_add]
    rw [hR1] at h1; rw [hR2] at h2
    exact Int.add_le_add h1 h2
  have hcomb3 : ((A * B) * ((D : Int) * (D : Int))) * ((q1sq * q2sq) * normSq (adjOp (rotZigZag hD hd G H) f)) ≤
      ((A * B) * ((D : Int) * (D : Int))) * ((A + B) * d4 * normSq f) := by
    have hL : ((A * B) * ((D : Int) * (D : Int))) * ((q1sq * q2sq) * normSq (adjOp (rotZigZag hD hd G H) f)) =
        (q1sq * q2sq) * (A * B * (((D : Int) * (D : Int)) * normSq (adjOp (rotZigZag hD hd G H) f))) := by
      rw [Int.mul_left_comm ((A * B) * ((D : Int) * (D : Int))), Int.mul_assoc (A * B)]
    have hM : (q1sq * q2sq) * ((A + B) * (B * normSq X + A * normSq Y)) =
        (A + B) * ((q1sq * q2sq) * (B * normSq X + A * normSq Y)) := by
      rw [Int.mul_left_comm]
    have hR : (A + B) * ((A * B) * d4 * (((D : Int) * (D : Int)) * normSq f)) =
        ((A * B) * ((D : Int) * (D : Int))) * ((A + B) * d4 * normSq f) := by
      rw [Int.mul_assoc (A * B) d4, Int.mul_left_comm d4 ((D : Int) * (D : Int)),
          ← Int.mul_assoc (A * B) ((D : Int) * (D : Int)),
          Int.mul_left_comm (A + B) ((A * B) * ((D : Int) * (D : Int))),
          ← Int.mul_assoc (A + B) d4]
    rw [hL]
    exact Int.le_trans hcomb1 (by rw [hM]; exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hcomb2 (by omega)) (by rw [hR]; exact Int.le_refl _))
  have hmain : (q1sq * q2sq) * normSq (adjOp (rotZigZag hD hd G H) f) ≤ (A + B) * d4 * normSq f :=
    Int.le_of_mul_le_mul_left hcomb3 (Int.mul_pos hAB_pos hDsq_pos)
  -- Finally apply `hbound` to convert `(A + B) / (q1sq * q2sq)` to `(p' / q')²`!
  have hq12_pos : 0 < q1sq * q2sq :=
    Int.mul_pos (Int.mul_pos (int_ofNat_pos hG.1) (int_ofNat_pos hG.1))
      (Int.mul_pos (int_ofNat_pos hH.1) (int_ofNat_pos hH.1))
  have hbound_int : ((q' : Int) * (q' : Int)) * (A + B) ≤
      ((p' : Int) * (p' : Int)) * (q1sq * q2sq) := by
    have hb : (((q' * q' * (p₁ * p₁ * q₂ * q₂ + 2 * q₁ * q₁ * p₂ * p₂) : Nat)) : Int) ≤
        (((p' * p' * q₁ * q₁ * q₂ * q₂ : Nat)) : Int) := Int.ofNat_le.mpr hbound
    dsimp only [A, B, p1sq, q1sq, p2sq, q2sq]
    simp only [Int.natCast_mul, Int.natCast_add] at hb
    have hL : (q' : Int) * (q' : Int) * ((p₁ : Int) * (p₁ : Int) * ((q₂ : Int) * (q₂ : Int)) +
        (q₁ : Int) * (q₁ : Int) * ((p₂ : Int) * (p₂ : Int)) +
        (q₁ : Int) * (q₁ : Int) * ((p₂ : Int) * (p₂ : Int))) =
        (q' : Int) * (q' : Int) * ((p₁ : Int) * (p₁ : Int) * (q₂ : Int) * (q₂ : Int) +
        2 * (q₁ : Int) * (q₁ : Int) * (p₂ : Int) * (p₂ : Int)) := by
      congr 1
      have h1 : (p₁ : Int) * (p₁ : Int) * ((q₂ : Int) * (q₂ : Int)) = (p₁ : Int) * (p₁ : Int) * (q₂ : Int) * (q₂ : Int) := by
        rw [← Int.mul_assoc]
      have h2 : (q₁ : Int) * (q₁ : Int) * ((p₂ : Int) * (p₂ : Int)) +
          (q₁ : Int) * (q₁ : Int) * ((p₂ : Int) * (p₂ : Int)) =
          2 * (q₁ : Int) * (q₁ : Int) * (p₂ : Int) * (p₂ : Int) := by
        have ht : 2 * (q₁ : Int) * (q₁ : Int) * (p₂ : Int) * (p₂ : Int) =
            2 * ((q₁ : Int) * (q₁ : Int) * ((p₂ : Int) * (p₂ : Int))) := by
          simp only [Int.mul_assoc]
        rw [ht]; omega
      rw [h1, Int.add_assoc, h2]
    have hR : (p' : Int) * (p' : Int) * ((q₁ : Int) * (q₁ : Int) * ((q₂ : Int) * (q₂ : Int))) =
        (p' : Int) * (p' : Int) * (q₁ : Int) * (q₁ : Int) * (q₂ : Int) * (q₂ : Int) := by
      simp only [Int.mul_assoc]
    rw [hL, hR]; exact hb
  have hfin1 := Int.mul_le_mul_of_nonneg_left hmain (sq_nonneg (q' : Int))
  have hfin2 := Int.mul_le_mul_of_nonneg_right hbound_int
    (Int.mul_nonneg (sq_nonneg ((d : Int) * (d : Int))) (normSq_nonneg f))
  have hEqL : ((q' : Int) * (q' : Int)) * ((q1sq * q2sq) * normSq (adjOp (rotZigZag hD hd G H) f)) =
      (q1sq * q2sq) * (((q' : Int) * (q' : Int)) * normSq (adjOp (rotZigZag hD hd G H) f)) := by
    rw [Int.mul_left_comm]
  have hEqM : ((q' : Int) * (q' : Int)) * ((A + B) * d4 * normSq f) =
      (((q' : Int) * (q' : Int)) * (A + B)) * (d4 * normSq f) := by
    simp only [Int.mul_assoc]
  have hEqR : (((p' : Int) * (p' : Int)) * (q1sq * q2sq)) * (d4 * normSq f) =
      (q1sq * q2sq) * (((p' : Int) * (p' : Int)) * (((d * d : Nat) : Int) * ((d * d : Nat) : Int)) * normSq f) := by
    dsimp only [d4]; simp only [Int.natCast_mul]
    rw [Int.mul_comm ((p' : Int) * (p' : Int)) (q1sq * q2sq), Int.mul_assoc (q1sq * q2sq),
        ← Int.mul_assoc ((p' : Int) * (p' : Int))]
  rw [hEqL, hEqM] at hfin1
  rw [hEqR] at hfin2
  exact Int.le_of_mul_le_mul_left (Int.le_trans hfin1 hfin2) hq12_pos

/-! ## Part 4. Finite-Field Base Expander `affineFieldGraph` (`H(F)`) -/

/-- Minimal core-only finite field on `Fin Q` (`0 < Q`). -/
structure FinField (Q : Nat) where
  hQ : 0 < Q
  zero : Fin Q
  one : Fin Q
  add : Fin Q → Fin Q → Fin Q
  neg : Fin Q → Fin Q
  mul : Fin Q → Fin Q → Fin Q
  inv : Fin Q → Fin Q
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

namespace FinField

def sub {Q : Nat} (F : FinField Q) (a b : Fin Q) : Fin Q := F.add a (F.neg b)

theorem zero_add {Q : Nat} (F : FinField Q) (a : Fin Q) : F.add F.zero a = a := by
  rw [F.add_comm, F.add_zero]

theorem neg_add {Q : Nat} (F : FinField Q) (a : Fin Q) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

theorem add_cancel_left {Q : Nat} (F : FinField Q) {a b c : Fin Q} (h : F.add a b = F.add a c) :
    b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add, F.zero_add, F.zero_add] at h1
  exact h1

theorem neg_neg {Q : Nat} (F : FinField Q) (a : Fin Q) : F.neg (F.neg a) = a := by
  apply F.add_cancel_left (a := F.neg a)
  rw [F.add_neg, F.neg_add]

theorem sub_sub_self {Q : Nat} (F : FinField Q) (a b : Fin Q) :
    F.sub a (F.sub a b) = b := by
  unfold sub
  have hneg_add : ∀ x y, F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := by
    intro x y
    apply F.add_cancel_left (a := F.add x y)
    rw [F.add_neg, F.add_assoc, ← F.add_assoc y, F.add_comm y (F.neg x),
        F.add_assoc (F.neg x), F.add_neg, F.add_zero, F.add_neg]
  rw [hneg_add, F.neg_neg, ← F.add_assoc, F.add_neg, F.zero_add]

theorem sub_eq_zero_iff {Q : Nat} (F : FinField Q) (a b : Fin Q) :
    F.sub a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => F.add x b) h
    unfold sub at h1
    rw [F.add_assoc, F.neg_add, F.add_zero, F.zero_add] at h1
    exact h1
  · rintro rfl; exact F.add_neg a

theorem mul_zero {Q : Nat} (F : FinField Q) (a : Fin Q) : F.mul a F.zero = F.zero := by
  apply F.add_cancel_left (a := F.mul a F.zero)
  rw [← F.mul_add, F.add_zero, F.add_zero]

theorem mul_neg {Q : Nat} (F : FinField Q) (a b : Fin Q) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply F.add_cancel_left (a := F.mul a b)
  rw [← F.mul_add, F.add_neg, F.mul_zero, F.add_neg]

theorem mul_sub {Q : Nat} (F : FinField Q) (a b c : Fin Q) :
    F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  unfold sub; rw [F.mul_add, F.mul_neg]

theorem sub_mul {Q : Nat} (F : FinField Q) (a b c : Fin Q) :
    F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_sub, F.mul_comm c a, F.mul_comm c b]

theorem sub_add_cancel {Q : Nat} (F : FinField Q) (a b : Fin Q) :
    F.add (F.sub a b) b = a := by
  unfold sub; rw [F.add_assoc, F.neg_add, F.add_zero]

theorem add_sub_cancel {Q : Nat} (F : FinField Q) (a b : Fin Q) :
    F.sub (F.add a b) b = a := by
  unfold sub; rw [F.add_assoc, F.add_neg, F.add_zero]

theorem sub_sub_cancel {Q : Nat} (F : FinField Q) (a b c : Fin Q) :
    F.sub (F.sub a c) (F.sub b c) = F.sub a b := by
  unfold sub
  have hneg_add : ∀ x y, F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := by
    intro x y
    apply F.add_cancel_left (a := F.add x y)
    rw [F.add_neg, F.add_assoc, ← F.add_assoc y, F.add_comm y (F.neg x),
        F.add_assoc (F.neg x), F.add_neg, F.add_zero, F.add_neg]
  rw [hneg_add, F.neg_neg, F.add_assoc a, F.add_comm (F.neg c), F.add_assoc (F.neg b),
      F.add_neg, F.add_zero]

end FinField

/-- Affine-plane rotation graph `H(F)` on `F × F` (`Q²` vertices, degree `Q`):
    `Rot((x, y), a) = ((a, a*x - y), x)`. -/
def affineFieldGraph {Q : Nat} (F : FinField Q) : RotGraph (Q * Q) Q where
  rot xy a :=
    let (x, y) := dec2 F.hQ xy
    (enc2 a (F.sub (F.mul a x) y), x)
  invol xy a := by
    dsimp only
    rw [dec2_enc2 F.hQ, F.mul_comm (dec2 F.hQ xy).1 a, F.sub_sub_self]
    exact Prod.ext (enc2_dec2 F.hQ xy) rfl

/-- **Pure-`ℤ` Finite-Field Base Expander Theorem (`affineFieldGraph_spectralBound`):**
    For EVERY finite field `F` of order `Q`, zero-sum `f : Fin (Q * Q) → Int` satisfies
    `‖A_{H(F)} f‖² ≤ Q * ‖f‖²`. Consequently, whenever `q² ≤ p² * Q`,
    `SpectralBound (affineFieldGraph F) p q` holds! -/
theorem affineFieldGraph_spectralBound {Q p q : Nat} (F : FinField Q)
    (hq : 0 < q) (hle : q * q ≤ p * p * Q) :
    SpectralBound (affineFieldGraph F) p q := by
  refine ⟨hq, fun f hf => ?_⟩
  let fp : Fin Q → Fin Q → Int := fun a u => f (enc2 a u)
  let S : Fin Q → Int := fun a => finSum (fp a)
  have hsum_S : finSum S = 0 := by
    unfold S
    rw [← finSum_dec2 F.hQ fp]
    have heq : (fun k : Fin (Q * Q) => fp (dec2 F.hQ k).1 (dec2 F.hQ k).2) = f := by
      funext k; dsimp only [fp]; rw [enc2_dec2]
    rw [heq]; exact hf
  have hnorm_f : normSq f = finSum (fun a => finSum (fun u => fp a u * fp a u)) := by
    unfold normSq inner
    rw [← finSum_dec2 F.hQ (fun a u => fp a u * fp a u)]
    exact finSum_congr fun k => by dsimp only [fp]; rw [enc2_dec2]
  -- Expand `normSq (adjOp (affineFieldGraph F) f)` as `∑_a ∑_b ∑_x ∑_y fp a (ax - y) * fp b (bx - y)`.
  have hexpand : normSq (adjOp (affineFieldGraph F) f) =
      finSum (fun a : Fin Q => finSum (fun b : Fin Q =>
        finSum (fun x : Fin Q => finSum (fun y : Fin Q =>
          fp a (F.sub (F.mul a x) y) * fp b (F.sub (F.mul b x) y))))) := by
    unfold normSq inner adjOp affineFieldGraph
    dsimp only
    rw [finSum_dec2 F.hQ (fun x y =>
      finSum (fun a : Fin Q => fp a (F.sub (F.mul a x) y)) *
      finSum (fun b : Fin Q => fp b (F.sub (F.mul b x) y)))]
    have h1 : ∀ x y : Fin Q,
        finSum (fun a : Fin Q => fp a (F.sub (F.mul a x) y)) *
        finSum (fun b : Fin Q => fp b (F.sub (F.mul b x) y)) =
        finSum (fun a : Fin Q => finSum (fun b : Fin Q =>
          fp a (F.sub (F.mul a x) y) * fp b (F.sub (F.mul b x) y))) := by
      intro x y
      rw [← finSum_mul_right]
      exact finSum_congr fun a => (finSum_mul_left _ _).symm
    rw [finSum_congr (fun x => finSum_congr (fun y => h1 x y))]
    -- Swap `(x, y)` inside `(a, b)` using `finSum_swap`:
    rw [finSum_congr (fun x => finSum_swap (fun y a => finSum (fun b => fp a (F.sub (F.mul a x) y) * fp b (F.sub (F.mul b x) y))))]
    rw [finSum_swap]
    apply finSum_congr; intro a
    rw [finSum_congr (fun x => finSum_swap (fun y b => fp a (F.sub (F.mul a x) y) * fp b (F.sub (F.mul b x) y)))]
    rw [finSum_swap]
  -- Evaluate the inner `(x, y)` sum for each `(a, b)`:
  have hinner_eval : ∀ a b : Fin Q,
      finSum (fun x : Fin Q => finSum (fun y : Fin Q =>
        fp a (F.sub (F.mul a x) y) * fp b (F.sub (F.mul b x) y))) =
      if a = b then (Q : Int) * finSum (fun u : Fin Q => fp a u * fp a u) else S a * S b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      have hy_bij : ∀ x : Fin Q,
          finSum (fun y : Fin Q => fp a (F.sub (F.mul a x) y) * fp a (F.sub (F.mul a x) y)) =
          finSum (fun u : Fin Q => fp a u * fp a u) := by
        intro x
        exact finSum_bijection (fun y => F.sub (F.mul a x) y) (fun u => F.sub (F.mul a x) u)
          (fun y => F.sub_sub_self (F.mul a x) y)
          (fun u => F.sub_sub_self (F.mul a x) u)
          (fun u => fp a u * fp a u)
      rw [finSum_congr hy_bij, finSum_const]
    · rw [if_neg hab]
      have hsub_ne : F.sub a b ≠ F.zero := fun h => hab ((F.sub_eq_zero_iff a b).mp h)
      let σ : Fin Q → Fin Q → Fin Q × Fin Q := fun x y =>
        (F.sub (F.mul a x) y, F.sub (F.mul b x) y)
      let τ : Fin Q → Fin Q → Fin Q × Fin Q := fun u v =>
        let x := F.mul (F.inv (F.sub a b)) (F.sub u v)
        (x, F.sub (F.mul a x) u)
      have hL : ∀ x y, let r := σ x y; τ r.1 r.2 = (x, y) := by
        intro x y
        dsimp only [σ, τ]
        have hx : F.mul (F.inv (F.sub a b)) (F.sub (F.sub (F.mul a x) y) (F.sub (F.mul b x) y)) = x := by
          rw [F.sub_sub_cancel, ← F.sub_mul, ← F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv _ hsub_ne,
              F.mul_comm F.one, F.mul_one]
        rw [hx, F.sub_sub_self]
      have hR : ∀ u v, let r := τ u v; σ r.1 r.2 = (u, v) := by
        intro u v
        dsimp only [σ, τ]
        have hu : F.sub (F.mul a (F.mul (F.inv (F.sub a b)) (F.sub u v)))
            (F.sub (F.mul a (F.mul (F.inv (F.sub a b)) (F.sub u v))) u) = u :=
          F.sub_sub_self _ u
        have hv : F.sub (F.mul b (F.mul (F.inv (F.sub a b)) (F.sub u v)))
            (F.sub (F.mul a (F.mul (F.inv (F.sub a b)) (F.sub u v))) u) = v := by
          -- `(b*x) - (a*x - u) = u - (a - b)*x = u - (u - v) = v`!
          let x := F.mul (F.inv (F.sub a b)) (F.sub u v)
          have hax : F.sub (F.mul a x) (F.mul b x) = F.sub u v := by
            rw [← F.sub_mul]
            dsimp only [x]
            rw [← F.mul_assoc, F.mul_inv _ hsub_ne, F.mul_comm F.one, F.mul_one]
          have heq : F.sub (F.mul b x) (F.sub (F.mul a x) u) =
              F.sub u (F.sub (F.mul a x) (F.mul b x)) := by
            unfold FinField.sub
            have hneg_add : ∀ s t, F.neg (F.add s t) = F.add (F.neg s) (F.neg t) := by
              intro s t
              apply F.add_cancel_left (a := F.add s t)
              rw [F.add_neg, F.add_assoc, ← F.add_assoc t, F.add_comm t (F.neg s),
                  F.add_assoc (F.neg s), F.add_neg, F.add_zero, F.add_neg]
            rw [hneg_add, F.neg_neg, hneg_add, F.neg_neg, F.add_comm u, F.add_assoc (F.neg (F.mul a x)),
                F.add_comm (F.mul b x) u, ← F.add_assoc, F.add_comm (F.mul b x) (F.neg (F.mul a x)),
                F.add_assoc, F.add_comm (F.mul b x) u]
          change F.sub (F.mul b x) (F.sub (F.mul a x) u) = v
          rw [heq, hax, F.sub_sub_self]
        rw [hu, hv]
      have hbij := finSum_pair_bijection F.hQ σ τ hL hR (fun u v => fp a u * fp b v)
      rw [hbij]
      unfold S
      rw [← finSum_mul_right]
      exact finSum_congr fun u => finSum_mul_left (fp a u) (fp b)
  -- Sum over `a, b`: `normSq (adjOp f) = Q * normSq f + (∑ S)^2 - ∑ S^2 ≤ Q * normSq f`!
  have hnorm_le : normSq (adjOp (affineFieldGraph F) f) ≤ (Q : Int) * normSq f := by
    rw [hexpand, finSum_congr (fun a => finSum_congr (fun b => hinner_eval a b))]
    have hsplit_ab : ∀ a : Fin Q,
        finSum (fun b : Fin Q =>
          if a = b then (Q : Int) * finSum (fun u : Fin Q => fp a u * fp a u) else S a * S b) =
        (Q : Int) * finSum (fun u : Fin Q => fp a u * fp a u) - S a * S a + S a * finSum S := by
      intro a
      have hpt : ∀ b : Fin Q,
          (if a = b then (Q : Int) * finSum (fun u : Fin Q => fp a u * fp a u) else S a * S b) =
          S a * S b + if b = a then (Q : Int) * finSum (fun u : Fin Q => fp a u * fp a u) - S a * S a else 0 := by
        intro b
        by_cases hba : b = a
        · subst hba; rw [if_pos rfl, if_pos rfl]; omega
        · have hab : a ≠ b := fun h => hba h.symm
          rw [if_neg hab, if_neg hba, Int.add_zero]
      rw [finSum_congr hpt, finSum_add, finSum_mul_left, finSum_delta a]
      omega
    rw [finSum_congr hsplit_ab, hsum_S]
    have hsimp : ∀ a : Fin Q,
        (Q : Int) * finSum (fun u : Fin Q => fp a u * fp a u) - S a * S a + S a * 0 =
        (Q : Int) * finSum (fun u : Fin Q => fp a u * fp a u) - S a * S a := by
      intro a; rw [Int.mul_zero, Int.add_zero]
    rw [finSum_congr hsimp, finSum_sub, finSum_mul_left, ← hnorm_f]
    have hSnn : 0 ≤ finSum (fun a : Fin Q => S a * S a) :=
      finSum_nonneg fun a => sq_nonneg (S a)
    omega
  -- Multiply by `q²` and apply `q² ≤ p² * Q`:
  have h1 := Int.mul_le_mul_of_nonneg_left hnorm_le (sq_nonneg (q : Int))
  have hle_int : ((q : Int) * (q : Int)) * (Q : Int) ≤ ((p : Int) * (p : Int)) * ((Q : Int) * (Q : Int)) := by
    have hqle : (q : Int) * (q : Int) ≤ (p : Int) * (p : Int) * (Q : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul]
      exact Int.ofNat_le.mpr hle
    have hmul := Int.mul_le_mul_of_nonneg_right hqle (Int.natCast_nonneg Q)
    rw [Int.mul_assoc ((p : Int) * (p : Int))] at hmul
    exact hmul
  have h2 := Int.mul_le_mul_of_nonneg_right hle_int (normSq_nonneg f)
  rw [← Int.mul_assoc ((q : Int) * (q : Int))] at h1
  exact Int.le_trans h1 h2

/-! ## Part 5. Concrete Prime Field `𝔽_37`, Quadratic Extension `𝔽_37[√2]`, and Infinite Family `G_t` -/

private def f37Add (a b : Fin 37) : Fin 37 := ⟨(a.val + b.val) % 37, Nat.mod_lt _ (by decide)⟩
private def f37Neg (a : Fin 37) : Fin 37 := ⟨(37 - a.val) % 37, Nat.mod_lt _ (by decide)⟩
private def f37Mul (a b : Fin 37) : Fin 37 := ⟨(a.val * b.val) % 37, Nat.mod_lt _ (by decide)⟩
private def f37Inv (a : Fin 37) : Fin 37 :=
  ((List.finRange 37).find? fun b => (a.val * b.val) % 37 == 1).getD ⟨0, by decide⟩

private theorem f37_add_comm : ∀ a b : Fin 37, f37Add a b = f37Add b a := by decide
private theorem f37_add_assoc : ∀ a b c : Fin 37, f37Add (f37Add a b) c = f37Add a (f37Add b c) := by
  intro a b c; apply Fin.ext; unfold f37Add; dsimp only; omega
private theorem f37_add_zero : ∀ a : Fin 37, f37Add a ⟨0, by decide⟩ = a := by decide
private theorem f37_add_neg : ∀ a : Fin 37, f37Add a (f37Neg a) = ⟨0, by decide⟩ := by decide
private theorem f37_mul_comm : ∀ a b : Fin 37, f37Mul a b = f37Mul b a := by decide
private theorem f37_mul_assoc : ∀ a b c : Fin 37, f37Mul (f37Mul a b) c = f37Mul a (f37Mul b c) := by
  intro a b c
  apply Fin.ext; unfold f37Mul; dsimp only
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
private theorem f37_mul_one : ∀ a : Fin 37, f37Mul a ⟨1, by decide⟩ = a := by decide
private theorem f37_mul_add : ∀ a b c : Fin 37,
    f37Mul a (f37Add b c) = f37Add (f37Mul a b) (f37Mul a c) := by
  intro a b c
  apply Fin.ext; unfold f37Mul f37Add; dsimp only
  rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]
private theorem f37_mul_inv : ∀ a : Fin 37, a ≠ ⟨0, by decide⟩ → f37Mul a (f37Inv a) = ⟨1, by decide⟩ := by
  decide

/-- Concrete prime field `𝔽_37`. -/
def field37 : FinField 37 where
  hQ := by decide
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f37Add
  neg := f37Neg
  mul := f37Mul
  inv := f37Inv
  add_comm := f37_add_comm
  add_assoc := f37_add_assoc
  add_zero := f37_add_zero
  add_neg := f37_add_neg
  mul_comm := f37_mul_comm
  mul_assoc := f37_mul_assoc
  mul_one := f37_mul_one
  mul_add := f37_mul_add
  mul_inv := f37_mul_inv

/-- `2` is a quadratic non-residue in `𝔽_37`, so `a² - 2 b² ≠ 0` whenever `(a, b) ≠ (0, 0)`. -/
private theorem f37_quad_norm_ne_zero :
    ∀ a b : Fin 37, (a ≠ field37.zero ∨ b ≠ field37.zero) →
      field37.sub (field37.mul a a) (field37.mul ⟨2, by decide⟩ (field37.mul b b)) ≠ field37.zero := by
  decide

/-- Concrete quadratic extension field `𝔽_{37²} = 𝔽_37[√2]` on `Fin (37 * 37)` (`1369` elements). -/
private def f1369Add (x y : Fin (37 * 37)) : Fin (37 * 37) :=
  let (a₁, b₁) := dec2 (by decide) x
  let (a₂, b₂) := dec2 (by decide) y
  enc2 (field37.add a₁ a₂) (field37.add b₁ b₂)

private def f1369Neg (x : Fin (37 * 37)) : Fin (37 * 37) :=
  let (a, b) := dec2 (by decide) x
  enc2 (field37.neg a) (field37.neg b)

private def f1369Mul (x y : Fin (37 * 37)) : Fin (37 * 37) :=
  let (a₁, b₁) := dec2 (by decide) x
  let (a₂, b₂) := dec2 (by decide) y
  enc2 (field37.add (field37.mul a₁ a₂) (field37.mul ⟨2, by decide⟩ (field37.mul b₁ b₂)))
       (field37.add (field37.mul a₁ b₂) (field37.mul b₁ a₂))

private def f1369Inv (x : Fin (37 * 37)) : Fin (37 * 37) :=
  let (a, b) := dec2 (by decide) x
  let d := field37.inv (field37.sub (field37.mul a a) (field37.mul ⟨2, by decide⟩ (field37.mul b b)))
  enc2 (field37.mul a d) (field37.neg (field37.mul b d))

private theorem f37_add_mul (a b c : Fin 37) :
    field37.mul (field37.add a b) c = field37.add (field37.mul a c) (field37.mul b c) := by
  rw [field37.mul_comm, field37.mul_add, field37.mul_comm c a, field37.mul_comm c b]

private theorem f37_add_four (w x y z : Fin 37) :
    field37.add (field37.add w x) (field37.add y z) =
    field37.add (field37.add w y) (field37.add x z) := by
  rw [field37.add_assoc, ← field37.add_assoc x y z, field37.add_comm x y,
      field37.add_assoc y x z, ← field37.add_assoc]

/-- Concrete finite field `𝔽_{1369} = 𝔽_37[√2]` (zero brute-force on `1369`). -/
def field1369 : FinField (37 * 37) where
  hQ := by decide
  zero := enc2 field37.zero field37.zero
  one := enc2 field37.one field37.zero
  add := f1369Add
  neg := f1369Neg
  mul := f1369Mul
  inv := f1369Inv
  add_comm x y := by
    unfold f1369Add; dsimp only; rw [field37.add_comm, field37.add_comm (dec2 _ x).2]
  add_assoc x y z := by
    unfold f1369Add; dsimp only; rw [dec2_enc2, dec2_enc2, field37.add_assoc, field37.add_assoc]
  add_zero x := by
    unfold f1369Add; dsimp only; rw [dec2_enc2, field37.add_zero, field37.add_zero, enc2_dec2]
  add_neg x := by
    unfold f1369Add f1369Neg; dsimp only; rw [dec2_enc2, field37.add_neg, field37.add_neg]
  mul_comm x y := by
    unfold f1369Mul; dsimp only
    rw [field37.mul_comm (dec2 _ x).1 (dec2 _ y).1,
        field37.mul_comm (dec2 _ x).2 (dec2 _ y).2,
        field37.add_comm (field37.mul (dec2 _ x).1 (dec2 _ y).2),
        field37.mul_comm (dec2 _ x).2 (dec2 _ y).1,
        field37.mul_comm (dec2 _ x).1 (dec2 _ y).2]
  mul_assoc x y z := by
    unfold f1369Mul; dsimp only; rw [dec2_enc2, dec2_enc2]
    let a₁ := (dec2 (by decide) x).1; let b₁ := (dec2 (by decide) x).2
    let a₂ := (dec2 (by decide) y).1; let b₂ := (dec2 (by decide) y).2
    let a₃ := (dec2 (by decide) z).1; let b₃ := (dec2 (by decide) z).2
    let two : Fin 37 := ⟨2, by decide⟩
    congr 1
    · -- Real part: `(a₁a₂ + 2b₁b₂)a₃ + 2(a₁b₂ + b₁a₂)b₃ = a₁(a₂a₃ + 2b₂b₃) + 2b₁(a₂b₃ + b₂a₃)`
      change field37.add (field37.mul (field37.add (field37.mul a₁ a₂) (field37.mul two (field37.mul b₁ b₂))) a₃)
          (field37.mul two (field37.mul (field37.add (field37.mul a₁ b₂) (field37.mul b₁ a₂)) b₃)) =
        field37.add (field37.mul a₁ (field37.add (field37.mul a₂ a₃) (field37.mul two (field37.mul b₂ b₃))))
          (field37.mul two (field37.mul b₁ (field37.add (field37.mul a₂ b₃) (field37.mul b₂ a₃))))
      rw [f37_add_mul, f37_add_mul, field37.mul_add, field37.mul_add, field37.mul_add, field37.mul_add]
      rw [f37_add_four]
      congr 1
      · rw [field37.mul_assoc a₁ a₂ a₃]
        congr 1
        rw [field37.mul_assoc a₁ b₂ b₃,
            field37.mul_comm two (field37.mul a₁ (field37.mul b₂ b₃)),
            field37.mul_assoc a₁ (field37.mul b₂ b₃) two,
            field37.mul_comm (field37.mul b₂ b₃) two]
      · rw [field37.add_comm]
        congr 1
        · rw [field37.mul_assoc b₁ a₂ b₃]
        · rw [field37.mul_assoc two (field37.mul b₁ b₂) a₃, field37.mul_assoc b₁ b₂ a₃]
    · -- √2 part: `(a₁a₂ + 2b₁b₂)b₃ + (a₁b₂ + b₁a₂)a₃ = a₁(a₂b₃ + b₂a₃) + b₁(a₂a₃ + 2b₂b₃)`
      change field37.add (field37.mul (field37.add (field37.mul a₁ a₂) (field37.mul two (field37.mul b₁ b₂))) b₃)
          (field37.mul (field37.add (field37.mul a₁ b₂) (field37.mul b₁ a₂)) a₃) =
        field37.add (field37.mul a₁ (field37.add (field37.mul a₂ b₃) (field37.mul b₂ a₃)))
          (field37.mul b₁ (field37.add (field37.mul a₂ a₃) (field37.mul two (field37.mul b₂ b₃))))
      rw [f37_add_mul, f37_add_mul, field37.mul_add, field37.mul_add, f37_add_four]
      congr 1
      · rw [field37.mul_assoc a₁ a₂ b₃, field37.mul_assoc a₁ b₂ a₃]
      · rw [field37.add_comm, field37.mul_assoc b₁ a₂ a₃]
        congr 1
        rw [field37.mul_assoc two (field37.mul b₁ b₂) b₃, field37.mul_assoc b₁ b₂ b₃,
            field37.mul_comm two (field37.mul b₁ (field37.mul b₂ b₃)),
            field37.mul_assoc b₁ (field37.mul b₂ b₃) two,
            field37.mul_comm (field37.mul b₂ b₃) two]
  mul_one x := by
    unfold f1369Mul; dsimp only; rw [dec2_enc2]
    rw [field37.mul_one, field37.mul_zero, field37.mul_zero, field37.add_zero,
        field37.mul_zero, field37.mul_one, field37.zero_add, enc2_dec2]
  mul_add x y z := by
    unfold f1369Mul f1369Add; dsimp only; rw [dec2_enc2, dec2_enc2, dec2_enc2]
    congr 1
    · rw [field37.mul_add, field37.mul_add, field37.mul_add, f37_add_four]
    · rw [field37.mul_add, field37.mul_add, f37_add_four]
  mul_inv x hx := by
    unfold f1369Mul f1369Inv; dsimp only; rw [dec2_enc2]
    let a := (dec2 (by decide) x).1; let b := (dec2 (by decide) x).2
    let two : Fin 37 := ⟨2, by decide⟩
    let denom := field37.sub (field37.mul a a) (field37.mul two (field37.mul b b))
    let d := field37.inv denom
    have hne_ab : a ≠ field37.zero ∨ b ≠ field37.zero := by
      by_cases ha : a = field37.zero
      · by_cases hb : b = field37.zero
        · exfalso
          have hxe : x = enc2 field37.zero field37.zero := by
            rw [← enc2_dec2 (by decide) x]; change enc2 a b = _; rw [ha, hb]
          exact hx hxe
        · exact Or.inr hb
      · exact Or.inl ha
    have hdenom_ne : denom ≠ field37.zero := f37_quad_norm_ne_zero a b hne_ab
    congr 1
    · change field37.add (field37.mul a (field37.mul a d))
        (field37.mul two (field37.mul b (field37.neg (field37.mul b d)))) = field37.one
      rw [field37.mul_neg, field37.mul_neg, ← field37.mul_assoc a a d,
          ← field37.mul_assoc b b d, ← field37.mul_assoc two (field37.mul b b) d]
      change field37.sub (field37.mul (field37.mul a a) d)
        (field37.mul (field37.mul two (field37.mul b b)) d) = field37.one
      rw [← field37.sub_mul]
      exact field37.mul_inv denom hdenom_ne
    · change field37.add (field37.mul a (field37.neg (field37.mul b d)))
        (field37.mul b (field37.mul a d)) = field37.zero
      rw [field37.mul_neg, ← field37.mul_assoc a b d, ← field37.mul_assoc b a d,
          field37.mul_comm b a, field37.neg_add]

/-- Squared rotation graph `G²` on `Fin N` with degree `D * D` and reversed-step involution. -/
def rotSq {N D : Nat} (hD : 0 < D) (G : RotGraph N D) : RotGraph N (D * D) where
  rot v idx :=
    let (i₁, i₂) := dec2 hD idx
    let (v₁, j₁) := G.rot v i₁
    let (v₂, j₂) := G.rot v₁ i₂
    (v₂, enc2 j₂ j₁)
  invol v idx := by
    change let (i₁, i₂) := dec2 hD (enc2 (G.rot (G.rot v (dec2 hD idx).1).1 (dec2 hD idx).2).2
      (G.rot v (dec2 hD idx).1).2)
      let p1 := G.rot (G.rot (G.rot v (dec2 hD idx).1).1 (dec2 hD idx).2).1 i₁
      let p2 := G.rot p1.1 i₂
      (p2.1, enc2 p2.2 p1.2) = (v, idx)
    rw [dec2_enc2 hD]
    dsimp only
    rw [G.invol, G.invol]
    dsimp only
    exact Prod.ext rfl (enc2_dec2 hD idx)

theorem adjOp_rotSq {N D : Nat} (hD : 0 < D) (G : RotGraph N D) (f : Fin N → Int) :
    adjOp (rotSq hD G) f = adjOp G (adjOp G f) := by
  funext v
  unfold adjOp rotSq
  dsimp only
  exact finSum_dec2 hD (fun a b => f (G.rot (G.rot v a).1 b).1)

/-- Pure-`ℤ` squaring spectral theorem: `SpectralBound G p q → SpectralBound (rotSq G) (p²) (q²)`. -/
theorem spectralBound_sq {N D p q : Nat} (hD : 0 < D) {G : RotGraph N D}
    (hG : SpectralBound G p q) :
    SpectralBound (rotSq hD G) (p * p) (q * q) := by
  refine ⟨Nat.mul_pos hG.1 hG.1, fun f hf => ?_⟩
  rw [adjOp_rotSq hD G f]
  have hf1 : finSum (adjOp G f) = 0 := by rw [adjOp_sum hD G f, hf, Int.mul_zero]
  have h1 := hG.2 f hf
  have h2 := hG.2 (adjOp G f) hf1
  have hq2 : (0 : Int) ≤ (q : Int) * (q : Int) := sq_nonneg _
  have hpD2 : (0 : Int) ≤ (p : Int) * (p : Int) * ((D : Int) * (D : Int)) :=
    Int.mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have ha := Int.mul_le_mul_of_nonneg_left h2 hq2
  have hb := Int.mul_le_mul_of_nonneg_left h1 hpD2
  have hL : (((q * q : Nat) : Int) * ((q * q : Nat) : Int)) * normSq (adjOp G (adjOp G f)) =
      ((q : Int) * (q : Int)) * ((q : Int) * (q : Int) * normSq (adjOp G (adjOp G f))) := by
    simp only [Int.natCast_mul, Int.mul_assoc]
  have hM : ((q : Int) * (q : Int)) * ((p : Int) * (p : Int) * ((D : Int) * (D : Int)) * normSq (adjOp G f)) =
      ((p : Int) * (p : Int) * ((D : Int) * (D : Int))) * ((q : Int) * (q : Int) * normSq (adjOp G f)) := by
    rw [Int.mul_left_comm]
  have hR : ((p : Int) * (p : Int) * ((D : Int) * (D : Int))) *
      ((p : Int) * (p : Int) * ((D : Int) * (D : Int)) * normSq f) =
      (((p * p : Nat) : Int) * ((p * p : Nat) : Int)) *
      (((D * D : Nat) : Int) * ((D * D : Nat) : Int)) * normSq f := by
    simp only [Int.natCast_mul]
    rw [← Int.mul_assoc, int_mul4_swap ((p : Int) * (p : Int)) ((D : Int) * (D : Int))
        ((p : Int) * (p : Int)) ((D : Int) * (D : Int))]
  rw [hL]
  exact Int.le_trans ha (by rw [hM]; exact Int.le_trans hb (by rw [hR]; exact Int.le_refl _))

/-- Zero-cost vertex-count reassociation cast on `RotGraph`. -/
def rotCastV {N₁ N₂ D : Nat} (hN : N₁ = N₂) (G : RotGraph N₁ D) : RotGraph N₂ D :=
  hN ▸ G

theorem spectralBound_rotCastV {N₁ N₂ D p q : Nat} (hN : N₁ = N₂) {G : RotGraph N₁ D}
    (hG : SpectralBound G p q) : SpectralBound (rotCastV hN G) p q := by
  subst hN; exact hG

/-- Small base expander `H₂ = H(𝔽_37)`: `37² = 1369` vertices, degree `37`, `λ ≤ 1/6`. -/
def baseH2 : RotGraph (37 * 37) 37 := affineFieldGraph field37

theorem baseH2_spectral : SpectralBound baseH2 1 6 :=
  affineFieldGraph_spectralBound field37 (by decide) (by decide)

/-- Medium base expander `H₁ = H(𝔽_{37²})`: `37⁴` vertices, degree `37² = 1369`, `λ ≤ 1/36`. -/
def baseH1 : RotGraph ((37 * 37) * (37 * 37)) (37 * 37) := affineFieldGraph field1369

theorem baseH1_spectral : SpectralBound baseH1 1 36 :=
  affineFieldGraph_spectralBound field1369 (by decide) (by decide)

/-- Fixed uniform degree of the infinite expander family: `expanderD = 37⁴ = 1,874,161`. -/
abbrev expanderD : Nat := (37 * 37) * (37 * 37)

private theorem expanderD_pos : 0 < expanderD := by unfold expanderD; decide
private theorem expanderD_sq_pos : 0 < expanderD * expanderD :=
  Nat.mul_pos expanderD_pos expanderD_pos

/-- Intermediate zig-zag block `baseB = H₁ ⓩ H₂`: `|V| = 37⁶`, degree `37² = 1369`, `λ ≤ 6/25`. -/
def baseB : RotGraph (expanderD * (37 * 37)) (37 * 37) :=
  rotZigZag (by omega) (by omega) baseH1 baseH2

theorem baseB_spectral : SpectralBound baseB 6 25 :=
  spectralBound_zigzag (by omega) (by omega) (by omega) (by omega)
    baseH1_spectral baseH2_spectral (by omega)

/-- Fixed zig-zag building block `baseH4 = baseB ⓩ H₂` cast to `|V| = expanderD * expanderD = 37⁸`,
    fixed degree `37² = 1369`, `SpectralBound baseH4 101 300`. -/
def baseH4 : RotGraph (expanderD * expanderD) (37 * 37) :=
  rotCastV (Nat.mul_assoc expanderD (37 * 37) (37 * 37))
    (rotZigZag (by omega) (by omega) baseB baseH2)

theorem baseH4_spectral : SpectralBound baseH4 101 300 :=
  spectralBound_rotCastV _ (spectralBound_zigzag (by omega) (by omega) (by omega) (by omega)
    baseB_spectral baseH2_spectral (by omega))

/-- Vertex count of the `t`-th expander `G_t`: `N_t = 37^{6 + 8t}`. -/
def expanderN : Nat → Nat
  | 0 => expanderD * (37 * 37)
  | t + 1 => expanderN t * (expanderD * expanderD)

theorem expanderN_pos (t : Nat) : 0 < expanderN t := by
  induction t with
  | zero => exact Nat.mul_pos expanderD_pos (by decide)
  | succ t ih => exact Nat.mul_pos ih expanderD_sq_pos

theorem expanderN_ge_base (t : Nat) : 1000 ≤ expanderN t := by
  induction t with
  | zero => unfold expanderN expanderD; decide
  | succ t ih =>
    unfold expanderN
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ expanderD_sq_pos)

/-- **Explicit Infinite Constant-Degree Expander Family `expanderG t`:**
    `G_0 = rotSq baseB`, `G_{t+1} = rotZigZag (rotSq (expanderG t)) baseH4`.
    Fixed degree `expanderD = 37⁴ = 1,874,161` independent of `t`; unbounded vertex count
    `N_t = 37^{6 + 8t}`. -/
def expanderG : (t : Nat) → RotGraph (expanderN t) expanderD
  | 0 => rotSq (by omega) baseB
  | t + 1 => rotZigZag expanderD_sq_pos (by omega) (rotSq expanderD_pos (expanderG t)) baseH4

/-- **Uniform Spectral Expansion Theorem:** `SpectralBound (expanderG t) 3 5` for EVERY `t : Nat`! -/
theorem expanderG_spectralBound (t : Nat) : SpectralBound (expanderG t) 3 5 := by
  induction t with
  | zero =>
    have hsq := spectralBound_sq (by omega) baseB_spectral
    exact spectralBound_mono hsq (by omega) (by omega)
  | succ t ih =>
    have hsq := spectralBound_sq expanderD_pos ih
    exact spectralBound_zigzag expanderD_sq_pos (by omega) (by omega) (by omega)
      hsq baseH4_spectral (by omega)

/-- Uniform constant vertex edge-incidence bound: every vertex of `edgesOfRot (expanderG t)` is
    incident to at most `3,748,322` (`2 * expanderD`) edges (independent of `t`), and
    `2 * edges.length = 3,748,322 * N_t`. -/
theorem expanderG_bounded_degree (t : Nat) :
    (edgesOfRot (expanderG t)).length = expanderN t * 1874161 ∧
    2 * (edgesOfRot (expanderG t)).length = 3748322 * expanderN t ∧
    ∀ v : Fin (expanderN t),
      ((edgesOfRot (expanderG t)).filter fun uv => decide (uv.1 = v ∨ uv.2 = v)).length ≤ 3748322 := by
  have hlen := edgesOfRot_length (expanderG t)
  have hDval : expanderD = 1874161 := rfl
  refine ⟨by rw [hlen, hDval], by rw [hlen, hDval]; omega, fun v => ?_⟩
  have hdeg := edgesOfRot_degree_le expanderD_pos (expanderG t) v
  exact Nat.le_trans hdeg (by change 2 * expanderD ≤ 3748322; rw [hDval]; exact Nat.le_refl _)

/-- **Linear Edge-Expansion on Balanced Cuts (`Ω(N_t)`):**
    For EVERY `t : Nat`:
    1. Every bisection (`vertexCount f = N_t / 2`) crosses at least `370,000 * N_t` edges.
    2. Every `[N_t/16, 15 N_t/16]` cut crosses at least `87,850 * N_t` edges. -/
theorem expanderG_bisection_linear (t : Nat) (f : Fin (expanderN t) → Bool)
    (hbal : vertexCount f = expanderN t / 2) :
    370000 * expanderN t ≤ cutSize (edgesOfRot (expanderG t)) f := by
  have hch := cheeger_cutSize_ge (expanderN_pos t) expanderD_pos (expanderG t)
    (expanderG_spectralBound t) (by omega) f
  rw [hbal] at hch
  have hNbig : 1000 ≤ expanderN t := expanderN_ge_base t
  have h1 : expanderN t - 1 ≤ 2 * (expanderN t / 2) := by omega
  have h2 : expanderN t ≤ 2 * (expanderN t - expanderN t / 2) := by omega
  have hprod : (expanderN t - 1) * expanderN t ≤ 4 * ((expanderN t / 2) * (expanderN t - expanderN t / 2)) := by
    have hm := Nat.mul_le_mul h1 h2
    have h4 : (2 * (expanderN t / 2)) * (2 * (expanderN t - expanderN t / 2)) =
        4 * ((expanderN t / 2) * (expanderN t - expanderN t / 2)) := by
      rw [Nat.mul_assoc 2, Nat.mul_left_comm (expanderN t / 2) 2, ← Nat.mul_assoc 2 2]
    rw [h4] at hm; exact hm
  have hch' : 1874161 * (4 * ((expanderN t / 2) * (expanderN t - expanderN t / 2))) ≤
      5 * (expanderN t * cutSize (edgesOfRot (expanderG t)) f) := by
    have hL : 2 * (5 - 3) * expanderD * (expanderN t / 2) * (expanderN t - expanderN t / 2) =
        1874161 * (4 * ((expanderN t / 2) * (expanderN t - expanderN t / 2))) := by
      have hcoef : 2 * (5 - 3) * expanderD = 1874161 * 4 := rfl
      rw [hcoef, Nat.mul_assoc 1874161 4, Nat.mul_assoc 1874161, Nat.mul_assoc 4]
    have hR : 5 * expanderN t * cutSize (edgesOfRot (expanderG t)) f =
        5 * (expanderN t * cutSize (edgesOfRot (expanderG t)) f) := Nat.mul_assoc ..
    rw [hL, hR] at hch
    exact hch
  have h4le : 1874161 * ((expanderN t - 1) * expanderN t) ≤
      5 * (expanderN t * cutSize (edgesOfRot (expanderG t)) f) :=
    Nat.le_trans (Nat.mul_le_mul_left 1874161 hprod) hch'
  have h370 : expanderN t * (5 * (370000 * expanderN t)) ≤
      expanderN t * (5 * cutSize (edgesOfRot (expanderG t)) f) := by
    have hL : expanderN t * (5 * (370000 * expanderN t)) = 1850000 * (expanderN t * expanderN t) := by
      rw [Nat.mul_left_comm (expanderN t) 5, Nat.mul_left_comm (expanderN t) 370000,
          ← Nat.mul_assoc 5 370000, ← Nat.mul_assoc (5 * 370000)]
    have hR : expanderN t * (5 * cutSize (edgesOfRot (expanderG t)) f) =
        5 * (expanderN t * cutSize (edgesOfRot (expanderG t)) f) := by
      rw [Nat.mul_left_comm]
    have hgap : 1850000 * (expanderN t * expanderN t) ≤ 1874161 * ((expanderN t - 1) * expanderN t) := by
      have h9 : 1850000 * expanderN t ≤ 1874161 * (expanderN t - 1) := by omega
      have hm := Nat.mul_le_mul_right (expanderN t) h9
      rw [Nat.mul_assoc 1850000, Nat.mul_assoc 1874161] at hm
      exact hm
    rw [hL, hR]
    exact Nat.le_trans hgap h4le
  have hcancel1 := Nat.le_of_mul_le_mul_left h370 (expanderN_pos t)
  exact Nat.le_of_mul_le_mul_left hcancel1 (by omega)

theorem expanderG_balanced16_linear (t : Nat) (f : Fin (expanderN t) → Bool)
    (hlo : expanderN t ≤ 16 * vertexCount f) (hhi : 16 * vertexCount f ≤ 15 * expanderN t) :
    87850 * expanderN t ≤ cutSize (edgesOfRot (expanderG t)) f := by
  have hch := cheeger_cutSize_ge (expanderN_pos t) expanderD_pos (expanderG t)
    (expanderG_spectralBound t) (by omega) f
  let N := expanderN t
  let k := vertexCount f
  have hk_le : k ≤ N := by omega
  have hch' : 1874161 * (4 * (k * (N - k))) ≤ 5 * (N * cutSize (edgesOfRot (expanderG t)) f) := by
    have hL : 2 * (5 - 3) * expanderD * k * (N - k) = 1874161 * (4 * (k * (N - k))) := by
      have hcoef : 2 * (5 - 3) * expanderD = 1874161 * 4 := rfl
      rw [hcoef, Nat.mul_assoc 1874161 4, Nat.mul_assoc 1874161, Nat.mul_assoc 4]
    have hR : 5 * N * cutSize (edgesOfRot (expanderG t)) f =
        5 * (N * cutSize (edgesOfRot (expanderG t)) f) := Nat.mul_assoc ..
    rw [hL, hR] at hch
    exact hch
  have hquad : 15 * (N * N) ≤ 256 * (k * (N - k)) := by
    have h1 : (16 * k - N) * (15 * N - 16 * k) + 15 * (N * N) =
        (16 * k) * (16 * (N - k)) := by
      have ha : 16 * (N - k) = 16 * N - 16 * k := Nat.mul_sub_left_distrib 16 N k
      rw [ha]
      have hint : (((16 * k - N) * (15 * N - 16 * k) + 15 * (N * N) : Nat) : Int) =
          (((16 * k) * (16 * N - 16 * k) : Nat) : Int) := by
        have hc1 : ((16 * k - N : Nat) : Int) = 16 * (k : Int) - (N : Int) := by omega
        have hc2 : ((15 * N - 16 * k : Nat) : Int) = 15 * (N : Int) - 16 * (k : Int) := by omega
        have hc3 : ((16 * N - 16 * k : Nat) : Int) = 16 * (N : Int) - 16 * (k : Int) := by omega
        have hc15 : ((15 : Nat) : Int) = 15 := rfl
        have hc16 : ((16 : Nat) : Int) = 16 := rfl
        simp only [Int.natCast_add, Int.natCast_mul, hc15, hc16]
        rw [hc1, hc2, hc3]
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have hm1 : 16 * (k : Int) * (15 * (N : Int)) = 240 * ((k : Int) * (N : Int)) := by
          rw [Int.mul_assoc 16, Int.mul_left_comm (k : Int) 15, ← Int.mul_assoc 16 15, Int.mul_assoc]; omega
        have hm2 : 16 * (k : Int) * (16 * (N : Int)) = 256 * ((k : Int) * (N : Int)) := by
          rw [Int.mul_assoc 16, Int.mul_left_comm (k : Int) 16, ← Int.mul_assoc 16 16, Int.mul_assoc]; omega
        have hm3 : (N : Int) * (15 * (N : Int)) = 15 * ((N : Int) * (N : Int)) := by
          rw [Int.mul_left_comm]
        have hm4 : (N : Int) * (16 * (k : Int)) = 16 * ((k : Int) * (N : Int)) := by
          rw [Int.mul_left_comm, Int.mul_comm (N : Int) (k : Int)]
        rw [hm1, hm2, hm3, hm4]
        omega
      exact Int.ofNat.inj hint
    have h256 : (16 * k) * (16 * (N - k)) = 256 * (k * (N - k)) := by
      rw [Nat.mul_assoc 16, Nat.mul_left_comm k 16, ← Nat.mul_assoc 16 16]
    rw [h256] at h1
    omega
  -- `15 * 1,874,161 = 28,112,415 ≥ 320 * 87,850 = 28,112,000`!
  have h80 : N * (320 * (87850 * N)) ≤ N * (320 * cutSize (edgesOfRot (expanderG t)) f) := by
    have hL : N * (320 * (87850 * N)) = 28112000 * (N * N) := by
      rw [Nat.mul_left_comm N 320, Nat.mul_left_comm N 87850, ← Nat.mul_assoc 320 87850, ← Nat.mul_assoc (320 * 87850)]
    have hR : N * (320 * cutSize (edgesOfRot (expanderG t)) f) =
        64 * (5 * (N * cutSize (edgesOfRot (expanderG t)) f)) := by
      rw [Nat.mul_left_comm N 320, ← Nat.mul_assoc 64 5]
    have hstep : 28112000 * (N * N) ≤ 1874161 * (15 * (N * N)) := by
      rw [← Nat.mul_assoc 1874161 15]
      exact Nat.mul_le_mul_right (N * N) (by omega)
    have hstep2 : 1874161 * (15 * (N * N)) ≤ 1874161 * (256 * (k * (N - k))) :=
      Nat.mul_le_mul_left 1874161 hquad
    have hstep3 : 1874161 * (256 * (k * (N - k))) ≤ 64 * (5 * (N * cutSize (edgesOfRot (expanderG t)) f)) := by
      have h256 : 1874161 * (256 * (k * (N - k))) = 64 * (1874161 * (4 * (k * (N - k)))) := by
        rw [Nat.mul_left_comm 64 1874161, ← Nat.mul_assoc 64 4]
      rw [h256]
      exact Nat.mul_le_mul_left 64 hch'
    rw [hL, hR]
    exact Nat.le_trans hstep (Nat.le_trans hstep2 hstep3)
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h80 (expanderN_pos t)) (by omega)

/-- **Infinite Bounded-Degree Expander Reversal Defect Barrier (`DER-44989`):**
    Lifts `DER-44984`'s finite Petersen witness (`≥ 5`) to an explicit infinite family with fixed
    vertex incidence `≤ 3,748,322` (independent of `t`) and unbounded vertex count
    `N_t = 37^{6 + 8t}`: for EVERY `t : Nat`, EVERY single-port reversal walk from all-`false`
    vertices to all-`true` vertices on `graphAssembly (edgesOfRot (expanderG t))` suffers at least
    `370,000 * N_t` (`Ω(N_t)`) simultaneously violated reports. -/
theorem infinite_bounded_degree_expander_reversal_barrier (t : Nat)
    (path : List (GraphPort (expanderN t) (edgesOfRot (expanderG t)).length → Bool))
    (start finish : GraphPort (expanderN t) (edgesOfRot (expanderG t)).length → Bool)
    (hhead : path.head? = some start) (hlast : path.getLast? = some finish)
    (hsteps : ∀ i (hi : i + 1 < path.length),
      GraphSingleFlip (path.get ⟨i, by omega⟩) (path.get ⟨i + 1, hi⟩))
    (hstart : ∀ v : Fin (expanderN t), start (.vertex v) = false)
    (hfinish : ∀ v : Fin (expanderN t), finish (.vertex v) = true) :
    ∃ s ∈ path, 370000 * expanderN t ≤ totalDefect s (graphAssembly (edgesOfRot (expanderG t))) :=
  graph_expander_reversal_barrier (edgesOfRot (expanderG t))
    (expanderN t / 2) (370000 * expanderN t) (Nat.div_le_self _ _)
    (expanderG_bisection_linear t) path start finish hhead hlast hsteps hstart hfinish

/-- **Infinite Constant-Degree Expander `ContractionDeriv` Lower Bound (`DER-44989` × `DER-44988`):**
    For EVERY `t : Nat`, EVERY complete read-once `ContractionDeriv` absorbing all reports of
    `graphAssemblyNat (edgesOfRot (expanderG t))` requires:
    - `peakArity ≥ expanderN t / 43` (`Ω(N_t)`), AND
    - `totalEntries ≥ 2 ^ (expanderN t / 43)` (`2 ^ Ω(N_t)`),
    contrasting with `chain_countDeriv_bounded_arity` (`peakArity ≤ 9`, `DER-44988`). -/
theorem expander_contraction_lower_bound (t : Nat)
    {Lall : List (Fin (graphAssemblyNat (edgesOfRot (expanderG t))).length)}
    {Pall : List Nat}
    (d : ContractionDeriv (graphAssemblyNat (edgesOfRot (expanderG t))) Lall Pall)
    (hcomp : ∀ i, i ∈ Lall) :
    expanderN t / 43 ≤ d.toCountDeriv.peakArity ∧
    2 ^ (expanderN t / 43) ≤ d.toCountDeriv.totalEntries := by
  let edges := edgesOfRot (expanderG t)
  obtain ⟨hlen, hdeg_eq, hdeg_le⟩ := expanderG_bounded_degree t
  have hEpos : 1 ≤ edges.length := by
    have hpos := expanderN_pos t
    change 1 ≤ (edgesOfRot (expanderG t)).length
    rw [hlen]; omega
  have hrs_ge2 : 2 ≤ (graphAssemblyNat edges).length := by
    rw [graphAssemblyNat_length]; omega
  have hmin_ge : expanderN t / 43 ≤
      min (edges.length / 12) (min (expanderN t / 16) ((87850 * expanderN t) / 3748322)) := by
    have h1 : expanderN t / 43 ≤ edges.length / 12 := by
      change expanderN t / 43 ≤ (edgesOfRot (expanderG t)).length / 12
      rw [hlen]; omega
    have h2 : expanderN t / 43 ≤ expanderN t / 16 := by omega
    have h3 : expanderN t / 43 ≤ (87850 * expanderN t) / 3748322 := by
      have hm : 3748322 * (expanderN t / 43) ≤ 87850 * expanderN t := by omega
      have hd := Nat.div_le_div_right (c := 3748322) hm
      rw [Nat.mul_div_right _ (by omega)] at hd
      exact hd
    exact Nat.le_min.mpr ⟨h1, Nat.le_min.mpr ⟨h2, h3⟩⟩
  have hres := contraction_lower_bound_of_balanced_boundary hrs_ge2
    (min (edges.length / 12) (min (expanderN t / 16) ((87850 * expanderN t) / 3748322)))
    (fun L hLnd hlo hhi =>
      graphAssembly_balanced_boundary_from_cut edges (by omega) hEpos hdeg_le hdeg_eq
        (expanderG_balanced16_linear t) L hLnd hlo hhi)
    d hcomp
  exact ⟨Nat.le_trans hmin_ge hres.1,
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hmin_ge) hres.2⟩

end OmegaCodex.Computation.ExplicitExpanderFamily


import Gln.Reciprocity.FontaineMazur.FineMarks.Descent.ManySmallMarks

noncomputable section

open Set Function CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal

namespace FontaineMazurTheory.Fine.Descent

variable {P : Points} {Θ S : Type} [AddCommGroup Θ] [Finite Θ] [Finite S] [Nonempty S] {β : P.Pairing} [β.IsLocal]

section

variable {H : Type} [AddCommGroup H] [Finite H] {ι : H →+ Θ} {Y Y' : Box P Θ} {T : ℕ}

theorem tame_of_excess (inj : Injective ι) (reads : Y.Reads (range ι) T (tiny T)) {α : Type} {Z : Θ → α}
    (fibres : ∀ x y, Z x = Z y ↔ x - y ∈ range ι) (excess : β.pair (P.info Z) (Y.pt id) ≤ tiny T) :
    Y.Tame β ι T := by
  refine ⟨reads, le_trans ?_ excess⟩
  have sec (x : Θ) : Z (invFun Z (Z x)) = Z x := invFun_eq ⟨x, rfl⟩
  choose r hr using fun x => (fibres _ _).1 (sec x).symm
  have same (x : Θ) (f : H) : Z (invFun Z (Z x) + ι f) = Z x := ((fibres _ _).2 ⟨f, by simp⟩).trans (sec x)
  have back (x : Θ) (f : H) : r (invFun Z (Z x) + ι f) = f := inj (by simp [hr, same])
  obtain ⟨e, he⟩ : ∃ e : H × Θ ≃ Θ × H, ∀ x, e x = (invFun Z (Z x.2) + ι x.1, r x.2) :=
    ⟨⟨fun x => (invFun Z (Z x.2) + ι x.1, r x.2), fun x => (r x.1, invFun Z (Z x.1) + ι x.2),
      fun x => by simp only [back, same]; simp [hr], fun x => by simp only [back, same]; simp [hr]⟩, fun _ => rfl⟩
  have uniform : IsUniform Z := isUniform_of_translate fun x y => ⟨y - x, fun z h => (fibres _ _).2 (by
    convert (fibres _ _).1 h using 1; abel)⟩
  have test : P.relabel e (P.info Prod.snd) = P.sum (P.info Z) (P.info fun f : H => f) := by
    rw [← P.info_prodMap uniform isUniform_id]
    refine P.relabel_info_eq e fun x y => ?_
    simp only [he, same, Prod.mk.injEq]
    exact ⟨fun h => by simp [h], fun h => by simpa [hr, h.1] using congrArg ι h.2⟩
  have := coneAdd_smul_neg_pair β 1 (P.info Prod.snd) (Y.pt (displace ι id))
  rw [one_smul, Box.mass_displace_id, NNReal.coe_one, one_mul] at this
  rw [Box.excess, ← P.noise_infoSubWhole_snd, Points.noise, this, sub_add_cancel, ← β.pair_relabel e, test,
    Y.relabel_eq (ξ := displace id ι) e (by intro x; simp [he, hr]; abel)]
  exact reads.pair_top_le invariant_id _ _ _

theorem disagreement_sq_le_highest_level (large : 100 ≤ T) (card : Real.log (Nat.card H) ≤ T ^ 2)
    (seed : Real.log (Nat.card S) ≤ T ^ 2) (h : Y.Tame β ι T) (h' : Y'.Tame β ι T) (d d' : S → Θ) :
    β.dis (Y.pt (displace ι d)) (Y'.pt (displace ι d')) ^ 2 ≤
      β.dis (Y.pt (displace id d)) (Y'.pt (displace id d')) ^ 2 + 1 / T :=
  disagreement_sq_le_add_one_div large card seed h h' (.inl invariant_id) (.inl invariant_id) invariant_id d d'

end

theorem le_of_many {g T j u y a b c : ℝ} (large : 100 ≤ g) (cube : g ^ 3 ≤ T) (many : T ≤ 6 * (j * g))
    (h1 : j * (u - y - 1 / T) ≤ a) (h2 : a ≤ b + 1 / T) (h3 : b ≤ c + 1 / T) (flat : c ≤ T / g ^ 3) :
    u ≤ y + 1 / g := by
  have pos : 0 < g := by linarith
  have big : 2 * g ≤ T := le_trans (by rw [pow_succ]; gcongr; nlinarith) cube
  have hj : 0 < j := by nlinarith
  have a1 : 1 / T ≤ 1 / (2 * g) := by gcongr
  have a2 : 1 / (2 * g) ≤ T / g ^ 3 :=
    (div_le_one_of_le₀ (by linarith) (by positivity)).trans ((one_le_div (by positivity)).2 cube)
  have a3 : 3 * (T / g ^ 3) ≤ j * (1 / (2 * g)) := by field_simp; nlinarith [mul_pos hj pos]
  have : u - y - 1 / T ≤ 1 / (2 * g) := le_of_mul_le_mul_left (by linarith) hj
  have e : 1 / g = 2 * (1 / (2 * g)) := by field_simp
  linarith

theorem descent {H : ℕ → Type} [∀ k, AddCommGroup (H k)] [∀ k, Finite (H k)] (Y Y' : ℕ → Box P Θ)
    (ι : ∀ k, H k →+ Θ) {π : Θ →+ Θ} {Z : ℕ → Set Θ} (balls : Balls π Z) (g : ℕ → ℕ) {K L : ℕ}
    (large : 100 ≤ g 0) (grow : ∀ k < K, g k ^ 3 ≤ g (k + 1)) (room : ∀ k < K, g (k + 1) ≤ L)
    (top : Surjective (ι K)) (nested : ∀ k < K, range (ι k) ⊆ range (ι (k + 1)))
    (stable : ∀ k < K, MapsTo π (range (ι k)) (range (ι k)))
    (card : ∀ k < K, Real.log (Nat.card (H k)) ≤ g (k + 1) ^ 2)
    (first : ∀ k < K, Stage β P.innerPairing (Y k) (Y (k + 1)) (ι k) π (Z (L - 2 * g k)) (g k) (g (k + 1)))
    (second : ∀ k < K, Stage β β (Y' k) (Y' (k + 1)) (ι k) π (Z (L - 2 * g k)) (g k) (g (k + 1)))
    (flat : ∀ k < K, β.dis ((Y (k + 1)).pt (ι (k + 1))) ((Y' (k + 1)).pt (ι (k + 1))) ^ 2 ≤ g (k + 1) / g k ^ 3)
    (seed : Real.log (Nat.card S) ≤ g 0 ^ 2) (d : S → Θ) (bounded : ∀ z, d z ∈ π^[L - g 0] '' Z (2 * g 0)) :
    β.dis ((Y 0).pt (displace (ι 0) d)) ((Y' 0).pt (displace (ι 0) d)) ^ 2 ≤
      β.dis ((Y 0).pt (ι 0)) ((Y' 0).pt (ι 0)) ^ 2 + 1 / g 0 := by
  induction K generalizing H S Y Y' g with
  | zero =>
    rw [Box.disagreement_displace_of_invariant (invariant_range (ι 0)) fun z => top (d z)]
    exact le_add_of_nonneg_right (by positivity)
  | succ K ih =>
    have z := K.succ_pos
    have cube : g 0 ^ 3 ≤ g 1 := grow 0 z
    have big : 100 * g 0 ≤ g 1 := le_trans (by rw [pow_succ]; gcongr; nlinarith) cube
    choose σ mem eq using bounded
    obtain rfl : π^[L - g 0] ∘ σ = d := funext eq
    obtain ⟨j, fits, many⟩ : ∃ j, 4 * (j * g 0) + g 0 ≤ g 1 ∧ g 1 ≤ 6 * (j * g 0) := by
      have h1 := Nat.div_mul_le_self (g 1 / 5) (g 0)
      have h2 := Nat.lt_div_mul_add (a := g 1 / 5) (b := g 0) (by omega)
      exact ⟨g 1 / 5 / g 0, by omega, by omega⟩
    obtain ⟨S', _, _, σ', mem', seed', h1⟩ := exists_large (T := g 1) balls (by omega) (by omega) (room 0 z)
      (stable 0 z) (card 0 z) (first 0 z) (second 0 z) seed mem j fits
    replace seed' : Real.log (Nat.card S') ≤ g 1 ^ 2 := seed'.trans (by rw [sq]; gcongr; omega)
    have level {Y : ℕ → Box P Θ} {γ} (h : ∀ k < K + 1,
        Stage β γ (Y k) (Y (k + 1)) (ι k) π (Z (L - 2 * g k)) (g k) (g (k + 1))) : IsLevel (Y 1) (g 1) (ι 1) := by
      obtain rfl | pos := K.eq_zero_or_pos
      · exact .inl ((invariant_range _).mono fun x _ => top x)
      · exact .inr ⟨g 2, (Nat.le_self_pow (by norm_num) _).trans (grow 1 (by omega)), _, card 1 (by omega),
          (h 1 (by omega)).reads, invariant_range _⟩
    have h2 := disagreement_sq_le_add_one_div (T := g 1) (by omega) (card 0 z) seed' (first 0 z).large (second 0 z).large
      (level first) (level second) ((invariant_range _).mono (nested 0 z)) (π^[L - g 1] ∘ σ') (π^[L - g 1] ∘ σ')
    have h3 := ih (fun k => Y (k + 1)) (fun k => Y' (k + 1)) (fun k => ι (k + 1)) (fun k => g (k + 1))
      (by simp only [zero_add]; omega) (fun k h => grow _ (by omega)) (fun k h => room _ (by omega)) top
      (fun k h => nested _ (by omega)) (fun k h => stable _ (by omega)) (fun k h => card _ (by omega))
      (fun k h => first _ (by omega)) (fun k h => second _ (by omega)) (fun k h => flat _ (by omega)) seed'
      (π^[L - g 1] ∘ σ') fun z => ⟨σ' z, balls.mono (by simp only [zero_add]; omega) (mem' z), rfl⟩
    exact le_of_many (g := g 0) (T := g 1) (j := j) (mod_cast large) (mod_cast cube) (mod_cast many) h1 h2 h3 (flat 0 z)

end FontaineMazurTheory.Fine.Descent

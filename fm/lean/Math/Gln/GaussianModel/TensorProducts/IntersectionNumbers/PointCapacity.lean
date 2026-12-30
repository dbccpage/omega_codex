import Gln.GaussianModel.TensorProducts.IntersectionNumbers.OnePosition
import Gln.GaussianModel.TensorProducts.Cycles.Defs

noncomputable section
namespace GaussianTensorProducts.Number
open Grand Grand.Limit Real Theory Finset Filter Asymptotics

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R α β Q : ι → ℝ} {𝒯 : Theory R P} {ρ : ℝ} {X X' : ι → Loc P} {ζ ζ' y y' : ι → Cls P}
  {S : ι → Finset ℕ} {A : Set ℕ}

structure Slight (ρ α : ℝ) (S : Finset ℕ) (Q ε : ℝ) (W : P → ℝ) : Prop where
  norm : DominatedSizeLE W Q
  size : SizeLE W ε
  le (p) : |W p| ≤ Q * zs S p
  fits : ∀ p ∈ near ρ α, |W p| ≤ Q * (strip ρ α p / 2)

theorem isBigO_of_negligible {f : ι → ℂ} (h : Negligible R f) : f =O[⊤] fun _ => (1 : ℝ) := isBigO_top.2 (by simpa using h.exists_le)

theorem negligible_sub_of_evals {B B' W : ι → P → ℝ} (h : Evals R 𝒯.good B X W y) (k : Evals R 𝒯.good B' X W y') (o : Over R 𝒯.good B) (o' : Over R 𝒯.good B') :
    IsNegligibleClass R fun i => y i - y' i :=
  ((h.mono (B' := fun i p => |B i p| + |B' i p|) (.of_le (by simp))).unique (k.mono (.of_le (by simp)))).negligible_of_error_of_over
    (NegligibleOn.add (NegligibleOn.of_le o (by simp)) (NegligibleOn.of_le o' (by simp)))

theorem eventually_slight (x : Placed 𝒯 ρ α X) (x' : Placed 𝒯 ρ β X') (s : Primes 𝒯 A S) (b : Bounded R Q) (z : Bdd R ζ) (z' : Bdd R ζ') :
    ∀ᶠ ω in wide R, ∀ {W W' B B' y y'}, (∀ i, Slight ρ (α i) (S i) (Q i) (Q i / ω i) (W i)) → (∀ i, Slight ρ (β i) (S i) (Q i) (Q i / ω i) (W' i)) →
      Evals R 𝒯.good B X W y → Evals R 𝒯.good B' X' W' y' → Over R 𝒯.good B → Over R 𝒯.good B' →
      (fun i => deg (star (ζ i + y i) * (ζ' i + y' i)) - deg (star (ζ i) * ζ' i)) =O[⊤] fun _ => (1 : ℝ) := by
  let κ := Σ (i : ι) (ε : ℝ), {W : P → ℝ // Slight ρ (α i) (S i) (Q i) ε W} × {W : P → ℝ // Slight ρ (β i) (S i) (Q i) ε W}
  let e : κ → ι := Sigma.fst
  have all {α X} (x : Placed 𝒯 ρ α X) (W : κ → P → ℝ) (h : ∀ k, Slight ρ (α (e k)) (S (e k)) (Q (e k)) k.2.1 (W k)) :=
    have m : Normed (fun k => R (e k)) W := ⟨_, b.comp e, (h · |>.norm)⟩
    (x.comp e).supportedTest.exists_evals ⟨(m.actual _).good, _, b.comp e, fun k p _ => (h k).fits p⟩ m .refl (.of_le_mul (b.comp e) (h · |>.le))
  obtain ⟨u, h⟩ := all x (·.2.2.1) (·.2.2.1.2)
  obtain ⟨u', h'⟩ := all x' (·.2.2.2) (·.2.2.2.2)
  have o := NegligibleOn.comp s.isOver e
  obtain ⟨C, δ, c, d, l⟩ := h.conj.deg_le o ((z'.comp e).add h'.bdd) (·.2.2.1.2.size.nonneg) fun k p _ => k.2.2.1.2.size.abs_le p
  obtain ⟨C', δ', c', d', l'⟩ := h'.deg_le o (z.comp e).star (·.2.2.1.2.size.nonneg) fun k p _ => k.2.2.2.2.size.abs_le p
  obtain ⟨K, k, one, le⟩ := (c.add c').exists_uniform e
  obtain ⟨M, m⟩ := (d.add d').exists_le
  filter_upwards [wide_ge (k.mul b).big] with ω big W W' B B' y y' w w' v v' ov ov'
  let j (i) : κ := ⟨i, _, ⟨_, w i⟩, _, w' i⟩
  have a := (((negligible_sub_of_evals v (h.comp j) ov s.isOver).star.mul (z'.add v'.bdd)).add
    ((negligible_sub_of_evals v' (h'.comp j) ov' s.isOver).mul (z.add (h.comp j).bdd).star)).deg
  have : (fun i => deg (star (u (j i)) * (ζ' i + u' (j i))) + deg (u' (j i) * star (ζ i))) =O[⊤] fun _ => (1 : ℝ) := isBigO_top.2 ⟨1 + M, fun i => by
    have : K i * (Q i / ω i) ≤ 1 := by rw [← mul_div_assoc]; exact div_le_one_of_le₀ ((le_big _).trans (big i)) ((big_pos _).le.trans (big i))
    refine (norm_add_le_of_le (l (j i)) (l' (j i))).trans ?_
    have x := mul_le_mul_of_nonneg_right (le_of_abs_le (le (j i))) (w i).size.nonneg
    rw [norm_one]; linarith [le_of_abs_le (m (j i))]⟩
  exact ((isBigO_of_negligible a).add this).congr_left fun i => by simp only [← map_add, ← map_sub, star_add, star_sub]; congr 1; ring

end GaussianTensorProducts.Number

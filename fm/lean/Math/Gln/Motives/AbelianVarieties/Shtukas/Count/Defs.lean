import Gln.Motives.AbelianVarieties.Shtukas.Fibre.Defs
import Gln.Motives.AbelianVarieties.Flags
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Count
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter

abbrev Rule (N S : System) (α : Type) := ∀ Ω : Type, (α → N.Flag Ω) → S.Flag Ω

variable {N S : System} {α : Type} [Fintype α]

structure IsMean (μ : α → ℝ) (Ψ : Rule N S α) : Prop where
  nonneg (a) : 0 ≤ μ a
  total : ∑ a, μ a = 1
  mono {Ω} [Finite Ω] [Nonempty Ω] {C C' : α → N.Flag Ω} : (∀ a, C a ≤ C' a) → Ψ Ω C ≤ Ψ Ω C'
  move {Ω Ω'} [Finite Ω] [Nonempty Ω] (e : Ω ≃ Ω') (C : α → N.Flag Ω) :
    Ψ Ω' (fun a => N.move e (C a)) = S.move e (Ψ Ω C)
  zero (Ω) [Finite Ω] [Nonempty Ω] : Ψ Ω (fun _ => 0) = 0
  len_eq {Ω} [Finite Ω] [Nonempty Ω] (C : α → N.Flag Ω) : GaussianFoundations.Flag.mean (Ψ Ω C) = ∑ a, μ a * GaussianFoundations.Flag.mean (C a)
  shift_eq {Ω} [Finite Ω] [Nonempty Ω] (C : α → N.Flag Ω) (c : α → ℝ) :
    Ψ Ω (fun a => GaussianFoundations.Flag.shift (C a) (c a)) = GaussianFoundations.Flag.shift (Ψ Ω C) (∑ a, μ a * c a)
  oplus {Ω Ω'} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (C : α → N.Flag Ω) (C' : α → N.Flag Ω') :
    Ψ (Ω × Ω') (fun a => N.oplus (C a) (C' a)) = S.oplus (Ψ Ω C) (Ψ Ω' C')
  le_pair {Ω ι} [Finite Ω] [Nonempty Ω] [Finite ι] {q : ι → Setoid Ω} (C : α → N.Flag Ω) (c) : IsChart q →
    ∑ a, μ a * GaussianFoundations.Flag.pair (C a) (N.chart q c) ≤ GaussianFoundations.Flag.pair (Ψ Ω C) (S.chart q c)

structure IsFlow (μ : α → ℝ) (Λ : ℝ → Rule N S α) : Prop where
  mean {s} : 0 < s → IsMean μ (Λ s)
  dil_eq {Ω} [Finite Ω] [Nonempty Ω] {s w : ℝ} (C : α → N.Flag Ω) : 0 < s → 0 < w →
    Λ s Ω (fun a => ((w : ℝ) • C a)) = ((w : ℝ) • Λ (w * s) Ω C)

variable {R X ι : Type} [CommRing R] [Adic R] [AddCommGroup X] {n : ℕ}

def cell (e : X ≃+ (ι → Res R R n)) (t : ι → ℕ) : Setoid X := Setoid.ker fun x j => Res.val (e x j) / Adic.L R ^ t j

def mark (N : System) (e : X ≃+ (ι → Res R R n)) (t : ι → ℕ) : N.Flag X := (N.read (cell e t) + N.whole X (-1))

def CountTheorem : Prop :=
  ∀ (I : Index) (R : Type) [CommRing R] [Adic R] (ι : Type) [Fintype ι] (n b : I → ℕ) (ε d : ℝ) (q : ℕ),
    I.Modulus n → b ≤ n → 0 < ε → I.HasSize (fun i => (Adic.L R : ℝ) ^ b i) ε →
    ∃ (m : I → ℕ) (s : ∀ i, Fin (m i + 1) → ℝ), (∀ i j, 1 ≤ s i j) ∧
      ∀ (N S : I → System) (_ : ∀ i, (N i).Exact) (hS : ∀ i, (S i).Exact) (α : I → Type) [∀ i, Fintype (α i)]
        (μ : ∀ i, α i → ℝ) (Λ : ∀ i, ℝ → Rule (N i) (S i) (α i)) (X : I → Type) [∀ i, AddCommGroup (X i)]
        (e : ∀ i, α i → X i ≃+ (ι → Res R R (n i))) (t : ∀ i, α i → ι → ℕ),
        (∀ i, IsFlow (μ i) (Λ i)) → (∀ i a j, t i a j ≤ n i) →
        (∀ d' < d, ∀ᶠ i in I.𝒰, d' * I.U i ≤ (∑ a, μ i a * ∑ j, (t i a j : ℝ)) * Real.log (Adic.L R)) →
        ∃ Ξ : ℕ → ∀ i, Finset (X i), (∀ k i, (Ξ k i).Nonempty) ∧
          (∀ k < q, ∀ f : ∀ i, Res R R (n i) →+ X i, (∀ᶠ i in I.𝒰, f i (Submodule.Quotient.mk 1) ∈ Ξ k i) →
            (Fibre.self I S hS).Mor (fun i => (((k + 1) / (q + 2) : ℝ) • ((S i).β R (n i) (b i))))
              (fun i => bar fun j => Λ i (s i j) (X i) fun a => mark (N i) (e i a) (t i a)) f) ∧
          ∀ η > 0, ∀ᶠ i in I.𝒰, (∑ k ∈ Finset.range q, Real.log (Nat.card (X i) / (Ξ k i).card)) / (q + 2) ≤
            Real.log (Nat.card (X i)) - (d - 2 * Fintype.card ι * ε - η) * I.U i

end ShtukaTheory.Count

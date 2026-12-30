import Gln.GaussianModel.TensorProducts.IntersectionNumbers.Main
import Gln.GaussianModel.TensorProducts.Polarisation.QuadraticErrorBoundsCost.Defs

noncomputable section
namespace GaussianTensorProducts.WeilInequalityCycles
open Grand Grand.Limit Real Theory Finset Filter Number

variable {I P ι κ : Type} {n N : I → ℕ} [Fintype I] [DecidableEq I] [Setting I n P] {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ}
  {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {ρ v : ℝ} {q : ℕ} {R C : ι → ℝ} {𝒯 : Theory R P} {S : ι → Finset ℕ} {t : Bool → ι → ℝ}
  {φ : Bool → ι → ℝ → ℝ} {B : Bool → Slot n → ι → P → ℝ} {y : Bool → Slot n → ι → Cls P}

abbrev site (n : I → ℕ) (q : ℕ) (t : Bool → ι → ℝ) (i : ι) (a : Bool × Slot n) : ℝ := t a.1 i + a.2 * log q

def Rough (R : ι → ℝ) (a : ι → ℝ → ℝ) : Prop := ∃ K : ι → ℝ, Bounded R K ∧ ∀ i σ, |a i σ| ≤ 1 ∧ ∀ s, |a i s - a i σ| ≤ exp (K i) * |s - σ|

variable (F A ρ q C 𝒯 S t φ B y) in
structure Cycles : Prop where
  applies (σ) (j : Slot n) : letI α i := t σ i + j * log q; Applies 𝒯 F ρ α (fun i s => φ σ i (s - α i)) (B σ j) (fun i => strip ρ (α i)) (y σ j)
  band (σ) (j : Slot n) : Number.IsBand 𝒯 ρ (fun i => t σ i + j * log q) (B σ j)
  apart : ∀ᶠ ω in wide R, ∀ j k, NegligibleSize R fun i p => min (deep (S i) (ω i) (B true j i) p) (deep (S i) (ω i) (B false k i) p)
  square (σ i) : ‖deg (star (combine A q (y σ · i)) * combine A q (y σ · i))‖ ≤ C i
  sign : ∃ (L Q c : ι → ℝ) (x : Bool → Slot n → ι → Cls P), Bounded R Q ∧ (∀ i, 1 ≤ Q i) ∧ Bounded R c ∧ (∀ a i, exp (|site n q t i a| + 1) ≤ c i) ∧
    (∀ σ (j : Slot n), letI α i := t σ i + j * log q
      Applies 𝒯 F ρ α (fun i s => -2 * c i * (1 + exp (-s)) * φ σ i (s - α i)) (fun i => zs (S i)) (fun i => trunkStump q (c i)) (x σ j)) ∧
    ∀ᶠ ω in wide R, ∃ (st : ∀ i, Stumps P ρ (site n q t i) (L i) (S i) (Q i) (ω i)) (o e : Bool → Slot n → ι → Cls P),
      (∀ σ (j : Slot n), letI β i := t σ i + j * log q; letI Z := Applies 𝒯 F ρ β (fun i s => φ σ i (s - β i)) fun i => zs (S i)
        Normed R (fun i => whole (st i) q (c i) (σ, j)) ∧ Z (fun i => own (S i) (ω i) (strip ρ (β i))) (o σ j) ∧ Z (fun i => whole (st i) q (c i) (σ, j)) (e σ j)) ∧
      letI η σ i := combine A q fun j => y σ j i - o σ j i + e σ j i + x σ j i
      ∀ᶠ i in Polar.large R, ‖deg (star (η true i) * η false i)‖ ≤ C i + ‖deg (star (η true i) * η true i)‖ + ‖deg (star (η false i) * η false i)‖

theorem Cycles.total_le [Nonempty I] (h : Cycles F A ρ q C 𝒯 S t φ B y) (f : Forms N 𝒯 F A ρ v) (s : Primes 𝒯 {q | ∀ k, ¬q ∣ N k} S) (pr : q.Prime)
    (ram : ∀ a, ‖eigen A q a‖ = 1) (mem : ∀ i, q ∈ S i) (bt : ∀ σ, Bounded R fun i => exp |t σ i|) (ar : ∀ σ i, Around (ρ / 2) 0 (φ σ i))
    (far : ∀ i, t false i + count (∀ k, Fin (n k)) * log q + 1 < t true i) (g : κ → ι) (lip : ∀ σ, Lip (fun k => R (g k)) fun k => φ σ (g k)) :
    ∃ M, ∀ᶠ k in Polar.large fun k => R (g k), |v| * ‖total A q (S (g k)) (t true (g k)) (t false (g k)) (φ true (g k)) (φ false (g k))‖ ≤ 3 * C (g k) + M := by
  have d : Sides F ρ q (𝒯.comp g) (fun σ k => t σ (g k)) (fun σ k => φ σ (g k)) (fun σ j k => B σ j (g k)) fun σ j k => y σ j (g k) :=
    ⟨fun σ => (bt σ).comp g, fun σ _ => ar σ _, lip, fun σ j => (h.applies σ j).comp g⟩
  have s' := s.comp g fun _ => subset_rfl
  obtain ⟨ω₀, b₀, two, apart⟩ := (wide_bounded.and ((wide_ge (.const 2)).and h.apart)).exists
  obtain ⟨M₀, m₀⟩ := (d.cross (f.comp g) s' (fun _ => far _) (b₀.comp g) (fun _ => two _) (fun σ j => (h.band σ j).comp g) fun j k => (apart j k).comp g).exists_le
  obtain ⟨L, Q, c, x, bQ, one, bc, le, hx, ev⟩ := h.sign
  have := d.stumps (L := fun k => L (g k)) (x := fun σ j k => x σ j (g k)) (α := fun k => site n q t (g k)) (f.comp g) s' pr ram (fun _ => mem _) (bQ.comp g)
    (fun _ => one _) (bc.comp g) Prod.mk (fun _ _ _ => rfl) (fun _ _ _ => le _ _) fun σ j => (hx σ j).comp g
  obtain ⟨ω, ⟨st, o, e, k, sign⟩, near⟩ := (ev.and ((tendsto_wide g).eventually this)).exists
  choose M m using near (fun k => st (g k)) (fun σ j k => o σ j (g k)) (fun σ j k => e σ j (g k)) fun σ j => ⟨(k σ j).1.comp g, (k σ j).2.1.comp g, (k σ j).2.2.comp g⟩
  refine ⟨M₀ + M true false + M true true + M false false, ?_⟩
  have tg : Tendsto g (Polar.large fun k => R (g k)) (Polar.large R) := tendsto_comap_iff.2 tendsto_comap
  filter_upwards [tg.eventually sign] with k sign
  have a := (abs_le.1 ((abs_norm_sub_norm_le _ _).trans (m₀ k))).1
  have b (σ τ) := abs_le.1 ((abs_norm_sub_norm_le _ _).trans (m σ τ k))
  simp only [norm_mul, Complex.norm_real, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_eq_abs] at a
  linarith [(b true false).1, (b true true).2, (b false false).2, h.square true (g k), h.square false (g k)]

end GaussianTensorProducts.WeilInequalityCycles

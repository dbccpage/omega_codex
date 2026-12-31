import Gln.GaussianModel.RankTwo.Automorphic.AnalyticStatements.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Counting
import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.BoundedGenerators
import Gln.GaussianModel.Foundations.Hecke.LFunctions.Primitive

noncomputable section
namespace Automorphic.Fourth
open NumberField Finset ComplexConjugate Module
open Complex (I)
open Real (exp log)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (a : Ideal (𝓞 F) → ℂ) (𝔞 : Ideal (𝓞 F)) (g : ℝ → ℂ) {𝔠 𝔮 : Ideal (𝓞 F)} {χ : 𝓞 F → ℂ}

def mass (x : ℝ) : ℝ := ∑ 𝔫 ∈ ideals F (exp x), ‖a 𝔫‖ ^ 2 / 𝔫.absNorm

def hsum (ψ : Hecke F) (G : ℝ → ℂ) : ℂ := ∑' 𝔫, a 𝔫 * ψ.χ 𝔫 * G (log 𝔫.absNorm)

theorem exists_ideals {G : ℝ → ℂ} (h : HasCompactSupport G) : ∃ X, ∀ 𝔫 ≠ ⊥, G (log (Ideal.absNorm 𝔫)) ≠ 0 → 𝔫 ∈ ideals F X :=
  have ⟨x, le⟩ := h.isCompact.bddAbove
  ⟨exp x, fun _ n z => mem_ideals.2 ⟨n, Real.le_exp_of_log_le (le (subset_tsupport _ z))⟩⟩

def cond (ψ : Hecke F) : ℝ := ψ.𝔪.absNorm * archSize ψ 0

structure Weight : Prop where
  continuous : Continuous g
  compact : HasCompactSupport g
  one : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = 1
  polar : ∀ ε > (0 : ℝ), ε ≤ 1 / 4 → ∃ C, ∀ ψ : Hecke F, ψ.Primitive → ∃ (P : ℂ) (P' : ℂ × ℂ), ‖P‖ ≤ C * cond ψ ^ ε ∧ ‖P'‖ ≤ C * cond ψ ^ (3 / 4 + ε) ∧
    (P ≠ 0 → ψ.fin ^ 3 = ψ.fin) ∧ ∀ y : ℝ, ‖hsum a ψ (fun x => g (x - y)) -
      Complex.exp ((drift ψ * y : ℝ) * I) * (P * exp y + (P'.1 + P'.2 * y) * exp (y / 2))‖ ≤ C * cond ψ ^ (3 / 2 + ε) * exp (ε * y)
  second : ∀ ε > (0 : ℝ), ∃ (C : ℝ) (N : ℕ), ∀ ψ : Hecke F, ψ.Primitive → drift ψ = 0 → ∀ Z ≥ (ψ.𝔪.absNorm : ℝ) ^ (3 / 2 + ε),
    ∀ (K : Finset ℕ) (ℓ : ℝ), ∑ k ∈ K, ‖hsum a ψ fun x => g (x + ℓ - k)‖ ^ 2 * exp (ℓ - k) ≤ C * archSize ψ 0 ^ N *
      (1 + ∫ t : ℝ, ‖∑ 𝔫 ∈ ideals F Z, a 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + t * I)‖ ^ 2 / (1 + t ^ 2))

def Removable : Prop := ∃ ρ : Ideal (𝓞 F) → ℝ, (∀ 𝔫 ≠ ⊥, 0 < ρ 𝔫) ∧ (∃ σ < (2 : ℝ), Summable fun 𝔫 => ρ 𝔫 ^ 2 / (𝔫.absNorm : ℝ) ^ σ) ∧
  ∀ 𝔡 ≠ ⊥, ∀ 𝔨 ≠ ⊥, ∀ ψ G, HasCompactSupport G → ∃ ℓ ≥ 0,
    ‖hsum (fun 𝔫 => if IsCoprime 𝔫 𝔨 then a (𝔡 * 𝔫) else 0) ψ G‖ ≤ ρ 𝔡 * ρ 𝔨 * ‖hsum a ψ fun x => G (x + ℓ)‖

def totient (𝔠 : Ideal (𝓞 F)) : ℕ := Nat.card (𝓞 F ⧸ 𝔠)ˣ

theorem exists_mulChar (ψ : Hecke F) : ∃ η : MulChar (𝓞 F ⧸ ψ.𝔪) ℂ, η ∘ Ideal.Quotient.mk ψ.𝔪 = ψ.fin := by
  refine ⟨⟨⟨⟨Quotient.lift ψ.fin fun _ _ h => ψ.fin_congr ((Submodule.quotientRel_def _).1 h), ψ.fin_one⟩, ?_⟩, ?_⟩, rfl⟩
  · rintro ⟨x⟩ ⟨y⟩; exact ψ.fin_mul x y
  · rintro ⟨x⟩ n
    refine ψ.fin_eq_zero fun c => n ?_
    obtain ⟨y, h⟩ := GaussianFoundations.Statement.Hecke.coprime_span.1 c
    exact .of_mul_eq_one (Ideal.Quotient.mk _ y) (Ideal.Quotient.eq.2 h)

theorem finite_chars (𝔠) : {χ | ∃ ψ : Hecke F, ψ.Primitive ∧ ψ.𝔪 = 𝔠 ∧ ψ.fin = χ}.Finite := by
  by_cases h : 𝔠 = ⊥
  · simp [h, GaussianFoundations.Statement.Hecke.ne_bot]
  have := Ideal.finiteQuotientOfFreeOfNeBot 𝔠 h
  refine (Set.finite_range fun η : MulChar (𝓞 F ⧸ 𝔠) ℂ => η ∘ Ideal.Quotient.mk 𝔠).subset ?_
  rintro _ ⟨ψ, -, rfl, rfl⟩
  exact exists_mulChar ψ

def chars (𝔠 : Ideal (𝓞 F)) : Finset (𝓞 F → ℂ) := (finite_chars 𝔠).toFinset

theorem mem_chars : χ ∈ chars 𝔠 ↔ ∃ ψ : Hecke F, ψ.Primitive ∧ ψ.𝔪 = 𝔠 ∧ ψ.fin = χ := Set.Finite.mem_toFinset _

variable (F) in
def Sieve : Prop := ∃ (C : ℝ) (N : ℕ), ∀ Q ≥ (1 : ℝ), ∀ ψ : Ideal (𝓞 F) → (𝓞 F → ℂ) → Hecke F,
  (∀ 𝔠, ∀ χ ∈ chars 𝔠, (ψ 𝔠 χ).Primitive ∧ (ψ 𝔠 χ).𝔪 = 𝔠 ∧ (ψ 𝔠 χ).fin = χ ∧ drift (ψ 𝔠 χ) = 0) → ∀ Z ≤ Q ^ 2, ∀ b : Ideal (𝓞 F) → ℂ,
    ∑ 𝔠 ∈ ideals F Q, 𝔠.absNorm / totient 𝔠 * ∑ χ ∈ chars 𝔠, ‖∑ 𝔫 ∈ ideals F Z, b 𝔫 * (ψ 𝔠 χ).χ 𝔫‖ ^ 2 / archSize (ψ 𝔠 χ) 0 ^ N ≤
      C * Q ^ 2 * ∑ 𝔫 ∈ ideals F Z, ‖b 𝔫‖ ^ 2

abbrev Point (F : Type) [Field F] := InfinitePlace F → ℂ

def pos (ν : 𝓞 F) : ℝ := log (Ideal.span {ν}).absNorm

def logs (y : ℝ) (ν : 𝓞 F) : Point F := fun v => Complex.log (v.embedding ν) - (y / finrank ℚ F : ℝ)

def plane (ξ z : Point F) : ℂ := Complex.exp ((∑ v, (ξ v * z v).re : ℝ) * I)

def size (ξ : Point F) : ℝ := ∏ v, (1 + ‖ξ v‖) ^ v.mult

def pitch (ξ : Point F) : ℝ := (∑ v, (ξ v).re) / finrank ℚ F

variable (F) in
def cone : ContDiffBump (0 : Point F) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

def spread (ν : 𝓞 F) : ℂ := if ν = 0 then 0 else dilate 𝔞 a (.span {ν}) * cone F (logs (pos ν) ν)

def packet (y : ℝ) (ξ : Point F) (ν : 𝓞 F) : ℂ := spread a 𝔞 ν * plane ξ (logs y ν) * g (pos ν - y) * exp (-y)

def pair (𝔮 : Ideal (𝓞 F)) (f f' : 𝓞 F → ℂ) : ℂ := ∑' (μ) (ν), if μ - ν ∈ 𝔮 then f μ * conj (f' ν) else 0

def triples (𝔮 : Ideal (𝓞 F)) := {x ∈ (divisors 𝔮 ×ˢ divisors 𝔮) ×ˢ divisors 𝔮 | x.1.1 * x.1.2 * x.2 = 𝔮}

theorem mem_triples (h : 𝔮 ≠ ⊥) {x} : x ∈ triples 𝔮 ↔ x.1.1 * x.1.2 * x.2 = 𝔮 := by
  simp only [triples, mem_filter, mem_product, mem_divisors h, and_iff_right_iff_imp]
  rintro rfl
  exact ⟨⟨(dvd_mul_right ..).mul_right _, (dvd_mul_left ..).mul_right _⟩, dvd_mul_left ..⟩

structure Resolution (A : ℕ) where
  w : Ideal (𝓞 F) × Ideal (𝓞 F) → ℝ
  nonneg (x) : 0 ≤ w x
  summable : Summable w
  θ : Ideal (𝓞 F) × Ideal (𝓞 F) → Ideal (𝓞 F) → (𝓞 F → ℂ) → 𝓞 F → ℂ
  eq : ∀ 𝔮 ≠ ⊥, ∀ μ ∈ 𝔞, ∀ ν ∈ 𝔞, μ ≠ 0 → ν ≠ 0 → (if μ - ν ∈ 𝔞 * 𝔮 then 1 else 0) = ∑ x ∈ triples 𝔮,
    (w x.1 * x.1.1.absNorm ^ 2 * x.1.2.absNorm / totient x.2 : ℝ) * ∑ χ ∈ chars x.2, θ x.1 x.2 χ μ * conj (θ x.1 x.2 χ ν)
  le (x) : x.1 ≠ ⊥ → x.2 ≠ ⊥ → ∀ 𝔠, ∀ χ ∈ chars 𝔠, ∀ ξ G, HasCompactSupport G →
    ∃ ψ : Hecke F, (ψ.Primitive ∧ ψ.𝔪 = 𝔠 ∧ ψ.fin = χ ∧ drift ψ = pitch ξ) ∧ ∃ ℓ ≥ log x.1.absNorm,
      ‖∑' ν, θ x 𝔠 χ ν * spread a 𝔞 ν * plane ξ (logs 0 ν) * G (pos ν)‖ * (1 + archSize ψ 0 / size ξ) ^ A ≤ ‖hsum a ψ fun x => G (x + ℓ)‖

def Long : Prop := ∃ C, ∀ m ≥ (0 : ℝ), ∀ K : Finset ℕ,
  ∑ k ∈ K, exp k * ∑ 𝔮 ∈ ideals F (exp m), 𝔮.absNorm * ‖pair (𝔞 * 𝔮) (packet a 𝔞 g k 0) (packet a 𝔞 g k 0)‖ ≤
    C * exp (2 * m) * (1 + mass a (1.505 * m))

def Kills (l : Fin 7 → ℝ) : Prop := ∀ y : ℝ, ∀ p ≤ 2, ∀ q ≤ p, ∑ i, l i * ((y + i) ^ q * exp (-(y + i) / 2) ^ (p : ℕ)) = 0

def Short : Prop := ∀ l, Kills l → ∀ c : ℝ, ∃ C, ∀ j ≥ (0 : ℝ), ∀ y ≥ 2.9 * j, ∃ B : Ideal (𝓞 F) → ℝ, 0 ≤ B ∧
  ∑ 𝔮 ∈ ideals F (exp (j + c)), B 𝔮 ≤ C * exp (-1.05 * j) ∧
    ∀ 𝔮 ∈ ideals F (exp (j + c)), ∀ R ≥ (1 : ℝ), ∀ ξ ξ' : Point F, 𝔮.absNorm * size ξ ≤ R * exp j → 𝔮.absNorm * size ξ' ≤ R * exp j →
      ‖∑ i, l i * pair (𝔞 * 𝔮) (packet a 𝔞 g (y + i) ξ) (packet a 𝔞 g (y + i) ξ')‖ ≤ B 𝔮 * R ^ 4

variable {a 𝔞 g} {ν : 𝓞 F}

theorem of_spread_ne_zero (h : spread a 𝔞 ν ≠ 0) : ν ≠ 0 ∧ ν ∈ 𝔞 ∧ ‖logs (pos ν) ν‖ < 1 := by
  simp only [spread, ne_eq, ite_eq_left_iff, mul_eq_zero, Classical.not_imp, not_or, Complex.ofReal_eq_zero] at h
  exact ⟨h.1, Ideal.dvd_span_singleton.1 (not_not.1 fun n => h.2.1 (dilate_of_not_dvd n a)),
    not_le.1 fun l => h.2.2 ((cone F).zero_of_le_dist (by rwa [dist_zero_right]))⟩

theorem mem_box_logs {y C : ℝ} (n : ν ≠ 0) (h : ‖logs y ν‖ ≤ C) : ν ∈ Family.box F C (y / finrank ℚ F) :=
  Family.mem_box.2 ⟨n, fun v => by
    simpa [logs, Complex.log_re, v.norm_embedding_eq] using (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ v).trans h)⟩

variable (a 𝔞) in
theorem exists_support (h : HasCompactSupport g) : ∃ s : Finset (𝓞 F), ∀ ν, spread a 𝔞 ν ≠ 0 → g (pos ν) ≠ 0 → ν ∈ s := by
  obtain ⟨x, le⟩ := h.isCompact.bddAbove
  refine ⟨Family.ball F (exp (1 + x / finrank ℚ F)), fun ν s z => Family.mem_ball.2 fun v => ?_⟩
  obtain ⟨n, -, l⟩ := of_spread_ne_zero s
  grw [Family.mem_ball.1 (mem_filter.1 (mem_box_logs n l.le)).1 v, le (subset_tsupport _ z)]

end Automorphic.Fourth

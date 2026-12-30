import Gln.GaussianModel.SteinbergForms.Leaf.RootsOfUnity
import Gln.GaussianModel.SteinbergRankThree.Adic.Ordinary

noncomputable section
namespace SteinbergForms.Local
open Maass SteinbergRankThree SteinbergRankThree.Half Filter Matrix Set
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots)
open Fintype (card)
variable [SteinbergRankThree.Datum] {σ : Scale} {ι α S : Type} [Fintype ι] {κ ρ : σ → Type} [∀ i, Fintype (κ i)]

def small (t : ℝ) (i : σ) : ℝ := (ℓ : ℝ) ^ (-t * σ.N i)

variable (ι) in
abbrev Pt := ι → Roots ℂ_[ℓ]

def chr (a : ι → ℚ_[ℓ]) (x : Pt ι) : ℂ_[ℓ] := ∏ j, x j (a j)

variable (ι) in
def polys (k : ℕ) : Subalgebra ℂ_[ℓ] (Pt ι → ℂ_[ℓ]) := Algebra.adjoin _ (chr '' {a | ‖a‖ ≤ (ℓ : ℝ) ^ k})

def coordAt (k : ℕ) (x : Pt ι) (j : ι) : ℂ_[ℓ] := x j ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1

def Periodic (k : ℕ) (U : Set (Pt ι)) : Prop := ∀ x ∈ U, ∀ y, coordAt k y = coordAt k x → y ∈ U

def Splits (k : ℕ) (U U' : Set (Pt ι)) (ε δ : ℝ) (f : Pt ι → ℂ_[ℓ]) : Prop :=
  ∃ g ∈ polys ι k, (∀ x ∈ U, ‖f x - g x‖ ≤ ε) ∧ ∀ x ∈ U', ‖g x‖ ≤ δ

def comb {J : Type} [Fintype J] (b : J → Pt ι → ℂ_[ℓ]) (v : J → Cl) (x : Pt ι) : ℂ_[ℓ] := ∑ j, (v j : ℂ_[ℓ]) * b j x

def IsInt (a : ∀ i, Matrix (ρ i) (κ i) Cl) : Prop := ∃ 𝕜 : Coef, ∀ i u v, a i u v ∈ 𝕜.int

structure Reads (U : ℝ → Set (Pt ι)) (C K ν : ℝ) (b : ∀ i, κ i → Pt ι → ℂ_[ℓ]) (a : ∀ i, Matrix (ρ i) (κ i) Cl) : Prop where
  int : IsInt a
  zero : ν ≤ 0 → ∀ i, a i = 0
  splits : 0 < ν → ∃ k, ∀ θ ≤ K, ∀ s ∈ Icc C K, ∀ᶠ i in σ.𝒰, ∀ v, ‖v‖ ≤ 1 → (∀ r, ‖(a i *ᵥ v) r‖ ≤ small θ i) →
    Splits k (U C) (U s) (small (θ - ν * C) i) (small (ν * (s - C)) i) (comb (b i) v)
  le : 0 < ν → ∀ k, ∀ θ ≤ K, ∀ s ∈ Icc 0 K, ∀ t ∈ Icc 0 K, ∀ᶠ i in σ.𝒰, ∀ v, ‖v‖ ≤ 1 →
    Splits k (U s) (U t) (small (θ + ν * (s + C)) i) (small (θ + ν * (t + C)) i) (comb (b i) v) → ∀ r, ‖(a i *ᵥ v) r‖ ≤ small θ i

structure ReadsOn (Y : Set S) (U : S → ℝ → Set (Pt ι)) (C K ν : ℝ) (b : ∀ i, κ i → Pt ι → ℂ_[ℓ]) (a : S → ∀ i, Matrix (ρ i) (κ i) Cl) : Prop where
  int : ∀ y ∈ Y, IsInt (a y)
  zero : ν ≤ 0 → ∀ y i, a y i = 0
  splits : 0 < ν → ∃ k, ∀ θ ≤ K, ∀ s ∈ Icc C K, ∀ᶠ i in σ.𝒰, ∀ y ∈ Y, ∀ v, ‖v‖ ≤ 1 → (∀ r, ‖(a y i *ᵥ v) r‖ ≤ small θ i) →
    Splits k (U y C) (U y s) (small (θ - ν * C) i) (small (ν * (s - C)) i) (comb (b i) v)
  le : 0 < ν → ∀ k, ∀ θ ≤ K, ∀ s ∈ Icc 0 K, ∀ t ∈ Icc 0 K, ∀ᶠ i in σ.𝒰, ∀ y ∈ Y, ∀ v, ‖v‖ ≤ 1 →
    Splits k (U y s) (U y t) (small (θ + ν * (s + C)) i) (small (θ + ν * (t + C)) i) (comb (b i) v) → ∀ r, ‖(a y i *ᵥ v) r‖ ≤ small θ i

theorem ReadsOn.reads {Y : Set S} {U : S → ℝ → Set (Pt ι)} {C K ν b} {a : S → ∀ i, Matrix (ρ i) (κ i) Cl} (h : ReadsOn Y U C K ν b a) {y} (m : y ∈ Y) :
    Reads (U y) C K ν b (a y) :=
  ⟨h.int y m, fun p => h.zero p y, fun p => (h.splits p).imp fun _ H θ l s o => (H θ l s o).mono fun _ H => H y m,
    fun p k θ l s o t q => (h.le p k θ l s o t q).mono fun _ H => H y m⟩

def HasSeries (τ : Pt ι → ι → ℂ_[ℓ]) (F : (ι →₀ ℕ) → ℂ_[ℓ]) (f : Pt ι → ℂ_[ℓ]) : Prop := ∀ x, HasSum (fun d => F d * ∏ j, τ x j ^ d j) (f x)

def IsSeries (τ : Pt ι → ι → ℂ_[ℓ]) (f : Pt ι → ℂ_[ℓ]) : Prop := ∃ F, (∀ d, ‖F d‖ ≤ 1) ∧ HasSeries τ F f

structure IsCoords (k : ℕ) (τ : Pt ι → ι → ℂ_[ℓ]) : Prop where
  zero : τ 0 = 0
  series (j : ι) : IsSeries (coordAt k) (τ · j)
  inverse (j : ι) : IsSeries τ (coordAt k · j)
  onto (t : ι → ℂ_[ℓ]) : ‖t‖ < 1 → ∃ x, τ x = t

structure IsSystem (k : ℕ) (b : ∀ i, κ i → Pt ι → ℂ_[ℓ]) : Prop where
  series : ∃ τ, IsCoords k τ ∧ ∃ 𝕜 : Coef, ∀ i j, ∃ F : (ι →₀ ℕ) → Cl, (∀ d, F d ∈ 𝕜.int) ∧ HasSeries τ (F ·) (b i j)
  many : ∃ C : ℝ, ∀ᶠ i in σ.𝒰, (σ.N i : ℝ) ^ card ι ≤ C * card (κ i)

variable (σ α) in
abbrev PolyMat (ρ κ : σ → Type) := ∀ i, Matrix (ρ i) (κ i) (MvPolynomial α Cl)

namespace PolyMat
variable (a : PolyMat σ α ρ κ)

def eval (w : α → Cl) (i : σ) : Matrix (ρ i) (κ i) Cl := (a i).map (MvPolynomial.eval w)

def IsInt : Prop := ∃ 𝕜 : Coef, ∀ i u v d, (a i u v).coeff d ∈ 𝕜.int

def SlowOn [Fintype α] [∀ i, Fintype (ρ i)] (W : Set (α → Cl)) (θ : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ (b : PolyMat σ (α ⊕ α) ρ ρ) (𝕜 : Coef) (c : ℝ), (∀ i u v d, (b i u v).coeff d ∈ 𝕜) ∧
    ∀ᶠ i in σ.𝒰, ∃ E : Finset (ρ i), E.card ≤ ε * card (κ i) ∧ ∀ o ∈ W, ∀ w w', ‖w - o‖ ≤ r → ‖w' - o‖ ≤ r →
      (∀ u v, ‖b.eval (Sum.elim w w') i u v‖ ≤ c) ∧ ∀ u ∉ E, ∀ v, ‖a.eval w i u v - ∑ t, b.eval (Sum.elim w w') i u t * a.eval w' i t v‖ ≤ small θ i

end PolyMat

structure Saturated (Y : Set S) (u : α → S → Cl) : Prop where
  le (a : α) : ∀ y ∈ Y, ‖u a y‖ ≤ 1
  near (s : Finset α) : ∀ ε > 0, ∃ Q : Finset (MvPolynomial α Cl), (∀ q ∈ Q, ∀ y ∈ Y, MvPolynomial.eval (u · y) q = 0) ∧
    ∀ w : α → Cl, (∀ a, ‖w a‖ ≤ 1) → (∀ q ∈ Q, MvPolynomial.eval w q = 0) → ∃ y ∈ Y, ∀ a ∈ s, ‖u a y - w a‖ ≤ ε

variable (ι) in
def mixed (u : α → S → Cl) : Subalgebra ℂ_[ℓ] (S × Pt ι → ℂ_[ℓ]) :=
  Algebra.adjoin _ ((range fun a p => (u a p.1 : ℂ_[ℓ])) ∪ range fun (k : ℕ × ι) p => coordAt k.1 p.2 k.2)

def Presented (Y : Set S) (u : α → S → Cl) (U : S → ℝ → Set (Pt ι)) (C : ℝ) : Prop :=
  ∀ K : ℝ, ∃ (Z : ι → S × Pt ι → ℂ_[ℓ]) (F : Finset (S × Pt ι → ℂ_[ℓ])) (e : ι → ℝ) (r r' : ℝ),
    (∀ j, Z j ∈ mixed ι u ∧ 0 < e j) ∧ (∀ f ∈ F, f ∈ mixed ι u) ∧ 0 ≤ r' ∧ r' < r ∧ r < 1 ∧ ∀ y ∈ Y,
      let V (s : ℝ) : Set (Pt ι) := {x | ‖x‖ ≤ r ∧ (∀ f ∈ F, ‖f (y, x)‖ ≤ 1) ∧ ∀ j, ‖Z j (y, x)‖ ≤ (ℓ : ℝ) ^ (-(e j * s))}
      (∀ x ∈ V 0, ‖x‖ ≤ r' ∧ ∀ f ∈ F, ‖f (y, x)‖ < 1) ∧ ∀ s ∈ Icc 0 K, U y (s + C) ⊆ V s ∧ V s ⊆ U y (s - C)

end SteinbergForms.Local

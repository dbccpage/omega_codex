import Gln.GaussianModel.AllRanks.Volume.SystemIntersection
import Gln.GaussianModel.AllRanks.ModeratePlaces.Moderate

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Volume Filter MeasureTheory
open Grand.Variety (Consts)
open scoped Pointwise

section
variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {𝒰 : Ultrafilter I} (𝓒 : Counter K F 𝒰)

def beyond (Λ : ℝ) (M N : I → Finset F) : ℝ := Λ * (𝓒.tail (M ⊔ N) Λ - 𝓒.tail N Λ)

structure Graded where
  W : ℕ → I → Finset F
  one (s : ℕ) : 𝓒.Sub 1 (W s)
  copy (g : I → 𝔖) (s : ℕ) : 𝓒.Sub (g • W s) (W s)
  mul {M N : I → Finset F} {a s : ℕ} : 𝓒.Sub M (W a) → 𝓒.Sub N (W s) → Apt M N → 𝓒.Sub (M * N) (W (a + s))

structure Polar (d : ℕ) extends Graded 𝓒 where
  vol : ℝ
  pos : 0 < vol
  dim : d ≠ 0
  mult (s : ℕ) : 𝓒.HasMult (W s) (vol * s ^ d)

def IsPower (b : I → F) (l : ℕ) (c : I → F) : Prop := ∀ i, IsPow (b i) l (c i)

def Loses (Λ : ℝ) (b : I → F) (l : ℕ) (M N : I → Finset F) (r : ℝ) : Prop := ∀ c, IsPower b l c → Apt (single c) (M ⊔ N) → beyond 𝓒 Λ (single c * M) N ≤ r

variable {𝓒}

def Graded.times (𝓦 : Graded 𝓒) (X : I → Finset F) (s : ℕ) : I → Finset F := X * (exists_separatedFamilies_smul (𝓦.W s) X).choose • 𝓦.W s

structure Filtration (𝓦 : Graded 𝓒) where
  X : ℕ → ℕ → I → Finset F
  zero (t : ℕ) : 𝓒.Sub (𝓦.W t) (X 0 t)
  le (j t : ℕ) : 𝓒.Sub (X j t) (𝓦.W (j + t))
  anti (j i t : ℕ) : 𝓒.Sub (X (j + i) t) (X j (t + i))
  copy (g : I → 𝔖) (j t : ℕ) : 𝓒.Sub (g • X j t) (X j t)
  mul {M N : I → Finset F} {i j s t : ℕ} : 𝓒.Sub M (X j t) → 𝓒.Sub N (X i s) → Apt M N → 𝓒.Sub (M * N) (X (j + i) (t + s))

def Filtration.sec {𝓦 : Graded 𝓒} (𝔞 : Filtration 𝓦) (j t : ℕ) : Set (I → F) := {c | 𝓒.Sub (single c) (𝔞.X j t)}

def Filtration.HasLong {d : ℕ} {𝓦 : Polar 𝓒 d} (𝔞 : Filtration 𝓦.toGraded) (b : I → F) : Prop :=
  ∀ R : ℕ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ Λ in atTop, Loses 𝓒 Λ b ((R + 4) * n) (𝓦.W n) (𝔞.X (R * n) (8 * n)) (ε * n ^ d)

end

section
open GaussianFoundations GaussianFoundations.Galois Maass
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {β I : Type} [Countable I] {h : β → Height k F} {𝒰 : Ultrafilter I}

def value (S : ModeratePlaces h 𝒰) (x : S.Index) (c : I → Op Ω) : (S.place x).Field := (S.place x).val (ultralimitMap 𝒰 fun i => Place.mapOf (c i))

variable (h 𝒰) in
def Dominates (A : ℕ → ℕ → Set (I → Op Ω)) (b : I → Op Ω) : Prop := ∀ (S : ModeratePlaces h 𝒰) (w : S.Index → ℝ), Measurable w →
  (∀ j t, ∀ s ∈ A j t, ∀ᵐ x ∂S.μ, (j * w x - 5 * t : ℝ) ≤ v (value S x s)) → ∀ᵐ x ∂S.μ, w x ≤ QuaternionForms.mean (value S x b)

end
end FormsAsCovers.Blur.Skoda

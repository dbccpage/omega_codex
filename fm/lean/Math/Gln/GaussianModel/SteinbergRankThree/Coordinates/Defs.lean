import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.Defs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Defs
import Gln.GaussianModel.MaassForms.AdicConstants.Calculus
import Gln.GaussianModel.MaassForms.RichFields.Stack

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {σ : Scale} {K K' : Lin} [Tensor K] [Tensor K']

variable (F K) in
@[ext] structure Mark where
  shift : Fin 3 → F
  thick : Addr → ℝ
  sub : K.Sub Unit

structure IsProblem (M : Set (Mark F K)) : Prop where
  finite : M.Finite
  thick : ∀ μ ∈ M, IsThickness μ.thick

section
variable [Complete K] (𝒜 : Adic σ F K) (z : Fin 3 → F) {m : σ → ℕ} {w : ℝ}

def kernel (R : Chart (Idx m w)) (ζ : Fin 3 → F) (A : Addr → ℝ) : K.Sub Unit := 𝒜.ker R fun x => Vanishes z m ζ A fun i => poly z i (x i)

def sol (R : Chart (Idx m w)) (M : Set (Mark F K)) : K.Sub Unit := 𝒜.top R ⊓ ⨅ μ ∈ M, kernel 𝒜 z R μ.shift μ.thick ⊔ μ.sub

@[irreducible] def countAt (m : σ → ℕ) (w : ℝ) (M : Set (Mark F K)) : ℝ :=
  w ^ 3 * sSup {r | ∃ R : Chart (Idx m w), (∀ μ ∈ M, On (↑R.sites)ᶜ μ.sub) ∧ rk (sol 𝒜 z R M) / rk (𝒜.top R) = r}

def count (w : ℝ) (M : Set (Mark F K)) : ℝ := countAt 𝒜 z (stdLevel σ) w M

def reading (w : ℝ) (M : Set (Mark F K)) (β : Addr → ℝ) (Y : K.Sub Unit) : ℝ := (count 𝒜 z w M - count 𝒜 z w (insert ⟨0, β, Y⟩ M)) / mass β

def step (w : ℝ) (M : Set (Mark F K)) : K.Sub Unit :=
  sInf {Y | ∃ β, IsThickness β ∧ 0 < β 0 ∧ count 𝒜 z w (insert ⟨0, β, Y⟩ M) = count 𝒜 z w M}

end

variable (K) in
structure Pattern where
  degree : ℝ
  height : ℝ
  degree_pos : 0 < degree
  height_pos : 0 < height
  n : ℕ
  thick : Fin n → Addr → ℝ
  sub : Fin n → K.Sub Unit
  isThickness (a) : IsThickness (thick a)
  label : Label K ℝ
  uniform : label.IsUniform
  apart : ∃ S T : Set Site, S.Countable ∧ T.Countable ∧ Disjoint S T ∧ (∀ a, On S (sub a)) ∧ label.In (On T)

theorem IsThickness.pull {A : Addr → ℝ} (h : IsThickness A) (g : Addrˣ) (u : Addr) : IsThickness fun x => A (x * g + u) := by
  obtain ⟨c, C, k, l⟩ := h
  exact ⟨by fun_prop, (fun x => (x - u) * (g⁻¹ : Addrˣ)) '' C, k.image (by fun_prop), fun x n => l _ fun m => n ⟨_, m, by simp⟩⟩

namespace Pattern
variable (p : Pattern K)

structure In (P : Class K) : Prop where
  sub (a) : P (p.sub a)
  label : p.label.In P

@[simps] def pull (g : Addrˣ) (u : Addr) : Pattern K :=
  { p with thick a x := p.thick a (x * g + u), isThickness a := (p.isThickness a).pull g u }

@[simps] def scale (s t : ℝ) : Pattern K :=
  { p with
    degree := Real.exp s * p.degree, degree_pos := mul_pos (Real.exp_pos _) p.degree_pos
    height := Real.exp t * p.height, height_pos := mul_pos (Real.exp_pos _) p.height_pos }

def act (h : Addrˣ) (p : Pattern K) : Pattern K := (p.pull h 0).scale 0 (Real.log (modulus h))

def translate (h : Addrˣ) (p : Pattern K) : Pattern K := (p.pull h 0).scale (-Real.log (modulus h)) 0

@[simps] def map (j : SitedFieldEmbedding K K') : Pattern K' :=
  { p with
    sub a := j (p.sub a), label := p.label.image j.toEmb, uniform := p.uniform.image _
    apart := let ⟨S, T, s, t, d, a, b⟩ := p.apart; ⟨S, T, s, t, d, fun i => j.on (a i), fun V => j.on (b V)⟩ }

def degreeAt (τ : ℝ) : ℝ := (1 + max τ 0) * p.degree

def thickAt (τ : ℝ) (a : Fin p.n) (u : Addr) : ℝ := p.height * (p.thick a u - max τ 0)

def problem (τ : ℝ) (ζ : Fin 3 → F) : Set (Mark F K) := .range fun a => ⟨ζ, p.thickAt τ a, p.sub a⟩

variable [Complete K]

def stepAt (𝒜 : Adic σ F K) (z ζ : Fin 3 → F) (τ : ℝ) : K.Sub Unit := step 𝒜 z (p.degreeAt τ) (p.problem τ ζ)

def valueOver (𝒜 : Adic σ F K) (z ζ : Fin 3 → F) : K.Sub Unit := p.label.integral (p.stepAt 𝒜 z ζ)

end Pattern

open Classical in
def lower (𝕜 : Coef) (v : Fin 3 → Cl) : Fin 3 → 𝕜.field := fun j => if h : v j ∈ 𝕜.field then ⟨v j, h⟩ else 0

@[irreducible] def coefOf (z ζ : Fin 3 → Cl) : Coef := (Coef.exists_subset ((Set.finite_range z).union (Set.finite_range ζ))).choose

variable [Complete K] [AdicAction σ K]

def Pattern.value (p : Pattern K) (z : Hs) (ζ : Fin 3 → Cl) : K.Sub Unit :=
  p.valueOver (adic K (coefOf z.vec ζ)) (lower _ z.vec) (lower _ ζ)

def Pattern.coord (p : Pattern K) (g : Addrˣ) (z : Hs) : K.Sub Unit := (p.translate g).value z 0

end SteinbergRankThree.Coordinates

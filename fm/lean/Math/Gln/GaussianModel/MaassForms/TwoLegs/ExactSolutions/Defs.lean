import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Defs
import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.Foundations.Slopes.Main

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Polynomial Finset Adic
open scoped Classical BigOperators

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓜 : Matrices τ F Adic.Admissible L)

structure Polys where
  ι : τ → Type
  [fintype : ∀ i, Fintype (ι i)]
  chart : Chart ι
  poly (i) : ι i → F[X]
  width : ℝ
  width_pos : 0 < width
  tendsto : Tendsto (fun i => (Fintype.card (ι i) / τ.N i : ℝ)) τ.𝒰 (𝓝 width)
  degree_lt (i u) : (poly i u).natDegree < Fintype.card (ι i)
  admissible : Adic.Admissible fun i => Matrix.of fun (n : ℕ) u => (poly i u).coeff n
  inverse : ∃ a : ∀ i, Matrix (ι i) ℕ F, Adic.Admissible a ∧ ∀ᶠ i in τ.𝒰, ∀ n < Fintype.card (ι i), ∑ u, a i u n • poly i u = X ^ n
  ne_zero : 𝓜.act (chart.kernel fun _ => 1) ≠ 0

attribute [instance] Polys.fintype

variable (F L) in
@[ext] structure Marked where
  toFun : F → L.Sub Unit
  finite : {a | toFun a ≠ ⊤}.Finite
  neutral (a) : Neutral (toFun a)

instance : CoeFun (Marked F L) fun _ => F → L.Sub Unit := ⟨Marked.toFun⟩

def Marked.support (X : Marked F L) : Finset F := X.finite.toFinset

@[simp] theorem Marked.mem_support {X : Marked F L} {a} : a ∈ X.support ↔ X a ≠ ⊤ := X.finite.mem_toFinset

def Marked.mean (X : Marked F L) : ℝ := 𝔼 a ∈ X.support, rk (X a)

namespace Polys
variable {𝓜} (T : Polys 𝓜)

def sites : Set Site := T.chart.sites

def K (d : F →₀ ℝ) : L.Sub Unit := ⨆ (m : ∀ i, Matrix (T.ι i) (T.ι i) F) (_ : Adic.Admissible m)
  (_ : ∀ i v a, (X - C a) ^ ⌊d a * τ.N i⌋₊ ∣ ∑ u, m i u v • T.poly i u), (𝓜.act (T.chart.kernel m)).image ⊤

def unit : ℝ := rk (T.K 0) / T.width

def sols (X : Marked F L) (s : ℝ) : L.Sub Unit := T.K 0 ⊓ X.support.inf fun a => T.K (.single a s) ⊔ X a

end Polys

def step (X : Marked F L) (s : ℝ) (a : F) (D : ℝ) : L.Sub Unit := sSup {Y | ∃ T : Polys 𝓜, ∃ η ∈ Set.Ioc 0 T.width,
  T.width ≤ D ∧ (∀ b, On T.sitesᶜ (X b)) ∧ On T.sitesᶜ Y ∧ Y ⊓ T.K 0 ≤ T.sols X s ⊔ T.K (.single a η)}

def count (X : Marked F L) (s D : ℝ) : ℝ := ⨆ T : {T : Polys 𝓜 // T.width = D ∧ ∀ b, On T.sitesᶜ (X b)}, rk (T.1.sols X s) / T.1.unit

variable (L) in
structure Dial extends Label L ℝ where
  uniform : toLabel.IsUniform
  neutral : toLabel.In Neutral
  sites : Set Site
  countable : sites.Countable
  on : toLabel.In (On sites)

def value (u : Dial L) (X : Marked F L) (s : ℝ) (a : F) : L.Sub Unit := u.integral fun t => step 𝓜 X s a (t * (s * #X.support))

structure ExactLine : Prop where
  on_K (T : Polys 𝓜) (d) : On T.sites (T.K d)
  unit_pos (T : Polys 𝓜) : 0 < T.unit
  rk_K (T : Polys 𝓜) {d : F →₀ ℝ} : 0 ≤ d → rk (T.K d) = T.unit * max (T.width - d.sum fun _ t => t) 0
  K_sup (T : Polys 𝓜) (d e) : T.K (d ⊔ e) = T.K d ⊓ T.K e
  rk_sols (T : Polys 𝓜) {X : Marked F L} {s : ℝ} : 0 < s → (∀ b, On T.sitesᶜ (X b)) → rk (T.sols X s) = T.unit * count 𝓜 X s T.width
  count_eq {X : Marked F L} {s D : ℝ} : 0 < s → s * #X.support ≤ D → count 𝓜 X s D = D - s * #X.support * (1 - X.mean)
  integral_step {X : Marked F L} {s a} (D) : 0 < s → X a = ⊤ → ∫ t in 0..D, rk (step 𝓜 X s a t) = count 𝓜 X s D
  on_step {X : Marked F L} {s a D R} : 0 < s → X a = ⊤ → (∀ b, On R (X b)) → On R (step 𝓜 X s a D)
  step_anti (X : Marked F L) {s s' : ℝ} (a D) : s ≤ s' → step 𝓜 X s' a D ≤ step 𝓜 X s a D
  count_sub (X : Marked F L) {s s' : ℝ} (D) : 0 < s → s ≤ s' → count 𝓜 X s D - count 𝓜 X s' D ∈ Set.Icc 0 ((s' - s) * #X.support)
  dist_value_log (u : Dial L) {X : Marked F L} {s s' a} : 0 < s → 0 < s' → X a = ⊤ → (∀ b, On u.sitesᶜ (X b)) →
    dist (value 𝓜 u X s a) (value 𝓜 u X s' a) ≤ 2 * |Real.log s - Real.log s'|
  on_value (u : Dial L) {X : Marked F L} {s a R} : 0 < s → X a = ⊤ → (∀ b, On u.sitesᶜ (X b)) → (∀ b, On R (X b)) → On (R ∪ u.sites) (value 𝓜 u X s a)
  rk_value (u : Dial L) {X : Marked F L} {s a} : 0 < s → X a = ⊤ → (∀ b, On u.sitesᶜ (X b)) → rk (value 𝓜 u X s a) = X.mean
  step_affine {X X' : Marked F L} {s : ℝ} {a c : F} : 0 < s → X a = ⊤ → c ≠ 0 → (∀ b, X' b = X (a + c * b)) → step 𝓜 X' s 0 = step 𝓜 X s a
  sections (u : Dial L) (T : Polys 𝓜) {X : Marked F L} {s : ℝ} {R} : 0 < s → s * #X.support ≤ T.width → (∀ b, On R (X b)) → Disjoint R u.sites →
    Disjoint (R ∪ u.sites) T.sites → ∃ S, On (R ∪ u.sites ∪ T.sites) S ∧ S ≤ T.sols X s ∧
      T.unit * ((T.width - s * #X.support) * X.mean + 2 * ∫ t in 0..1, count 𝓜 X s (t * (s * #X.support))) ≤ rk S ∧
      ∀ a, X a = ⊤ → ∀ η ≥ 0, exc S (T.K (.single a η) ⊔ value 𝓜 u X s a) ≤ 8 * η / s * (T.unit * η)

class ExactLines : Prop where
  out {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) : ExactLine 𝓦.toMatrices

end Maass.Legs

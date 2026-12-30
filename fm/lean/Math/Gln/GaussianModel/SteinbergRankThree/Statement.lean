import Mathlib

noncomputable section

namespace SteinbergRankThree.Statement

open NumberField IsDedekindDomain Filter Topology
open scoped AdeleRing TensorProduct

def hecke {G : Type} [Group G] (K : Subgroup G) (m : G) (φ : G → ℂ) : ℂ := ∑ᶠ c ∈ MulAction.orbit K (m : G ⧸ K), φ c.out

variable {E : Type} [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E))

def maximal : Subgroup (GL (Fin 3) (v.adicCompletion E)) := .closure {k | ∀ i j, Valued.v (k.1 i j) ≤ 1 ∧ Valued.v (k⁻¹.1 i j) ≤ 1}

def iwahori : Subgroup (GL (Fin 3) (v.adicCompletion E)) := .closure {k | k ∈ maximal v ∧ ∀ i j, j < i → Valued.v (k.1 i j) < 1}

open Classical in
def adeleAt (x : v.adicCompletion E) : 𝔸[E] :=
  (0, RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 E) => w.adicCompletionIntegers E) v x)

open Classical in
def charAt (χ : IdeleClassGroup (𝓞 E) E →ₜ* Circle) : ℂ :=
  if h : ∃ z : ℂ, ∀ ϖ : (v.adicCompletion E)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → χ (IdeleClassGroup.ofAdicCompletion (𝓞 E) E v ϖ) = z
  then h.choose else 0

variable (D : Type) [DivisionRing D] [Algebra E D]

variable (E) in
def Adeles : Type := 𝔸[E] ⊗[E] D

instance : Ring (Adeles E D) := inferInstanceAs (Ring (𝔸[E] ⊗[E] D))
instance : Algebra 𝔸[E] (Adeles E D) := inferInstanceAs (Algebra 𝔸[E] (𝔸[E] ⊗[E] D))
instance : TopologicalSpace (Adeles E D) := moduleTopology 𝔸[E] _

variable (E) in
def Adeles.of : D →+* Adeles E D := (Algebra.TensorProduct.includeRight (R := E) (A := 𝔸[E]) (B := D)).toRingHom

structure Splitting where
  emb : Matrix (Fin 3) (Fin 3) (v.adicCompletion E) →ₙ+* Adeles E D
  scalar (x) : emb (Matrix.scalar _ x) = algebraMap _ _ (adeleAt v x)

variable {v D} in
def Splitting.unit (ι : Splitting v D) : GL (Fin 3) (v.adicCompletion E) →* (Adeles E D)ˣ :=
  Units.map ⟨⟨fun m => 1 + ι.emb (m - 1), by simp⟩, fun m n => by
    simp only [mul_add, add_mul, one_mul, mul_one, ← map_mul, add_assoc, ← map_add]; congr 2; noncomm_ring⟩

variable (E) in
structure Eigenform where
  φ : (Adeles E D)ˣ → ℂ
  ne_zero : φ ≠ 0
  continuous : Continuous φ
  left (δ : Dˣ) (g) : φ (Units.map (Adeles.of E D).toMonoidHom δ * g) = φ g
  ω : 𝔸[E]ˣ →ₜ* Circle
  central (z : 𝔸[E]ˣ) (g) : φ (Units.map (algebraMap 𝔸[E] (Adeles E D)).toMonoidHom z * g) = ω z * φ g
  level : ∀ᶠ k in 𝓝 (1 : (Adeles E D)ˣ), algebraMap 𝔸[E] (Adeles E D) (1, 0) * (k.1 - 1) = 0 → ∀ g, φ (g * k) = φ g
  S : Finset (HeightOneSpectrum (𝓞 E))
  ι : ∀ v ∉ S, Splitting v D
  integral (x : D) : ∀ᶠ v in cofinite, ∀ h : v ∉ S, ∃ m, (∀ i j, Valued.v (m i j) ≤ 1) ∧ (ι v h).emb m = adeleAt v 1 • Adeles.of E D x
  unramified : ∀ v h g, ∀ k ∈ maximal v, φ (g * (ι v h).unit k) = φ g
  α : HeightOneSpectrum (𝓞 E) → Fin 3 → ℂ
  eigen : ∀ v h g (ϖ : v.adicCompletion E) (m : GL (Fin 3) (v.adicCompletion E)), Valued.v ϖ = WithZero.exp (-1 : ℤ) →
    let T := hecke (maximal v) m fun x => φ (g * (ι v h).unit x)
    (m.1 = .diagonal ![ϖ, 1, 1] → T = v.asIdeal.absNorm * (α v 0 + α v 1 + α v 2) * φ g) ∧
    (m.1 = .diagonal ![ϖ, ϖ, 1] → T = v.asIdeal.absNorm * (α v 0 * α v 1 + α v 0 * α v 2 + α v 1 * α v 2) * φ g) ∧
    (m.1 = .diagonal ![ϖ, ϖ, ϖ] → T = α v 0 * α v 1 * α v 2 * φ g)

namespace Eigenform

variable {D} (f : Eigenform E D)

def Steinberg (v : HeightOneSpectrum (𝓞 E)) : Prop := ∃ ι : Splitting v D, ∀ g, (∀ k ∈ iwahori v, f.φ (g * ι.unit k) = f.φ g) ∧
  ∀ (ϖ : v.adicCompletion E) (m : GL (Fin 3) (v.adicCompletion E)), Valued.v ϖ = WithZero.exp (-1 : ℤ) →
    m.1 = !![0, 1, 0; 1, 0, 0; 0, 0, 1] ∨ m.1 = !![1, 0, 0; 0, 0, 1; 0, 1, 0] ∨ m.1 = !![0, 0, ϖ⁻¹; 0, 1, 0; ϖ, 0, 0] →
      hecke (iwahori v) m (fun x => f.φ (g * ι.unit x)) = -f.φ g

def Riemann : Prop := ∀ χ, ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
  (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ f.S} => ∏ i, (1 - charAt v.1 χ * f.α v i * (v.1.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) (L s)) ∧
  ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2

def Ramanujan : Prop := ∀ v ∉ f.S, ∀ i, ‖f.α v i‖ = 1

def Degenerate : Prop := ∃ n > 0, ∃ χ, ∀ ε > 0, ∀ᶠ v : HeightOneSpectrum (𝓞 E) in cofinite,
  v.asIdeal.absNorm.Prime → ∃ i, ‖f.α v i ^ (n : ℕ) - charAt v χ‖ < ε

end Eigenform

def IsRational : Prop := v.asIdeal.absNorm.Prime ∧ (v.asIdeal.absNorm : 𝓞 E) ∉ v.asIdeal ^ 2

def Claims : Prop := ∀ (E D : Type) [Field E] [NumberField E] [IsTotallyReal E] [IsGalois ℚ E] [DivisionRing D] [Algebra E D]
  [Algebra.IsCentral E D], Module.finrank E D = 9 → ∀ (f : Eigenform E D) (v), IsRational v → f.Steinberg v → ¬f.Degenerate →
    f.Riemann ∧ f.Ramanujan

end SteinbergRankThree.Statement

import Gln.GaussianModel.SteinbergRankThree.Statement
import Gln.GaussianModel.Ramanujan.Statement

noncomputable section
namespace SteinbergForms.Statement
open NumberField IsDedekindDomain Filter Topology
open SteinbergRankThree.Statement (Adeles adeleAt hecke)
open RamanujanBound.Statement (maximalCompact heckeMatrix)
open scoped AdeleRing

variable (n : ℕ) {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (D : Type) [DivisionRing D] [Algebra F D]

structure Splitting where
  emb : Matrix (Fin n) (Fin n) (v.adicCompletion F) →ₙ+* Adeles F D
  scalar (x) : emb (Matrix.scalar _ x) = algebraMap _ _ (adeleAt v x)

variable {n v D} in
def Splitting.unit (ι : Splitting n v D) : GL (Fin n) (v.adicCompletion F) →* (Adeles F D)ˣ :=
  Units.map ⟨⟨fun m => 1 + ι.emb (m - 1), by simp⟩, fun m n => by
    simp only [mul_add, add_mul, one_mul, mul_one, ← map_mul, add_assoc, ← map_add]; congr 2; noncomm_ring⟩

variable (F) in
structure Eigenform where
  φ : (Adeles F D)ˣ → ℂ
  ne_zero : φ ≠ 0
  continuous : Continuous φ
  left (δ : Dˣ) (g) : φ (Units.map (Adeles.of F D).toMonoidHom δ * g) = φ g
  ω : 𝔸[F]ˣ →ₜ* Circle
  central (z : 𝔸[F]ˣ) (g) : φ (Units.map (algebraMap 𝔸[F] (Adeles F D)).toMonoidHom z * g) = ω z * φ g
  level : ∀ᶠ k in 𝓝 (1 : (Adeles F D)ˣ), algebraMap 𝔸[F] (Adeles F D) (1, 0) * (k.1 - 1) = 0 → ∀ g, φ (g * k) = φ g
  S : Finset (HeightOneSpectrum (𝓞 F))
  ι : ∀ v ∉ S, Splitting n v D
  integral (x : D) : ∀ᶠ v in cofinite, ∀ h : v ∉ S, ∃ m, (∀ i j, Valued.v (m i j) ≤ 1) ∧ (ι v h).emb m = adeleAt v 1 • Adeles.of F D x
  unramified : ∀ v h g, ∀ k ∈ maximalCompact n v, φ (g * (ι v h).unit k) = φ g
  α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ
  eigen : ∀ v h (ϖ : (v.adicCompletion F)ˣ), Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → ∀ j, 1 ≤ j → j ≤ n → ∀ g,
    hecke (maximalCompact n v) (heckeMatrix ϖ j) (fun x => φ (g * (ι v h).unit x)) =
      (√(v.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) * (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α v i) * φ g

namespace Eigenform
variable {n D} (f : Eigenform n F D)

def satake (v : HeightOneSpectrum (𝓞 F)) : Multiset ℂ := Finset.univ.val.map (f.α v)

def Ramanujan : Prop := ∀ᶠ v in cofinite, ∀ i, ‖f.α v i‖ = 1

end Eigenform
end SteinbergForms.Statement

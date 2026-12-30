import Gln.GaussianModel.Foundations.Statement.ExistenceOfCurves

noncomputable section
namespace GaussianFoundations.Motives
open Filter MeasureTheory Galois NumberField Set
open Integers (Cover PrimePlace placesOver HoldsForMostPlaces)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ℓ r : ℕ} [Fact ℓ.Prime]

namespace Curve

structure BelongsTo (c : Curve Θ.primes Z) (N : Cover Θ Z) : Prop where
  mem_K (w ψ) : N.field (c.K w ψ)
  act_K (u) {w : ℕ} {ψ} : IsOpenProfile ψ → mass ψ < w → N.act u (c.K w ψ) = c.K w fun z => ψ (z * u⁻¹)
  periods : ∀ p ∈ c.good, ∀ᵐ v ∂placesOver Θ.primes p, N.act.periods v = Subgroup.zpowers (c.frob (p, v))

end Curve

def Restriction {Z' : Flow} (M : Cover Θ Z) (N : Cover Θ Z') (q : Onto Z Z') : Prop := ∀ (ι : Type) [Finite ι] (X : L.Sub ι),
  (N.field X ↔ M.field X ∧ ∀ u, q u = 1 → M.act u X = X) ∧ (N.field X → ∀ u, N.act (q u) X = M.act u X)

def HasTower (F : Frobenii Θ.primes) (M : Cover Θ Z) : Prop := ∃ T : Tower F M.act,
  ∀ (Z' : Flow) (q : Onto Z Z') (h : Z'.Lie), ∃ N : Cover Θ Z', (T.curve q h).BelongsTo N ∧ Restriction M N q

variable (Θ)

structure AllCurves (F : Frobenii Θ.primes) where
  curve {Z : Flow} : Cover Θ Z → Z.Lie → FullCurve Θ.primes Z
  belongsTo {Z : Flow} (N : Cover Θ Z) (h) : (curve N h).BelongsTo N
  good_iff {Z : Flow} (N : Cover Θ Z) (h p) : p ∈ (curve N h).good ↔ ∀ᵐ v ∂placesOver Θ.primes p, ∀ u ∈ N.act.periods v, Z.pos u = 0 → u = 1
  covers {Z Z' : Flow} {M : Cover Θ Z} {N : Cover Θ Z'} (h h') : N.field ≤ M.field →
    ∃ q, Restriction M N q ∧ (curve M h).Covers (curve N h').toCurve q
  composita {Z₁ Z₂ : Flow} (N₁ : Cover Θ Z₁) (N₂ : Cover Θ Z₂) (h₁ h₂) :
    ∃ (Z : Flow) (N : Cover Θ Z) (h : Z.Lie), N.field = N₁.field ⊔ N₂.field ∧ (curve N₁ h₁).good ∩ (curve N₂ h₂).good ⊆ (curve N h).good
  numberFields : ∃ (C : ℝ) (Z : Flow) (M : Cover Θ Z) (σ : Z.ker ≃ₜ* GalQ), ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E],
    ∃ (Z' : Flow) (N : Cover Θ Z') (h : Z'.Lie) (q : Onto Z Z') (e : Z'.ker ≃* (E ≃ₐ[ℚ] E)), Restriction M N q ∧ (curve N h).OfField F ∅ C E e ∧
      ∀ (g : Z.ker) (g' : Z'.ker), q g = g' → ∀ x : E, e g' x = σ g x
  enough : F.EnoughCurves ∅ fun _ => {c | ∃ N h, (curve N h).toCurve = c}

structure Appendix (F : Frobenii Θ.primes) : Prop where
  curves {Z : Flow} (N : Cover Θ Z) : Z.Lie → ∃ c : FullCurve Θ.primes Z, c.BelongsTo N
  lFunctions {Z : Flow} {N : Cover Θ Z} {c : FullCurve Θ.primes Z} : Z.Lie → c.BelongsTo N → c.HasLFunctions
  numberFields : ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
    ∃ (Z : Flow) (N : Cover Θ Z) (c : FullCurve Θ.primes Z) (e : Z.ker ≃* (E ≃ₐ[ℚ] E)), Z.Lie ∧ c.BelongsTo N ∧
      (∀ p : Nat.Primes, ¬(p.1 : ℤ) ∣ discr E → p ∈ c.good ∧ ∀ᵐ v ∂placesOver Θ.primes p,
        ∃ 𝔭 : Ideal (𝓞 E), 𝔭.IsPrime ∧ (p.1 : 𝓞 E) ∈ 𝔭 ∧ ∀ x : 𝓞 E, e (c.colour (p, v)) • x - x ^ p.1 ∈ 𝔭) ∧
      ∀ (g : Z.ker) (ξ : ℝ), ∀ h > 0, ∀ ι ∈ Ioc (0 : ℝ) (1 / 2),
        let ψ := constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ Z.phase z = g}
        c.energy ψ ≤ .ofReal (C * h * comass ψ * (genus E + Real.log ι⁻¹))
  composita (Z : ℕ → Flow) (N : ∀ i, Cover Θ (Z i)) : ∃ (Z' : Flow) (M : Cover Θ Z'), HasTower F M ∧ ∀ i, (N i).field ≤ M.field
  recurrence {A} : Recurrent Θ.primes A → ∃ (Z : Flow) (M : Cover Θ Z), HasTower F M ∧ LiesAlong M.act A
  allCurves : Nonempty (AllCurves Θ F)

def System.HasExtension (S : System ℓ r) : Prop :=
  ∃ (Z : Flow) (N : Cover Θ Z) (c : FullCurve Θ.primes Z), Z.Lie ∧ c.BelongsTo N ∧ c.HasAngles S ∧ c.HasTraces S

end GaussianFoundations.Motives

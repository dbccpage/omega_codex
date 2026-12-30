import Gln.Reciprocity.FontaineMazur.Model.Places
import Gln.Reciprocity.FontaineMazur.Ground.Defs

noncomputable section

open NumberField IsDedekindDomain MetricLattice Finset

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F]

def Line.closeness (𝔭 : HeightOneSpectrum (𝓞 F)) : OnePoint (𝓞 F) → OnePoint (𝓞 F) → ℝ
  | .some c, .some c' => 𝔭.ord ((c - c' : 𝓞 F) : F)
  | _, _ => 0

structure Line (E : Bundle Λ) (V : FieldDepths P F) (n : ℝ) where
  sub : OnePoint (𝓞 F) → ℝ → E.Sub
  pos : 0 < n
  antitone : ∀ c, Antitone (sub c)
  sub_zero : ∀ c, sub c 0 = ⊤
  finDeg : ∀ c s, (sub c s).FinDeg
  val_inf : ∀ {T : Type} [Fintype T] {c : T → OnePoint (𝓞 F)} {s : T → ℝ}, c.Injective → 0 ≤ s → ∑ t, s t ≤ n →
    val (univ.inf fun t => sub (c t) (s t)) = 1 - (∑ t, s t) / n
  cut_le : ∀ (𝔭) {T : Type} [Fintype T] {c : T → OnePoint (𝓞 F)} {s s' : T → ℝ} {b d : ℝ}, c.Injective → 0 ≤ s →
    0 ≤ s' → ∑ t, max (s t) (s' t) ≤ n → 0 ≤ d →
    ∑ t with s' t < s t, ∑ u with s u < s' u, (s t - s' t + (s' u - s u)) * Line.closeness 𝔭 (c t) (c u) ≤ b →
    (univ.inf fun t => sub (c t) (min (s t) (s' t))).cut (-(b • V 𝔭) +ᵥ E.o) (-(d • V 𝔭) +ᵥ E.o) ≤
      (univ.inf fun t => sub (c t) (s t)).red (d • V 𝔭) ⊔ (univ.inf fun t => sub (c t) (s' t)).red (d • V 𝔭)
  red_le : ∀ (𝔭) {c c' : OnePoint (𝓞 F)} {s t d : ℝ}, 0 ≤ s → 0 ≤ t → 0 ≤ d → d ≤ t * Line.closeness 𝔭 c c' →
    (sub c' (s + t)).red (d • V 𝔭) ≤ (sub c s).red (d • V 𝔭)

end FontaineMazurTheory

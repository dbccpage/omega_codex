import Gln.GaussianModel.Foundations.Moduli.Defs
import Gln.GaussianModel.Foundations.CurveSquare.Main
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Types

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set Places Rules MeasureTheory

variable {L : Lin} [World L] [Sheaves L] [Places L] {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] (c : SmoothCurve L)

namespace SmoothCurve

def IsLeg (F : Rules.Factor c.square) : Prop := ∃ (f : Frame c.toCurve) (g : Equiv.Perm Site), f.factor.Copy F g

theorem isLeg_factor (f : Frame c.toCurve) : c.IsLeg f.factor := ⟨f, 1, by constructor <;> simp⟩

theorem IsLeg.of_copy {c : SmoothCurve L} {F G : Rules.Factor c.square} {g} (l : c.IsLeg F) (h : F.Copy G g) : c.IsLeg G :=
  let ⟨f, k, e⟩ := l
  ⟨f, g * k, by constructor <;> simp [h.width, h.sites, h.T, h.Γ, h.van, h.K, e.width, e.sites, e.T, e.Γ, e.van, e.K, perm_mul, image_image]⟩

theorem IsLeg.copy {c : SmoothCurve L} {F : Rules.Factor c.square} (l : c.IsLeg F) (g) : c.IsLeg (F.copy g) := l.of_copy (F.copy_spec g)

theorem exists_leg {k : ℕ} (p : 0 < k) {S : Set Site} (s : S.Countable) : ∃ F, c.IsLeg F ∧ F.width = k ∧ Disjoint S F.sites :=
  let ⟨f, e, _⟩ := exists_frame c.toCurve p countable_empty
  let ⟨g, d⟩ := Site.exists_disjoint f.factor.countable s
  ⟨_, (c.isLeg_factor f).copy g, congrArg Nat.cast e, d⟩

structure TwoLegs (F G : Rules.Factor c.square) (w₁ w₂ : ℝ) : Prop where
  left : c.IsLeg F
  right : c.IsLeg G
  disjoint : Disjoint F.sites G.sites
  le_left : w₁ ≤ F.width
  le_right : w₂ ≤ G.width

def SameType (x : c.Valued Ω) (x' : c.Valued Ω') : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : L.Sub ι⦄, c.Alg X → c.Alg Y → exc (x X) (x Y) = exc (x' X) (x' Y)

end SmoothCurve

class Regularity : Prop where
  thin_layer {ι : Type} [Finite ι] {B : L.Sub ι} {ε : ℝ} : c.Alg B → Bdl B → On c.σ.sitesᶜ B → 0 < ε →
    ∃ δ > 0, ∀ {z α φ} (k), Thin δ z α → IsProfile φ →
      exc (c.σ.Γ k (Sheaf.sheaf B) ⊓ (c.K k φ).left ι) ((c.K k (φ + α)).left ι ⊔ (c.tr z B).right (Fin k)) ≤ ε * mass α
  thin_layer_leg {B : L.Sub Unit} {ε : ℝ} : c.Alg B → Bdl B → 0 < ε →
    ∃ δ > 0, ∀ {z α φ} (F : Rules.Factor c.square), On F.sitesᶜ B → Thin δ z α → IsProfile φ →
      F.width * exc (F.Γ B ⊓ F.K φ) (F.K (φ + α) ⊔ c.tr z B) ≤ ε * mass α
  map_K_T {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} (r : c.IsRegular x) {φ} (p : IsProfile φ) (k w) :
    x (c.K k φ ⊓ c.σ.T k w) = x (c.K k φ) ⊓ x (c.σ.T k w)
  map_Γ_K_T {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} (r : c.IsRegular x) {F} (l : c.IsLeg F) {B φ} (o : F.Off B) (p : IsProfile φ) (w) :
    x (F.Γ B ⊓ F.K φ ⊓ F.T w) = x (F.Γ B) ⊓ x (F.K φ) ⊓ x (F.T w)
  map_K_sup {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} (r : c.IsRegular x) {φ ψ} (p : IsProfile φ) (q : IsProfile ψ)
    (h : ∀ s t, ψ s < φ s → φ t < ψ t → s⁻¹ * t ∉ c.periods x) (k) : x (c.K k (φ ⊔ ψ)) = x (c.K k φ) ⊓ x (c.K k ψ)
  two_legs {ψ} (M : ℝ) {ε : ℝ} : c.square.Fin ψ → 0 < ε → ∃ w, ∀ {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} {F G w₁ w₂ φ₁ φ₂},
    c.IsRegular x → c.TwoLegs F G w₁ w₂ → w ≤ max w₁ w₂ → IsProfile φ₁ → IsProfile φ₂ → mass φ₁ ≤ M → mass φ₂ ≤ M →
      F.width * G.width * exc (x (G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂) ⊓ x (F.K φ₁) ⊓ x (G.K φ₂))
        (x (G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂ ⊓ F.K φ₁ ⊓ G.K φ₂)) ≤ ε
  leading_one {ψ φ β β'} {w₀ ε : ℝ} : c.square.Fin ψ → IsProfile φ → IsProfile β → IsProfile β' → β ≤ β' → comass ψ + mass β' < w₀ → 0 < ε →
    ∃ w, ∀ {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} {F G w₁ w₂} {C : Ω.Sub Unit},
      c.IsRegular x → c.TwoLegs F G w₁ w₂ → w₀ ≤ w₂ → w ≤ max w₁ w₂ → On G.sitesᶜ C →
        F.width * (∫ ξ, (β' ξ - β ξ) * exc (x (F.K (φ + Flow.line.shift ξ ψ) ⊓ F.T w₁)) C) - ε ≤
          F.width * G.width * exc (x (G.Γ (F.K ψ) ⊓ F.T w₁ ⊓ G.T w₂) ⊓ x (F.K φ) ⊓ x (G.K β)) (C ⊔ x (G.K β'))
  leading_Γ {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} (r : c.IsRegular x) {G} (l : c.IsLeg G) {B β β' w} {C : Ω.Sub Unit} :
    c.Alg B → Bdl B → On G.sitesᶜ B → IsProfile β → IsProfile β' → β ≤ β' → w ≤ G.width → On G.sitesᶜ C →
      (∫ ξ, (β' ξ - β ξ) * exc (x (c.tr ξ B)) C) - h1 ⊥ B (w - mass β') ≤ G.width * exc (x (G.Γ B ⊓ G.T w) ⊓ x (G.K β)) (C ⊔ x (G.K β'))
  leading_two {ψ ψ' β β'} (w₁ w₃ : ℝ) {ε : ℝ} : c.square.Fin ψ → c.square.Fin ψ' → IsProfile β → IsProfile β' → β ≤ β' → 0 < ε →
    ∃ w, ∀ {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} {F G H w₂} {C : Ω.Sub Unit},
      c.IsRegular x → c.TwoLegs F G w₁ w₂ → c.TwoLegs H G w₃ w₂ → Disjoint F.sites H.sites → w ≤ w₂ → On G.sitesᶜ C →
        F.width * H.width * (∫ ξ, (β' ξ - β ξ) *
          exc (x (F.K (Flow.line.shift ξ ψ) ⊓ F.T w₁) ⊓ x (H.K (Flow.line.shift ξ ψ') ⊓ H.T w₃)) C) - ε ≤
        F.width * H.width * G.width * exc (x (G.Γ (F.K ψ) ⊓ G.Γ (H.K ψ') ⊓ F.T w₁ ⊓ H.T w₃ ⊓ G.T w₂) ⊓ x (G.K β)) (C ⊔ x (G.K β'))
  exists_bound_on_jumps {ι : Type} [Finite ι] {X Y : L.Sub ι} {ε : ℝ} : c.Alg X → c.Alg Y → 0 < ε → ∃ M : ℝ, ∀ {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} {ℓ},
    c.Free ℓ x → volume {ξ ∈ Icc 0 ℓ | exc (x (c.flow ξ X)) (x (c.flow ξ Y)) < exc X Y - ε} ≤ .ofReal M

namespace SmoothCurve
export Regularity (thin_layer thin_layer_leg two_legs leading_one leading_two exists_bound_on_jumps)
namespace IsRegular
export Regularity (map_K_T map_Γ_K_T map_K_sup leading_Γ)
end IsRegular
end SmoothCurve

class PlacesAreFlat : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) (v : L.Place) :
    ∃ (E : Nullstellensatz.Extension c.consts.lin) (x : c.Valued E.Ω), Nullstellensatz.FlatExt E.j ∧ c.SameType x (c.place v) ∧
      ∀ {ι : Type} [Finite ι] (X : c.consts.lin.Sub ι), x (c.consts.incl X) = E.j X

end GaussianFoundations.Moduli
